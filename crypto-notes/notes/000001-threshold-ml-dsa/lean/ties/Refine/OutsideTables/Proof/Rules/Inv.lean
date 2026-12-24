import Refine.OutsideTables.Statement.Rules
import Refine.OutsideTables.Proof.Signer.Memory
/-! # What the events so far say of the memory -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)

def coinOf : Event → Option Item
  | .listed n .. | .seeded n | .masked n .. | .opened n _ | .answered n .. | .shown n .. => some n
  | .responded .. => none
/-- The event may follow these events. -/
def Due (before : List Event) : Event → Prop
  | .responded a _ => ∃ n i, .answered n i a ∈ before
  | .listed _ _ _ items => items.Nodup ∧ ∀ early n S μ l late, before = early ++ .listed n S μ l :: late → ∀ x ∈ items, x ∈ l → ∃ j, .shown n j 1 ∈ late
  | .seeded n => (∃ S μ l, .listed n S μ l ∈ before) ∧ .seeded n ∉ before
  | .masked n i _ => .seeded n ∈ before ∧ (i = 0 ∨ ∃ k, .masked n (i - 1) k ∈ before)
  | .opened n i => (∃ k, .masked n i k ∈ before) ∧ .opened n i ∉ before
  | .answered n i _ => .opened n i ∈ before ∧ (i = 0 ∨ .shown n (i - 1) 0 ∈ before) ∧ ∀ j, .shown n j 1 ∉ before
  | .shown n i _ => ∃ a, .answered n i a ∈ before
/-- The position x with number i of the list on coin n stands as the events say. -/
def Stands (log : List Event) (n : Item) (i : ℕ) (x : Place) : Prop := (x.step ≠ .Listed → ∃ k, .masked n i k ∈ log) ∧
  (.opened n i ∈ log ↔ x.step = .Opened ∨ x.step = .Answered) ∧ (x.step = .Answered → .answered n i x.attempt ∈ log) ∧ ∀ b ∈ x.shown, .shown n i b ∈ log
structure Told (log : List Event) (o : Opened) : Prop where
  seeds : o.seeds ≠ none ↔ .seeded o.coin ∈ log
  one : ∀ j, .shown o.coin j 1 ∉ log
  places : ∀ i, ∀ x ∈ o.places[i]?, Stands log o.coin i x
def coinsIn (log : List Event) : List Item := log.filterMap fun | .listed n _ _ _ => some n | _ => none
def kitsIn (log : List Event) : List Item := log.filterMap fun | .masked _ _ k => some k | _ => none
def attemptsIn (log : List Event) : List Item := log.filterMap fun | .answered _ _ a => some a | _ => none
structure Inv (p : Profile) (m : Memory) (seen : List Bytes) (log : List Event) : Prop where
  fit : FitMemory p m
  known : ∀ h ∈ m.stock, ridOf h ∈ seen
  coins : (m.lists.map (·.coin)).Nodup
  listed : ∀ n S μ l, .listed n S μ l ∈ log → n.kind = 2 ∧ ¬ FreeIn m.stock n ∧ ∀ x ∈ n :: l, x.rid ∈ seen
  opens : ∀ o ∈ m.lists, .listed o.coin o.S o.mu o.items ∈ log
  named : ∀ e ∈ log, ∀ n ∈ coinOf e, ∃ S μ l, .listed n S μ l ∈ log
  masked : ∀ n i k, .masked n i k ∈ log → k.kind = 1 ∧ k.rid ∈ seen ∧ ¬ FreeIn m.stock k ∧ ∀ o ∈ m.lists, ∀ x ∈ o.places, x.kit = k → x.step ≠ .Listed
  answered : ∀ n i a, .answered n i a ∈ log → a.kind = 0 ∧ a.rid ∈ seen ∧ ¬ FreeIn m.stock a ∧
    ∀ o ∈ m.lists, ∀ x ∈ o.places, x.attempt = a → x.step = .Answered
  responded : ∀ a c, .responded a c ∈ log → c ≠ none ∧ (∃ n i, .answered n i a ∈ log) ∧ (∀ c', .responded a c' ∈ log → c = c') ∧
    ∀ o ∈ m.lists, ∀ x ∈ o.places, x.attempt = a → x.pick = c
  state : ∀ o ∈ m.lists, Told log o
  again : ∀ early n S μ l late, log = early ++ .listed n S μ l :: late → ∀ x ∈ l,
    (∃ j, .shown n j 1 ∈ late) ∨ ¬ FreeIn m.stock x ∧ ∀ o ∈ m.lists, x ∈ o.items → o.coin = n
  once : (coinsIn log).Nodup ∧ (kitsIn log).Nodup ∧ (attemptsIn log).Nodup
  order : ∀ before e after, log = before ++ e :: after → Due before e
variable {p : Profile} {m m' : Memory} {seen : List Bytes} {log : List Event}

theorem split_last {α : Type} {l a b : List α} {e x : α} (h : l ++ [e] = a ++ x :: b) : l = a ∧ e = x ∧ b = [] ∨ ∃ c, l = a ++ x :: c ∧ b = c ++ [e] := by
  rcases List.eq_nil_or_concat b with rfl | ⟨c, y, rfl⟩
  · exact .inl ⟨(List.append_inj' h rfl).1, by simpa using (List.append_inj' h rfl).2, rfl⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨u, v⟩ := List.append_inj' h rfl
    exact .inr ⟨c, u, by simp_all⟩
theorem Inv.ordered (I : Inv p m seen log) {e} (d : Due log e) : ∀ before x after, log ++ [e] = before ++ x :: after → Due before x := fun _ _ _ h =>
  (split_last h).elim (fun ⟨a, b, _⟩ => a ▸ b ▸ d) fun ⟨_, a, _⟩ => I.order _ _ _ a
/-- Fewer lists and free items, with no event. -/
theorem Inv.less (I : Inv p m seen log) (f : FitMemory p m') (l : m'.lists.Sublist m.lists) {seen'} (s : ∀ r ∈ seen, r ∈ seen')
    (k : ∀ h ∈ m'.stock, ridOf h ∈ seen') (free : ∀ x : Item, x.rid ∈ seen → FreeIn m'.stock x → FreeIn m.stock x) : Inv p m' seen' log where
  fit := f
  known := k
  coins := I.coins.sublist (l.map _)
  listed n S μ i h := let ⟨a, b, c⟩ := I.listed n S μ i h; ⟨a, fun d => b (free _ (c n (by simp)) d), fun x hx => s _ (c x hx)⟩
  opens o h := I.opens o (l.subset h)
  named := I.named
  masked n i x h := let ⟨a, b, c, d⟩ := I.masked n i x h; ⟨a, s _ b, fun e => c (free _ b e), fun o h => d o (l.subset h)⟩
  answered n i x h := let ⟨a, b, c, d⟩ := I.answered n i x h; ⟨a, s _ b, fun e => c (free _ b e), fun o h => d o (l.subset h)⟩
  responded a c h := let ⟨u, v, w, d⟩ := I.responded a c h; ⟨u, v, w, fun o h => d o (l.subset h)⟩
  state o h := I.state o (l.subset h)
  again e n S μ i t h x hx := (I.again e n S μ i t h x hx).imp_right fun ⟨a, b⟩ =>
    ⟨fun d => a (free _ ((I.listed n S μ i (by simp [h])).2.2 x (by simp [hx])) d), fun o h => b o (l.subset h)⟩
  once := I.once
  order := I.order
theorem Inv.fewer (I : Inv p m seen log) (f : FitMemory p m') (h : Fewer m m') : Inv p m' seen log :=
  I.less f h.lists (fun _ => id) (fun x hx => let ⟨y, a, b⟩ := List.mem_map.1 (h.rids x hx); b ▸ I.known y a) fun x _ => h.free x
theorem Told.other {o e} (h : Told log o) (c : coinOf e ≠ some o.coin) : Told (log ++ [e]) o := by
  have n {x} (q : coinOf x = some o.coin) : x ∈ log ++ [e] ↔ x ∈ log := by
    rw [List.mem_append, List.mem_singleton]; exact or_iff_left fun r => c (r ▸ q)
  refine ⟨by rw [n rfl]; exact h.seeds, fun j => by rw [n rfl]; exact h.one j, fun i x hx => ?_⟩
  obtain ⟨a, b, c, d⟩ := h.places i x hx
  exact ⟨fun q => (a q).imp fun _ => (n rfl).2, by rw [n rfl]; exact b, fun q => (n rfl).2 (c q), fun y q => (n rfl).2 (d y q)⟩
theorem mem_set {α : Type} {L : List α} {l a y} (h : y ∈ L.set l a) : y = a ∨ y ∈ L.eraseIdx l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_set]
  split
  exacts [.inl rfl, .inr (List.mem_eraseIdx_iff_getElem.2 ⟨j, by simpa using hj, Ne.symm ‹_›, rfl⟩)]
theorem mem_items {o : Opened} {x} (h : x ∈ o.places) : x.attempt ∈ o.items ∧ x.kit ∈ o.items :=
  ⟨List.mem_flatMap.2 ⟨x, h, by simp⟩, List.mem_flatMap.2 ⟨x, h, by simp⟩⟩
theorem Inv.apart (I : Inv p m seen log) {l o y} (e : m.lists[l]? = some o) (h : y ∈ m.lists.eraseIdx l) : y.coin ≠ o.coin := fun q =>
  Sign.apart (g := fun o : Opened => [o.coin]) (by rw [← List.map_eq_flatMap]; exact I.coins) e h (List.mem_singleton.2 rfl) (List.mem_singleton.2 q)
theorem Inv.lent (I : Inv p m seen log) {o x} (h : o ∈ m.lists) (hx : x ∈ o.items) : x.rid ∈ seen ∧ ¬ FreeIn m.stock x :=
  ⟨let ⟨y, a, b, _⟩ := I.fit.items.2 o h x hx; b ▸ I.known y a, lent_not_free I.fit.stock.1 (I.fit.items.2 o h x hx)⟩

/-- A List request keeps the invariant and logs the event listed. -/
theorem Inv.start {s : Lasting} {A o} (I : Inv s.record.profile m seen log) (h : Started s m A o m') :
    Inv s.record.profile m' seen (log ++ [.listed o.coin o.S o.mu o.items]) := by
  obtain ⟨e1, -, -, -⟩ := h.lists
  have was {x} (hx : x ∈ o.coin :: o.items) := (h.items.2 x hx).1
  have less {x} (c : FreeIn m'.stock x) := (h.stock.free c).resolve_right id
  have new {e} (he : e ∈ log) : coinOf e ≠ some o.coin := fun q =>
    let ⟨_, _, _, c⟩ := I.named e he _ q; (I.listed _ _ _ _ c).2.1 (was (by simp))
  have old {e} (q : ∀ n S μ l, e ≠ .listed n S μ l) : e ∈ log ++ [.listed o.coin o.S o.mu o.items] ↔ e ∈ log := by simp [q]
  have up {e} (q : e ∈ log) : e ∈ log ++ [.listed o.coin o.S o.mu o.items] := List.mem_append_left _ q
  have no {e} (q : ∀ n S μ l, e ≠ .listed n S μ l) (c : coinOf e = some o.coin) : e ∉ log ++ [.listed o.coin o.S o.mu o.items] :=
    fun r => new ((old q).1 r) c
  have known {x} (c : FreeIn m.stock x) : x.rid ∈ seen := let ⟨y, a, b, _⟩ := c; b ▸ I.known y a
  have both {P : Opened → Prop} (a : ∀ y ∈ m.lists, P y) (b : P o) : ∀ y ∈ m'.lists, P y :=
    e1 ▸ List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 b⟩
  refine ⟨h.fit I.fit, fun y hy => ?_, ?_, fun n S μ l q => ?_, both (fun y hy => up (I.opens y hy)) (by simp), fun e q n hn => ?_,
    fun n i k q => ?_, fun n i a q => ?_, fun a c q => ?_, both (fun y hy => (I.state y hy).other fun q => ?_) ?_, fun e n S μ l t q x hx => ?_, ?_,
    I.ordered ⟨(List.nodup_cons.1 h.items.1).2, fun e n S μ l t q x hx hl => (I.again e n S μ l t q x hl).resolve_right fun c => c.1 (was (by simp [hx]))⟩⟩
  · obtain ⟨z, a, b⟩ := List.mem_map.1 (h.stock.rids ▸ List.mem_map_of_mem (f := ridOf) hy)
    exact b ▸ I.known z a
  · rw [e1, List.map_append, List.map_singleton, List.nodup_append_comm]
    refine List.nodup_cons.2 ⟨fun q => ?_, I.coins⟩
    obtain ⟨y, hy, c⟩ := List.mem_map.1 q
    exact new (I.opens y hy) (congrArg some c)
  · rcases List.mem_append.1 q with q | q
    · exact (I.listed n S μ l q).imp_right fun c => ⟨fun d => c.1 (less d), c.2⟩
    · cases List.mem_singleton.1 q
      exact ⟨h.good.1.2.1, (h.items.2 _ (by simp)).2, fun x hx => known (was hx)⟩
  · rcases List.mem_append.1 q with q | q
    · exact (I.named e q n hn).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => up
    · cases List.mem_singleton.1 q; cases hn; exact ⟨o.S, o.mu, o.items, by simp⟩
  · obtain ⟨a, b, c, d⟩ := I.masked n i k ((old (by nofun)).1 q)
    exact ⟨a, b, fun r => c (less r), both d fun x hx r => absurd (r ▸ was (List.mem_cons_of_mem _ (mem_items hx).2)) c⟩
  · obtain ⟨u, b, c, d⟩ := I.answered n i a ((old (by nofun)).1 q)
    exact ⟨u, b, fun r => c (less r), both d fun x hx r => absurd (r ▸ was (List.mem_cons_of_mem _ (mem_items hx).1)) c⟩
  · obtain ⟨u, ⟨n, i, v⟩, w, d⟩ := I.responded a c ((old (by nofun)).1 q)
    exact ⟨u, ⟨n, i, up v⟩, fun c' r => w c' ((old (by nofun)).1 r),
      both d fun x hx r => absurd (r ▸ was (List.mem_cons_of_mem _ (mem_items hx).1)) (I.answered n i a v).2.2.1⟩
  · exact new (I.opens y hy) (Eq.symm q)
  · refine ⟨iff_of_false (not_not.2 h.good.2.1) (no nofun rfl), fun j => no nofun rfl, fun i x hx => ?_⟩
    obtain ⟨a, b, -⟩ := h.good.2.2 x (List.mem_of_getElem? hx)
    exact ⟨fun c => absurd a c, iff_of_false (no nofun rfl) (by simp [a]), by simp [a], by simp [b]⟩
  · rcases split_last q with ⟨-, c, -⟩ | ⟨t', c, rfl⟩
    · cases c
      exact .inr ⟨(h.items.2 x (by simp [hx])).2, both (fun y hy r => absurd (was (by simp [hx])) (I.lent hy r).2) fun _ => rfl⟩
    · refine (I.again e n S μ l t' c x hx).imp (Exists.imp fun _ => List.mem_append_left _) fun ⟨a, b⟩ => ⟨fun r => a (less r), both b fun r => ?_⟩
      exact absurd (was (by simp [r])) a
  · simp only [coinsIn, kitsIn, attemptsIn, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil]
    refine ⟨List.nodup_append_comm.1 (List.nodup_cons.2 ⟨fun q => ?_, I.once.1⟩), I.once.2⟩
    obtain ⟨e, he, c⟩ := List.mem_filterMap.1 q
    cases e <;> cases c
    exact new he rfl

end Refine.OutsideTables.Proof.Sign
