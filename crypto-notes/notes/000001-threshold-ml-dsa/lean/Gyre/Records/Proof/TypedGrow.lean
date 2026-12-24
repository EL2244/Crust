import Gyre.Records.Proof.TypedDefs
import Gyre.Records.Proof.TypedSeats
import Common.Tools.Prog
import Common.Tools.Calls
/-! # The record under fixed tables: growth, and what a hashed input means -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK] {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

structure Grows (c c' : Core p π) : Prop where
  get : ∀ d, ∀ m ∈ c.get d, c'.get d = some m
  entry : ∀ sid i d, i ∈ p.C → ∀ w ∈ c.wires sid i d, c'.wires sid i d = some w
namespace Grows
variable {c c' c'' : Core p π}
theorem refl (c : Core p π) : Grows c c := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩
theorem trans (a : Grows c c') (b : Grows c' c'') : Grows c c'' :=
  ⟨fun d m h => b.get d m (a.get d m h), fun s i d hi w h => b.entry s i d hi w (a.entry s i d hi w h)⟩
variable (h : Grows c c')
include h
theorem pick {α : Type} (f : Meaning p π → Option α) {d a} (e : (c.get d).bind f = some a) : (c'.get d).bind f = some a := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
  rw [h.get d m hm]; exact e
theorem parcel {d a} (e : c.parcel d = some a) : c'.parcel d = some a := h.pick _ e
theorem listing {d a} (e : c.listing d = some a) : c'.listing d = some a := h.pick _ e
theorem batch {d a} (e : c.batch d = some a) : c'.batch d = some a := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [Core.batch, h.listing hy]
theorem script {d a} (e : c.script d = some a) : c'.script d = some a := h.pick _ e
theorem label {d a} (e : c.label d = some a) : c'.label d = some a := h.pick _ e
theorem body {d a} (e : c.body d = some a) : c'.body d = some a := h.pick _ e
theorem task {d a} (e : c.task d = some a) : c'.task d = some a := h.pick _ e
theorem purpose {d a} (e : c.purpose d = some a) : c'.purpose d = some a := h.pick _ e
theorem record {d a} (e : c.record d = some a) : c'.record d = some a := h.pick _ e
theorem gift {d a} (e : c.gift d = some a) : c'.gift d = some a := h.pick _ e
theorem held {n w k a} (e : c.held n w k = some a) : c'.held n w k = some a := by
  simp only [Core.held, Option.filter_eq_some_iff, decide_eq_true_eq] at e ⊢
  exact ⟨h.label e.1, h.record e.2.1, h.get _ _ e.2.2⟩
theorem claim {b d a} (e : c.claim b d = some a) : c'.claim b d = some a := h.pick _ e
theorem within {b d a} (e : c.within b d = some a) : c'.within b d = some a := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff] at e ⊢
  obtain ⟨y, ⟨hy, hb⟩, e⟩ := e
  exact ⟨y, ⟨h.script hy, hb⟩, e⟩
theorem stray {d a} (e : c.stray d = some a) : c'.stray d = some a := h.pick _ e
theorem pair {sid i l y} (e : c.pair sid i l = some y) : c'.pair sid i l = some y := by
  simp only [Core.pair, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨b, hb, e⟩ := e
  exact ⟨b, h.batch hb, e⟩
theorem wire {sid i d l a} (e : c.wire sid i d l = some a) : c'.wire sid i d l = some a := by
  simp only [Core.wire, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨y, hy, x, hx, w, hw, e⟩ := e
  exact ⟨y, h.listing hy, x, hx, w, h.parcel hw, e⟩
end Grows
theorem listing_batch {c : Core p π} {d b o} (e : c.listing d = some (b, o)) : c.batch d = some b := by simp [Core.batch, e]
theorem wire_listed {c : Core p π} {sid i d l a b} (hb : c.batch sid = some b) (e : c.wire sid i d l = some a) : l ∈ roll b.1.com b.2 := by
  simp only [Core.wire, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨b', o⟩, hy, x, hx, w, hw, u, -, e⟩ := e
  rw [listing_batch hy] at hb; cases hb
  simp [roll, (Option.ite_none_right_eq_some.1 e).1.1]
theorem Grows.wires {c c' : Core p π} (h : Grows c c') {sid i d w} (e : c.wires sid i d = some w) : c'.wires sid i d = some w := by
  by_cases hi : i ∈ p.C
  · exact h.entry _ _ _ hi _ e
  · simp only [Core.wires, hi, if_false] at e ⊢
    split_ifs at e with ha
    obtain ⟨b, hb, h₁, ⟨x, hx, h₂⟩, h₃⟩ := ha
    have same : ∀ l, l ≠ i → c'.wire sid i d l = c.wire sid i d l := fun l hl => by
      by_cases m : l ∈ roll b.1.com b.2
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h₃ l m hl); rw [hu, h.wire hu]
      · rcases e₁ : c'.wire sid i d l with _ | u
        · rcases e₂ : c.wire sid i d l with _ | u
          · rfl
          · exact absurd (wire_listed hb e₂) m
        · exact absurd (wire_listed (h.batch hb) e₁) m
    rw [if_pos ⟨b, h.batch hb, h₁, ⟨x, hx, h.parcel h₂⟩, fun l m hl => by rw [same l hl]; exact h₃ l m hl⟩, ← e]
    congr 1; funext l
    split_ifs with hl
    exacts [rfl, same l hl]
theorem within_eq {c : Core p π} {d b W} (e : c.script d = some (b, W)) : c.within b d = some W := by simp [Core.within, e]
theorem script_get {c : Core p π} {d b W} : c.script d = some (b, W) ↔ c.get d = some (.script b W) := by
  unfold Core.script; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem label_get {c : Core p π} {d a} : c.label d = some a ↔ c.get d = some (.label a) := by
  unfold Core.label; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem purpose_get {c : Core p π} {d a} : c.purpose d = some a ↔ c.get d = some (.purpose a) := by
  unfold Core.purpose; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem record_get {c : Core p π} {d u R} : c.record d = some (u, R) ↔ c.get d = some (.record u R) := by
  unfold Core.record; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem task_get {c : Core p π} {d a} : c.task d = some a ↔ c.get d = some (.task a) := by
  unfold Core.task; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem gift_get {c : Core p π} {d a} : c.gift d = some a ↔ c.get d = some (.gift a) := by
  unfold Core.gift; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem script_of_within {c : Core p π} {d b W} (e : c.within b d = some W) : c.script d = some (b, W) := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨⟨b', W'⟩, ⟨hy, rfl⟩, rfl⟩ := e
  exact hy
theorem listing_get {c : Core p π} {d b o} : c.listing d = some (b, o) ↔ c.get d = some (.batch b o) := by
  unfold Core.listing; cases c.get d with
  | none => simp
  | some m => cases m <;> simp

/-! ## Numbers -/
/-- Two members of a batch, by their numbers. -/
theorem pair_num {c : Core p π} {sid a k i l} (hb : c.batch sid = some a) (hk : a.1.com = k) (ok : k.Ok) (hi : i ∈ k.members) (hl : l ∈ k.members) :
    c.pair sid (num k i) (num k l) = some (a, i, l) := by subst hk; simp [Core.pair, hb, both_of ok ok hi hl]
theorem pair_batch {c : Core p π} {sid i l y} (e : c.pair sid i l = some y) : c.batch sid = some y.1 := by
  simp only [Core.pair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨b, hb, _, -, rfl⟩ := e
  exact hb
theorem everyone_filter {k : Committee p} (ok : k.Ok) {D : Finset (Party p)} (hD : D ⊆ k.members) :
    (everyone k).filter (· ∈ D) = ordered k D := by
  have sorted (M : Members p) : (roll k M).Pairwise fun a b => num k a ≤ num k b :=
    (List.pairwise_mergeSort (le := fun a b : Party p => decide ((k.point a).val ≤ (k.point b).val))
      (fun a b c h h' => by simp only [decide_eq_true_eq] at h h' ⊢; exact h.trans h') (fun a b => by simpa using le_total _ _) _).imp
      fun h => of_decide_eq_true h
  refine List.Perm.eq_of_pairwise (le := fun a b => num k a ≤ num k b) (fun a b ha hb h h' => ?_) ((sorted _).filter _) (sorted _) ?_
  · exact num_same ok (mem_everyone.1 (List.mem_filter.1 ha).1) (hD (mem_ordered.1 hb)) (h.antisymm h')
  · refine (List.perm_ext_iff_of_nodup ((everyone_nodup k).filter _) (roll_nodup ..)).2 fun a => ?_
    rw [List.mem_filter, mem_everyone, decide_eq_true_eq]
    exact ⟨fun h => mem_ordered.2 h.2, fun h => ⟨hD (mem_ordered.1 h), mem_ordered.1 h⟩⟩
theorem Grows.parse {c c' : Core p π} (G : Grows c c') {sid L rest y} (e : c.parse sid L rest = some y) : c'.parse sid L rest = some y :=
  parse_iff.2 ((parse_iff (h := y.2.1) (m := y.2.2)).1 e |>.imp_left G.batch)
/-- An honest header with parcels has one digest for each listed member. -/
theorem wires_length {c : Core p π} {sid i d w b} (hi : i ∉ p.C) (hb : c.batch sid = some b) (e : c.wires sid i d = some w) :
    d.length = (roll b.1.com b.2).length := by
  simp only [Core.wires, hi, if_false] at e
  split_ifs at e with q
  obtain ⟨b', hb', q, -⟩ := q
  cases hb.symm.trans hb'; exact q

variable (pub mat Γ H E) in
/-- The record is well formed, and its log is that of the tables. -/
structure Good (g : Tables p π) (r : Rec p π) : Prop where
  wf : Wf pub mat Γ H E r.1 r.2
  table : ∀ x d k, (x, d, k) ∈ r.2.log → x.digest (g.2 x) = some d
  gam : ∀ d b W, r.1.script d = some (b, W) → ∀ i, ∀ k ∈ W.heads i, k.gamma = g.1 (.deal b i k.wires)
  dealers : ∀ d b W, r.1.script d = some (b, W) → W.D ⊆ b.1.com.members
  count : Countable π.sig.PK
/-- One record comes after another. -/
structure Later (r r' : Rec p π) : Prop where
  grows : Grows r.1 r'.1
  log : ∀ y ∈ r.2.log, y ∈ r'.2.log
  bad : r.2.bad → r'.2.bad
  named : r.2.named ⊆ r'.2.named
  still : ¬ r'.2.bad → ∀ d ∈ r.2.named, r'.1.get d = r.1.get d
theorem Later.refl (r : Rec p π) : Later r r := ⟨.refl _, fun _ h => h, id, fun _ h => h, fun _ _ _ => rfl⟩
theorem Later.trans {r r' r'' : Rec p π} (a : Later r r') (b : Later r' r'') : Later r r'' :=
  ⟨a.grows.trans b.grows, fun y h => b.log y (a.log y h), fun h => b.bad (a.bad h), a.named.trans b.named,
    fun nb d hd => (b.still nb d (a.named hd)).trans (a.still (fun q => nb (b.bad q)) d hd)⟩
variable {g : Tables p π}
theorem val_hash (c : Core p π) (x : Node p π) : val g c (.hash x) = g.2 (.hash x) := rfl
theorem before_means (c : Core p π) (x : In p π) : (c.before x).means = c.means ∧ (c.before x).seen = c.seen := by
  unfold Core.before
  split
  · rename_i sid n _
    cases (c.batch sid).bind (member ·.1.com n)
    · exact ⟨rfl, rfl⟩
    · simp only [Option.elim_some, Core.sight]; split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem before_get (c : Core p π) (x : In p π) (d) : (c.before x).get d = c.get d := by simp only [Core.get, (before_means c x).1]
theorem get_after {c : Core p π} {x : In p π} {γ v d m} (e : (c.after pub mat Γ H E x γ v).get d = some m) :
    c.get d = some m ∨ ((x.digest v = some d ∧ x ∉ c.seen) ∧ (c.before x).meaning pub mat Γ H E γ x = some m) := by
  unfold Core.after at e
  dsimp only at e
  split at e
  · rename_i d' hd
    split_ifs at e with hs
    · exact .inl (by rwa [before_get] at e)
    · simp only [Core.get, List.find?_append, (before_means c x).1] at e ⊢
      cases hf : c.means.find? (·.1 = d) with
      | some y => left; simpa [hf] using e
      | none =>
        right
        cases hm : (c.before x).meaning pub mat Γ H E γ x with
        | none => simp [hf, hm] at e
        | some m' =>
          simp only [hf, hm, Option.map_some, Option.toList_some, Option.none_or, List.find?_singleton] at e
          split_ifs at e with h
          · simp only [decide_eq_true_eq] at h
            simp only [Option.map_some, Option.some.injEq] at e
            exact ⟨⟨h ▸ hd, (before_means c x).2 ▸ hs⟩, e ▸ rfl⟩
          · simp at e
  · exact .inl (by rwa [before_get] at e)
theorem after_later (hK : Keeps) (r : Rec p π) (x : In p π) (γ v) : Later r (r.after pub mat Γ H E x γ v) := by
  have h := (hK p π pub mat Γ H E r x γ v).1
  refine ⟨⟨h.1, h.2.1⟩, h.2.2.2.1, h.2.2.2.2, h.2.2.1, fun nb d hd => ?_⟩
  rcases e : (r.after pub mat Γ H E x γ v).1.get d with _ | m
  · rcases e' : r.1.get d with _ | m
    · rfl
    · rw [h.1 d m e'] at e; cases e
  · rcases get_after e with q | ⟨⟨q, hs⟩, -⟩
    · exact q.symm
    · exact absurd (by simp [Rec.after, Ghost.step, q, hs, hd]) nb
theorem seen_after {c : Core p π} {x y : In p π} {γ v} (h : y ∈ (c.after pub mat Γ H E x γ v).seen) : y = x ∨ y ∈ c.seen := by
  simp only [Core.after] at h
  split at h
  · split_ifs at h
    · exact .inr (by rwa [(before_means _ _).2] at h)
    · exact (List.mem_cons.1 h).imp id fun h => by rwa [(before_means _ _).2] at h
  · exact .inr (by rwa [(before_means _ _).2] at h)
theorem log_after {r : Rec p π} {x : In p π} {γ v y} (h : y ∈ (r.after pub mat Γ H E x γ v).2.log) :
    y ∈ r.2.log ∨ (y.1 = x ∧ x.digest v = some y.2.1) := by
  simp only [Rec.after, Ghost.step] at h
  split at h
  · rename_i d hd
    split_ifs at h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨rfl, hd⟩, .inl h]
  · exact .inl h
/-- Only a first view and a next view mean a transcript. -/
theorem meaning_script {c : Core p π} {γ x b W} (e : c.meaning pub mat Γ H E γ x = some (.script b W)) :
    (∃ sid L rest h m, x = .hash (.first sid L rest) ∧ c.parse sid L rest = some (b, h, m) ∧
      W = ⟨setOf b.1.com L, c.heads sid b h (γ ∘ num b.1.com), []⟩) ∨
      ∃ V ev W', x = .hash (.next V ev) ∧ c.script V = some (b, W') ∧ W = W'.push ev := by
  unfold Core.meaning at e
  split at e
  case h_7 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split_ifs at e <;> cases e
  case h_13 =>
    obtain ⟨⟨b', h, m⟩, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e; exact .inl ⟨_, _, _, _, _, rfl, hb, rfl⟩
  case h_14 => obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e; cases e; exact .inr ⟨_, _, _, rfl, hy, rfl⟩
  case h_16 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      split at e <;> simp at e
    · cases e
  case h_17 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e
    · cases e
    · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      dsimp only at e
      split_ifs at e <;> simp [Option.bind_eq_some_iff] at e
  all_goals simp [Option.bind_eq_some_iff] at e
/-- Each meaning is that of an input, or of a nonce. -/
theorem made {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {d m} (e : c.get d = some m) :
    (∃ x k γ, (c.sized k).meaning pub mat Γ H E γ x = some m) ∨ ∃ n i task ek, m = .nonce n i task ek := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain rfl : y.1 = d := by simpa using List.find?_some hy
  obtain ⟨-, x, k, hx⟩ := W.source y (List.mem_of_find?_eq_some hy)
  rcases W.spec _ _ _ hx with ⟨γ, q⟩ | ⟨n, i, t, ek, -, q⟩
  exacts [.inl ⟨x, k, γ, q ▸ e⟩, .inr ⟨n, i, t, ek, q _ e⟩]
/-- What the meanings of records, tasks and lists ask for. -/
def Asks (c : Core p π) : Meaning p π → Prop
  | .record u R => R.com.Ok ∧ R.com = u.2.2
  | .task j => (∃ d u, c.record d = some (u, j.record)) ∧ ∀ a R n, j = .reshare a R n → ∃ d u, c.record d = some (u, R)
  | .batch b _ => (∃ d, c.task d = some b.1) ∧ ∀ i, (b.2 i).isSome → i ∈ b.1.com.members
  | _ => True
theorem meaning_asks {c : Core p π} {γ x m} (e : c.meaning pub mat Γ H E γ x = some m) : Asks c m := by
  have held {n w k a} (h : c.held n w k = some a) : c.record w = some (a.purpose, a.record) := by
    simp only [Core.held, Option.filter_eq_some_iff, decide_eq_true_eq] at h; exact h.2.1
  unfold Core.meaning at e
  split at e
  case h_7 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split_ifs at e with q <;> cases e
    exacts [⟨q.2, rfl⟩, trivial]
  case h_8 =>
    obtain ⟨⟨u, R⟩, h, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e; exact ⟨⟨_, _, h⟩, nofun⟩
  case h_9 => obtain ⟨a, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨⟨_, _, held h⟩, nofun⟩
  case h_10 =>
    obtain ⟨a, h, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨u, R⟩, h', e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e; exact ⟨⟨_, _, held h⟩, fun _ _ _ q => by cases q; exact ⟨_, _, h'⟩⟩
  case h_11 =>
    obtain ⟨j, h, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨M, hM, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    refine ⟨⟨_, h⟩, fun i hi => by_contra fun q => ?_⟩
    obtain ⟨-, hM⟩ := Option.ite_none_right_eq_some.1 hM
    cases hM; simp [q] at hi
  case h_16 =>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases m <;> try trivial
      all_goals split at e <;> simp at e
    · cases e
  case h_17 =>
    cases m <;> try trivial
    all_goals
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      split_ifs at e
      · cases e
      · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
        dsimp only at e
        split_ifs at e <;> simp [Option.bind_eq_some_iff] at e
  all_goals cases m <;> first | trivial | simp [Option.bind_eq_some_iff] at e
theorem get_asks {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {d m} (e : c.get d = some m) : Asks c m := by
  rcases made W e with ⟨x, k, γ, q⟩ | ⟨_, _, _, _, rfl⟩
  · have := meaning_asks q
    cases m <;> exact this
  · trivial
/-- The committees of records, tasks and batches with a meaning pass their check. -/
theorem record_ok {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {d u R} (e : c.record d = some (u, R)) : R.com.Ok ∧ R.com = u.2.2 :=
  get_asks W (record_get.1 e)
theorem task_ok {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {d j} (e : c.task d = some j) :
    j.com.Ok ∧ ∀ a R n, j = .reshare a R n → R.com.Ok := by
  obtain ⟨⟨_, _, h⟩, h'⟩ := get_asks W (task_get.1 e)
  exact ⟨(record_ok W h).1, fun a R n q => let ⟨_, _, k⟩ := h' a R n q; (record_ok W k).1⟩
theorem batch_ok {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {d b} (e : c.batch d = some b) :
    b.1.com.Ok ∧ (∀ a R n, b.1 = .reshare a R n → R.com.Ok) ∧ ∀ i, (b.2 i).isSome → i ∈ b.1.com.members := by
  obtain ⟨⟨_, o⟩, k, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨⟨_, h⟩, h'⟩ := get_asks W (listing_get.1 k)
  exact ⟨(task_ok W h).1, (task_ok W h).2, h'⟩
theorem after_good (hK : Keeps) {r : Rec p π} (h : Good pub mat Γ H E g r) (x : In p π) (γ) (rd : Ready r.1 x)
    (hγ : ∀ sid L rest b hd m, x = .hash (.first sid L rest) → r.1.parse sid L rest = some (b, hd, m) →
      ∀ i, ∀ k ∈ hd i, ∀ w ∈ r.1.wires sid i k.digests, γ (num b.1.com i) = g.1 (.deal b i w))
    (nb : ¬ (r.after pub mat Γ H E x γ (val g r.1 x)).2.bad) : Good pub mat Γ H E g (r.after pub mat Γ H E x γ (val g r.1 x)) := by
  refine ⟨(hK p π pub mat Γ H E r x γ _).2.1 h.count h.wf rd nb, fun y d k hy => ?_, fun d b W e i k hk => ?_, fun d b W e => ?_, h.count⟩
  · rcases log_after hy with hy | ⟨rfl, hy⟩
    · exact h.table _ _ _ hy
    · cases y <;> first | exact hy | simp [In.digest] at hy
  · rcases get_after (script_get.1 e) with e | ⟨-, e⟩
    · exact h.gam d b W (script_get.2 e) i k hk
    · rcases meaning_script e with ⟨sid, D, rest, hd, m, rfl, hb, rfl⟩ | ⟨V, ev, W', rfl, hV, rfl⟩
      · obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
        exact hγ _ _ _ _ _ _ rfl hb i a ha w hw
      · exact h.gam V b W' hV i k hk
  · rcases get_after (script_get.1 e) with e | ⟨-, e⟩
    · exact h.dealers d b W (script_get.2 e)
    · rcases meaning_script e with ⟨sid, D, rest, hd, m, rfl, hb, rfl⟩ | ⟨V, ev, W', rfl, hV, rfl⟩
      exacts [filter_subset _ _, h.dealers V b W' hV]
/-- After a small step on a node, the node is in the log with its digest. -/
theorem logged_after {r : Rec p π} (h : Good pub mat Γ H E g r) (x : Node p π) (γ) :
    ∃ k, (.hash x, g.2 (.hash x), k) ∈ (r.after pub mat Γ H E (.hash x) γ (g.2 (.hash x))).2.log := by
  by_cases hx : In.hash x ∈ r.1.seen
  · obtain ⟨d, k, hd⟩ := (h.wf.seen _).1 hx
    have := h.table _ _ _ hd
    simp only [In.digest, Option.some.injEq] at this
    exact ⟨k, by simpa [Rec.after, Ghost.step, In.digest, hx, this] using hd⟩
  · exact ⟨r.1.seen.length, by simp [Rec.after, Ghost.step, In.digest, hx]⟩
/-- A logged node has its meaning in the present record. -/
theorem means_now {r : Rec p π} (h : Good pub mat Γ H E g r) {x : Node p π} {d k} (hx : (In.hash x, d, k) ∈ r.2.log) :
    ∃ γ, r.1.get d = (r.1.sized k).meaning pub mat Γ H E γ (.hash x) :=
  (h.wf.spec _ _ _ hx).elim id fun ⟨_, _, _, _, e, _⟩ => by simp at e
def isFirst : In p π → Prop | .hash (.first ..) => True | _ => False
theorem next_plain {r : Rec p π} {x : In p π} (h : ¬ isFirst x) : r.next pub mat Γ H E g x = r.after pub mat Γ H E x 0 (val g r.1 x) := by
  unfold Rec.next expand
  split
  · exact absurd trivial h
  · rfl
/-- A quiet input leaves the record as it is. -/
theorem next_quiet {r : Rec p π} {x : In p π} (q : x.loud = false) : r.next pub mat Γ H E g x = r := by
  cases x <;> first | rfl | simp [In.loud] at q
theorem steps_seq {α β : Type} (c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α) (f : α → Prog _ _ β) (r : Rec p π) :
    steps pub mat Γ H E g (c >>= f) r = steps pub mat Γ H E g (f (steps pub mat Γ H E g c r).1) (steps pub mat Γ H E g c r).2 := by
  induction c generalizing r with
  | ret a => rfl
  | draw l k ih => exact ih _ r
  | ask x k ih => exact ih _ _
theorem steps_later (hK : Keeps) {α : Type} (c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α) (r : Rec p π) :
    Later r (steps pub mat Γ H E g c r).2 := by
  induction c generalizing r with
  | ret a => exact .refl _
  | draw l k ih => exact ih _ r
  | ask x k ih => exact (after_later hK r _ _ _).trans (ih _ _)
theorem next_later (hK : Keeps) (r : Rec p π) (x : In p π) : Later r (r.next pub mat Γ H E g x) := steps_later hK _ r
theorem steps_seen {α : Type} {c : Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out) α} (hc : c.Calls (· matches (.nonce .., _)) 0)
    {r : Rec p π} {n i j e} (h : In.nonce n i j e ∈ (steps pub mat Γ H E g c r).2.1.seen) : In.nonce n i j e ∈ r.1.seen := by
  induction c generalizing r with
  | ret a => exact h
  | draw l k ih => exact ih _ (hc _) h
  | ask x k ih =>
    refine (seen_after (ih _ ((hc.2 _).mono (by simp)) h)).resolve_left fun q => ?_
    obtain ⟨x, γ⟩ := x; cases q; simpa using hc.1
/-- A logged input of a challenge means the dealing of the member with that number. -/
theorem get_dealing {r : Rec p π} (good : Good pub mat Γ H E g r) {sid n d e k b i w} (hk : (In.hash (.gamma sid n d), e, k) ∈ r.2.log)
    (hb : r.1.batch sid = some b) (hi : member b.1.com n = some i) (hw : r.1.wires sid i d = some w) : r.1.get e = some (.dealing b i w) := by
  obtain ⟨γ, e⟩ := means_now good hk
  have h₁ : (r.1.sized k).batch sid = some b := hb
  have h₂ : (r.1.sized k).wires sid i d = some w := hw
  simpa only [Core.meaning, h₁, h₂, hi, Option.bind_eq_bind, Option.bind_some, Option.pure_def] using e
/-- The challenge of a header is that of the table below. -/
theorem gamma_step (hK : Keeps) {r : Rec p π} (h : Good pub mat Γ H E g r) (sid n d)
    (nb : ¬ (r.after pub mat Γ H E (.hash (.gamma sid n d)) 0 (g.2 (.hash (.gamma sid n d)))).2.bad) :
    let r' := r.after pub mat Γ H E (.hash (.gamma sid n d)) 0 (g.2 (.hash (.gamma sid n d)))
    Good pub mat Γ H E g r' ∧ ∀ b i, r'.1.batch sid = some b → member b.1.com n = some i → (i ∈ p.C → (r'.1.wires sid i d).isSome) ∧
      ∀ w, r'.1.wires sid i d = some w → val g r'.1 (.coin (g.2 (.hash (.gamma sid n d)))) = g.1 (.deal b i w) := by
  intro r'
  have good : Good pub mat Γ H E g r' := after_good hK h (.hash (.gamma sid n d)) 0 trivial (by simp) nb
  obtain ⟨k, hk⟩ := logged_after h (.gamma sid n d) 0
  refine ⟨good, fun b i hb hi => ⟨good.wf.sighted _ _ _ _ _ hk b hb i hi, fun w hw => ?_⟩⟩
  simp only [val, Core.route]; rw [get_dealing good hk hb hi hw]; rfl
/-- A logged input of a challenge keeps its meaning, so parcels that are known later were known then. -/
theorem gamma_lasts {r r' : Rec p π} (good : Good pub mat Γ H E g r) (good' : Good pub mat Γ H E g r') (L : Later r r') (nb : ¬ r'.2.bad)
    {sid n d e k b i w} (hk : (In.hash (.gamma sid n d), e, k) ∈ r.2.log) (hb : r'.1.batch sid = some b) (hi : member b.1.com n = some i)
    (hw : r'.1.wires sid i d = some w) : r.1.get e = some (.dealing b i w) := by
  rw [← L.still nb e (good.wf.lt _ _ _ hk).2.1]; exact get_dealing good' (L.log _ hk) hb hi hw
theorem val_dealing {c : Core p π} {e b i w} (h : c.get e = some (.dealing b i w)) : val g c (.coin e) = g.1 (.deal b i w) := by
  simp only [val, Core.route]; rw [h]; rfl
abbrev Tiny (p : Setup) (π : Primitives) := Prog (In p π × (ℕ → Ext Fq)) fun y => y.1.Out
def readGamma (sid : Digest) (i : ℕ) (d : List Digest) : Tiny p π (Ext Fq) := do
  let e : Digest ← call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.hash (.gamma sid i d), 0)
  call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.coin e, 0)
/-- What is known after the challenges of some headers have been read. -/
theorem gammas_post (hK : Keeps) (sid) (l : List (ℕ × List Digest)) {r : Rec p π} (good : Good pub mat Γ H E g r) :
    let u := steps pub mat Γ H E g (l.mapM fun y => readGamma sid y.1 y.2) r
    ¬ u.2.2.bad → Good pub mat Γ H E g u.2 ∧ List.Forall₂ (fun y v => In.hash (.gamma sid y.1 y.2) ∈ u.2.1.seen ∧
      ∀ b i w, u.2.1.batch sid = some b → member b.1.com y.1 = some i → u.2.1.wires sid i y.2 = some w → v = g.1 (.deal b i w)) l u.1 := by
  induction l generalizing r with
  | nil => exact fun _ => ⟨good, .nil⟩
  | cons y l ih =>
    rw [List.mapM_cons]
    simp only [steps_seq]
    intro nb
    have L := steps_later (pub := pub) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) hK (l.mapM fun y => readGamma sid y.1 y.2)
      (steps pub mat Γ H E g (readGamma sid y.1 y.2) r).2
    have n₁ := fun q => nb (L.bad q)
    obtain ⟨g₁, -⟩ := gamma_step hK good sid y.1 y.2 n₁
    obtain ⟨m, hm⟩ := logged_after good (.gamma sid y.1 y.2) 0
    obtain ⟨g₂, q⟩ := ih g₁ nb
    exact ⟨g₂, .cons ⟨(g₂.wf.seen _).2 ⟨_, _, L.log _ hm⟩, fun b i w hb hi hw => val_dealing (gamma_lasts g₁ g₂ L nb hm hb hi hw)⟩ q⟩
theorem next_first (r : Rec p π) (sid L rest) : r.next pub mat Γ H E g (.hash (.first sid L rest)) =
    let u := steps pub mat Γ H E g ((r.1.due sid L rest).mapM fun y => readGamma sid y.1 y.2) r
    u.2.after pub mat Γ H E (.hash (.first sid L rest)) (fun k => u.1.getD (L.idxOf k) 0) (g.2 (.hash (.first sid L rest))) :=
  congrArg Prod.snd (steps_seq _ _ r)
/-- The headers whose challenges are read stand in the order of the numbers. -/
theorem due_at {c : Core p π} {sid L rest b h m} (e : c.parse sid L rest = some (b, h, m)) (ok : b.1.com.Ok) {i k} (hk : h i = some k) :
    (c.due sid L rest)[L.idxOf (num b.1.com i)]? = some (num b.1.com i, k.digests) := by
  obtain ⟨-, hL, hD, -⟩ := parse_iff.1 e
  have sub := setOf_subset b.1.com L
  have hi := (hD i).1 (by rw [hk]; rfl)
  have lt := List.idxOf_lt_length_of_mem (mem_ordered.2 hi : i ∈ ordered b.1.com _)
  have : (everyone b.1.com).filterMap (fun i => (h i).map fun k => (num b.1.com i, k.digests)) =
      (ordered b.1.com (setOf b.1.com L)).map fun i => (num b.1.com i, ((h i).map (·.digests)).getD []) := by
    rw [← everyone_filter ok sub, ← List.filterMap_eq_map, List.filterMap_filter]
    refine List.filterMap_congr fun j _ => ?_
    rcases q : h j with _ | a
    · simpa [q] using (hD j).2
    · simpa [q] using (hD j).1
  rw [Core.due, e, Option.elim_some, this, show L.idxOf _ = _ from hL ▸ numbers_idx ok sub (sub hi), List.getElem?_take_of_lt
    (lt.trans_le ((List.length_map (num b.1.com)).symm.trans_le (numbers_le ok sub))), List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf]
  simp [hk]
theorem next_good (hK : Keeps) {r : Rec p π} (h : Good pub mat Γ H E g r) (x : In p π) (nb : ¬ (r.next pub mat Γ H E g x).2.bad) :
    Good pub mat Γ H E g (r.next pub mat Γ H E g x) := by
  by_cases f : isFirst x
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | x | _ <;> try exact f.elim
    cases x <;> try exact f.elim
    rename_i sid D rest
    rw [next_first] at nb ⊢
    obtain ⟨g₁, q⟩ := gammas_post hK sid (r.1.due sid D rest) h fun b => nb ((after_later hK _ _ _ _).bad b)
    have L := steps_later (pub := pub) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) hK ((r.1.due sid D rest).mapM fun y => readGamma sid y.1 y.2) r
    generalize hu : steps pub mat Γ H E g ((r.1.due sid D rest).mapM fun y => readGamma sid y.1 y.2) r = u at nb g₁ q L ⊢
    have same : u.2.1.parse sid D rest = r.1.parse sid D rest := by
      rcases e : r.1.parse sid D rest with _ | y
      · rw [← hu, Core.due, e, Option.elim_none, List.take_nil]; exact e
      · exact L.grows.parse e
    refine after_good hK g₁ (.hash (.first sid D rest)) _ (fun y hy => ?_) (fun _ _ _ b hd m e hb i k hk w hw => ?_) nb
    · rw [Core.due, same] at hy
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hn
      exact (List.Forall₂.get q lt (q.length_eq ▸ lt)).1
    · cases e
      have ok := (batch_ok g₁.wf (parse_iff.1 hb).1).1
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (due_at (same ▸ hb) ok hk)
      have := (List.Forall₂.get q lt (q.length_eq ▸ lt)).2 b i w (parse_iff.1 hb).1
      simp only [List.get_eq_getElem, e] at this
      rw [List.getD_eq_getElem _ _ (q.length_eq ▸ lt)]
      exact this (member_of ok (setOf_subset _ _ (((parse_iff.1 hb).2.2.1 i).1 (by rw [Option.mem_def.1 hk]; rfl)))) hw
  · rw [next_plain f] at nb ⊢
    refine after_good hK h x 0 ?_ (by rintro _ _ _ _ _ _ rfl; exact absurd trivial f) nb
    unfold Ready; split
    · exact absurd trivial f
    · trivial
/-- After a call of the hash, the node is in the log with its digest. -/
theorem logged (hK : Keeps) {r : Rec p π} (h : Good pub mat Γ H E g r) (x : Node p π) (nb : ¬ (r.next pub mat Γ H E g (.hash x)).2.bad) :
    ∃ k, (.hash x, g.2 (.hash x), k) ∈ (r.next pub mat Γ H E g (.hash x)).2.log := by
  by_cases f : isFirst (In.hash x)
  · cases x <;> try exact f.elim
    rename_i sid D rest
    rw [next_first] at nb ⊢
    exact logged_after (gammas_post hK sid _ h fun b => nb ((after_later hK _ _ _ _).bad b)).1 _ _
  · rw [next_plain f]; exact logged_after h x 0
theorem seen_next {r : Rec p π} {x : In p π} (hx : ∀ n i j e, x ≠ .nonce n i j e) {n i j e}
    (h : In.nonce n i j e ∈ (r.next pub mat Γ H E g x).1.seen) : In.nonce n i j e ∈ r.1.seen := by
  refine steps_seen ?_ h
  unfold expand; split
  · refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => ⟨by simp, fun _ => trivial⟩) (by simp)
    generalize List.take _ _ = l
    induction l with
    | nil => trivial
    | cons y l ih =>
      rw [List.mapM_cons]
      exact Prog.Calls.bind_le (a := 0) (b := 0) ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
        (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) ih (fun _ => trivial) (by simp)) (by simp)
  · refine ⟨?_, fun _ => trivial⟩
    cases x <;> first | exact absurd rfl (hx _ _ _ _) | simp
end Gyre.Records.Typed
