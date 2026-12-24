import Refine.SeedEngine.Statement.Senders
/-! # The builder of sections 10 and 11 gives each place enough senders -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Senders
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes card Within need wire addNode addShown bare addStep addLine told Panel one opening)

/-- The rules on the sizes of the sets of parties that an empty program tests. -/
structure Sits (t : keys.Terms) (p : Parties) : Prop where
  wide : 2 * t.f.val < card p.wide
  narrow : t.f.val < card p.narrow
  all : 2 * t.f.val < card p.preparers
  early : p.folds = false → 3 * t.f.val < card p.preparers
  packs : 1 < t.slots.val → 2 * t.f.val + t.slots.val ≤ card p.preparers
/-- The program has these terms and parties, and keeps the rule unless it is refused. -/
def Inv (t : keys.Terms) (p : Parties) (c : Program) : Prop :=
  c.plan.terms = t ∧ c.plan.parties = p ∧ (c.refused = false → Sits t p ∧ ∀ s ∈ c.plan.steps.val, Seated t s)
variable {t : keys.Terms} {p : Parties} {c c' : Program}

theorem need_ok {q : Prop} : (need c q).refused = false ↔ c.refused = false ∧ q := by simp [need]
theorem vec_sub {α : Type} {l : List α} {x : α} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold vec at h
  split at h
  · rwa [alloc.vec.Vec.from_val] at h
  · simp at h
theorem within_card {U V : U32} (h : Within U V) : card U ≤ card V := Finset.card_le_card fun j hj => by
  simp only [members, Finset.mem_filter] at hj ⊢
  have := congrArg (·.testBit j) h
  simp only [Nat.testBit_and, hj.2, Bool.true_and] at this
  exact ⟨hj.1, this⟩
theorem loop {α β : Type} (f : α → Makes β) (hf : ∀ a c, Inv t p c → Inv t p (f a c).2) (l : List α) :
    ∀ c, Inv t p c → Inv t p (l.mapM (m := Makes) f c).2 := by
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun c h => by rw [List.mapM_cons]; exact ih _ (hf a c h)

/-! ## Places -/
theorem seated_bare {r k ring n U} (h1 : k = .Open → t.f.val < card U) (h2 : k = .Kept ∨ (∃ v, k = .Loose v) → 2 * t.f.val < card U) :
    Seated t (bare r k ring n U) := by
  refine ⟨?_, ?_, nofun, nofun⟩
  · rintro (h | h | h)
    exacts [(nomatch h), by have := h2 (.inl h); show _ < card U; omega, h1 h]
  · rintro (⟨_, h, -⟩ | h | h | h)
    exacts [(nomatch h), (nomatch h), h2 (.inl h.1), h2 (.inr h)]
theorem seated_other {k : Kind} (h1 : k ≠ .Open) (h2 : k ≠ .Kept) (h3 : ∀ v, k ≠ .Loose v) {r ring n U} : Seated t (bare r k ring n U) :=
  seated_bare (absurd · h1) (·.elim (absurd · h2) fun ⟨v, e⟩ => absurd e (h3 v))
theorem seated_form {s : Step} {F : Form} {q : Prop} (e : s.form = some F) (k : s.kind = .Kept ∨ s.kind = .Open) (i : s.inner = none)
    (hq : F.products.val ≠ [] ∨ F.star.isSome ∨ s.dot.isSome → q) (h : (if q then 2 else 1) * t.f.val < card s.senders)
    (b : s.packed.isSome → 2 * t.f.val + t.slots.val ≤ card s.senders) : Seated t s := by
  refine ⟨fun _ => by split at h <;> omega, fun x => ?_, fun x => by simp [i] at x, b⟩
  rw [if_pos (hq ?_)] at h
  · exact h
  rcases x with ⟨G, hG, x⟩ | x | x | ⟨v, x⟩
  · obtain rfl : F = G := by simpa [e] using hG
    exact x.imp_right .inl
  · exact .inr (.inr x)
  · simp [e] at x
  · simp [x] at k
theorem drawnIn_ok {u y r k a z} (o : (drawnIn u y r k a z c).2.refused = false) : c.refused = false := (need_ok.1 o).1
theorem either {q : Prop} [Decidable q] (x : Inv t p c) (y : Inv t p c') : Inv t p (if q then c else c') := by
  split <;> assumption

namespace Inv
variable (h : Inv t p c)
include h
theorem same (e1 : c'.plan.terms = c.plan.terms) (e2 : c'.plan.parties = c.plan.parties) (e3 : c'.plan.steps = c.plan.steps)
    (ok : c'.refused = false → c.refused = false) : Inv t p c' := ⟨e1.trans h.1, e2.trans h.2.1, fun o => e3 ▸ h.2.2 (ok o)⟩
theorem need (q : Prop) : Inv t p (need c q) := h.same rfl rfl rfl fun o => (need_ok.1 o).1
theorem node (x) : Inv t p (addNode x c).2 := h.same rfl rfl rfl fun o => (need_ok.1 o).1
theorem shown (r k a b) : Inv t p (addShown r k a b c).2 := h.same rfl rfl rfl id
theorem line (r k f w u s i) : Inv t p (addLine r k f w u s i c) := h.same rfl rfl rfl id
theorem row (L) : Inv t p (addRow L c) := h.same rfl rfl rfl id
theorem drawnIn (u y r k a z) : Inv t p (drawnIn u y r k a z c).2 := h.same rfl rfl rfl fun o => (need_ok.1 o).1
theorem drawn (u y r k z) : Inv t p (drawn u y r k z c).2 := h.drawnIn ..
theorem apart (u r k s y) : Inv t p (apart u r k s y c).2 := h.same rfl rfl rfl fun o => (need_ok.1 o).1
theorem given (r k a U) : Inv t p (given r k a U c).2 := (h.need _).node _
theorem step {s : Step} (hs : c.refused = false → Sits t p → Seated t s) : Inv t p (addStep s c).2 :=
  ⟨h.1, h.2.1, fun o => let a := (need_ok.1 o).1
    ⟨(h.2.2 a).1, fun x hx => (List.mem_append.1 (vec_sub hx)).elim ((h.2.2 a).2 x) fun e => List.mem_singleton.1 e ▸ hs a (h.2.2 a).1⟩⟩
theorem told {s : Step} (hs : c.refused = false → Sits t p → Seated t s) : Inv t p (told s c).2 :=
  (h.shown s.ring s.count s.round false).step hs
theorem nodes (l) : Inv t p (addNodes l c).2 := h.same rfl rfl rfl id
theorem maskedIn {s : Step} (y U V) (hs : c.refused = false → Sits t p → Seated t s) : Inv t p (maskedIn s y U V c).2 := by
  simp only [Full.maskedIn]
  exact Inv.step (Inv.nodes (Inv.shown (h.drawnIn ..) ..) _) fun o => hs (drawnIn_ok (u := .Mask) (y := y) (r := s.ring) (k := s.count)
    (a := V) (z := false) o)
theorem masked {s : Step} (y U) (hs : c.refused = false → Sits t p → Seated t s) : Inv t p (masked s y U c).2 := h.maskedIn y U _ hs
theorem packs (S : Sits t p) (s F k) (x : (sent c s F k).packed.isSome) : 2 * t.f.val + t.slots.val ≤ card s.senders := by
  simp only [sent] at x
  split at x
  · next y => rw [y.2.2.2.2, h.2.1]; exact S.packs (h.1 ▸ y.1)
  · cases x
theorem opened {f : Form} (z : f.star = none) (U a i) : Inv t p (opened f U a i c).2 :=
  ((h.need _).told (s := sends c .Open f U a) fun o S => seated_form (F := f) rfl (.inr rfl) rfl
    (fun x => x.resolve_right (by simp [z, sends, sent, bare])) (h.1 ▸ (need_ok.1 o).2.2.1) (h.packs S _ _ _)).line ..
theorem keepIn {f : Form} (z : f.star = none) (U a V) : Inv t p (keepIn f U a V c).2 :=
  ((h.need _).maskedIn (s := sends c .Kept f U a) .All 0#u32 V fun o S => seated_form (F := f) rfl (.inl rfl) rfl
    (fun x => x.resolve_right (by simp [z, sends, sent, bare])) (h.1 ▸ (need_ok.1 o).2.2.1) (h.packs S _ _ _)).line ..
theorem entered (j r k a) : Inv t p (entered j r k a c).2 :=
  h.masked (s := bare a (.Input j) r k (one j)) _ _ fun _ _ => seated_other (k := .Input j) nofun nofun nofun
theorem input (j r k a) : Inv t p (input j r k a c).2 := (h.need _).entered ..
theorem keepDot (d U a) : Inv t p (keepDot d U a c).2 :=
  ((h.need _).masked (s := dotPlace c .Kept d none U a) .All 0#u32 fun o S => seated_form (F := lone none) (q := True) rfl (.inl rfl) rfl
    (fun _ => trivial) (h.1 ▸ (need_ok.1 o).2.2.1) (h.packs S _ _ _)).row _
theorem openDot (d w U a) : Inv t p (openDot d w U a c).2 :=
  ((h.need _).told (s := dotPlace c .Open d w U a) fun o S => seated_form (F := lone w) (q := True) rfl (.inr rfl) rfl
    (fun _ => trivial) (h.1 ▸ (need_ok.1 o).2.2.1) (h.packs S _ _ _)).row _
theorem openParts (l U a) : Inv t p (openParts l U a c).2 := by
  simp only [Full.openParts]
  refine Inv.row (Inv.told (h.need _) fun o _ => ?_) _
  exact seated_form (F := lone l.head?) (q := False) rfl (.inr rfl) rfl (by simp [lone, bare, vec]) (h.1 ▸ (need_ok.1 o).2.1) nofun
theorem early (L ψ μ r) : Inv t p (early L ψ μ r c).2 := by
  refine Inv.same ((h.need _).told fun o S => ?_) rfl rfl rfl id
  have : 3 * t.f.val < card c.plan.parties.preparers := h.2.1 ▸ S.early (h.2.1 ▸ (need_ok.1 o).2.2.1)
  exact ⟨fun _ => by show _ < card c.plan.parties.preparers; omega, fun _ => by show _ < card c.plan.parties.preparers; omega, fun _ => this,
    nofun⟩
theorem late (e a) : Inv t p (late e a c).2 := by
  simp only [Full.late]
  generalize hY : Full.keepDot _ _ _ _ = Y
  have g : Inv t p Y.2 := by
    rw [← hY]
    exact Inv.keepDot (Inv.need (by exact h.same rfl rfl rfl id) _) ..
  exact g.same rfl rfl rfl id

/-! ## Checks -/
theorem level (r) {U} (hU : Sits t p → 2 * t.f.val < card U) (b w) : Inv t p (level r U b w c).2 :=
  h.masked (s := bare (word w) .Kept r (word (2 * b - 2)) U) _ _ fun _ S => seated_bare nofun fun _ => hU S
theorem levels (r) {U} (hU : Sits t p → 2 * t.f.val < card U) (l w) : Inv t p (levels r U l w c).2 :=
  loop (fun b : ℕ × ℕ => Full.level r U b.1 (w + 1 + b.2)) (fun _ _ g => g.level r hU ..) _ _ h
theorem lastMask (r) {U} (hU : Sits t p → t.f.val < card U) (l w) : Inv t p (lastMask r U l w c).2 := by
  unfold Full.lastMask
  split
  · exact h
  · exact (h.drawn ..).told fun _ S => seated_bare (fun _ => hU S) (by rintro (x | ⟨_, x⟩) <;> cases x)
theorem settle : Inv t p (settle c) := h.same rfl rfl rfl fun o => (need_ok.1 o).1
theorem folds {P : Plan} (e : P.parties = p) (l a R) : Inv t p (folds P l a R c).2 := by
  unfold Full.folds
  refine loop _ (fun s d g => ?_) _ _ (Inv.apart (Inv.lastMask (h.levels _ (fun S => e ▸ S.all) ..) _ (fun S => ?_) ..) ..)
  · split
    exacts [g.apart .., g]
  · have := S.all
    rw [e]; omega
theorem runCheck (a) : Inv t p (runCheck a c).2 := by
  have s := h.settle
  simp only [Full.runCheck]
  generalize Full.settle c = d at s ⊢
  generalize hY : List.mapM (m := Makes) (Full.folds _ _ _) _ _ = Y
  have g : Inv t p Y.2 := by
    rw [← hY]
    exact loop _ (fun R _ g => g.folds s.2.1 ..) _ _ (Inv.need (by exact s.same rfl rfl rfl id) _)
  exact g.same rfl rfl rfl id
theorem check (m R) : Inv t p (check m c R) := by
  have a := (h.levels R.2.1 (U := c.plan.parties.wide) (fun S => h.2.1 ▸ S.wide) (eights c.plan (everyLine c.plan) R) c.plan.weighed.val).lastMask
    R.2.1 (U := c.plan.parties.narrow) (fun S => h.2.1 ▸ S.narrow) (eights c.plan (everyLine c.plan) R) (c.plan.weighed.val + m + 1)
  simp only [Full.check]
  generalize Full.lastMask _ _ _ _ _ = last at a ⊢
  refine either a ?_
  generalize hY : List.mapM (m := Makes) (fun s => Full.apart _ _ _ (word s) _) _ _ = Y
  have g : Inv t p Y.2 := by
    rw [← hY]
    exact loop _ (fun _ _ g => g.apart ..) _ _ (a.drawn ..)
  exact g.same rfl rfl rfl id

/-! ## The link, finish and grow -/
theorem coin (a) : Inv t p (coin a c).2 := (h.drawn ..).opened rfl ..
theorem dealer (a l j) : Inv t p (dealer a l j c).2 :=
  (((((((h.need _).entered ..).given ..).given ..).given ..).given ..).line ..).line ..
theorem firstSums (j m) : Inv t p (firstSums j m c).2 := (h.drawn ..).input ..
theorem secondSums (a x) : Inv t p (secondSums a x c).2 := by
  simp only [Full.secondSums]
  exact Inv.input (h.told fun _ _ => seated_other (k := .Note _) nofun nofun nofun) ..
theorem link : Inv t p (link c) := by
  simp only [Full.link]
  generalize hY : List.mapM (m := Makes) (Full.dealer _ _) _ _ = Y
  have g : Inv t p Y.2 := by
    rw [← hY]
    exact loop _ (fun _ _ g => g.dealer ..) _ _ (Inv.coin (loop _ (fun _ _ g => g.secondSums ..) _ _
      (Inv.coin (loop _ (fun _ _ g => g.firstSums ..) _ _ h) _)) _)
  exact g.same rfl rfl rfl id
theorem closed : Inv t p (closed c) := by
  have o : Inv t p (opening c) := h.same rfl rfl rfl id
  have a : Inv t p (weigh (if c.plan.ties.val ≠ [] then Full.link (opening c) else opening c)) :=
    (either o.link o).same rfl rfl rfl fun o => (need_ok.1 o).1
  unfold Full.closed checked
  generalize weigh _ = d at a
  exact (((a.check ..).check ..).check ..).same rfl rfl rfl fun o => (need_ok.1 o).1
theorem ripe : Inv t p (tested (place (Full.settle c))) :=
  (h.settle.same (c' := place (Full.settle c)) rfl rfl rfl fun o => (need_ok.1 o).1).need _
theorem grow : Inv t p (grow c).2 := by
  unfold Full.grow
  dsimp only
  split
  exacts [h.ripe, h.ripe.same rfl rfl rfl id]

theorem call (x : Call) (ok : x.Ok c) : Inv t p (x.next c) := by
  cases x
  case first x =>
    cases x <;> simp only [Call.next, Build.Call.next]
    case turnTo | output | factors => exact h.same rfl rfl rfl id
    case guard | «seal» | tie | numbers => exact h.same rfl rfl rfl fun o => (need_ok.1 o).1
    case checkRing | sourceUp | sourceDown | sourceSmall | low | keepUnder => exact ok.elim
    case source => exact h.drawn ..
    case paired =>
      unfold paired
      dsimp only
      split
      exacts [h.apart .., (h.apart ..).apart ..]
    case givenPublic => exact h.shown ..
    case input => exact h.input ..
    case keep => exact h.keepIn ok.1 ..
    case «open» => exact h.opened ok.1 ..
    case loose r k v U a =>
      refine Inv.step ((h.need _).drawn ..) fun o _ => seated_bare (r := a) (k := .Loose v) (ring := r) (n := k) (U := U) nofun fun _ => ?_
      have : Panel c U True := (need_ok.1 (need_ok.1 o).1).2.2.2.1
      simpa [Panel, h.1] using this
    case sum => exact h.told fun _ _ => seated_other (k := .Sum) nofun nofun nofun
    case cut U k y a =>
      exact Inv.step (((h.need _).shown ..).shown ..) fun _ _ => seated_other (k := .Cut y) (r := a) (ring := .Residue) (n := k) (U := U) nofun nofun nofun
    case claim => exact (h.need _).line ..
    case sourceInAll => exact loop _ (fun _ _ g => g.apart ..) _ _ h
    case zeros => exact h.node _
    case note => exact (h.need _).told fun _ _ => seated_other (k := .Note _) nofun nofun nofun
    all_goals exact (h.need _).node _
  all_goals simp only [Call.next]
  case follow | pack | tag => exact h.same rfl rfl rfl id
  case picks => exact h.shown ..
  case pick => exact (h.need _).node _
  case keepIn => exact h.keepIn ok.1 ..
  case openParts => exact h.openParts ..
  case tieParts => exact h.same rfl rfl rfl fun o => (need_ok.1 o).1
  case keepDot => exact h.keepDot ..
  case openDot => exact h.openDot ..
  case named => exact (h.need _).settle.same rfl rfl rfl id
  case early => exact h.early ..
  case late => exact h.late ..
  case check => exact h.runCheck _
  case grow => exact h.grow
end Inv

theorem new {t} (v : Valid t) (p) : Inv t p (Build.new t p) := ⟨rfl, rfl, fun o => by
  simp only [Build.new, Bool.not_eq_false', decide_eq_true_eq] at o
  obtain ⟨-, -, a, -, b, d, e, g⟩ := o
  refine ⟨⟨b, d, b.trans_le (within_card a), fun z => e.resolve_left (by simp [z]), fun z => ?_⟩, by simp [Build.new, vec]⟩
  have := v.2.2.2.2.2.2
  omega⟩
theorem built {n} (h : Built c n) : ∃ t p, Inv t p c := by
  induction h with
  | new t p _ v => exact ⟨t, p, new v p⟩
  | run t U fixed folds _ v => exact ⟨t, _, ((new v ⟨U, 0#u32, U, U, folds⟩).same (c' := { Build.new t ⟨U, 0#u32, U, U, folds⟩ with
      plan.run := true, growth.fixed := fixed, follows := true, packs := false }) rfl rfl rfl id).need _⟩
  | call x _ ok _ _ ih | within x _ ok _ _ _ _ ih => exact let ⟨t, p, g⟩ := ih; ⟨t, p, g.call x ok⟩

theorem _root_.Refine.SeedEngine.Batch.Full.seats_holds : Seats := by
  intro c n h P e
  obtain ⟨t, p, g⟩ := built h
  rcases e with e | e
  · unfold finish at e
    split at e
    · next x => cases e; exact g.closed.1 ▸ (g.closed.2.2 x.2.2.2.2.1).2
    · cases e
  · unfold Full.grow at e
    dsimp only at e
    split at e
    · cases e
    · next x => cases e; exact g.ripe.1 ▸ (g.ripe.2.2 (by simpa using x)).2

end Refine.SeedEngine.Batch.Full.Senders
