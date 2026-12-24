import Ogive.Proof.Three.Bare
/-! # Uniform strings at Commit: the relation, and the calls that read no record of a Commit -/
noncomputable section
namespace Ogive.Three.Proof.StringsStep
open Classical Finset Function Common Common.Hop Three.Front BareStep
open scoped ENNReal
variable {Γ : Setting} {α : Type}

section
variable (g : Table Γ) (A : Mat) (w : Written Γ)
/-- The value of a nonce, and the part that a place sends for the attempt a + t. -/
def valueAt (P : Pool Γ) (pid : Hash) (j : ℕ) (c : Fin 3) : Option Γ.ρ.Value := Hop.eval (seen .late A g w) (drawn A pid P.S P.toss j c).run
def partAt (P : Pool Γ) (pid : Hash) (a : ℕ) (t : Fin 64) : Γ.ρ.Half := Γ.ρ.part .three (fun c => (valueAt g A w P pid (a + t) c).getD 0) P.p
/-- The records of Commits, with the parts added to the pads. -/
def lifted (β : Books Γ) (y : Γ.Party × Hash × ℕ) : Option (ℕ × Hash × Pads Γ) :=
  (β.sent y).map fun x => (x.1, moved x.1 ((β.seat y.1 y.2.1).elim 0 fun P => partAt g A w P y.2.1 y.2.2) x.2)
end
def setSent (β : Books Γ) (σ : Γ.Party × Hash × ℕ → Option (ℕ × Hash × Pads Γ)) : Books Γ := { β with sent := σ }
def lift (g : Table Γ) (s : All Γ) : All Γ := (s.1, s.2.1, setSent s.2.2.1 (lifted g s.1.2 s.2.2.2.2 s.2.2.1), s.2.2.2)
/-- A record is the value of its cell, and a cell that was read lies under the counter. -/
structure Filled (β : Books Γ) (e : Extra Γ) (T : Drawn Γ) : Prop where
  sent : ∀ i pid a K x, β.sent (i, pid, a) = some (K, x) → T (.cmt pid a K i) = some x
  read : ∀ i pid a K, T (.cmt pid a K i) ≠ none → a < e.next (i, pid)
def Rel (g : Table Γ) (s t : All Γ × Drawn Γ) : Prop := t.1 = lift g s.1 ∧ Tidy bare s.1.2.2.1 s.1.2.2.2.1 ∧ Filled s.1.2.2.1 s.1.2.2.2.1 s.2
/-- A place reads the values of its own groups alone. -/
theorem part_congr {a a' : Fin 3 → Γ.ρ.Value} {p : Fin 3} (h : ∀ c, c ≠ p + 1 → a c = a' c) : Γ.ρ.part .three a p = Γ.ρ.part .three a' p := by
  fin_cases p
  · show _ - _ = _ - _; simp only [h 0 (by decide), h 2 (by decide)]
  · show _ - _ = _ - _; simp only [h 0 (by decide), h 1 (by decide)]
  · show _ + _ = _ + _; simp only [h 1 (by decide), h 2 (by decide)]
variable {g : Table Γ} {s s' : All Γ}
theorem valueAt_keeps (k : Keeps s s') {P : Pool Γ} {pid j c} (h : (s.2.2.1.pools pid).isSome) (A) : valueAt g A s'.2.2.2.2 P pid j c = valueAt g A s.2.2.2.2 P pid j c := by
  unfold valueAt; exact k.seen (settled_drawn h) .late A g
theorem partAt_keeps (k : Keeps s s') {P : Pool Γ} {pid a} (h : (s.2.2.1.pools pid).isSome) (A) : partAt g A s'.2.2.2.2 P pid a = partAt g A s.2.2.2.2 P pid a := by
  funext t; simp only [partAt, valueAt_keeps k h]
/-- Records that stay keep their lifts. -/
theorem lifted_keeps (t : Tidy bare s.2.2.1 s.2.2.2.1) (k : Keeps s s') (p : ∀ pid P, s.2.2.1.pools pid = some P → s'.2.2.1.pools pid = some P) {y}
    (e : s'.2.2.1.sent y = s.2.2.1.sent y) : lifted g s'.1.2 s'.2.2.2.2 s'.2.2.1 y = lifted g s.1.2 s.2.2.2.2 s.2.2.1 y := by
  obtain ⟨i, pid, a⟩ := y
  rw [lifted, lifted, e, k.1]
  refine Option.map_congr fun x h => ?_
  obtain ⟨P, hP, -⟩ := t.blocks.sent i pid a x.1 x.2 h
  have hP : s.2.2.1.pools pid = some P := hP
  have st : s'.2.2.1.seat i pid = s.2.2.1.seat i pid := by rw [Books.seat, Books.seat, p pid P hP, hP]
  simp only [st, partAt_keeps k (Option.isSome_iff_exists.2 ⟨P, hP⟩)]
section
variable (σ : Γ.Party × Hash × ℕ → Option (ℕ × Hash × Pads Γ))
def after' (y : Both Γ α) : Both Γ α := (y.1, setSent y.2.1 σ, y.2.2)
theorem map_elim {β γ δ : Type} (f : β → γ) (o : Option δ) (p : C Γ β) (q : δ → C Γ β) : f <$> o.elim p q = o.elim (f <$> p) fun d => f <$> q d := by cases o <;> rfl
theorem map_ite {β γ : Type} (f : β → γ) (c : Prop) [Decidable c] (p q : C Γ β) : f <$> (if c then p else q) = if c then f <$> p else f <$> q := apply_ite ..
variable {A : Mat} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {pid r x₀ d₁}
theorem set_key : (setSent β σ).key = β.key := rfl
theorem set_opens : (setSent β σ).opens = β.opens := rfl
theorem set_live : (setSent β σ).live = β.live := rfl
theorem set_stages : (setSent β σ).stages = β.stages := rfl
theorem set_closed : (setSent β σ).closed = β.closed := rfl
theorem set_sealed : (setSent β σ).sealed = β.sealed := rfl
theorem set_seat : (setSent β σ).seat i pid = β.seat i pid := rfl
theorem set_at : (setSent β σ).at i d₁ = β.at i d₁ := rfl
theorem set_closes {S t rq} : (setSent β σ).Closes S d₁ t rq = β.Closes S d₁ t rq := rfl
theorem set_releases {S n c} : (setSent β σ).Releases S d₁ n c = β.Releases S d₁ n c := rfl
theorem set_shown {S t o} : (setSent β σ).shown S d₁ t o = β.shown S d₁ t o := rfl
theorem set_close {n d₂ st first T} : close (setSent β σ) P pid d₁ n d₂ st first T = close β P pid d₁ n d₂ st first T := rfl
theorem set_lastKeys {lb keys} : lastKeys (setSent β σ) P d₁ lb keys = lastKeys β P d₁ lb keys := rfl
theorem set_seals {lb} : seals (setSent β σ) P pid d₁ lb = seals β P pid d₁ lb := rfl
theorem set_unmasked {sealed m} : unmasked (setSent β σ) P d₁ sealed m = unmasked β P d₁ sealed m := rfl
theorem set_unsealed {sealed} : unsealed (setSent β σ) P d₁ sealed = setSent (unsealed β P d₁ sealed) σ := by simp only [unsealed, setSent]
theorem set_first {rq places} : firstC A strung (setSent β σ) P pid r x₀ d₁ rq places = firstC A bare β P pid r x₀ d₁ rq places := rfl
theorem set_more {places} : moreC A strung P r x₀ places = moreC A bare P r x₀ places := rfl
theorem set_nonceOf {S : Seats Γ} {toss j c} : nonceOf strung A S pid toss j c = nonceOf bare A S pid toss j c := rfl
theorem sent_lastRelease {x c pb lb y} {noted : Resp → (Fin 3 → Key) → Books Γ} :
    lastRelease strung A (setSent β σ) i P pid r x₀ d₁ x c pb lb (fun z k => setSent (noted z k) σ) y =
      (fun y => (y.1, setSent y.2 σ)) <$> lastRelease bare A β i P pid r x₀ d₁ x c pb lb noted y := by
  simp only [lastRelease, _root_.map_bind, LawfulApplicative.map_pure, set_lastKeys, set_seals, set_unmasked, set_unsealed, set_nonceOf]
theorem sent_byName {rq d₂ places} {noted : (Fin 3 → Counts Γ) → Tables Γ → Books Γ} :
    scoreByName strung A (setSent β σ) e i P pid r x₀ d₁ rq d₂ places (fun o T => setSent (noted o T) σ) =
      Option.map (fun y => (y.1, y.2.1, setSent y.2.2.1 σ, y.2.2.2)) <$> scoreByName bare A β e i P pid r x₀ d₁ rq d₂ places noted := by
  simp only [byName_eq, tail, _root_.map_bind, LawfulApplicative.map_pure, map_ite, apply_ite (Option.map _), set_closes, set_stages, set_shown, set_close, set_first, set_more,
    set_closed, Option.map_some, Option.map_none]
  simp only [setSent]; congr!
theorem sent_step (a x₀) (x : Op Γ) (h : ¬ isBlock x) : step strung a x₀ x (setSent β σ) e = after' σ <$> step bare a x₀ x β e := by
  cases x with
  | commit | «open» => exact (h trivial).elim
  | ora | toss => simp only [step, Functor.map_map, after', setSent]
  | name => simp only [step, Functor.map_map, after', set_key]
  | deal => simp only [step, LawfulApplicative.map_pure, after', setSent]
  | take i pid b K sd =>
    simp only [step, set_seat, set_opens]; split
    · simp only [take, oddly, _root_.map_bind, LawfulApplicative.map_pure, map_elim, map_ite, after', setSent]
    · rfl
  | list i r places =>
    simp only [step, set_seat, set_key]; split
    · simp only [list, oddly, show strung.direct = false from rfl, show bare.direct = false from rfl, Bool.false_eq_true, if_false, _root_.map_bind, LawfulApplicative.map_pure,
        map_ite, Functor.map_map, pure_bind, after', setSent, SameList, Books.Opens]
    · rfl
  | coin i d₁ c =>
    simp only [step, set_at, set_live, map_elim, coin, oddly, _root_.map_bind, LawfulApplicative.map_pure, map_ite, Functor.map_map, apply_ite (after' σ)]; rfl
  | score i d₁ rq =>
    simp only [step, set_at, set_key]; split
    · simp only [score, show strung.named = true from rfl, show bare.named = true from rfl, if_true, _root_.map_bind, set_stages]
      refine congrArg (Bind.bind _) (funext fun b => congrArg (Bind.bind _) (funext fun pb => congrArg (Bind.bind _) (funext fun places => ?_)))
      have := sent_byName σ (A := a.2) (β := β) (e := e) (i := i) (d₁ := d₁) (x₀ := x₀) (rq := rq) (d₂ := b.2.1) (places := places) (P := ‹Pool Γ›)
        (pid := ‹Listed (Ask .three Γ)›.pid) (r := ‹(Γ.Party → Pair) × Vec 6 Fq›.1)
        (noted := fun o T => noteStage β i d₁ ⟨rq, pb, b.2.1, b.1, b.2.2.1 + rq.sizes.1, ⟨places, rq.sizes.2, o⟩, T⟩)
      simp only [setSent, noteStage] at this ⊢
      rw [this, bind_map_left]; refine congrArg (Bind.bind _) (funext fun y => ?_)
      cases y
      · rfl
      · simp only [Option.map_some, Option.elim, _root_.map_bind, LawfulApplicative.map_pure, after', setSent]
    · rfl
  | release i d₁ n told =>
    simp only [step, set_at, set_key]; split
    · simp only [release, releaseByName, show strung.named = true from rfl, show bare.named = true from rfl, if_true, _root_.map_bind, LawfulApplicative.map_pure, map_elim,
        Functor.map_map, set_stages, set_closed]
      refine congrArg (Bind.bind _) (funext fun pb => congrArg (Bind.bind _) (funext fun y => ?_))
      have := fun x c lb y => sent_lastRelease σ (A := a.2) (β := β) (i := i) (d₁ := d₁) (x₀ := x₀) (P := ‹Pool Γ›) (pid := ‹Listed (Ask .three Γ)›.pid)
        (r := ‹(Γ.Party → Pair) × Vec 6 Fq›.1) (x := x) (c := c) (pb := pb) (lb := lb) (y := y) (noted := fun z keys => noteGave β i d₁ ⟨n, told, pb, z, keys⟩)
      simp only [setSent, noteGave] at this ⊢
      simp only [this, Functor.map_map, after', setSent, Books.Releases]; congr!
    · rfl
  | shows i d₁ value =>
    simp only [step, set_at, set_sealed, map_elim, shows, oddly, _root_.map_bind, LawfulApplicative.map_pure, map_ite, apply_ite (after' σ)]; rfl
end
end Ogive.Three.Proof.StringsStep
