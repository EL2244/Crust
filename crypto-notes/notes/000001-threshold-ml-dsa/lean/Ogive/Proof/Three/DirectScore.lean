import Ogive.Proof.Three.DirectOps
/-! # Score and List in both games -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting} {α : Type}
variable (g : Table Γ) (A : Mat) (w : Written Γ) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (r : Γ.Party → Pair) (t : Vec 6 Fq) (d : Hash)
  (l : Listed (Ask .three Γ)) (rq : Request Γ)

def begun : (Fin 3 → Key) × Hash × ℕ × Hash := Hop.eval (tab g A w) (begin d (β.stages (i, d)).getLast? rq)
def picked : List (ℕ × Attempt × Pick) := Hop.eval (seenPub g w) (picks A t d l (begun g A w β i d rq).1 (begun g A w β i d rq).2.2.1 rq.sizes.1)
def valuesO : Fin 3 → Counts Γ := let o := Hop.eval (tab g A w) (counts A P l.pid r rq.sizes.2 (picked g A w β i t d l rq)); update o P.p (o P.p + 0)
/-- The books with the record of the Score. -/
def scored (T : Tables Γ) : Books Γ := let b := begun g A w β i d rq
  { β with stages := update β.stages (i, d) (β.stages (i, d) ++ [⟨rq, tab g A w (pt (.asked b.2.2.2 rq)), b.2.1, b.1, b.2.2.1 + rq.sizes.1,
    ⟨picked g A w β i t d l rq, rq.sizes.2, valuesO g A w β i P r t d l rq⟩, T⟩]) }
def finish (T : Tables Γ) (β' : Books Γ) : Both Γ (List ℕ × Counts Γ × Counts Γ × Tables Γ) :=
  let pl := picked g A w β i t d l rq; let d₂ := (begun g A w β i d rq).2.1
  ((pl.map (·.1), valuesO g A w β i P r t d l rq P.p + Hop.eval (tab g A w) (veils l.pid P d₂ pl rq.sizes.2 P.p),
    Hop.eval (tab g A w) (veils l.pid P d₂ pl rq.sizes.2 (P.p + 2)), T), β', { e with kits := update e.kits (i, l.pid) (rq.sizes.2 + pl.length) })
/-- The result of a Score, for the first pass and the drawn tables X. -/
def scoreV (first : Option ℕ) (X : Tables Γ) : Both Γ (List ℕ × Counts Γ × Counts Γ × Tables Γ) :=
  let pl := picked g A w β i t d l rq; let k := (β.stages (i, d)).length; let T := cut pl.length X; let β₁ := scored g A w β i P r t d l rq T
  if β₁.Closes P.S d k rq then
    let st : Stage Γ := ⟨pl, rq.sizes.2, β₁.shown P.S d k (valuesO g A w β i P r t d l rq)⟩
    let c := Hop.eval (tab g A w) (close β₁ P l.pid d rq.sizes.1 (begun g A w β i d rq).2.1 st first T)
    if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d))[k]?.map (·.st.places) = some pl then
      finish g A w β e i P r t d l rq c.2 { scored g A w β i P r t d l rq c.2 with closed := update β.closed d (β.closed d ++ [⟨c.1, st, first⟩]) }
    else (([], 0), β, { e with odd := True })
  else finish g A w β e i P r t d l rq T β₁
/-- The program that gives the first pass. -/
def firstBy (v : Way) (places : List (ℕ × Attempt × Pick)) : C Γ (Option ℕ) :=
  if v.direct then pure (firstOf ((β.live d).getD []) places) else firstBit places.length <$> stagedC places fun _ x =>
    verdictOf v A (allOf r x₀) P.S x.2.1 x.2.2.c (sec (.cell (.num d x.1)))
variable {g A w x₀ β e i P r t d l rq} {v : Way} {lv : Hash → Option (List Bool)} {pl : List (Hash × ℕ)}
theorem nd_close {β : Books Γ} {pid n d₂ st first T} : NoDraw (close β P pid d n d₂ st first T) :=
  noDraw_bind (noDraw_elim trivial fun _ => noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite
    (noDraw_bind (nd (only_pieces fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩)) fun _ => noDraw_bind (nd (only_own fun _ _ => only_stream streams)) fun _ => trivial)
    trivial) fun _ => trivial
theorem on_score (named : v.named) (bare : v.bare) {first : Option ℕ} (h : ∀ T, (scored g A w β i P r t d l rq T).Closes P.S d (β.stages (i, d)).length rq →
      onG .split A g w (firstBy A x₀ β P r d v (picked g A w β i t d l rq)) = .pure (first, w)) :
    onG .split A g w (score v A β e i P r x₀ t d l rq) = (unif (Tables Γ)).map fun X => (scoreV g A w β e i P r t d l rq first X, w) := by
  have n₁ : NoDraw (begin d (β.stages (i, d)).getLast? rq) := nd (only_begin fun _ => trivial)
  have n₂ (k p) : NoDraw (counts A P l.pid r k p) := nd (only_counts (fun _ _ => trivial) fun _ _ _ _ => ⟨streams, streams⟩)
  have n₃ (a b c q) : NoDraw (veils l.pid P a b c q) := nd (only_veils fun _ _ => streams)
  simp only [score, named, if_true, scoreByName, bare, true_or, onG_bind, onG_run _ _ _ _ n₁, onG_run _ _ _ _ (noDraw_H _), onG_open _ _ _ _ (noDraw_picks ..),
    onG_run _ _ _ _ (n₂ _ _), PMF.pure_bind, onG_pure, onG_sample, PMF.map, PMF.bind_bind, Function.comp_def, eval_H]
  refine congrArg _ (funext fun X => ?_)
  unfold scoreV
  by_cases c : (scored g A w β i P r t d l rq (cut (picked g A w β i t d l rq).length X)).Closes P.S d (β.stages (i, d)).length rq
  · have := h _ c
    simp only [firstBy] at this
    erw [if_pos c, if_pos c]
    simp only [onG_bind, PMF.bind_bind]
    erw [this]
    simp only [PMF.pure_bind, onG_run _ _ _ _ nd_close, onG_pure]
    by_cases c' : ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d))[(β.stages (i, d)).length]?.map (·.st.places) = some (picked g A w β i t d l rq)
    · erw [if_pos c', if_pos c']
      simp only [Option.elim, onG_bind, onG_run _ _ _ _ (n₃ _ _ _ _), PMF.pure_bind, onG_pure]; rfl
    · erw [if_neg c', if_neg c']; rfl
  · erw [if_neg c, if_neg c]
    simp only [onG_pure, PMF.pure_bind, Option.elim, onG_bind, onG_run _ _ _ _ (n₃ _ _ _ _)]; rfl
theorem scoreV_lift (first X) : (scoreV g A w (relive β lv) (replace e pl) i P r t d l rq first X, w) = lift lv pl (scoreV g A w β e i P r t d l rq first X, w) := by
  have e₁ : begun g A w (relive β lv) i d rq = begun g A w β i d rq := by simp only [begun]
  have e₂ : picked g A w (relive β lv) i t d l rq = picked g A w β i t d l rq := by simp only [picked, e₁]
  have e₃ : valuesO g A w (relive β lv) i P r t d l rq = valuesO g A w β i P r t d l rq := by simp only [valuesO, e₂]
  have e₄ (T) : scored g A w (relive β lv) i P r t d l rq T = relive (scored g A w β i P r t d l rq T) lv := by unfold scored; rw [e₁, e₂, e₃]
  have e₅ (β : Books Γ) (k) : (relive β lv).Closes P.S d k rq = β.Closes P.S d k rq := by simp only [Books.Closes]
  have e₆ (β : Books Γ) (k o) : (relive β lv).shown P.S d k o = β.shown P.S d k o := by unfold Books.shown; rfl
  have e₇ (β : Books Γ) (n d₂ st f T) : close (relive β lv) P l.pid d n d₂ st f T = close β P l.pid d n d₂ st f T := by simp only [close]
  simp only [scoreV, finish, e₁, e₂, e₃, e₄, e₅, e₆, e₇]
  split_ifs <;> simp only [lift]
theorem on_first_left (h : ∀ z ∈ picked g A w β i t d l rq, ∀ q, Whole g A P.S z.2.1.pid z.2.1.toss z.2.1.j q) :
    onG .split A g w (firstBy A x₀ β P r d parted (picked g A w β i t d l rq)) = .pure (firstBit (picked g A w β i t d l rq).length fun m =>
      (picked g A w β i t d l rq)[m.val]?.elim 0 fun z => verdictV g A w P.S (allOf r x₀) z.2.1 z.2.2.c (g (.num d z.1)), w) := by
  rw [firstBy, if_neg (by decide), onG_map, stagedC, onG_each _ _ _ _ (a := fun m => (picked g A w β i t d l rq)[m.val]?.elim 0 fun z =>
    verdictV g A w P.S (allOf r x₀) z.2.1 z.2.2.c (g (.num d z.1))) fun m => ?_, PMF.pure_map]
  rcases o : (picked g A w β i t d l rq)[m.val]? with _ | z
  · rfl
  · exact on_verdict (.inr (h z (List.mem_of_getElem? o))) _ _

/-! ## The verdicts at an opening -/
variable (g A w P t d) in
def verdV (pid : Hash) (s : Γ.Party → Pair) (mu : Bytes) : List Attempt → ℕ → Bool → List (Bool × Bool)
  | [], _, _ => []
  | x :: l, k, live => let b := live && bitV g A w s t pid P.S mu d k x; (live, b) :: verdV pid s mu l (k + 1) (live && !b)
theorem on_verdicts {pid s mu} : ∀ (l : List Attempt) (k : ℕ) (live : Bool),
    onG .split A g w (verdicts (direct 2) A P pid s t d mu l k live) = .pure (verdV g A w P t d pid s mu l k live, w)
  | [], _, _ => rfl
  | x :: l, k, false => by simp only [verdicts, verdV, Bool.false_eq_true, if_false, onG_bind, onG_pure, PMF.pure_bind, onG_map, on_verdicts l, PMF.pure_map, Bool.false_and]
  | x :: l, k, true => by
    simp only [verdicts, verdV, if_true, onG_bind, onG_cell, PMF.pure_bind, bitV, pickV, PMF.bind_bind, Bool.true_and]
    rcases g (.shf pid P.S d k) with _ | u
    · simp only [Option.elim, onG_pure, PMF.pure_bind, onG_map, on_verdicts l, PMF.pure_map, Option.bind_none]
    · have n : NoDraw (Γ.ρ.steer .three (fips (f := .three) (Γ := Γ)) A t mu x.w u) := nd (only_steer (fun _ => trivial) ..)
      simp only [Option.elim_some, onG_open _ _ _ _ n, PMF.pure_bind, steer_pub, Option.bind_some]
      rcases Hop.eval (fun z => g (.ora z)) (Γ.ρ.steer .three fips A t mu x.w u) with _ | p
      · simp only [Option.elim_none, onG_pure, PMF.pure_bind, onG_map, on_verdicts l, PMF.pure_map]
      · simp only [Option.elim_some, onG_map, on_verdict (v := direct 2) (.inl rfl), PMF.pure_map, PMF.pure_bind, on_verdicts l]
theorem verdV_bits {pid s mu} : ∀ (l : List Attempt) (k m : ℕ) (x : Attempt), l[m]? = some x → Clean ((verdV g A w P t d pid s mu l k true).map (·.2)) m →
    ((verdV g A w P t d pid s mu l k true).map (·.2))[m]? = some (bitV g A w s t pid P.S mu d (k + m) x)
  | a :: l, k, 0, x, h, _ => by cases h; simp [verdV]
  | a :: l, k, m + 1, x, h, c => by
    have b : bitV g A w s t pid P.S mu d k a = false := by simpa [verdV] using c 0 (by omega)
    simp only [verdV, b, Bool.and_false, Bool.not_false, Bool.and_self, List.map_cons, List.getElem?_cons_succ] at c ⊢
    rw [verdV_bits l (k + 1) m x h fun j hj => c (j + 1) (by omega), show k + 1 + m = k + (m + 1) by omega]
end Ogive.Three.Proof.Directing
