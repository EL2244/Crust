import LowDegreePcd.ChainFormat
import LowDegreePcd.NameBinding
/-! Broken schemes lose the game of Theorem 4 with probability 1. -/
namespace LowDegreeOracle.Broken
open Finset Classical Chains
noncomputable section
variable {F Φ Y Pt Dig C Non : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y]
  [Fintype (Φ →ₗ[F] Y)] [Fintype Dig] [Fintype Non] [Nonempty Non]
theorem pr_one {W : Type} [Fintype W] {Lc : Locator F Φ W Pt} {hd h} (Q : SimRunNonce (Dig := Dig) Y Non Lc hd h)
    {A : (Fin Q.n → Non) → (Φ →ₗ[F] Y) → Prop} (a : ∀ ω f, A ω f) : Q.Pr A = 1 := by
  have : A = fun _ _ => True := by funext ω f; simp [a]
  have pos : (Fintype.card (Fin Q.n → Non) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [this, SimRunNonce.Pr, PRun.total, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self pos]

abbrev W (Dig Y : Type) := Call (Ty 1) Dig (Dig × Y) 0 3
abbrev Wd (Dig Y : Type) := Word (Ty 1 × Fin 1) (Dig × Y)
variable (Lc : Locator F Φ (W Dig Y) Pt) (τ : Y → Dig) (kap : Y → C)
/-- the point of type t with s in every slot -/
def at' (t : Ty 1) (s : Dig) (y : Y) : W Dig Y := (t, 0, fun _ => s, (s, y))

/-! ### probes that land on the cell that judges them -/
variable (μ : ℝ) (hμ : ∀ r, P (fun y => kap y = r) ≤ μ)
/-- No trace is good. The second message names a point, the third its value, and the verifier tests that the second
challenge is the challenge part of that value. One probe a round, and round error μ; but the probe is fixed only by
the message of its own round, so the set of (H2) has to hold one point for each digest. -/
def aim : IOPBlocks F Φ Y (Ty 1 × Fin 1) (Dig × Y) (Fin 1) Unit (Dig × Y) Unit (W Dig Y × Y) C Pt Lc.ev where
  pI := []
  aI := (.inr 0, 0)
  enc _ _ := none
  kap := kap
  V x z p _ := ∃ m0 ρ0 m1 m2 d1 d2, p = .next (.next (.start m0) ρ0 m1) (fun _ => kap z.2) m2 ∧ m0 [] = some x ∧
    m1 [] = some d1 ∧ m2 [] = some d2 ∧ z = (at' (rt 1) d1.1 0, d2.2)
  tru f z := f (Lc.e z.1) = z.2
  Valid _ _ _ _ := False
  gates _ := []
  δ := 0
  gate_den _ _ h := nomatch h
  Ext _ := ()
  u := 1
  J p := match p with
    | .start _ => ∅
    | .next _ _ m => (m []).elim ∅ fun d => {Lc.cube (at' (rt 1) d.1 0)}
  J_card p := by
    rcases p with _ | ⟨_, _, m⟩
    · simp
    · cases h : m [] <;> simp [h]
  Bad f p ρ := ∃ p0 ρ0 m d, p = .next p0 ρ0 m ∧ m [] = some d ∧ ρ 0 = kap (f (Lc.e (at' (rt 1) d.1 0)))
  Bad_meas p f g a ρ := by
    rintro ⟨p0, ρ0, m, d, rfl, e, h⟩
    simp only [e, Option.elim] at a
    exact ⟨p0, ρ0, m, d, rfl, e, by rw [h]; exact congrArg kap (a _ (mem_spanPts (mem_singleton_self _)))⟩
  ε := μ
  Bad_den f p := by
    rw [← P_equiv (Equiv.funUnique (Fin 1) Y).symm]
    by_cases h : ∃ p0 ρ0 m d, p = .next p0 ρ0 m ∧ m [] = some d
    · obtain ⟨p0, ρ0, m, d, rfl, e⟩ := h
      refine le_trans (P_mono ?_) (hμ (kap (f (Lc.e (at' (rt 1) d.1 0)))))
      rintro y ⟨_, _, _, d', ⟨⟩, e', h⟩
      cases e.symm.trans e'; exact h
    · refine le_trans (P_mono (B := fun y => kap y = kap 0) ?_) (hμ _)
      rintro y ⟨a, b, c, d, e, e', -⟩; exact absurd ⟨a, b, c, d, e, e'⟩ h
  sound f _ x z p' p _ v r _ cl _ t := by
    obtain ⟨m0, ρ0, m1, m2, d1, d2, rfl, -, a, -, rfl⟩ := v
    cases r with | next r s2 => cases r with | next r s1 =>
    generalize e : Pre.next _ _ _ = q at cl
    cases cl with
    | start => cases e
    | next _ _ _ nb => cases e; exact absurd ⟨_, _, _, d1, rfl, s1 _ _ a, congrArg kap t.symm⟩ nb
  u' := Fintype.card Dig
  tree _ := False
  Jc _ _ := univ.image fun s => Lc.cube (at' (rt 1) s 0)
  Jt _ _ := ∅
  Jc_card _ _ := card_image_le
  Jt_card _ _ := by simp
  lag p := by
    rcases p with _ | ⟨p, ρ, m⟩
    · exact .inl rfl
    · refine .inr (.inl ⟨p, ρ, m, rfl, ?_⟩)
      cases h : m [] <;> simp [h]
def aimPcd := (shape 1).pcd Lc (aim Lc kap μ hμ) (fun _ h => h.elim) τ 0 (fun x (_ : Unit) => x.1) (fun _ => ()) fun _ _ => []
def aimReads : (aimPcd Lc τ kap μ hμ).Reads where
  encx x p := if p = [] then some x else none
  stmt p := match p with
    | .next (.next p _ m1) _ m2 => ((p.first []).getD (τ 0, 0), at' (rt 1) ((m1 []).getD (τ 0, 0)).1 0, ((m2 []).getD (τ 0, 0)).2)
    | _ => ((τ 0, 0), at' (rt 1) (τ 0) 0, 0)
  reads x z p' ρ v pos s e := by
    obtain ⟨m0, ρ0, m1, m2, d1, d2, rfl, a, -⟩ := v
    dsimp only at e
    split_ifs at e with c
    cases e; subst c; exact a
  bind x z p' p ρ v r := by
    obtain ⟨m0, ρ0, m1, m2, d1, d2, rfl, a, b, c, e⟩ := v
    cases r with | next r s2 => cases r with | next r s1 => cases r with | start s0 =>
    simp only [Pre.first, s0 _ _ a, s1 _ _ b, s2 _ _ c, Option.getD_some, ← e]
  injx x x' m a b := Option.some.inj ((a [] x (by simp)).symm.trans (b [] x' (by simp)))
  inji _ _ _ _ _ := rfl
/-- four queries: the index and the three cells -/
def aimGame (nn : Non → Dig) (v0 : Non) : Game Y Pt (Ty 1) Dig (Dig × Y) C Non 0 3 :=
  ⟨shape 1, τ, kap, 0, nn, 4, 0, Lc.cube (at' (rt 0) (τ 0) 0), at' (rt 0) (τ 0) 0, v0, fun h => .inl (Lc.cube (match h with
    | [] => at' (.inr 0) (τ 0) 0
    | [a] => at' (rt 0) (τ a.1) 0
    | [a, _] => at' (rt 1) (τ a.1) 0
    | a :: _ => at' (rt 2) (τ a.1) a.1)), fun _ _ h => nomatch h⟩
/-- **(H2) and the term T u' η are needed.** With T = 4, N = 0, ε = μ, u = 1 and u' η ≥ 1 extraction always fails. -/
theorem aim_wins (nn : Non → Dig) (v0 : Non) : ((aimGame Lc τ kap nn v0).sim Lc).Pr (fun ω f =>
    ¬ (aimPcd Lc τ kap μ hμ).Full ((aimGame Lc τ kap nn v0).R Lc ω) (aimReads Lc τ kap μ hμ) f) = 1 := by
  refine pr_one _ fun ω f h => ?_
  let H : W Dig Y → Y := fun w => f (Lc.e w)
  let w0 : W Dig Y := at' (.inr 0) (τ 0) 0
  let w1 : W Dig Y := at' (rt 0) (τ (H w0)) 0
  let w2 : W Dig Y := at' (rt 1) (τ (H w1)) 0
  let w3 : W Dig Y := at' (rt 2) (τ (H w2)) (H w2)
  have hQ : ((aimGame Lc τ kap nn v0).R Lc ω).Q 4 f =
      insert (Lc.cube w3) (insert (Lc.cube w2) (insert (Lc.cube w1) (insert (Lc.cube w0) ∅))) := rfl
  have op : ∀ w, Lc.cube w ∈ ((aimGame Lc τ kap nn v0).R Lc ω).Q 4 f →
      ((aimGame Lc τ kap nn v0).R Lc ω).Open (aimPcd Lc τ kap μ hμ).hd 4 f ((aimPcd Lc τ kap μ hμ).hd w) :=
    fun w m => ⟨w, LRun.loc_of_mem (mem_spanPts m), rfl⟩
  have q : ∀ w, Lc.cube w ∈ ((aimGame Lc τ kap nn v0).R Lc ω).Q 4 f →
      (aimPcd Lc τ kap μ hμ).fin ((aimGame Lc τ kap nn v0).R Lc ω) f w = some (H w) :=
    fun w m => PCDBlocks.tab_some.2 ⟨op w m, zero_add _⟩
  have q0 := q w0 (by simp [hQ])
  have q1 := q w1 (by simp [hQ])
  have q2 := q w2 (by simp [hQ])
  have q3 := q w3 (by simp [hQ])
  have co : ∀ w : W Dig Y, w.2.1 = 0 → (aimPcd Lc τ kap μ hμ).fin ((aimGame Lc τ kap nn v0).R Lc ω) f w = some (H w) →
      (aimPcd Lc τ kap μ hμ).Coins ((aimPcd Lc τ kap μ hμ).fin ((aimGame Lc τ kap nn v0).R Lc ω) f)
        (fun w _ => kap (H w)) w := fun w z e i => by
    obtain rfl : i = w.2.1 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨_, e, if_neg id⟩
  let one : W Dig Y → Wd Dig Y := fun w p => if p = [] then some w.2.2.2 else none
  have un : ∀ w, (aimPcd Lc τ kap μ hμ).M.Under ((aimPcd Lc τ kap μ hμ).fin ((aimGame Lc τ kap nn v0).R Lc ω) f)
      (one w) w := fun w p s e => by
    simp only [one] at e
    split_ifs at e with c
    cases e; subst c; exact ⟨_, .nil _, rfl⟩
  have u := h.good.2.2 id 4 (τ (H w0), 0) (w2, H w2) w3 (fun w _ => kap (H w)) (fun _ _ _ v => v.elim) le_rfl
    (op w3 (by simp [hQ])) ⟨.next (.next (.start w1) () w2) () w3,
      .next (.next (.start (one w1)) (fun _ => kap (H w1)) (one w2)) (fun _ => kap (H w2)) (one w3),
      .next (.next (.start rfl) ⟨q1, rfl, rfl⟩ rfl) ⟨q2, rfl, rfl⟩ rfl, rfl, ⟨_, q3⟩,
      ⟨⟨trivial, co _ rfl q1⟩, co _ rfl q2⟩, co _ rfl q3, .next (.next (.start (un _)) (un _)) (un _),
      ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨_, .nil _, rfl⟩⟩
    (.inr fun _ => ⟨w0, ⟨rfl, _, q0, rfl⟩, fun _ _ e => nomatch e⟩) rfl
  cases u with
  | sim _ _ _ s =>
    obtain ⟨i, hi, s, -⟩ := s
    interval_cases i <;> cases s
  | mk _ _ v => exact v

/-! ### a nonce that can be guessed -/
def fixSpec : Spec Dig (Dig × Y) Y 0 3 :=
  ⟨0, fun _ _ => τ 0, fun _ => (τ 0, 0), fun _ => 0, 0, fun _ => 0, fun _ => 0, fun _ _ h => absurd h (by simp)⟩
/-- query the first cell, then have it simulated -/
def fixGame (v0 : Non) : Game Y Pt (Ty 1) Dig (Dig × Y) C Non 0 3 :=
  ⟨shape 1, τ, kap, 0, fun _ => τ 0, 2, 1, Lc.cube (at' (rt 0) (τ 0) 0), at' (rt 0) (τ 0) 0, v0, fun h => match h with
    | [] => .inl (Lc.cube (at' (rt 0) (τ 0) 0))
    | _ => .inr (fixSpec τ), fun h sp e => by
      cases h with
      | nil => cases e
      | cons => cases e; exact ⟨fun _ => Nat.zero_le _, fun _ a _ c _ _ _ => (Nat.le_zero.1 a).trans (Nat.le_zero.1 c).symm⟩⟩
/-- **The fresh nonce is needed.** With a constant nonce, T = 2 and N = 1, programming is always refused. -/
theorem fix_wins {Ix St Wit Cl N : Type} (v0 : Non) (O : IOPBlocks F Φ Y _ _ _ Ix St Wit Cl C Pt Lc.ev) (ht)
    (key : St → N → Dig) (which kids R) : ((fixGame Lc τ kap v0).sim Lc).Pr (fun ω f =>
    ¬ ((shape 1).pcd Lc O ht τ 0 key which kids).Full ((fixGame Lc τ kap v0).R Lc ω) R f) = 1 := by
  refine pr_one _ fun ω f h => ?_
  have j : (fixGame Lc τ kap v0).job Lc ω f 1 =
      .inr ⟨fixSpec τ, 1, 0, fun _ => τ 0⟩ := by
    simp [Game.job, Game.cur, Mach.st, Game.mach, Game.Start, fixGame]
  refine h.good.1 1 Nat.one_lt_two (by rw [(Game.of_job j).1]; rfl) ?_
  simp only [PRun.pφ, (Game.of_job j).1, Option.getD_some]
  refine mem_spanPts (X := insert (Lc.cube (at' (rt 0) (τ 0) 0)) ∅) ?_
  simp [Game.at', Game.cell, at', fixGame, fixSpec, shape]
/-! ### digests that collide -/
/-- two queries to last cells -/
def twoGame (y y' : Y) (nn : Non → Dig) (v0 : Non) : Game Y Pt (Ty 1) Dig (Dig × Y) C Non 0 3 :=
  ⟨shape 1, τ, kap, 0, nn, 2, 0, Lc.cube (at' (rt 2) (τ 0) y), at' (rt 0) (τ 0) 0, v0, fun h => .inl (Lc.cube (match h with
    | [] => at' (rt 2) (τ 0) y
    | _ => at' (rt 2) (τ 0) y')), fun _ _ h => nomatch h⟩
/-- **The clause on collisions covers types that no slot names.** With a constant digest it always fails. -/
theorem const_wins {Ix St Wit Cl N : Type} (hτ : ∀ y, τ y = τ 0) {y y' : Y} (ne : y ≠ y') (nn : Non → Dig) (v0 : Non)
    (O : IOPBlocks F Φ Y _ _ _ Ix St Wit Cl C Pt Lc.ev) (ht) (key : St → N → Dig) (which kids R) :
    ((twoGame Lc τ kap y y' nn v0).sim Lc).Pr (fun ω f =>
      ¬ ((shape 1).pcd Lc O ht τ 0 key which kids).Full ((twoGame Lc τ kap y y' nn v0).R Lc ω) R f) = 1 := by
  refine pr_one _ fun ω f h => ne ?_
  have hQ : ((twoGame Lc τ kap y y' nn v0).R Lc ω).Q 2 f =
      insert (Lc.cube (at' (rt 2) (τ 0) y')) (insert (Lc.cube (at' (rt 2) (τ 0) y)) ∅) := rfl
  have q : ∀ w, Lc.cube w ∈ ((twoGame Lc τ kap y y' nn v0).R Lc ω).Q 2 f →
      (((shape 1).pcd Lc O ht τ 0 key which kids).fin ((twoGame Lc τ kap y y' nn v0).R Lc ω) f w).isSome :=
    fun w m => Option.isSome_iff_exists.2 ⟨_, PCDBlocks.tab_some.2 ⟨⟨w, LRun.loc_of_mem (mem_spanPts m), rfl⟩, rfl⟩⟩
  exact congrArg (·.2.2.2.2) (h.distinct (at' (rt 2) (τ 0) y) (at' (rt 2) (τ 0) y') ((shape 1).hd_of_zero rfl)
    ((shape 1).hd_of_zero rfl) (q _ (by simp [hQ])) (q _ (by simp [hQ])) rfl ((hτ _).trans (hτ _).symm))
/-- the adversary is shown the nonce of each simulation -/
theorem sees_nonce {T0 Sym : Type} [PartialOrder T0] {b s : ℕ} (G : Game Y Pt T0 Dig Sym C Non b s) (ω j σ y)
    (h : G.Start σ) : ((G.mach ω).upd j σ y).h = (y, some (G.om ω j)) :: σ.h := by simp [Game.mach, h]
/-- the event of Lemma 19 can occur: the empty list passes for {s} when the point drawn is 1 - s -/
theorem name_win {K Aux O Y : Type} [Field K] (τ : Y → K) (a : Aux) (s : K) (y y' : Y) (h : τ y' = 1 - s) :
    Names.Win (O := O) τ (fun _ _ _ => {s}) 1 {(.dg 0 0 a, y), (.cc 0 (τ y), y')} :=
  ⟨0, τ y, y', 0, {s}, by simp, ⟨[], [], [], 0, 0, a, y, rfl, .nil, by simp, rfl, .nil, .nil, rfl, by simp, by simp,
    by simp⟩, by simp [Names.PP, h]⟩
end
end LowDegreeOracle.Broken
#print axioms LowDegreeOracle.Broken.aim_wins
#print axioms LowDegreeOracle.Broken.fix_wins
#print axioms LowDegreeOracle.Broken.const_wins
