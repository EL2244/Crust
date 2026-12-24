import ExactSeeds.Joined.Witness.MadeAny
/-! # Keys that are not odd sign often, and hashes under which no key is odd -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Signing
open Classical Finset Function Common
open Further (Regular spread)
open scoped BigOperators

/-- An answer of the hash whose challenge has one nonzero coefficient. -/
def light : Out := fun i => if i = 8 then 0 else 255
theorem light_ball : sampleInBall light = fun k => if k = 0 then -1 else 0 := by
  have l : (List.ofFn light).drop 8 = 0 :: List.replicate 247 255 := by decide +kernel
  have still (f : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ) (u c) (a : f u 0 = (c, 208)) (b : f (c, 208) 255 = (c, 208)) (n : ℕ) :
      (0 :: List.replicate n 255).foldl f u = (c, 208) := by
    rw [List.foldl_cons, a]
    induction n with
    | zero => rfl
    | succ n ih => rwa [List.replicate_succ, List.foldl_cons, b]
  funext k
  unfold sampleInBall
  rw [l, still _ _ (update (update (fun _ => 0) 207 0) 0 (-1)) (if_pos (by decide)) (if_neg (by simp))]
  by_cases c : k = 0
  · subst c; simp
  · have : (k : ℕ) ≠ 0 := fun e => c (Fin.ext e)
    simp [update_apply, c, this]
/-- Under the hash with this one value all challenges are calm. -/
theorem light_calm (t : Vec 6 Fq) (mu : Bytes) : Further.calm (fun _ => light) t mu = 1 := by
  rw [ExactSeeds.Witness.calm_const, if_pos]
  have one : ∑ k, |sampleInBall light k| = 1 := by
    rw [light_ball, sum_eq_single 0] <;> simp +contextual
  have := sum_le_card_nsmul univ _ (4096 : ℤ) fun k _ =>
    (abs_scale_le (sampleInBall light) (low t) 4096 (Regularity.abs_low_le t) k).trans_eq (by rw [one, one_mul])
  rw [card_univ, Fintype.card_fin] at this
  exact this.trans (by norm_num)
theorem calm_of {H : Bytes → Out} (h : ∀ x : Bytes, x.length = 48 → H x = light) (t mu) : Further.calm H t mu = 1 := by
  rw [← light_calm t mu]
  refine expect_congr rfl fun w1 _ => ?_
  have e : spread H t mu w1 = spread (fun _ => light) t mu w1 := by
    unfold spread
    rw [h _ (by rw [take, List.length_take, List.length_ofFn]; rfl)]
  rw [e]
theorem neverOdd : NeverOdd := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨A, light, fun H h Γ G S kid msg f a => ?_⟩
  rintro (n | ⟨mu, -, c⟩)
  · exact n (by rw [f, a]; exact r)
  · rw [calm_of h] at c; norm_num at c
theorem rate {H : Bytes → Out} {A : Mat} (r : Regular ((4 + 1) * 1023) A) {mu : Bytes} {s : Pair} (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (c : 3 / 4 ≤ Further.calm H (image A s) mu) {x y : ℝ} (hx : x ≤ 1 / 2 ^ 30) (hy : y ≤ 1 / 2 ^ 30) :
    0.132 ≤ Further.chance H A s mu - (0.195356 * design.delta + wide ((4 + 1) * 1023 : ℕ) A) - x - y := by
  have p := (often H A s mu h₁ h₂).2
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.132 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 1 / 2 ^ 30 + 1 / 2 ^ 30) : ℝ) ≤ 0.177 * (3 / 4) := by norm_num
  rw [Regular] at r
  linarith

section Any
variable {Γ : Profile} (P : Deployment Γ) (ok : P.Ok (q ^ 11)) {A : Mat} {C : Finset P.G.H}
  {U : SeedEngine.Sets P.G.H Γ.f} (within : C ⊆ U.1) {L : ℕ}
  (last : ∀ y z, (P.J A).X.parse y = some z → z.prog.last ≤ L)
include ok within last
theorem shapes_of (y z) (h : (P.under C U A).X.parse y = some z) : z.prog.Shape (P.under C U A).X ∧ z.prog.last ≤ L := by
  refine ⟨((((Proof.deploys _ _ _ ok).1 C U within).2.1 A).1.programs _ z h).2.2.1, ?_⟩
  obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 h
  exact last _ z' e'
theorem delivers_of (r : Regular ((4 + 1) * 1023) A) (slots : Γ.σ = design) (x : (P.J A).Session) {k l : ℕ} (X : x.Fits ∅ k)
    (read : ∀ r m, (P.J A).X.read (Prep.Design.program x.y) r (x.write r m) = some m) (sh : Setup.short x.y k ≤ 7 / 2 ^ 70)
    (lv : ∀ one, P.G.levels one ≤ l) (loss : x.loss (flat ((L + 6) * ((Γ.N + 1) * stepCalls (P.J A)) +
      (10 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1))) k (q ^ 11) < 1 / 2 ^ 119) (H : Bytes → Out) (rho : Rho) {s : Pair} (t u y)
    (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (c : ∀ mu, digest (LowerBounds.Exact.fixedHash H) (.of (rho, A) (image A s)) x.msg = pure mu →
      3 / 4 ≤ Further.calm H (image A s) mu) (lead salt) :
    0.132 ≤ Setup.Session.deliversBeside (J := P.under C U A) H C
      { Moving.moved C U x with table := t, streams := u, key := y } (rho, A) s lead salt := by
  obtain ⟨g, f, -⟩ := (Proof.deploys _ _ _ ok).1 C U within
  have Y := Moving.moved_fits C U x X read
  have keeps := beside_keeps (J := P.under C U A) H C ((rho, A), image A s)
    { Moving.moved C U x with table := t, streams := u, key := y } lead salt (L := L) (fun ν z h => shapes_of P ok within last _ z h) lv
  have rt := beside_rate Proof.signsBeside (J := P.under C U A) (x := { Moving.moved C U x with table := t, streams := u, key := y })
    (a := (rho, A)) ((4 + 1) * 1023) (f A).1 g ⟨Y.parse, Y.read, Y.unpacked, Y.honest, Y.sets, Y.attempts, Y.sizes⟩ h₁ h₂ keeps
  rw [slots] at rt
  exact (rate r h₁ h₂ (c _ rfl) (sh.trans (by norm_num))
    (((Moving.moved_loss C U x _ _ _).trans_lt loss).le.trans (by norm_num))).trans rt
end Any

variable (e : Rho → Mat) (C : Finset (Fin 9)) (U : SeedEngine.Sets (Fin 9) 4) (msg : Bytes)
/-- The session under the sets `C` and `U`. -/
def sessions (A : Mat) : (((calm e).under C U).J A).Session :=
  Moving.moved (J := (deployment true).J A) C U (session true ∅ four (empty_subset _) A msg)
theorem count (A : Mat) : (151 + 6) * (((nine true).N + 1) * stepCalls ((deployment true).J A)) +
    (10 + (session true ∅ four (empty_subset _) A msg).y.r.attempts.length * (4 + 7)) * ((nine true).N + 1) ≤ 2 ^ 23 := by
  have e₁ : stepCalls ((deployment true).J A) = 2 + 9 * 406 :=
    (by decide : 2 + Fintype.card (Fin 9) * SeedEngine.parts 28 = 2 + 9 * 406)
  have e₂ : (session true ∅ four (empty_subset _) A msg).y.r.attempts.length = 32 := rfl
  have e₃ : (nine true).N = 9 := rfl
  rw [e₁, e₂, e₃]
  norm_num
variable {C U} (within : C ⊆ U.1)
include within
theorem shapes (A : Mat) (x z) (h : ((deployment true).under C U A).X.parse x = some z) :
    z.prog.Shape ((deployment true).under C U A).X ∧ z.prog.last ≤ 151 :=
  shapes_of (deployment true) (deployed_met true).1 within (batch_rounds true ∅ four (empty_subset _) A) x z h
/-- **A short key that is not odd signs often,** on all known streams and points. -/
theorem delivers (H : Bytes → Out) (rid rho) {s : Pair} (t u k) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Suite.Odd (S := (calm e).under C U) H (rid, rho, image (e rho) s) msg) (lead salt) :
    0.132 ≤ Setup.Session.deliversBeside H C
      { sessions e C U msg (e rho) with table := t, streams := u, key := k } (rho, e rho) s lead salt :=
  delivers_of (deployment true) (deployed_met true).1 within (batch_rounds true ∅ four (empty_subset _) _) (not_not.1 (not_or.1 even).1) rfl
    (session true ∅ four (empty_subset _) (e rho) msg) (session_fits true four (e rho) msg)
    (fun r m => read_write (key ∅ four (empty_subset _) (e rho)) _ r m) (short_le true ∅ four (empty_subset _) (e rho) msg)
    (levels_le true ∅ four (empty_subset _)) (loss_lt true ∅ four (empty_subset _) (e rho) msg
      (capped_flat ((count msg _).trans (by norm_num)))) H rho t u k h₁ h₂
    (fun mu d => not_lt.1 fun l => (not_or.1 even).2 ⟨mu, d, l⟩) lead salt
end ExactSeeds.Joined.Witness.Signing
