import Sylvanite.Witness.Timed
import Sylvanite.Witness.OmuTerms
/-!
The timed machines for `omu` gain nothing by themselves: for an adversary within the limits of `Sharp.omu` that names no
pair, all their advantages are zero (`solves_zero`).
-/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Timed
open Cost Final Model Scheme Impl Impl.Chain Seeding _root_.Sylvanite.Comp

theorem always_of_bound {Q R α} {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {n} (h : c.Bound w n P) : Always P c := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih => exact fun r => ih r (h.2 r)
  | sample p k ih => exact fun b _ => ih b (h b)

theorem always_fst {Q Q' R R' σ α} {P : α → Prop} {c : Comp Q R α} (hc : Always P c) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    Always (fun o => P o.1) (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact hc
  | query q k ih => exact (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun o _ => ih _ (hc _) _
  | sample p k ih => exact fun b hb => ih b (hc b hb) _

theorem midPlay_false {S : Suite} {Z : Seeding S} (W : S.Codec) (β : Bridge Final.Bytes Block Z.Q Z.R) (Y c) {A : Cost.Adv S}
    (h : ∀ pk, Always (·.2 = []) (A pk)) (k M mat) : Always (· = false) (midPlay W β Y c A k M mat) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  have af : Always (· = false) (after W β Y A M mat) := by
    refine (any _).bind fun _ _ => (any _).bind fun o _ => ?_
    rcases o with _ | ⟨pk, π, E⟩; · exact rfl
    refine (any _).bind fun _ _ => (any _).bind fun _ _ => (always_fst (h _) _ _).bind fun ⟨fg, s⟩ e => ?_
    dsimp only at e ⊢
    rw [if_neg fun w => by simpa [e] using w.1]; exact rfl
  have tr : ∀ n, Always (· = false) (tries Y c (after W β Y A M mat) n) := fun n => by
    induction n with
    | zero => exact rfl
    | succ n ih =>
      refine (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun b _ => ?_
      cases b
      · exact ih
      · exact (any _).bind fun _ _ => af
  exact ((always_fst (tr _) _ _).map fun _ e => e).subst _

theorem hard_zero {P : Params} {B : Cost.Play P} (h : ∀ k M mat, Always (· = false) (B k M mat)) :
    ∑ i, mlweAdv P (Consts.cbdElt P) (Fin P.n) (redB B i) + ∑ j, mlweAdv P (Consts.cbdElt P) (Fin P.n ⊕ Fin P.m) (redUV B j) +
      prfAdv P (redPrf B) = 0 := by
  have key : ∀ k M mat, ∀ b ∈ (B.key k M mat).support, b = false := fun k M mat => (h _ _ _).eval _
  have prf : Always (· = false) (redPrf B) :=
    (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ => h _ _ _
  simp only [mlweAdv]
  rw [Finset.sum_eq_zero fun i _ => adv_eq_zero ?_ ?_, Finset.sum_eq_zero fun i _ => adv_eq_zero ?_ ?_, prfAdv,
    adv_eq_zero ?_ ?_, add_zero, add_zero]
  all_goals simp only [redB, redUV, PMF.mem_support_bind_iff]
  · rintro b ⟨_, -, e⟩; exact prf.eval _ b e
  · rintro b ⟨_, -, e⟩; exact prf.eval _ b e
  · rintro b ⟨_, -, _, -, _, -, _, -, e⟩; exact key _ _ _ b e
  · rintro b ⟨_, -, _, -, _, -, e⟩; exact key _ _ _ b e
  · rintro b ⟨_, -, _, -, _, -, _, -, e⟩; exact key _ _ _ b e
  · rintro b ⟨_, -, _, -, _, -, e⟩; exact key _ _ _ b e

/-- Within the limits of `Sharp.omu`, which admits no direct evaluation and no honest session, an adversary that ends with the
empty tag and no pair leaves every machine with advantage zero. -/
protected theorem _root_.Sylvanite.SuiteId.solves_zero (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx)
    {A : timed.Adv Srv (Srv.Ans ℕ) Forgery} {n : Count} {x t l m} (a : AtServers A { n with check := x.tests }) (z : Checks A x m)
    (w : Wide A srvNums srvStrs forged (1 - ·.wCheck) n t l) (hu : n.key < 2 ^ 60) (h1 : n.value = 0) (h2 : n.session = 0)
    (h3 : n.close = 0) (o : A.Bound (fun _ => 0) 0 (·.2 = ([], []))) (i) :
    let M := machines (N := proofs s.C.hashes s.cl s.key) s.rust.id cx (confOf s.gauss s.gaussBits)
    M.solves (M.omu i A) = 0 := by
  intro M
  obtain ⟨p⟩ := s.chainParts e
  have quick : ∀ col, Guess.Sharp s.rust.id col (bif s.tagged then Guess.quickT else Guess.quickU) := by
    cases s; exacts [Guess.sharp_P192T, Guess.sharp_V192, Guess.sharp_V192T, Guess.sharp_B192]
  obtain ⟨r, ρ, p', ok⟩ : ∃ r ρ, Parts2 (N := proofs s.C.hashes s.cl s.key) (cx := cx) (id := s.rust.id)
      (conf := confOf s.gauss s.gaussBits) (bif s.tagged then Guess.quickT else Guess.quickU) r ∧
      Ok2 prices (bif s.tagged then Guess.quickT else Guess.quickU) r ρ :=
    ⟨_, bif s.tagged then .tagged else .plain, ⟨quick, fun hA hT => s.fast e ⟨rfl, rfl, rfl⟩ hA hT⟩,
      by cases s; exacts [Fine.ok_tagged, Fine.ok_plain, Fine.ok_tagged, Fine.ok_plain]⟩
  have sh := (shape_checks w.effort a z).mono (show 2 ^ 30 ≤ 2 ^ 31 by norm_num)
  have f := ok.omu n x t l m h1 h2 h3
  have lim := limits2 (p := p) p' sh f hu w.requests i
  have sh1 : Shape2 (2 ^ 31) (some <$> A) (·.checks n x t l m) (Brief 1) := fun v Λ hv =>
    (bound_and (sh v Λ hv) (o.map (P' := fun y => ∃ a, y = some a ∧ a.2 = ([], [])) some fun a h => ⟨a, rfl, h⟩)).mono le_rfl (by
      rintro _ ⟨⟨a, rfl, b⟩, _, ⟨⟩, c⟩
      exact ⟨a, rfl, b.1, by simp [Guess.written, c, size]⟩)
  have out := fun pk => oneKey_bound2 (p := p) p' sh1 ⟨f.other, f.keys, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ hu
    (w := fun _ => 0) (b := ⟨0, 0, 0, 0, 0, 0, 0⟩)
    ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ _ => Nat.zero_le _⟩ i pk
  refine (machines_solve (M := M) ⟨rfl, rfl, rfl⟩ ((s.codeOk e).sized lim) lim.writes lim.eval lim.few).trans
    (hard_zero (midPlay_false _ _ _ _ fun pk => (always_of_bound (out pk)).map ?_))
  rintro _ ⟨_, rfl, y, -, c, -, rfl⟩
  obtain ⟨_, _ | _⟩ := y
  · rfl
  · simp [Cache.parts] at c

end Sylvanite.Witness.Timed
