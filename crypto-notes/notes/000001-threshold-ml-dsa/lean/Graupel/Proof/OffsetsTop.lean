import Graupel.Proof.OffsetsOnce
open Common.Hop
noncomputable section
namespace Graupel.Proof.Offsets
open Classical Finset Function Common
variable {K M N I Q Z Z' W α σ : Type} [CommRing K] [AddCommGroup M] [Module K M] [Fintype M] [AddCommGroup N] [Module K N]
  [Fintype N] {n : ℕ} {R : Q → Type}

theorem fixed_sample {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem once_play (ν μ : PMF W) (p : PMF α) (f : α → I × σ) {h : (q : Q) → σ → Both Z Z' W (R q × σ)} {Inv : σ → Set Z' → Prop}
    (first : ∀ a, Inv (f a).2 ∅) (step : ∀ q s S, Inv s S → Once (h q s) S fun r S' => Inv r.2 S') (A : I → Prog Q R Bool) :
    lazy (Sum.elim (fun _ => ν) fun _ => μ) (play (f <$> sample p) h (fun a _ => pure a) A) (fun _ => none) =
      lazy (fun _ => ν) (play (f <$> sample p) (fun q s => (h q s).via (freshly μ)) (fun a _ => pure a) A) fun _ => none := by
  have one : Once (play (f <$> sample p) h (fun a _ => pure a) A) ∅ fun _ _ => True :=
    fun a => (Once.serve step (A (f a).1) (first a)).bind fun _ _ _ => trivial
  rw [one.law ν μ fun _ _ => rfl, via_play]; rfl
theorem play_congr [Countable W] (ν : Z → PMF W) (f : Prog Z (fun _ => W) (I × σ)) {h h' : (q : Q) → σ → Prog Z (fun _ => W) (R q × σ)}
    (e : ∀ g q s, fixed g (h q s) = fixed g (h' q s)) (A : I → Prog Q R Bool) :
    lazy ν (play f h (fun a _ => pure a) A) (fun _ => none) true =
      lazy ν (play f h' (fun a _ => pure a) A) (fun _ => none) true :=
  lazy_congr ν fun g => by simp only [fixed_play, e]
theorem via_back (μ : PMF W) (p : Prog Z (fun _ => W) α) :
    (p.via fun z => (call (.inl z) : Both Z Z' W _)).via (freshly μ) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem fixed_left (g : Z ⊕ Z' → W) (p : Prog Z (fun _ => W) α) :
    fixed g (p.via fun z => (call (.inl z) : Both Z Z' W _)) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _

namespace Setting
variable {G : Setting K N n} (x : M)
omit [Fintype M] [Fintype N] in
theorem Fits.shared_add (h : G.Fits) (φ : Rid n → N) (a : Fin (G.t 0 - 1) → M) :
    G.shared x (a + fun k => (G.away 0).coeff (k.val + 1) • x) = ((G.shared 0 a).1, G.lift x φ (G.shared 0 a).2) := by
  simp only [shared, lift, Pi.add_apply, h.share_add]
  congr 2
  · funext i; split
    · rename_i c; rw [h.ell_corrupt c, zero_smul, add_zero]
    · rfl
  · funext r name i; split
    · rename_i c; rw [c.1]; rfl
    · rfl
omit [Fintype N] in
theorem Fits.verdict_eq (h : G.Fits) (φ : Rid n → N) (g : Cell n → M × N) (A : (Fin n → M) → Prog (Call K M N n) Call.Reply Bool) :
    verdict ((unif _).map (G.shared x)) (G.realAt x φ g) A =
      verdict ((unif _).map fun a => ((G.shared 0 a).1, fun _ => none, (G.shared 0 a).2)) (G.jointAt x φ g) A := by
  simp only [verdict, PMF.bind_map]
  rw [← Reprogram.unif_equiv (Equiv.addRight fun k : Fin (G.t 0 - 1) => (G.away 0).coeff (k.val + 1) • x)]
  refine congrArg _ (funext fun a => ?_)
  simp only [comp, Equiv.coe_addRight, h.shared_add x φ]
  exact lawWith_follow (fun t => G.lift x φ t.2) (G.Sound x φ) (h.step x φ g) joint_sound _
    (t := (fun _ => none, (G.shared 0 a).2)) ⟨fun _ _ _ e => (by cases e), fun _ => rfl⟩
theorem Fits.same (h : G.Fits) (A : (Fin n → M) → Prog (Call K M N n) Call.Reply Bool) :
    (G.real .nothing x).chance A = G.simulated .nothing x A := by
  let μ : PMF (M × N) := G.flood.map (0, ·)
  let low := G.answer (M := M) (m := Prog (Cell n) fun _ => M × N) .nothing call
    fun ρ j => sample (if G.Head ρ.task j then .pure 0 else G.flood)
  rw [simulated, real, bare, game, game, chance_on, chance_on, funext (G.outer_run x _ A), play_nest, nest_adds]
  refine congrArg ENNReal.toReal ?_
  rw [play_congr _ _ (h' := fun q s => (G.celled q s).via (freshly μ)) fun g q s => ?_,
    ← once_play _ μ _ _ (Inv := G.Spent) (fun _ => ⟨fun _ _ => rfl, fun _ c => c.elim⟩) once_celled,
    shear (π := Cell.rid) (δ := fun z v => G.shift x z v.2) μ
      (p' := play ((fun a => ((G.shared 0 a).1, fun _ => none, (G.shared 0 a).2)) <$> sample (unif _))
        (G.joint x (fun ρ w => (w.at x + ·.2) <$> call (.inr ρ)) fun q s => (low q s).via fun z => call (.inl z))
        (fun a _ => pure a) A) fun g => ?_,
    once_play _ μ _ _ (Inv := fun t S => ∀ ρ ∈ S, t.1 ρ ≠ none) (fun _ _ c => c.elim) (once_joint low)]
  · refine play_congr _ _ (fun g q t => ?_) A
    rw [G.joint_keeps x (keeps_via _), G.joint_keeps x (keeps_fixed g), G.joint_keeps x (keeps_fixed g)]
    simp only [via_back]
    congr 1; funext ρ w
    rw [via_map, fixed_map, fixed_sample]
    exact (congrArg (PMF.map _) (fixed_sample g μ)).trans (PMF.map_comp ..)
  · rw [fixed_play, fixed_play, fixed_map, fixed_map, fixed_sample, fixed_sample]
    refine Eq.trans (congrArg (verdict _ · A true) ?_) ((congrArg (· true)
      (h.verdict_eq x (fun ρ => (g (.inr ρ)).2) (fun z => g (.inl z)) A)).trans (congrArg (verdict _ · A true) ?_))
    · funext q s
      rw [(keeps_fixed _).answer]
      congr 1; funext ρ j; split
      · exact (fixed_map ..).trans (PMF.pure_map ..)
      · exact fixed_sample ..
    · funext q t
      rw [G.joint_keeps x (keeps_fixed g), jointAt]
      congr 1
      funext q s; rw [fixed_left, (keeps_fixed _).answer]; simp only [fixed_sample]; rfl
  · rw [(keeps_via _).answer, (keeps_fixed g).answer, (keeps_fixed g).answer]
    congr 1; funext ρ j; split
    · rw [via_map, fixed_map, fixed_sample]
      exact ((congrArg (PMF.map Prod.snd) (fixed_sample g μ)).trans ((PMF.map_comp ..).trans (PMF.map_id _))).symm
    · rfl
end Setting

theorem sameChance : SameChance := fun _ _ _ _ _ _ _ _ _ _ _ _ h x A => h.same x A
end Graupel.Proof.Offsets
