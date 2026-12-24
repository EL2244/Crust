import MoulinMajority.Proof.KemSeedLate
open Common Common.Hop
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common
open Common (Layer Game Nothing Gains Sends onBelow)
variable {G : Setup} (k : Kit G) (b : ℕ)

theorem pbind_assoc' {Q : Type} {R : Q → Type} {β γ δ : Type} (p : Prog Q R β) (f : β → Prog Q R γ) (g : γ → Prog Q R δ) :
    Prog.bind (Prog.bind p f) g = Prog.bind p fun a => Prog.bind (f a) g := pbind_assoc p f g

theorem early_eq (C : Linking.Caller G) : (Keyed.early (may b) fun _ : Rest => unif Stream).chance ((layer k b).run C) =
    Game.chance ((safe k true).comp (kemGame k)) C := early_eq' k b C
theorem late_eq (C : Linking.Caller G) {N : ℕ} (hN : Sends Linking.Sec.isOra C N) (hb : 2 * N ≤ b) :
    (Keyed.late (may b) fun _ : Rest => unif Stream).chance ((layer k b).run C) =
      Game.chance ((safeB k).comp (kemGame k)) C := late_eq' k b C hN hb
theorem blank_eq (C : Linking.Caller G) :
    Game.chance ((safeB k).comp (kemGame k)) C = Game.chance ((safe k false).comp (kemGame k)) C := blank_eq' k C
theorem layer_profile : (layer k b).Profile Linking.Sec.isOra isAsk fun j => max j 1 := by
  intro x s hx
  cases x
  all_goals simp [Linking.Sec.isOra] at hx
  rename_i f
  refine ⟨funCall b f, ?_, fun j => ?_⟩
  · obtain ⟨s1, s2⟩ := s
    show (fun p => (p.1.1, p.1.2, p.2)) <$> (SafeS.answer k s1 (.ask f)).serve (inner k b) s2 = _
    simp only [SafeS.answer, lift, Safe.answer, Prog.via]
    change Prog.bind (Prog.bind (Prog.bind (funCall b f) fun a => .ret (a, s2)) fun r => .ret ((r.1, s1), r.2))
      (fun p => .ret (p.1.1, p.1.2, p.2)) = Prog.bind (funCall b f) fun a => .ret (a, s1, s2)
    rw [pbind_assoc', pbind_assoc']
    rfl
  · exact weigh_funCall b f j
theorem layer_steps : (layer k b).Steps Linking.Sec.isOra (onBelow isAsk) (fun _ => True) 8 :=
  ⟨fun _ => fun _ _ => trivial, fun x _ _ _ => Law.calls_iff.1 (Law.calls_map.2 (calls_serve k b _ _ _ (answer_calls k _ x))),
    fun _ _ _ => True.intro⟩
theorem near_mono {l r x x' e e' : ℝ} (h : Near l r x e) (hx : x ≤ x') (he : e ≤ e') : Near l r x' e' :=
  h.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) hx)
end MoulinMajority.KemSeed

namespace MoulinMajority.Linking
theorem seeded : Seeded := by
  intro G k C v N n b hv hN hn hb
  have : Nonempty (KemSeed.layer k b).σ := ⟨({ pk := fun _ => [] }, (fun _ => 0, []), 0)⟩
  have near := KemSeed.keys_atop (may := KemSeed.may b) (ν := fun _ => unif Stream) (b := b) (hb := fun x => by simp)
    (L := KemSeed.layer k b) (pro := KemSeed.layer_profile k b) (st := KemSeed.layer_steps k b) (hv := hv) (hM := hN)
    (w := 8) (n := n) (hn := le_trans (by omega : 8 * (N + 2) ≤ 2 ^ 7 * (N + 2)) hn)
  rw [KemSeed.early_eq, KemSeed.late_eq k b C hN (by omega), KemSeed.blank_eq] at near
  have cN : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num,
      ← pow_mul]
  have cH : (Fintype.card (Fin b) : ℝ) = b := by simp
  rw [cN, cH] at near
  refine KemSeed.near_mono near (le_max_right _ _) ?_
  have : (2 : ℝ) * 2 ^ 512 = 2 ^ 513 := (pow_succ' (2 : ℝ) 512).symm
  rw [this]
  exact add_le_add (le_max_right _ _) le_rfl
end MoulinMajority.Linking
