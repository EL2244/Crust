import WordProgramProof.SliceFamilies
/-! knowC: knowA for families at two places mod 4. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher HashProofs.CompressedOracleModel
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} (hJ : π.J + 1 ≤ 2 ^ 16) {ι α : Type} {C : ι → Finset Rows.D} {h : ι → ℕ} (M : ∀ i, KFm (π.alt (C i) (h i))) (q : ∀ i, (M i).X → IOP St (Cell0 π) (List K) α) (Ψ : ∀ i, (M i).X → List (Tab (List K)) → α → Prop) (ε : ℝ)
def BC (c : ι → Prop) (B : Log St (Cell π)) (e : St × Cell π) : Prop := ∃ i, c i ∧ (M i).fmt.Bad ε (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) B e
variable {M q Ψ ε}
theorem BC.wf {c B e} (b : BC M q Ψ ε c B e) : Wf π e.1 := have ⟨i, _, _, _, _, c, _⟩ := b; ((M i).chain_w c).1
theorem knowC (ne : ∀ i j f g, (M i).cid f = (M j).cid g → i = j) (h0 : ℕ) (hm : ∀ i, h i % ns π = π.hd % ns π ∨ h i % ns π = h0 % ns π) (t : ∀ i f, (q i f).Safe ε (Ψ i f) []) (k : π.kf = false) (J : π.J = 63) {x} (u : x ≤ 12) (e : ε = 1 / 2 ^ (128 + x)) :
    (∀ D0 (Q : ℕ), ∀ ω ∈ (ideal π hJ).con D0, (∀ e ∈ D0, ¬ Wf π e.1) → (ideal π hJ).Rare (fun D => ¬ ∀ i, (M i).Know (q i) (Ψ i) D) D0 Q (ρ ^ 2 * (Q * ε + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256))) ∧
    ∀ T, QK π T (fun D => ¬ ∀ i, (M i).Know (q i) (Ψ i) D) ε := by
  have e0 : 0 ≤ ε := by rw [e]; positivity
  let c := fun i => h i % ns π = π.hd % ns π
  have d : ∀ B x, (#{y | N2 π π.C0 h0 (BC M q Ψ ε c) (BC M q Ψ ε (¬ c ·)) B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π) := fun B x => Fmt.card_of_ex e0 fun _ ⟨n, b⟩ => by
    have one : ∀ {i j y y'} {R R' : Log St (Cell π)}, (M i).fmt.Bad ε (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) R (x, y) →
        (M j).fmt.Bad ε (fun f => up (π := π.alt (C j) (h j)) (q j f)) (Ψ j) R' (x, y') → (∀ e, R e → B e) → (∀ e, R' e → B e) → j = i := fun ⟨_, f, _, ⟨_, v, _⟩, _⟩ ⟨_, g, _, ⟨_, w, _⟩, _⟩ r r' => ne _ _ g f (Tx.uniq n ((Tx.alt (π := π) w).mono r') ((Tx.alt (π := π) v).mono r)).1
    obtain ⟨i, a, b⟩ | ⟨i, a, b⟩ := b
    · exact le_trans (Fmt.card_mono fun y m => m.2.elim (fun ⟨_, _, z⟩ => one b z (fun _ r => r.mem) (fun _ r => r.mem) ▸ z) fun ⟨_, s, z⟩ => (s (one b z (fun _ r => r.mem) (fun _ r => r.mem) ▸ a)).elim)
        (by convert (M i).fmt.bad_density (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) e0 ((sig π).Reach B ((sig π).W x)) x)
    · exact le_trans (Fmt.card_mono fun y m => m.2.elim (fun ⟨_, s, z⟩ => (a (one b z (fun _ r => r.mem) (fun _ r => r.mem) ▸ s)).elim) fun ⟨_, _, z⟩ => one b z (fun _ r => r.mem) (fun _ r => r.mem) ▸ z)
        (by convert (M i).fmt.bad_density (fun f => up (π := π.alt (C i) (h i)) (q i f)) (Ψ i) e0 ((sig (π.alt π.C0 h0)).Reach B ((sig (π.alt π.C0 h0)).W x)) x)
  have z : ∀ D : Finset (St × Cell π), Law π (· ∈ D) → ¬ R2 π π.C0 h0 (BC M q Ψ ε c) (BC M q Ψ ε (¬ c ·)) D → ∀ i, (M i).Know (q i) (Ψ i) D := fun D l n i f a e => (e.acc (π := π.alt (C i) (h i)) hJ l).imp fun _ k => ⟨k, by
    by_cases s : c i
    · exact (M i).fmt.readout (ver := fun f => up (π := π.alt (C i) (h i)) (q i f)) (Bad' := BC (π := π) M q Ψ ε c) (fun _ _ b => ⟨i, s, b⟩) (fun x => n (.inl ((congrArg (Sig.Rb · _ _) (sig_mod s)).mp x))) (up_safe (π := π.alt (C i) (h i)) (t i f)) k
    · exact (M i).fmt.readout (ver := fun f => up (π := π.alt (C i) (h i)) (q i f)) (Bad' := BC (π := π) M q Ψ ε (¬ c ·)) (fun _ _ b => ⟨i, s, b⟩)
        (fun x => n (.inr ((congrArg (Sig.Rb · _ _) (sig_mod (π := π.alt π.C0 h0) (C' := C i) ((hm i).resolve_left s))).mp x))) (up_safe (π := π.alt (C i) (h i)) (t i f)) k⟩
  refine ⟨fun D0 Q ω0 g o => ?_, fun T => ?_⟩
  · have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
    exact Ideal.cap rho1 (by positivity) fun q0 => Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c (z _ (law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m))) n)).trans
      (fineCount π hJ k (e ▸ SliceQuantum.epsX (by omega)) d (fun _ _ => BC.wf) (fun _ _ => BC.wf) (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m b.wf) (·.elim nc fun ⟨e, m, b⟩ => o e m (BC.wf b))) q0 A a)
  have E := evtAlt π π.C0 h0 (BC M q Ψ ε c) (BC M q Ψ ε (¬ c ·))
  have w : ∀ {z}, SqK π z → ¬ Wf π z := fun k w => by have := w.1.2; rw [k] at this; omega
  refine qb_cap (room (n := 0) u e.ge (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 10) E (wt _) (by positivity) (by positivity) (by norm_num) e0 ksq_shape d (fun _ _ _ _ => rfl) (cardK _) (room (d := 10) u e.ge (by rw [J]; omega)).1 (SqK π))
  rw [Nat.cast_zero, zero_add, mul_one_div (_ * _), Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => z _ (law_k fitEmpty) (mt (rec_strip fitEmpty E (fun _ _ _ k f m => (mem_union.1 m).elim (L1_none π (w k) f) (L1_none (π.alt π.C0 h0) (w k) f)) fun _ _ b k => b.2.elim (w k ·.wf) (w k ·.wf)) b)
  unfold dbF; simpa [db, R2] using ⟨Sig.not_rb_empty, Sig.not_rb_empty⟩
#print axioms knowC
end TowerProofs.FamilyFormats
