import FreeLane.ValueLaneJoin
import TowerBytes.QuantumFunctionSteps
/-! The first two steps of OneFin at the batch's own margin, without the cap on Q, in both classical worlds and against quantum callers. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.SliceQuantum
open HashProofs.CompressedOracleModel Rows TowerField
theorem TL.cc1 {t : TL} (n : t.n = 0) : #t.π.C0 ≤ 2 ^ 40 := (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by rw [card_univ, Fintype.card_fin, card_range]; omega))
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
open GSeal GSeal.ImagePinning AllImagesLog in
theorem Fam2.stepGB (F : Fam2) (T) : QGB T (¬ F.Know ·) (1 / 2 ^ 132) := by
  refine QGB.imp (P := (¬ F.M.Know F.p _ ·)) (FM.knowB (M := F.M) (p := F.p) (Φ := fun x T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) T) fun D => mt fun k i R c u r => ?_
  · by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) ((F.ok x.1 x.2.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
  cases r with | ask m r =>
  obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := (F.ok i x.i).run ρ ((F.t i).Nq.stm x)
  obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
  obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
namespace TL
open TowerProofs.BlakeCipher hiding words
open ReferenceVerifier SlotProgramsModel Leaf WeightExact ModelParams Bt Nt
open Rgs (dK0)
/-- StepH for the event R at margin m: the cipher asked both ways, a random function on the slice, quantum callers of it -/
def StepH (t : TL) (h : t.n < 2 ^ 16) (m : ℕ) (R : t.toBt.Lg → Prop) : Prop := (∀ D0 (Q : ℕ), (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) →
  (ideal t.π (hJ1 h)).Rare (¬ R ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + m) + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256)) ∧
    (idealG t.π).Rare (¬ R ·) D0 Q (1 ^ 2 * (Q * (1 / 2 ^ (128 + m) + 1 / 2 ^ 215) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256))) ∧ ∀ T, t.QHB T (¬ R ·) (1 / 2 ^ (128 + m))
theorem StepH.imp {t h m R R'} (k : StepH t h m R) (i : ∀ D, R D → R' D) : StepH t h m R' := ⟨fun _ Q a b => (k.1 _ Q a b).imp (·.imp fun D => mt (i D)) (·.imp fun D => mt (i D)), fun T => (k.2 T).imp fun D => mt (i D)⟩
variable {t : TL} {x : Fin (t.n + 1)} {r : Rf (t.vk x)} {vid th ptr V}
theorem stepH2 (g : agree t.VT vid th ptr V (t.ns x) 1024 0 (t.body x) r.ref = true) (sp : shp (t.ns x) r.ref = true) (n : t.n = 0) (tb : ∀ x l r, t.tbl x l = .inr r → l = 1) (un : t.Un (t.vk x) (t.la x) (t.em x))
    (ns : (t.vk x).f.ns = (t.vk x).ni * 2 ^ ((t.vk x).f.gg + 4)) {m} (l : m ≤ (t.vk x).f.X) (u : m ≤ 12) : StepH t (by omega) m r.Know := by
  let Φ := fun (_ : Fin (t.n + 1)) T (o : List TowerField.K × r.β) => t.Rows (t.vk x) (t.la x) (words dK0 (t.vk x).f o.1) (t.lz (t.vk x) (t.la x) (t.em x) (r.ex T o))
  have s : ∀ y, r.p.Safe (1 / 2 ^ (128 + m)) (Φ y) [] := fun _ => IOP.Safe.mono (epsX (Nat.add_le_add_left l _)) (fun T a _ => un.rows ns) r.safe
  have z : ∀ D : t.toBt.Lg, (∀ e ∈ D, ∀ e' ∈ D, e.1 = e'.1 → e = e') → t.NN.Know (fun _ => r.p) Φ D → r.Know D := fun D fn k S a => by
    obtain ⟨o, e, rfl⟩ := pass1 g sp (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by cases fn e m e' m' (u.trans u'.symm); exact v.symm.trans v')) a
    obtain ⟨tr, a, f⟩ := k x o e
    exact ⟨_, ⟨tr, o, a, rfl⟩, f⟩
  have c0 := cc1 n
  refine ⟨fun D0 Q o c => ?_, fun T => ?_⟩
  · have h0 : ¬ t.NN.RF (fun _ => r.p) Φ (1 / 2 ^ (128 + m)) D0 := fun r => r.elim c fun ⟨e, m, b⟩ => b.elim (fun ⟨_, _, _, ⟨_, x, _⟩, _⟩ => (o e m).1 (isG (by rw [x.abs]; rfl))) (o e m).2
    have T := nf_tagged t.fd t.inj id Function.injective_id t.ro t.tbl tb
    refine ⟨Ideal.cap rho1 (by positivity) fun q0 => Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (NF.rfC0 T (epsX (by omega)) c0 _ h0 q0 A a),
      Ideal.cap le_rfl (by positivity) fun q0 => Ideal.rare _ (fun _ => id) fun A a => (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (NF.fine T (twoG t.π) rfl rfl le_rfl (by positivity) c0 (fun q => .inl ⟨_, fun _ => rfl⟩) h0 q0 A a)⟩
    · have w := Ideal.log_gr _ ω A D0 ((Ideal.mem_con _).1 m)
      exact z _ (fun e m e' m' u => Prod.ext u (by rw [← w e m, ← w e' m', u])) (NF.knowF s (law _ _ w) n)
    · have w := Ideal.log_gr (idealG t.π) ω A D0 ((Ideal.mem_con _).1 m)
      exact z _ (fun e m e' m' u => Prod.ext u (by rw [← w e m, ← w e' m', u])) (NF.knowF s (lawG _ w) n)
  have j : t.π.J + 1 = 2 ^ 22 := show t.n * 2 ^ 22 + (2 ^ 22 - 1) + 1 = _ by rw [n]; rfl
  have e : (1 / 2 ^ (128 + m) : ℝ) ≤ 1 / 2 ^ (128 + m) + 1 / 2 ^ 215 := le_add_of_nonneg_right (by positivity)
  refine qb_cap (room (n := 0) u e (by rw [zero_mul]; exact Nat.zero_le _)).2 (by positivity) (by positivity) fun q => le_trans (pr_mono fun F => mt fun k => ?_)
    (mostE (T := T) (δ := 1 / 2 ^ 6) (Nw := fun B n => t.NN.Bad1 (fun _ => r.p) Φ (1 / 2 ^ (128 + m)) ((sig t.π).Reach B ((sig t.π).W n.1)) n) (Evt.rb (BlakeCipher.wt t.π) _) (BlakeCipher.wt t.π) (by positivity) (by positivity) (by norm_num) (by positivity) sq_shape
      (fun B x => NF.bad1_dens (by positivity) c0 ((sig t.π).Reach B ((sig t.π).W x)) x) (fun _ _ _ _ => rfl) (cardH _) (room u e (by rw [j]; omega)).1 (SqB t.π))
  rw [mul_one_div, Nat.cast_ofNat, Nat.cast_ofNat] at k
  refine (qb ?_ (by positivity) (by positivity) k).imp fun D => not_imp_comm.1 fun b => ?_
  · unfold dbF; simpa [db] using Sig.not_rb_empty
  replace b := mt (rec_strip fitEmpty (Evt.rb (BlakeCipher.wt t.π) _) (fun _ _ _ k => L1_none t.π (by rw [k]; rfl)) fun _ _ b k => NF.bad1_cl _ _ b (by rw [k]; rfl)) b
  exact z _ (fun ⟨_, _⟩ m ⟨_, _⟩ m' u => by cases u; cases rec_fun m m'; rfl) (NF.know s (law_b fitEmpty) b)
end TL
end TowerProofs.SliceQuantum
namespace TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
open SliceQuantum TL Im
variable {σ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
theorem stepGGraded (T) : QGB T (¬ DownG adv ·) (1 / 2 ^ 132) := (Fam2.stepGB _ T).imp fun _ => mt downG
attribute [local irreducible] opn gs tLanes pinF okA StepH Im.lf FOneLane.Im.fdBatch Im.em fdR sec r32 in
theorem stepHGraded (i : (fam1 adv).ι) (r : Rf ((tH i).vk 0)) {g} (o : okA (opn i.1) (adv i.1).1 (adv i.1).2 g = true) (e : g ((tH i).vk 0) = r.ref) : StepH (tH i) n0 (mH (opn i.1)) (DownH r) :=
  (stepH2 (e ▸ (okA_el o).2.1) (e ▸ (okA_el o).2.2) rfl tb1' i.2.2.un.1 i.2.2.un.2.2 (min_le_left ..) (min_le_right ..)).imp fun _ => downH i.2.2
#print axioms stepGGraded
#print axioms stepHGraded
end TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin
