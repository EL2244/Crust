import LedgerRules.ChildRelationWeights
/-! The converse of holds: the bits of a table of words that meets Tab.Holds meet the rows of the history proof. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open TowerProofs TowerProofs.KeccakLincheck TowerProofs.OracleLayers TowerProofs.IndexMaps
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {X Y : F}
/-- bit i of line n -/
noncomputable def bitsOf (L : Tab) (n i : ℕ) : F := bK (tb (L.T n (i / 64)) (i % 64))
theorem bitsOf_bit (L : Tab) (n i) : Bit (bitsOf (F := F) L n i) := by unfold bitsOf; cases tb _ _ <;> simp [bK, Bit]
/-- the values that Adds asks for are those of vU -/
theorem adds_vU {T} (h : Adds T) : ∀ e ∈ adds, AddRow (vU T e.1) (vU T e.2.1) (vU T e.2.2) := by
  obtain ⟨v, v0, v1, v2, v3⟩ := h
  have n0 : ∀ h < 228, (nd (353 + h)).1 = 353 + h ∧ (nd (353 + h)).2.1 < 353 + h ∧ (nd (353 + h)).2.2.1 < 353 + h ∧ (nd (353 + h)).2.2.2 ∈ [7, 8, 12, 16] := by decide +kernel
  have ln : nodes.length = 228 := by decide +kernel
  have n : ∀ h < 581, 352 < h → nd h ∈ nodes ∧ (nd h).1 = h ∧ (nd h).2.1 < h ∧ (nd h).2.2.1 < h ∧ (nd h).2.2.2 ∈ [7, 8, 12, 16] := fun h a b =>
    ⟨by rw [nd, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, by have := n0 (h - 353) (by omega); rwa [show 353 + (h - 353) = h by omega] at this⟩
  have e : ∀ h < 581, vU T h = v h := fun h => by
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro l; rw [vU, nv]
      by_cases c : 352 < h
      · obtain ⟨a, b, d, f, g⟩ := n h l c
        rw [dif_pos ⟨c, d, f, g⟩, ← vU, ih _ d (by omega), ih _ f (by omega), ← v2 _ a, b]
      · rw [dif_neg fun z => c z.1]
        cases h with
        | zero => exact v0.symm
        | succ h => rw [if_neg (by omega)]; exact (v1 h (by omega)).symm
  have b : ∀ x ∈ adds, x.1 < 581 ∧ x.2.1 < 581 ∧ x.2.2 < 581 := by decide +kernel
  exact fun x m => by rw [e _ (b x m).1, e _ (b x m).2.1, e _ (b x m).2.2]; exact v3 x m
attribute [local irreducible] ip
theorem rows_of_holds (g : Gen X Y) {r j pk cd x} {T : ℕ → ℕ → U} (hb : ∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1)
    (h : Tab.Holds ⟨2 ^ (r + j), T, port x, pk, QuadByteHash.p12⟩) : (hcChild X Y r j pk cd).Rows x (bitsOf ⟨2 ^ (r + j), T, port x, pk, QuadByteHash.p12⟩) := by
  set L : Tab := ⟨2 ^ (r + j), T, port x, pk, QuadByteHash.p12⟩
  set w : ℕ → ℕ → F := bitsOf L
  have H : ∀ n, Hold (w n) (L.T n) := fun n a z l => by show bK _ = _; rw [(dm l a).1, (dm l a).2]
  have wd : ∀ q < 128, ∀ n < 2 ^ (r + j), ∀ k < 3, ((hcChild X Y r j pk cd).tb x w).err (r + j) (rzl X 6) ((hcChild X Y r j pk cd).be x) k n q =
      ∑ c ∈ range 3, Y ^ c * io X ((if L.sum n (pk8 0 q 0) = 1 then L.sum n (pk8 1 q (3 * k + c)) ^^^ (if q / 16 ≤ 4 then lim (L.out n (q % 16)) (3 * k + c) else 0) else 0) ^^^ L.sum n (pk8 2 q (3 * k + c))) +
      (∑ m ∈ range (2 ^ (r + j)), ev (w m) (s3 X Y 2 2 k q) + if k = 0 ∧ q = 47 then ∑ j ∈ range 8, X ^ j * io X (port x (11 + 6 * j)) else 0) := fun q l n u k v => by
    have N : Hold (if n + 1 < 2 ^ (r + j) then w (n + 1) else 0) (L.nx n) := fun a z l => by
      rw [Tab.nx]; show _ = bK (tb (if n + 1 < 2 ^ (r + j) then _ else _) z); split; exacts [H _ a z l, by simp [tb_zero, bK]]
    have s := fun t ka => sum_ok g (H n) N (pk8 t q ka) fun e m => have := facts _ (pk8_mem m).2; ⟨this.1, this.2.1⟩
    have a0 := fun e (m : e ∈ pk8 0 q 0) => a_bits _ (pk8_mem m).2 (by omega)
    obtain ⟨β, a⟩ := a_bit L n _ fun e m => ⟨(a0 e m).2.1, (a0 e m).2.2.2⟩
    have a1 := s 0 0
    rw [a, io_bU, sv0 (s := 1) fun e m => by rw [(a0 e m).2.2.1]; omega, sum_z g _ fun e m => by rw [(a0 e m).2.2.1]; omega, map_zero, add_zero, add_zero] at a1
    have o : dt ((hcChild X Y r j pk cd).ou k) ((hcChild X Y r j pk cd).st (w n) (q % 16) 12) = ∑ c ∈ range 3, Y ^ c * io X (lim (L.out n (q % 16)) (3 * k + c)) := by
      rw [dt, sum_product, sum_congr rfl (g := fun a => if a < 4 ∧ a / 3 = k then Y ^ (a % 3) * io X (lim (L.out n (q % 16)) a) else 0) fun a _ => by
        simp only [Rl.ou]; split; swap; simp
        rw [io, mul_sum]; exact sum_congr rfl fun z m => by rw [p12_ok (L := L) rfl (H n) _ ⟨rfl, rfl⟩ _ a (And.left ‹_›) z (mem_range.mp m), mul_assoc]; rfl]
      interval_cases k <;> simp [sum_range_succ, lim, io_0]
    have e : mle (rzl X 6) (fun _ => ev (w n) (sv X 0 (pk8 0 q 0)) * (ev (w n) (s3 X Y 0 1 k q) + ∑ c ∈ range 3, Y ^ c * io X (Tab.sum ⟨0, fun _ _ => 0, L.X, L.pk, QuadByteHash.p12⟩ 0 (pk8 1 q (3 * k + c))) +
        (if q / 16 ≤ 4 then 1 else 0) * dt ((hcChild X Y r j pk cd).ou k) ((hcChild X Y r j pk cd).st (w n) (q % 16) 12)) + ev (w n) (s3 X Y 0 2 k q) + ev (if n + 1 < 2 ^ (r + j) then w (n + 1) else 0) (s3 X Y 1 2 k q) +
        ∑ m ∈ range (2 ^ (r + j)), ev (w m) (s3 X Y 2 2 k q)) + (if k = 0 ∧ q = 47 then ∑ j ∈ range 8, X ^ j * io X (port x (11 + 6 * j)) else 0) =
        ((hcChild X Y r j pk cd).tb x w).err (r + j) (rzl X 6) ((hcChild X Y r j pk cd).be x) k n q := by
      refine congrArg (· + _) (congrArg _ (funext fun z => ?_))
      simp only [Rl.tb, show ∀ a b, (hcChild X Y r j pk cd).C a b z q = s3 X Y a 2 b q from fun _ _ => if_pos l, show (hcChild X Y r j pk cd).A z q = _ from if_pos l, show (hcChild X Y r j pk cd).B k z q = _ from if_pos l, show (hcChild X Y r j pk cd).P x k q = _ from if_pos l]
      refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
      show _ = if n + 1 < 2 ^ (r + j) then _ else _; split; rfl; simp [ev_ap, ip]
    rw [← e, Rl.mc, o, ← a1, ← add_assoc]; symm; congr 2
    simp only [s3, map_sum, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib, a, bU_one]
    refine sum_congr rfl fun c _ => ?_
    rw [io_xor, io_ite, io_xor, s 1, s 2, sv0 (s := 1) (l := pk8 1 _ _) fun e m => (facts _ (pk8_mem m).2).2.2.1 (by have := (pk8_mem m).1; omega), sum_z g (pk8 2 _ _) fun e m => (facts _ (pk8_mem m).2).2.2.2 (by omega), map_zero]
    split; ring; rw [io_0]; ring
  have p47 : pk8 0 47 0 = [] ∧ ∀ ka < 9, pk8 2 47 ka = if ka = 0 then [⟨275, 0, 255, 2, 1⟩] else [] := by decide +kernel
  intro k v n u q lq
  change n < 2 ^ (r + j) at u
  show Tb.err (r + j) _ (rzl X 6) _ k n q = 0
  by_cases l : q < 128
  · rw [wd q l n u k v, sum_eq_zero fun c m => ?_, zero_add]
    · by_cases e : q = 47; swap
      · rw [if_neg (mt And.right e), show s3 X Y 2 2 _ _ = 0 from sum_eq_zero fun c _ => by
          rw [sv0 fun x m z => by have := (pk8_mem m).1; have := congrArg Prod.fst (sum_alone _ (pk8_mem m).2 (.inl z)); dsimp only at this; omega, smul_zero]]
        simp
      subst e
      by_cases e : k = 0; swap
      · rw [if_neg (mt And.left e), show s3 X Y 2 2 _ _ = 0 from sum_eq_zero fun c m => by
          have := mem_range.mp m; rw [p47.2 _ (by omega), if_neg (by omega)]; simp [sv]]
        simp
      subst e
      have a : ∀ n, io X (L.stSum n) = ∑ m ∈ range n, ev (w m) (s3 X Y 2 2 0 47) := fun n => by
        induction n with
        | zero => exact io_0
        | succ n ih => rw [Tab.stSum, io_xor, ih, sum_range_succ, add_comm]; simp [s3, sum_range_succ, p47.2, sv, vw_ok g (H n), bms, km_1]
      have b : ∀ n ≤ 8, io X (L.beW n) = ∑ j ∈ range n, X ^ j * io X (port x (11 + 6 * j)) := fun n l => by
        induction n with
        | zero => exact io_0
        | succ n ih =>
          rw [Tab.beW, io_xor, ih (by omega), sum_range_succ, add_comm, io_ite, io_eb (by omega), mul_comm, ← io_bU (X := X), Tab.be, show L.X = port x from rfl]
          obtain e | e := hb n l <;> rw [e] <;> rfl
      rw [if_pos ⟨rfl, rfl⟩, ← a, ← b 8 le_rfl, show L.stSum (2 ^ (r + j)) = _ from h.sum, CharTwo.add_self_eq_zero]
    · have c3 := mem_range.mp m
      rw [show _ ^^^ _ = (0 : U) from ?_, io_0, mul_zero]
      by_cases z : 3 * k + c < 8
      · simp only [pk8, if_pos z, show (0 : ℕ) < 8 by omega, if_true]
        exact xor0.mpr (h.eqn n u _ (Nat.mod_lt _ (by omega)) _ (by omega) _ z)
      · rw [show 3 * k + c = 8 by omega]; simp [pk8, Tab.sum, lim]
  · obtain ⟨p, rfl⟩ : ∃ p, q = 128 + p := ⟨q - 128, by omega⟩
    replace l : p < 128 := by omega
    by_cases e : k = 0; swap
    · simp [Tb.err, Rl.tb, hcChild, e, show ¬ (128 + p) / 16 ≤ 4 by omega, show ∀ u : ℕ → F, ip 15 0 u = 0 from fun u => map_zero (ev u), Rl.mc]
    subst e
    have bt : ∀ z < 64, let y := @br Bool ⟨xor⟩ ⟨false⟩ (fun k z => (vU (L.T n) k).toBitVec.getLsbD z) (fun a z => tb (L.T n a) z) p z; (y.1 && y.2.1) = y.2.2 := fun z v => by
      by_cases c : p < 120
      · have i : 2 * p + z / 32 < adds.length := by rw [(by decide +kernel : adds.length = 240)]; omega
        have := congrArg (·.toBitVec.getLsbD (z % 32)) (adds_vU (h.add n u) _ (List.getElem_mem i))
        have sh : ∀ y : UInt32, (y <<< 1).toBitVec.getLsbD (z % 32) = @shl Bool ⟨false⟩ y.toBitVec.getLsbD (z % 32) := fun y => by
          have v := Nat.mod_lt z (show 0 < 32 by omega); generalize z % 32 = z at v
          rw [show (y <<< 1).toBitVec = y.toBitVec <<< 1 from rfl, BitVec.getLsbD_shiftLeft, shl]; cases z <;> simp [v, -BitVec.getLsbD_eq_getElem] <;> rfl
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, sh, UInt32.toBitVec_xor, BitVec.getLsbD_xor, show ∀ a b : BitVec 32, (a ^^^ b).getLsbD = fun z => a.getLsbD z ^^ b.getLsbD z from fun _ _ => funext fun _ => BitVec.getLsbD_xor] at this
        simp only [br, c, if_true, List.getD_eq_getElem _ _ i]
        exact this
      · have := congrArg (tb · z) (h.bor n u ((p - 120) / 4) (by omega) (p % 4) (by omega))
        rw [tb_and, tb_xor, tb_xor, tb_xor, tb_carry _ _ _ v, apply_ite (tb · 63), tb_zero] at this
        simp only [br, c, if_false]
        exact this
    obtain ⟨l6, c, c0, c1⟩ := rz_eq 6 X fun e => absurd (io_inj g (a := eb 0 ^^^ eb 1) (by rwa [io_xor, io_eb (by omega), io_eb (by omega), pow_zero, pow_one])) (by decide)
    simp only [Tb.err, Rl.tb, hcChild, show ¬ 128 + p < 128 by omega, show ¬ (128 + p) / 2 ^ 4 ≤ 4 by omega, show 128 + p ≠ 47 by omega, if_false, if_true, and_self, and_false, one_ne_zero, false_and, two_ne_zero, Nat.add_sub_cancel_left,
      zero_mul, add_zero, show ∀ u : ℕ → F, ip 15 0 u = 0 from fun u => map_zero (ev u), ite_self, sum_const_zero, mle_eq, l6, ip.eq_1 6]
    refine sum_eq_zero fun z m => ?_
    have m := mem_range.mp m
    have := @br_map _ Bool _ _ ⟨xor⟩ ⟨false⟩ (fun a b => ev (w n) a = bK b) (map_zero _) (fun a b => (map_add ..).trans ((congrArg₂ _ a b).trans (bK_xor ..).symm)) _ _ _ _ (hv_ok (H n)) (fun a s z t => (ev_bt _ ⟨s, t⟩).trans (H n a z t)) p z ⟨l, m⟩
    rw [← ev_ap, ← ev_ap, ← ev_ap, this.1, this.2.1, this.2.2, ← bK_and, bt z m, CharTwo.add_self_eq_zero, mul_zero]
#print axioms rows_of_holds
end LedgerRules.ChainCircuits.ChildWeights
