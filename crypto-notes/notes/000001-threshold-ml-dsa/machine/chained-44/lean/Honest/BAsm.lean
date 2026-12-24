import Honest.Code
import Moulin.JInjA
import MoulinProg.OAsm
import Oracle.Read
/-! Assemble on the input that the coordinator makes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable (O : Oracle)
open Sig.Assemble Sig.Encode

/-- The challenge string that Assemble hashes. -/
noncomputable def ctOf (pk M : Bytes) (w : Nat → Nat → Int) : Bytes :=
  bytesOf (Vecs.cut48 (O (.shake256, bytesOf (O (.shake256, bytesOf (O (.shake256, pk.take 1312, 0)) ++ M, 0)) ++ w1Encode w, 0)))
theorem asm_exact (pub sec inp msg priv coins : Vec) (hb : Bnd inp 256) (hs : inp.size = 6434) (wt : Nat → Nat → Int) (κ : Nat) (y : Nat → Fq)
    (hw0 : ∀ i j, 0 ≤ wt i j ∧ wt i j < 45056) (hκ : κ < 8192) (h1 : rd inp 1312 + 256 * rd inp 1313 = κ)
    (h2 : ∀ n, n < 1024 → rd inp (1314 + 2 * n) + 256 * rd inp (1315 + 2 * n) = (wt (n / 256) (n % 256)).toNat)
    (h3 : ∀ n, n < 1024 → rd inp (3362 + 3 * n) + 256 * rd inp (3363 + 3 * n) + 65536 * rd inp (3364 + 3 * n) = (y n).val) :
    j_asm.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      tr = [.reply (AsmCode.verdict (Pf.matA O (inp.toList.take 32)) (AsmCode.keyT1 inp.toList)
        (Pf.sib O (ctOf O inp.toList msg.toList (w1Of (Pf.matA O (inp.toList.take 32)) wt κ))) (Sig.Assemble.zOf (polyQ y 0) (fun _ => 0) κ)
        (w1Of (Pf.matA O (inp.toList.take 32)) wt κ) (ctOf O inp.toList msg.toList (w1Of (Pf.matA O (inp.toList.take 32)) wt κ))) []] := by
  vc_start
  vc_step 1
  · omega
  have hl : 1312 ≤ inp.toList.length := by rw [length_toList']; omega
  vc
  vc_for ∀ m, m < n → rd w m = (wt (m / 256) (m % 256)).toNat + 512
  · intro m hm; omega
  · vc
    intro m hm
    rw [rd_wr]; split
    · next h => have := h2 n hi_n; have := hw0 (n / 256) (n % 256); rw [h.1]; omega
    · exact inv m (by omega)
  have hw : IsWt w wt := ⟨⟨sz_w, inv⟩, fun i j _ _ => hw0 i j⟩
  clear inv
  vc_for ∀ m, m < n → rd z m = (y m).val
  · intro m hm; omega
  · vc
    intro m hm
    rw [rd_wr]; split
    · next h => have := h3 n hi_n; have : (y n).val < 8380417 := (y n).val_lt; rw [h.1]; omega
    · exact inv m (by omega)
  have hz : Coefs z 4 (polyQ y 0) := ⟨sz_z, fun m hm => by
    rw [inv m hm]
    show _ = (Sig.Assemble.coef (polyQ y 0 (m / 256)) (m % 256)).toNat
    unfold Sig.Assemble.coef polyQ
    rw [Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide)), Nat.zero_add, Nat.div_add_mod]; rfl⟩
  have kk : k = κ := by omega
  subst kk
  vc_step 4
  vc_call high_spec O size_zeros h_offsets hw hκ
  have b16 : Bnd u (2 ^ 6) := AsmCode.w1_bnd h_j_high
  vc_step 3
  vc_call AsmCode.assemble_bytes O _ _ _ _ _ _ _ _ _ _ _ _ size_zeros hz h_expandA (by omega) hb sz_ct
    (Pf.bnd_of_bytes xof_ct (Lang.stream_lt _ _ _ _)) h_ballt h_j_high hκ
  vc
  · rw [Threshold.Pf.stream_64] at xof_tr xof_mu
    rw [sz_u, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_high] at h_pack
    rw [Threshold.Pf.stream_48, h_pack, xof_mu, xof_tr] at xof_ct
    rw [h_assemble.2]
    simp only [toList_slice_zero] at xof_ct ⊢
    have e : ct.toList = ctOf O inp.toList msg.toList (w1Of (Pf.matA O (inp.toList.take 32)) wt k) := xof_ct
    rw [← e]
end Threshold.JPf
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

theorem asm_blk {m : Nat} (f : Nat → Bytes) (hf : ∀ t, (f t).length = m) {i : Nat} (hi : i < m) (n : Nat) :
    ((List.range n).flatMap f).length = m * n ∧ ∀ t, t < n → ((List.range n).flatMap f).getD (m * t + i) 0 = (f t).getD i 0 := by
  induction n with
  | zero => exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, hf, Nat.mul_succ], fun t ht => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases c : t < n
    · have : m * t + i < m * n := Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left m (Nat.succ_le_of_lt c))
      rw [List.getElem?_append_left (by rw [ih.1]; exact this), ← List.getD_eq_getElem?_getD, ih.2 t c, List.getD_eq_getElem?_getD]
    · obtain rfl : t = n := by omega
      rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]
theorem asm_left (a b : Bytes) {i : Nat} (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem asm_right (a b : Bytes) {n i : Nat} (h : a.length = n) : (a ++ b).getD (n + i) 0 = b.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left]
theorem asm_le {n x i : Nat} (h : i < n) : (le n x).getD i 0 = x / 256 ^ i % 256 := getD_tab' _ _ h
theorem asm_pk (k : Key) : k.pk = rhoBytes k.ρ ++ Threshold.Spec.pack 10 1024 fun n => k.t1 (n / 256) (n % 256) := by
  rw [Key.pk_eq, Pm.rows_eq 10 4]
theorem asm_t1 (k : Key) (r : Bytes) {i : Nat} (hi : i < 4) : AsmCode.keyT1 (k.pk ++ r) i = Sig.Assemble.ofInts fun j => k.t1 i j :=
  Sig.Assemble.ofInts_congr fun j hj => by
    have := MLDSA.power2Round_spec (k.t.getD (256 * i + j) 0).val
    have l : k.t1 i j < 2 ^ 10 := by unfold Key.t1; omega
    rw [asm_pk, Orc.unpack_field (c := 10) (n := 1024) (m := 1280) rfl (length_rho _) _ r (by omega),
      show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega, Nat.mod_eq_of_lt l]
theorem asm_weight {h h' : Nat → Nat → Bool} (e : ∀ i, i < 4 → h i = h' i) : Sig.Encode.weight h = Sig.Encode.weight h' := by
  simp only [Sig.Encode.weight_eq, Sig.Encode.weightTo]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
open Sig.Assemble in
theorem asm_verdict {A : Mat} {t1 t1' : Nat → Rq} (e : ∀ i, i < 4 → t1 i = t1' i) {c : Sig.NP Int} {zz w : Nat → Nat → Int} {ct : Bytes}
    (hc : ct ≠ []) (h : ShortZ zz ∧ Sig.Encode.weight (hOf A t1' (toq c) zz w) ≤ 80 ∧
      ∀ i, i < 4 → ∀ j, j < 256 → useHints A t1' (toq c) zz (hOf A t1' (toq c) zz w) i j = w i j) : AsmCode.verdict A t1 c zz w ct ≠ [] := by
  have a : ∀ i, i < 4 → approx A t1 (toq c) zz i = approx A t1' (toq c) zz i := fun i hi => by unfold approx; rw [e i hi]
  have g : ∀ i, i < 4 → hOf A t1 (toq c) zz w i = hOf A t1' (toq c) zz w i := fun i hi => funext fun j => by unfold hOf; rw [a i hi]
  unfold AsmCode.verdict
  rw [if_pos ⟨h.1, by rw [asm_weight g]; exact h.2.1, fun i hi j hj => by rw [g i hi, a i hi]; exact h.2.2 i hi j hj⟩]
  exact List.ne_nil_of_length_pos (by rw [Sig.Encode.length_sigEncode _ _ _ (by rw [asm_weight g]; exact h.2.1)]; decide)
theorem asm_cut (y : Y) : bytesOf (Vecs.cut48 y) = (bytesOf y).take 48 := by
  apply List.ext_getElem <;> simp [bytesOf, Vecs.cut48]
theorem sib_take (O : Oracle) (ct : Bytes) : Pf.sib O (ct.take 32) = Pf.sib O ct := by
  unfold Pf.sib; rw [List.take_take, Nat.min_self]
theorem sib_cut {O : Oracle} {o : Ops} (hO : Tied O o) (y : Y) : Pf.sib O (bytesOf (Vecs.cut48 y)) = o.E.chal y := by
  have e : bytesOf (fun i : Fin 32 => y ⟨i.val, by omega⟩) = (bytesOf y).take 32 := by
    apply List.ext_getElem <;> simp [bytesOf]
  rw [← sib_take, asm_cut, List.take_take, show min 32 48 = 32 from rfl, ← e, hO.sib, e]; rfl

theorem asm_head {A : Mat} {t1 : Nat → Sig.Assemble.Rq} {c : Sig.NP Int} {zz w : Nat → Nat → Int} {ct : Bytes} (hc : ct.length = 48)
    (hb : IsBytes ct)    (h : AsmCode.verdict A t1 c zz w ct ≠ []) : Sig.Encode.sigC (AsmCode.verdict A t1 c zz w ct) = ct.take 32 := by
  unfold AsmCode.verdict at h ⊢
  split at h
  · next g => rw [if_pos g]; exact (Sig.Encode.sig_roundtrip _ _ _ (by rw [List.length_take, hc]; rfl) (fun _ m => hb _ (List.mem_of_mem_take m)) g.2.1).1
  · exact absurd rfl h
theorem asm_core {O : Oracle} {o : Ops} (hO : Tied O o) (k : Key) (M : Bytes) (wt : Nat → Nat → Int)
    (hw : ∀ i j, 0 ≤ wt i j ∧ wt i j < 45056) {κ : Nat} (hκ : κ < 8192) {c : Sig.NP Int} (hc : chalAt o k M wt κ = c) (z : Nat → Fq) :
    ∃ σ, marks O JCode.j_asm [[], [], k.pk ++ le 2 κ ++ (tab 1024 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten ++ encQ (tab 1024 z), M, [], []] =
        [.reply σ []] ∧ (Tests (o.E.xa k.ρ) k wt κ c z → σ ≠ []) ∧ (σ ≠ [] → Pf.sib O (Sig.Encode.sigC σ) = c) ∧
      (σ = [] ∨ Gives O (Fips.verify k.pk M σ) (some true) ∨ Gives O (Fips.verify k.pk M σ) none) := by
  have eW : (tab 1024 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten =
      (List.range 1024).flatMap fun n => le 2 (wt (n / 256) (n % 256)).toNat := by rw [List.flatMap_def]; rfl
  have eZ : encQ (tab 1024 z) = (List.range 1024).flatMap fun n => le 3 (z n).val := by rw [encQ, tab, List.flatMap_map]
  have bW := fun i (hi : i < 2) => asm_blk (fun n => le 2 (wt (n / 256) (n % 256)).toNat) (fun _ => length_le ..) hi 1024
  have bZ := fun i (hi : i < 3) => asm_blk (fun n => le 3 (z n).val) (fun _ => length_le ..) hi 1024
  have yW : IsBytes ((List.range 1024).flatMap fun n => le 2 (wt (n / 256) (n % 256)).toNat) := fun x hx => by
    obtain ⟨_, _, h⟩ := List.mem_flatMap.1 hx; exact le_lt _ _ _ h
  have yZ : IsBytes (encQ (tab 1024 z)) := encQ_lt _
  rw [eZ] at yZ
  rw [eW, eZ]
  generalize ((List.range 1024).flatMap fun n => le 2 (wt (n / 256) (n % 256)).toNat) = W at bW yW
  generalize ((List.range 1024).flatMap fun n => le 3 (z n).val) = Z at bZ yZ
  have lp : k.pk.length = 1312 := by rw [asm_pk, List.length_append, length_rho, Pm.length_pack (by decide)]
  have yp : IsBytes k.pk := fun b hb => by
    rw [asm_pk] at hb; exact (List.mem_append.1 hb).elim (Pm.rho_bytes _ b) (Pm.pack_bytes b)
  have lW : W.length = 2048 := (bW 0 (by omega)).1
  have lZ : Z.length = 3072 := (bZ 0 (by omega)).1
  have l2 : (k.pk ++ le 2 κ).length = 1314 := by rw [List.length_append, lp, length_le]
  have l3 : (k.pk ++ le 2 κ ++ W).length = 3362 := by rw [List.length_append, l2, lW]
  have as : k.pk ++ le 2 κ ++ W ++ Z = k.pk ++ (le 2 κ ++ W ++ Z) := by simp only [List.append_assoc]
  have t1 : (k.pk ++ le 2 κ ++ W ++ Z).take 1312 = k.pk := by rw [as, List.take_left' lp]
  have t0 : (k.pk ++ le 2 κ ++ W ++ Z).take 32 = rhoBytes k.ρ := by
    rw [as, asm_pk, List.append_assoc, List.take_left' (length_rho _)]
  have yb : IsBytes (k.pk ++ le 2 κ ++ W ++ Z) := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · exact yp x h
    · exact le_lt _ _ _ h
    · exact yW x h
    · exact yZ x h
  have gk : ∀ i, i < 2 → (k.pk ++ le 2 κ ++ W ++ Z).getD (1312 + i) 0 = κ / 256 ^ i % 256 := fun i hi => by
    rw [asm_left _ _ (by omega), asm_left _ _ (by omega), asm_right _ _ lp, asm_le hi]
  have gw : ∀ n i, n < 1024 → i < 2 → (k.pk ++ le 2 κ ++ W ++ Z).getD (1314 + (2 * n + i)) 0 =
      (wt (n / 256) (n % 256)).toNat / 256 ^ i % 256 := fun n i hn hi => by
    rw [asm_left _ _ (by omega), asm_right _ _ l2, (bW i hi).2 n hn, asm_le hi]
  have gz : ∀ n i, n < 1024 → i < 3 → (k.pk ++ le 2 κ ++ W ++ Z).getD (3362 + (3 * n + i)) 0 = (z n).val / 256 ^ i % 256 := fun n i hn hi => by
    rw [asm_right _ _ l3, (bZ i hi).2 n hn, asm_le hi]
  have kt : ∀ i, i < 4 → AsmCode.keyT1 (k.pk ++ le 2 κ ++ W ++ Z) i = Sig.Assemble.ofInts fun j => k.t1 i j := fun i hi => by
    rw [as]; exact asm_t1 k _ hi
  have ln : (k.pk ++ le 2 κ ++ W ++ Z).length = 6434 := by rw [List.length_append, l3, lZ]
  generalize k.pk ++ le 2 κ ++ W ++ Z = inp at t1 t0 yb gk gw gz kt ln
  have X := Proc.Gives.marks (ins := [[], [], inp, M, [], []]) (JPf.asm_fits ..)
    (JPf.asm_exact O #[] #[] inp.toArray M.toArray #[] #[] (Bnd.toArray (by decide) yb) (by simpa using ln) wt κ z hw hκ
      (by have a := gk 0 (by omega); have b := gk 1 (by omega); simp only [rd_toArray]; simp only [Nat.add_zero] at a; rw [a, b]; omega)
      (fun n hn => by
        have a := gw n 0 hn (by omega); have b := gw n 1 hn (by omega); have := hw (n / 256) (n % 256)
        rw [rd_toArray, rd_toArray, show 1314 + 2 * n = 1314 + (2 * n + 0) by omega, show 1315 + 2 * n = 1314 + (2 * n + 1) by omega, a, b]
        omega)
      (fun n hn => by
        have a := gz n 0 hn (by omega); have b := gz n 1 hn (by omega); have d := gz n 2 hn (by omega)
        have : (z n).val < 8380417 := (z n).val_lt
        rw [rd_toArray, rd_toArray, rd_toArray, show 3362 + 3 * n = 3362 + (3 * n + 0) by omega,
          show 3363 + 3 * n = 3362 + (3 * n + 1) by omega, show 3364 + 3 * n = 3362 + (3 * n + 2) by omega, a, b, d]
        omega))
  obtain ⟨σ, e, v⟩ := JPf.asm_valid O [] [] inp M [] [] yb
  rw [t1] at v
  have e' := e.symm.trans X
  simp only [List.toList_toArray] at e'
  rw [t0, hO.xa] at e'
  have s : σ = _ := (Ev.reply.inj (List.cons.inj e').1).1
  have lw : (Sig.Encode.w1Encode (Sig.Assemble.w1Of (o.E.xa k.ρ) wt κ)).length = 768 := by
    rw [Pm.w1Encode_eq, Pm.length_pack (by decide)]
  have ec : Pf.sib O (JPf.ctOf O inp M (Sig.Assemble.w1Of (o.E.xa k.ρ) wt κ)) = c := by
    rw [← hc, JPf.ctOf, sib_cut hO, t1, hO.H k.pk (by omega), hO.H (bytesOf (o.H k.pk) ++ M) (by rw [List.length_append, length_bytesOf]; omega),
      hO.H _ (by rw [List.length_append, length_bytesOf, lw]; omega)]
    rfl
  have lc : (JPf.ctOf O inp M (Sig.Assemble.w1Of (o.E.xa k.ρ) wt κ)).length = 48 := by rw [JPf.ctOf, length_bytesOf]
  rw [ec] at s
  refine ⟨σ, e, fun T => ?_, fun n => ?_, v⟩
  · rw [s]; exact asm_verdict kt (fun x => by rw [x] at lc; exact absurd lc (by decide)) T
  · rw [s] at n ⊢; rw [asm_head lc (E2E.bytesOf_isBytes _) n, sib_take, ec]
/-- For a rounded commitment wt with values in [0, 45056), an offset κ below 8192 with the challenge c, and the response z. -/
theorem asm_on {O : Oracle} {o : Ops} (hO : Tied O o) (k : Key) (hk : k.t.length = 1024) {M : Bytes} (hM : IsBytes M) (wt : Nat → Nat → Int)
    (hw : ∀ i j, 0 ≤ wt i j ∧ wt i j < 45056) {κ : Nat} (hκ : κ < 8192) {c : Sig.NP Int} (hc : chalAt o k M wt κ = c) (z : Nat → Fq) :
    ∃ σ, marks O JCode.j_asm [[], [], k.pk ++ le 2 κ ++ (tab 1024 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten ++ encQ (tab 1024 z), M, [], []] =
        [.reply σ []] ∧ (Tests (o.E.xa k.ρ) k wt κ c z → σ ≠ []) ∧
      (σ = [] ∨ Gives O (Fips.verify k.pk M σ) (some true) ∨ Gives O (Fips.verify k.pk M σ) none) :=
  have _ := hk; have _ := hM
  (asm_core hO k M wt hw hκ hc z).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
theorem best32_lt {A : Mat} {wt : Nat → Nat → Int} {κ : Nat} (h : κ ∈ best32 A wt) : κ < 8192 :=
  List.mem_range.1 (List.mem_mergeSort.1 (List.mem_of_mem_take h))
theorem wShift_range (A : Mat) (w : Nat → Fq) (y : Y) (i j : Nat) : 0 ≤ wShift A w y i j ∧ wShift A w y i j < 45056 :=
  Sig.Pack.rd_range _
end Threshold.Moulin.Hon
