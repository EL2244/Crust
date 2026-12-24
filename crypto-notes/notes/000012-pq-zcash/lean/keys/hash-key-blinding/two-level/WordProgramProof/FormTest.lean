import WordProgramProof.ProfileTest
import WordProgramProof.LastRowCheck
/-! THE TEST of a sealed image with rows and no link. The image's section 15 (sec m 15) is the S side; b n = shape and word program of row n + 1 (advice: the cid computed from it must be the one that the row's program holds). -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.SlotPrograms
open SliceQuantum ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im KeccakPrograms.ByteWires
open LedgerRules.ChainCircuits (W4 tagCv decW encW)
variable {τ ρ : Type} (I : Im) (f : ℕ → AdF) (c : Crt) (aL : ℕ → AdL τ ρ) (k : Lp) (kv : ℕ → List KeccakPrograms.HI) (b : ℕ → ByteArray) (r : ℕ) (net : UInt64) (chid : W4) (pin : Rows.D) (ck : Prog → ℕ → Bool)
/-- okZ; the last row under the test ck of its relation -/
def okQ (n : ℕ) : Bool := let s := shOf (b n); let P := prOf (b n); let o := (wpW (b n)).getD 7 0
  (P.ok && s.ok P && ReferenceVerifier.GeneratorTree.Ok ((s.evs P).drop (s.ncap + 1)) 16) && (if n + 1 = r then ck P o else okZ s P net chid o) && (s.hz P && (3 ≤ s.w ∧ 0 < s.d ∧ s.m < 62 + 2 * s.LR) && okJ (b n) 1 n)
/-- the calls behind the cids of V and the rows are off the slice and fit one permutation -/
def setQ : Bool := let u := (I.cdSeal 0).callT KeccakPerm.kL ((List.range r).flatMap fun n => (crP (b n)).calls KeccakPerm.kL).dedup
  (u.all fun c => (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 5 < (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) && asc ((u.map fun c => FTwoLanes.ky fun i => c.1.getD i 0).mergeSort Nat.ble) && asc ((u.map fun c => FTwoLanes.ky fun i => c.2.getD i 0).mergeSort Nat.ble) && u.length ≤ 2 ^ 32
def SetQ : Prop := ∀ π hK, π.kf = false → ∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal π hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) ∧ ∀ p ∈ I.cdSeal 0 :: (List.range r).map (crP <| b ·), p.Runs (onL (FamilyFormats.prim π (· ∈ D0))) (p.run KeccakPerm.kL)
attribute [local irreducible] cdSeal crP FTwoLanes.ky asc OP.calls KeccakPerm.kL in
theorem setQ_ok {I : Im} {b r} (h : setQ I b r = true) : SetQ I b r := fun π hK k => by
  simp only [setQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq] at h
  obtain ⟨⟨⟨c, d⟩, e⟩, n⟩ := h
  obtain ⟨D, x1, x2, x3, x⟩ := setK (π := π) (hJ := hK) ((((I.cdSeal 0).calls KeccakPerm.kL).reverse ++ ((List.range r).flatMap fun n => (crP (b n)).calls KeccakPerm.kL).dedup).map fun c => (fun i => c.1.getD i 0, fun i => c.2.getD i 0))
    (List.forall_mem_map.mpr fun y m => by rw [FamilyFormats.kind, FamilyFormats.TL, k]; exact (c y m).imp_right Nat.lt_of_succ_lt) (by rw [List.map_map, List.map_map]; exact ⟨asc_nd FTwoLanes.ky d, asc_nd FTwoLanes.ky e⟩)
  refine ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun j l => ?_⟩⟩ <;> refine OP.runs_of_calls KeccakPerm.kL _ fun c m => x _ (List.mem_map_of_mem ?_)
  exacts [List.mem_append_left _ (List.mem_reverse.2 m), List.mem_append_right _ (List.mem_dedup.2 (List.mem_flatMap.2 ⟨j, l, m⟩))]
def rwN (n : ℕ) : Rw := rwOf (shOf (b n)) (prOf (b n)) (cidR (b n))
/-- hdSeal for an image whose lane 1 has no circuit -/
def hdQ : Bool := let m := I.m; let h := hw m
  raw (sec m 2) [sec m 4, sec m 15, sec m 16] (sec m 5) [sec m 7] [I.shpX 0] &&
  ([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 24, 25, 26, 27, 44, 56, 108, 120].map h = [0x6567616d692d7170, 0, 0, 19, 0, 0, 0, 1, 1, 0, 0, 2, 240 * h 12, 0, 0, 0, 15, 2, 15, 1] ∧ h 8 ≠ 0 ∧ h 23 ≠ h 87 ∧ 0 < h 12 ∧ h 12 ≤ 32 ∧ 2 ≤ h 14 ∧ h 14 ≤ 15 ∧ h 55 + h 119 < 2 ^ 32 ∧
    m.size = 1024 + ((List.range' 24 19).map fun j => (h j + 63) / 64 * 64).sum ∧ (List.range' 35 4 ++ 43 :: List.range' 45 5 ++ List.range' 51 4 ++ List.range' 57 23 ++ List.range' 88 20 ++ List.range' 109 5 ++ List.range' 115 4 ++ List.range' 121 7).all (h · = 0) ∧ [50, 114].all fun i => h i = 0 ∨ 4 ≤ h i ∧ h i ≤ 12) &&
  (((List.range' 24 19).scanl (fun o j => o + (h j + 63) / 64 * 64) 1024).zipIdx.all fun x => (List.range' (x.1 + h (24 + x.2)) ((64 - h (24 + x.2) % 64) % 64)).all (m.get! · = 0)) &&
  ([(4, I.K, 8), (16, I.V, 8), (15, I.S, 4)].all fun x => r32 (sec m x.1) 8 = x.2.2 && rngK (sec m x.1) (sec m 5) x.2.1) && I.tie && I.tab &&
  (List.range (h 12)).all fun i => let u := I.su i
    ([0, 1, 6, 7].map u = [1818322291, 1, 130, I.z.get.2.2] ∧ u 2 ≤ 8 ∧ ws (sec m 0) (240 * i + 32) 2 = ws m 64 2 ∧ (u 3 % 128 = 0 ∧ 128 ≤ u 3 ∨ u 3 ∈ [16, 32, 64]) ∧ u 3 ≤ 8192 ∧ (i = 0 ∨ I.su (i - 1) 3 < u 3) ∧ 2 + (I.vX i).jj ≤ u 4 ∧ u 4 ≤ 6 ∧ 3 ≤ u 5 ∧ u 5 ≤ 6 ∧ u 12 = 1 ∧ u 19 ∈ [11, 15] ∧ u (9 + 8 * u 5) = 0 ∧ 0 < u (10 + 8 * u 5)) &&
    (List.range 48).all fun j => u (12 + j) ≤ if j / 8 < u 5 then [5, 65536, 600, 24, 20, 16, if j / 8 + 1 = u 5 then 64 else 0, if j = 7 then 15 else 0].getD (j % 8) 0 else 0
/-- 0 okV, 1 set-up calls, 2 the rows' numbers and relations, 3.. partsP, then no extra row -/
def partsF : List (Unit → Bool) := let l := fun j => (I.lfX f j).norm
  [fun _ => okV I f c (aL 0) pin, fun _ => setQ I b r && (l 0).nl.NI ≤ 13, fun _ => (List.range r).all (okQ b r net chid ck)] ++ partsP (l 0) (l 1) k (rwN b) r (label net chid) (encW (tagCv net chid 44)) kv (fun n => aL (n + 1)) ++
    (List.range r).flatMap fun n => (Rw.idle (k.PR n) (aL (n + 1)) (rwN b n) (kv n)).map fun x (_ : Unit) => decide (x () = some 0)
/-- THE TEST; parameters: the pin, r, network, chain id; the head tests are read by no proof -/
def okPG : Bool := (hdQ I && I.disjSeal && exact I.S.P ((shaQ r, k.em r) :: (List.range r).map fun n => (k.PR n, k.em n)) ((25 * r - 8) / 2)) && tasks (partsF I f c aL k kv b r net chid pin ck)
def ckL (P : Prog) (o : ℕ) : Bool := P.checkL o (tagCv net chid Ttk) && P.fullL o (tagCv net chid Ttk)
/-- the test for rows without a link -/
def okPF : Bool := okPG I f c aL k kv b r net chid pin (ckL net chid)
noncomputable def rxN (n : ℕ) : Rx := rxOf (shOf (b n)) (prOf (b n)) (cidR (b n))
variable (adv : ByteArray → (ℕ → AdF) × Crt) (m : ByteArray) in
/-- the pin, a set-up log, and the premises of stepGSeals, aloneV, FinP, stepTP -/
def EndP : Prop := (GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ SetQ (FTwoLanes.opn m) b r) ∧ (∀ n < r, (rxN b n).Safe (shOf (b n)).x) ∧
  ∃ i : (famS adv).ι, i.1 = m ∧ (lV i).nl.NI ≤ 13 ∧ OkP (lV i) (lS i) k (fun n => (rxN b n).toRw) r (label net chid) (encW (tagCv net chid 44))
variable {aL k kv b r net chid pin ck} {adv : ByteArray → (ℕ → AdF) × Crt} {m : ByteArray}
attribute [local irreducible] FTwoLanes.opn okV setQ SetQ partsP lfX tSeal okZ okJ Sh.hz Sh.ok Prog.ok ReferenceVerifier.GeneratorTree.Ok cidR prOf shOf hdQ exact in
theorem okPG_end (o : okPG (FTwoLanes.opn m) (adv m).1 (adv m).2 aL k kv b r net chid pin ck = true) : EndP k b r net chid pin adv m ∧ ∀ n < r, okQ b r net chid ck n = true := by
  simp only [okPG, partsF, Bool.and_eq_true, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.all_eq_true, List.mem_range, decide_eq_true_eq] at o
  obtain ⟨-, ⟨⟨u, g, w, -⟩, z⟩, -⟩ := o
  refine ⟨⟨⟨(okV_ok u).1, setQ_ok g.1⟩, fun n s => ?_, ⟨m, (okV_ok u).2⟩, rfl, by simp only [lV, lS, lfX_eq _ two_pos, lfX_eq _ one_lt_two]; exact ⟨g.2, okP_of z⟩⟩, w⟩
  have := w n s; simp only [okQ, Bool.and_eq_true] at this
  exact row_safeX rfl this.1.1.1.1 this.1.1.1.2 this.1.1.2
attribute [local irreducible] okPG EndP okJ Sh.hz Sh.ok Prog.ok ReferenceVerifier.GeneratorTree.Ok cidR prOf shOf Prog.check Prog.checkL Prog.full Prog.fullL in
/-- END for rows without a link: decoded rows are two BLAKE3 compressions, the last one final -/
theorem okPF_end (o : okPF (FTwoLanes.opn m) (adv m).1 (adv m).2 aL k kv b r net chid pin = true) : EndP k b r net chid pin adv m ∧ ∀ n < r, ∀ x c c', (rxN b n).Rel x (pubR c c') →
    let j := (wpW (b n)).getD 7 0; (if n + 1 = r then RowRelL else RowRel) (tagCv net chid Ttk) (decW c) (decW c') (lane x 0 j) (lane x 0 (j + 8)) (lane x 32 j) := (okPG_end o).imp_right fun w n l x c c' h => by
  have := w n l; dsimp only; split <;> simp only [*, okQ, okZ, ckL, if_true, if_false, Bool.and_eq_true] at this
  exacts [Prog.checkL_sound this.1.2.1 h, Prog.check_sound this.1.2.1.2 h]
#print axioms okPG_end
#print axioms okPF_end
end TowerProofs.SlotPrograms
