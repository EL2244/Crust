import ServiceChild.ChildOracleValues
import ListChild.ChildRelationRowFacts
/-! The relation of the hidden child as weights on the bits of a row; rows that vanish give Tab.Holds. F = any field of characteristic 2 in which X^z Y^c are independent. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildRowRelation
open TowerProofs TowerProofs.KeccakLincheck TowerProofs.OracleLayers TowerProofs.IndexMaps
variable {F : Type} [Field F] [Fintype F] [CharP F 2] (X Y : F)
def io (y : U) : F := ∑ z ∈ range 64, X ^ z * bK (tb y z)
structure Gen : Prop where
  x : X ^ 64 = X ^ 4 + X ^ 3 + X + 1
  y : Y ^ 3 = Y + 1
  ind : ∀ u : ℕ → U, ∑ c ∈ range 3, Y ^ c * io X (u c) = 0 → ∀ c < 3, u c = 0
noncomputable def bt1 (w z : ℕ) : ℕ → F := Pi.single (z + 64 * w) 1
noncomputable def vw (e : Pd) : ℕ → F := io X (.ofNat e.co) • if e.vw = 0 then ∑ z ∈ range 64, (X ^ z * bK (tb (bm e.j) z)) • bt1 e.w z else bt1 e.w e.j
noncomputable def sv (s : ℕ) (l : List Pd) : ℕ → F := (l.map fun e => if e.src = s then vw X e else 0).sum
def pk8 (t q ka : ℕ) : List Pd := if ka < 8 then pl t (q % 16) (q / 16) ka else []
noncomputable def s3 (s t j q : ℕ) : ℕ → F := ∑ c ∈ range 3, Y ^ c • sv X s (pk8 t q (3 * j + c))
def nd (h : ℕ) : ℕ × ℕ × ℕ × ℕ := nodes.getD (h - 481) (0, 0, 0, 0)
/-- half words and nodes -/
def nv {M} (b : ℕ → M) (op : M → M → ℕ → M) (h : ℕ) : M := if _ : 480 < h ∧ (nd h).2.1 < h ∧ (nd h).2.2.1 < h ∧ (nd h).2.2.2 ∈ [7, 8, 12, 16] then op (nv b op (nd h).2.1) (nv b op (nd h).2.2.1) (nd h).2.2.2 else b h
decreasing_by all_goals omega
noncomputable def hv : ℕ → ℕ → ℕ → F := nv (fun h z => if h = 0 ∨ 480 < h then 0 else bt1 (240 + (h - 1) / 2) (z + 32 * ((h - 1) % 2))) fun a b r z => a ((z + r) % 32) + b ((z + r) % 32)
def shl {M} [Zero M] (f : ℕ → M) (z : ℕ) : M := if z = 0 then 0 else f (z - 1)
/-- the bit rows on any values: v = bits of half words and nodes, u = bits of words -/
def br {M} [Add M] [Zero M] (v u : ℕ → ℕ → M) (p z : ℕ) : M × M × M :=
  if p < 120 ∨ 128 ≤ p then let e := adds.getD (2 * p + z / 32) (0, 0, 0); let k := fun z => v e.1 z + v e.2.1 z + v e.2.2 z
    (shl (fun z => v e.1 z + v e.2.2 z) (z % 32), shl (fun z => v e.1 z + v e.2.1 z) (z % 32), k (z % 32) + shl k (z % 32))
  else let s := (p - 120) / 4; let h := p % 4; let c := if z = 0 then (if h = 0 then 0 else u (407 + 4 * s + h) 63) else u (408 + 4 * s + h) (z - 1)
    (u (244 - 4 * s + h) z + c, u (240 + 8 * s + h) z + c, u (240 + 8 * s + h) z + u (408 + 4 * s + h) z)
noncomputable def rzl (X : F) : ℕ → List F | 0 => [] | n + 1 => X / (1 + X) :: rzl (X ^ 2) n
def port (x : List TowerField.K) (i : ℕ) : U := ⟨x.getD i 0⟩
/-- where the coins of row bits, then of lam, stand among the instance coins -/
def sg' (r j : ℕ) : List ℕ := ((List.range (r + j)).map fun b => if b < 4 then 2 + b else if b < 4 + j then r + b else 2 + b - j) ++ [0, 1, r + 2, r + 3]
def sg (r j : ℕ) : List ℕ := (List.range (r + j + 4)).map (sg' r j).idxOf
/-- the opening: coefficient bits (row bits reversed, slot), then half, lane and s -/
def kap (r j : ℕ) : List ℕ := (List.range (10 + (r + j))).map fun b => if b < r then 10 + (if r - 1 - b < 4 then r - 1 - b else r - 1 - b + j) else if b < r + 5 then 5 + (b - r) else if b < r + 10 then b - r - 5 else 4 + (b - r)
noncomputable def hcChild (r j : ℕ) (pk : W4) (cd : F → ℕ → F) : RlS F (List TowerField.K) where
  o := r + j
  nr := 12
  X := X
  Y := Y
  rz := rzl X 6
  σ := sg r j
  σ' := sg' r j
  κ := kap r j
  A z q := if q < 128 then sv X 0 (pk8 0 q 0) else (br hv bt1 (q - 128) z).1
  B j z q := if q < 128 then s3 X Y 0 1 j q else if j = 0 then (br hv bt1 (q - 128) z).2.1 else 0
  C k j z q := if q < 128 then s3 X Y k 2 j q else if k = 0 ∧ j = 0 then (br hv bt1 (q - 128) z).2.2 else 0
  P x j q := if q < 128 then ∑ c ∈ range 3, Y ^ c * io X (Tab.sum ⟨0, fun _ _ => 0, port x, pk, QuadByteHash.p12⟩ 0 (pk8 1 q (3 * j + c))) else 0
  be x := ∑ j ∈ range 8, X ^ j * io X (port x (11 + 6 * j))
  pl a l := if l < 21 then inSrc a l else none
  cd := cd
def ofB (β : ℕ → Bool) : ℕ → U | 0 => 0 | n + 1 => (if β n then eb n else 0) ^^^ ofB β n
/-- the table whose bits are w -/
noncomputable def tabOf (o : ℕ) (pk : W4) (x : List TowerField.K) (w : ℕ → ℕ → F) : Tab := ⟨2 ^ o, fun n a => ofB (fun z => w n (z + 64 * a) = 1) 64, port x, pk, QuadByteHash.p12⟩
variable {X Y}
theorem tb_eb {n} (h : n < 64) (j) : tb (eb n) j = decide (n = j) := by rw [tb, eb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h), Nat.testBit_two_pow]
theorem tb_ofB (β j) : ∀ n ≤ 64, tb (ofB β n) j = (decide (j < n) && β j)
  | 0, _ => by simp [ofB, tb_zero]
  | n + 1, h => by
    rw [ofB, tb_xor, tb_ofB β j n (by omega)]
    by_cases q : n = j
    · subst q; cases t : β n <;> simp [tb_eb h, tb_zero]
    · have : (j < n + 1) = (j < n) := propext (by omega)
      cases β n <;> simp [tb_eb h, q, tb_zero, this]
theorem bK_xor (u v) : (bK (xor u v) : F) = bK u + bK v := by cases u <;> cases v <;> simp [bK, CharTwo.add_self_eq_zero]
theorem bK_and (u v) : (bK (and u v) : F) = bK u * bK v := by cases u <;> cases v <;> simp [bK]
theorem io_xor (a b) : io X (a ^^^ b) = io X a + io X b := by simp only [io, tb_xor, bK_xor, mul_add, sum_add_distrib]
theorem io_0 : io X 0 = 0 := by simp [io, tb_zero, bK]
theorem io_eb {n} (h : n < 64) : io X (eb n) = X ^ n := by simp [io, tb_eb h, bK, h]
theorem io_bU (b) : io X (bU b) = bK b := by cases b; exacts [io_0, (io_eb (n := 0) (by omega)).trans (pow_zero _)]
theorem io_ite (b : Bool) (a) : io X (if b then a else 0) = bK b * io X a := by cases b <;> simp [io_0, bK]
def ev (u : ℕ → F) : (ℕ → F) →ₗ[F] F := ⟨⟨(ip 15 · u), fun _ _ => by simp only [ip, Pi.add_apply, add_mul, sum_add_distrib]⟩, fun _ _ => by simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply]⟩
attribute [local irreducible] ip
theorem ev_ap (u v : ℕ → F) : ev u v = ip 15 v u := rfl
theorem ev_bt (u : ℕ → F) {w z} (h : w < 512 ∧ z < 64) : ev u (bt1 w z) = u (z + 64 * w) := by
  rw [ev_ap]; simp only [ip, bt1, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]; exact if_pos (by omega)
/-- u holds the bits of the words T -/
def Hold (u : ℕ → F) (T : ℕ → U) : Prop := ∀ w, ∀ z < 64, u (z + 64 * w) = bK (tb (T w) z)
theorem nv_rel {M N} {R : M → N → Prop} {b op b' op'} (h0 : ∀ h, R (b h) (b' h)) (h1 : ∀ a c a' c', ∀ r ∈ [7, 8, 12, 16], R a a' → R c c' → R (op a c r) (op' a' c' r)) (h) : R (nv b op h) (nv b' op' h) := by
  rw [nv, nv.eq_1 b']; split; swap; exact h0 h
  next y => exact h1 _ _ _ _ _ y.2.2.2 (nv_rel h0 h1 _) (nv_rel h0 h1 _)
decreasing_by all_goals omega
def vU (T : ℕ → U) : ℕ → UInt32 := nv (fun h => if h = 0 ∨ 480 < h then 0 else half T (h - 1)) fun a b r => ByteBridge.ror (a ^^^ b) (.ofNat r)
theorem hv_ok {u : ℕ → F} {T} (h : Hold u T) (k) : ∀ z < 32, ev u (hv k z) = bK ((vU T k).toBitVec.getLsbD z) := by
  refine nv_rel (R := fun (a : ℕ → ℕ → F) (b : UInt32) => ∀ z < 32, ev u (a z) = bK (b.toBitVec.getLsbD z)) (fun k z l => ?_) (fun a c a' c' r m p q z l => ?_) k
  · split; simp [bK]
    rw [ev_bt u (by omega), h _ _ (by omega), half]
    rcases Nat.mod_two_eq_zero_or_one (k - 1) with e | e <;> simp [e, tb, ByteBridge.lo, ByteBridge.hi, l, BitVec.testBit_toNat, ← UInt64.toNat_toBitVec, add_comm, -BitVec.getLsbD_eq_getElem]
  · rw [map_add, p _ (by omega), q _ (by omega), ← bK_xor, ← BitVec.getLsbD_xor, ← UInt32.toBitVec_xor]
    generalize a' ^^^ c' = y
    have : ∀ r, 0 < r → r < 32 → (y.toBitVec >>> r ||| y.toBitVec <<< (32 - r)).getLsbD z = y.toBitVec.getLsbD ((z + r) % 32) := fun r a b => by
      rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      by_cases e : z < 32 - r
      · simp [e, show (z + r) % 32 = r + z by omega, -BitVec.getLsbD_eq_getElem]
      · simp [e, l, show (z + r) % 32 = z - (32 - r) by omega, BitVec.getLsbD_of_ge _ _ (show 32 ≤ r + z by omega), -BitVec.getLsbD_eq_getElem]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact congrArg _ (this _ (by omega) (by omega)).symm
theorem br_map {M N} [Add M] [Zero M] [Add N] [Zero N] {R : M → N → Prop} (z0 : R 0 0) (ad : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d)) {v u v' u'} (hv : ∀ k, ∀ z < 32, R (v k z) (v' k z)) (hu : ∀ w < 512, ∀ z < 64, R (u w z) (u' w z))
    {p z} (l : p < 384 ∧ z < 64) : R (br v u p z).1 (br v' u' p z).1 ∧ R (br v u p z).2.1 (br v' u' p z).2.1 ∧ R (br v u p z).2.2 (br v' u' p z).2.2 := by
  have s : ∀ {f g}, (∀ z < 32, R (f z) (g z)) → R (shl f (z % 32)) (shl g (z % 32)) := fun h => by unfold shl; split; exacts [z0, h _ (by omega)]
  unfold br; split
  · exact ⟨s fun _ a => ad (hv _ _ a) (hv _ _ a), s fun _ a => ad (hv _ _ a) (hv _ _ a), ad (ad (ad (hv _ _ (by omega)) (hv _ _ (by omega))) (hv _ _ (by omega))) (s fun _ a => ad (ad (hv _ _ a) (hv _ _ a)) (hv _ _ a))⟩
  · have c : R (if z = 0 then (if p % 4 = 0 then 0 else u (407 + 4 * ((p - 120) / 4) + p % 4) 63) else u (408 + 4 * ((p - 120) / 4) + p % 4) (z - 1)) (if z = 0 then (if p % 4 = 0 then 0 else u' (407 + 4 * ((p - 120) / 4) + p % 4) 63) else u' (408 + 4 * ((p - 120) / 4) + p % 4) (z - 1)) := by
      split_ifs; exacts [z0, hu _ (by omega) _ (by omega), hu _ (by omega) _ (by omega)]
    exact ⟨ad (hu _ (by omega) _ l.2) c, ad (hu _ (by omega) _ l.2) c, ad (hu _ (by omega) _ l.2) (hu _ (by omega) _ l.2)⟩
theorem rz_eq : ∀ n (X : F), 1 + X ≠ 0 → (rzl X n).length = n ∧ ∃ c ≠ 0, ∀ z < 2 ^ n, eqT (rzl X n) z = c * X ^ z
  | 0, _, _ => ⟨rfl, 1, one_ne_zero, fun z l => by simp [rzl, eqT, show z = 0 by omega]⟩
  | n + 1, X, h => have ⟨l, c, a, b⟩ := rz_eq n (X ^ 2) (by rw [← one_pow 2, ← CharTwo.add_sq]; exact pow_ne_zero _ h)
    ⟨congrArg (· + 1) l, c / (1 + X), div_ne_zero a h, fun z u => by
      rw [rzl, eqT, b _ (by omega), ← pow_mul]; conv_rhs => rw [← Nat.div_add_mod z 2, pow_add]
      rcases Nat.mod_two_eq_zero_or_one z with e | e <;> simp [e] <;> field_simp <;> ring⟩
theorem round_ok {a : Array U} {l : List TowerField.K} (h : ∀ j < 25, a[j]!.toBitVec = l.getD j 0) (c) : ∀ j < 25, (QuadByteHash.Fast.round a (.ofNat c))[j]!.toBitVec = (KeccakPerm.chi c (KeccakPerm.lin l)).getD j 0 := fun j p => by
  have rl : ∀ (x : U), ∀ n < 64, (QuadByteHash.Fast.rl x (.ofNat n)).toBitVec = x.toBitVec.rotateLeft n := fun x n u => BitVec.eq_of_getLsbD_eq fun z v => by
    have e : ∀ n < 64, ((UInt64.ofNat n).toBitVec % 64).toNat = n ∧ ((64 - UInt64.ofNat n).toBitVec % 64).toNat = (64 - n) % 64 := by decide
    rw [KeccakPerm.rol _ _ _ u v, QuadByteHash.Fast.rl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', (e n u).1, (e n u).2, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases e : z < n
    · simp [e, show (z + 64 - n) % 64 = (64 - n) % 64 + z by omega, -BitVec.getLsbD_eq_getElem]
    · by_cases o : n = 0
      · simp [o, v, Nat.mod_eq_of_lt v, -BitVec.getLsbD_eq_getElem]
      · simp [e, v, show (z + 64 - n) % 64 = z - n by omega, BitVec.getLsbD_of_ge _ _ (show 64 ≤ (64 - n) % 64 + z by omega), -BitVec.getLsbD_eq_getElem]
  have ro : ∀ i < 25, QuadByteHash.Fast.rot[i]! = .ofNat (KeccakPerm.rho i) ∧ KeccakPerm.rho i < 64 := by decide
  have of : ∀ {n} (f : Fin n → U) i (m : i < n), (Array.ofFn f)[i]! = f ⟨i, m⟩ := fun f i m => by simp [m]
  have c5 : ∀ x < 5, (Array.ofFn (n := 5) fun x => a[x.1]! ^^^ a[x.1+5]! ^^^ a[x.1+10]! ^^^ a[x.1+15]! ^^^ a[x.1+20]!)[x]!.toBitVec = KeccakPerm.col l x := fun x m => by
    simp only [of _ x m, UInt64.toBitVec_xor, KeccakPerm.col]; rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  unfold QuadByteHash.Fast.round; extract_lets u b
  have b5 : ∀ j < 25, b[j]!.toBitVec = (KeccakPerm.lin l).getD j 0 := fun j m => by
    have s : KeccakPerm.src j < 25 := by unfold KeccakPerm.src; omega
    rw [KeccakPerm.lin, KeccakPerm.gm _ m, of _ j m]; dsimp only
    rw [show (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5) = KeccakPerm.src j from rfl, (ro _ s).1, rl _ _ (ro _ s).2, UInt64.toBitVec_xor, UInt64.toBitVec_xor, show (1 : U) = .ofNat 1 from rfl, rl _ _ (by omega), h _ s, c5 _ (by omega), c5 _ (by omega)]
  rw [KeccakPerm.chi, KeccakPerm.gm _ p, ← b5 _ p, ← b5 _ (show KeccakPerm.nx j 1 < 25 by unfold KeccakPerm.nx; omega), ← b5 _ (show KeccakPerm.nx j 2 < 25 by unfold KeccakPerm.nx; omega), getElem!_pos _ j (by simpa using p), Array.getElem_modify]
  by_cases e : j = 0
  · subst e; simp [KeccakPerm.nx]; rfl
  · simp [e, Ne.symm e, KeccakPerm.nx]
attribute [local irreducible] QuadByteHash.Fast.round KeccakPerm.chi KeccakPerm.lin KeccakPerm.layB in
theorem p12_ok {u : ℕ → F} {L : Tab} {i} (k : L.Kp = QuadByteHash.p12) (h : Hold u (L.T i)) (R : RlS F (List TowerField.K)) (e : R.nr = 12 ∧ R.pl = fun a l => if l < 21 then inSrc a l else none) (a) :
    ∀ j < 4, ∀ z < 64, R.st u a 12 j z = bK (tb (lim (L.out i a) j) z) := by
  have rc : QuadByteHash.Fast.rc.toList = (List.range 12).map fun k => .ofNat (KeccakPerm.RC.getD (24 - 12 + k) 0) := by decide
  have : ∀ n (s : Array U), (∀ j < 25, ∀ z < 64, R.st u a 0 j z = bK (s[j]!.toBitVec.getLsbD z)) → ∀ j < 25, ∀ z < 64,
      R.st u a n j z = bK ((((List.range n).map fun k => UInt64.ofNat (KeccakPerm.RC.getD (24 - 12 + k) 0)).foldl QuadByteHash.Fast.round s)[j]!.toBitVec.getLsbD z) := fun n s b => by
    induction n with
    | zero => exact b
    | succ n ih =>
      intro j p z q
      rw [List.range_succ, List.map_append, List.foldl_append, RlS.st, e.1, List.map_singleton, List.foldl_cons, List.foldl_nil]
      generalize List.foldl _ s _ = t at ih ⊢
      have v : ∀ j < 25, t[j]!.toBitVec = ((List.range 25).map fun j => t[j]!.toBitVec).getD j 0 := fun j m => (KeccakPerm.gm (fun j => t[j]!.toBitVec) m).symm
      rw [round_ok v _ j p]; exact lay_bits (fun j m z n => by rw [← v j m]; exact ih j m z n) _ j p z q
  intro j p z q
  rw [this 12 (Array.ofFn (n := 25) fun l => if l.1 < 21 then ((List.range 21).map fun ln => match inSrc a ln with | some w => L.T i w | none => 0).getD l.1 0 else 0) (fun j m z n => ?_) j (by omega) z q, ← rc, Array.foldl_toList, Tab.out, k, QuadByteHash.p12_eq_fast]
  · interval_cases j <;> rfl
  · have b : ∀ w, inSrc a j = some w → j < 21 → w < 512 := fun w => by unfold inSrc; split_ifs <;> simp <;> omega
    rw [RlS.st, wire, e.2, getElem!_pos _ j (by simpa using m), Array.getElem_ofFn]; dsimp only
    split; swap; simp [bK]
    next l =>
    rw [List.getD_eq_getElem _ _ (by simpa using l), List.getElem_map, List.getElem_range]
    cases c : inSrc a j with
    | none => simp [bK]
    | some w => have := b w c l; exact (if_pos (by omega)).trans (h w z n)
theorem facts : ∀ e ∈ terms, e.2.w < 512 ∧ (e.2.vw ≠ 0 → e.2.j < 64) ∧ (e.1 < 2048 → e.2.src ≠ 1) ∧ (2048 ≤ e.1 → e.2.src < 3) := by decide +kernel
theorem pk8_mem {t q ka e} (h : e ∈ pk8 t q ka) : ka < 8 ∧ (((t * 16 + q % 16) * 8 + q / 16) * 8 + ka, e) ∈ terms := by
  unfold pk8 at h; split at h; swap; cases h
  obtain ⟨⟨k, e⟩, m, rfl⟩ := List.mem_map.mp h; have := List.mem_filter.mp m; exact ⟨‹_›, Nat.eq_of_beq_eq_true this.2 ▸ this.1⟩
theorem sv0 {s l} (h : ∀ e ∈ l, e.src ≠ s) : sv X s l = 0 := List.sum_eq_zero (List.forall_mem_map.mpr fun e m => if_neg (h e m))
theorem a_bit (L : Tab) (i) : ∀ l : List Pd, (∀ e ∈ l, e.vw = 1 ∧ e.co = 1) → ∃ b, L.sum i l = bU b
  | [], _ => ⟨false, rfl⟩
  | e :: l, h => have ⟨b, y⟩ := a_bit L i l fun x m => h x (.tail _ m); have z := h e (.head _)
    ⟨_, by show L.term i e ^^^ L.sum i l = _; rw [y, Tab.term, z.1, z.2, if_neg one_ne_zero]; exact (congrArg (· ^^^ _) (km_1 _)).trans (bU_xor ..)⟩
variable (g : Gen X Y)
include g
theorem io_km (c y) : io X (km c y) = io X c * io X y := by
  have a : ∀ c, io X (xt c) = X * io X c := fun c => by
    rw [xt, io_xor, io_ite, show (0x1b : U) = eb 4 ^^^ eb 3 ^^^ eb 1 ^^^ eb 0 by decide, io_xor, io_xor, io_xor, io_eb (by omega), io_eb (by omega), io_eb (by omega), io_eb (by omega), pow_one, pow_zero, ← g.x, io, io, sum_range_succ', sum_range_succ _ 63,
      sum_congr rfl fun z m => by rw [show tb (c <<< 1) (z + 1) = tb c z by simpa using tb_carry c 0 (z + 1) (by have := mem_range.mp m; omega), pow_succ', mul_assoc], show tb (c <<< 1) 0 = false by simpa [tb_zero] using tb_carry c 0 0 (by omega), ← mul_sum]
    rw [show bK false = (0 : F) from rfl]; ring
  have b : ∀ n, io X (xp c n) = X ^ n * io X c := fun n => by induction n with | zero => simp [xp] | succ n ih => rw [xp, a, ih]; ring
  rw [km, io.eq_1 X y]; generalize 64 = n
  induction n with
  | zero => simp [sumB, io_0]
  | succ n ih => rw [sumB, io_xor, io_ite, ih, b, sum_range_succ]; ring
theorem io_inj {a} (h : io X a = 0) : a = 0 := g.ind (fun c => if c = 0 then a else 0) (by simp [sum_range_succ, h, io_0]) 0 (by omega)
theorem bits0 {β : ℕ → Bool} (h : ∑ z ∈ range 64, X ^ z * bK (β z) = 0) : ∀ z < 64, β z = false := fun z l => by
  have := tb_ofB β z 64 le_rfl
  rw [io_inj g (a := ofB β 64) ((sum_congr rfl fun z m => by simp [tb_ofB β z 64 le_rfl, mem_range.mp m]).trans h), tb_zero] at this; simpa [l] using this
theorem vw_ok {u T} (h : Hold u T) {e : Pd} (b : e.w < 512 ∧ (e.vw ≠ 0 → e.j < 64)) : ev u (vw X e) = io X (km (.ofNat e.co) (if e.vw = 0 then T e.w &&& bm e.j else bU (tb (T e.w) e.j))) := by
  rw [vw, map_smul, io_km g, smul_eq_mul]; refine congrArg _ ?_; split
  · rw [map_sum]; exact sum_congr rfl fun z m => by have m := mem_range.mp m; rw [map_smul, ev_bt u ⟨b.1, m⟩, h _ _ m, tb_and, bK_and, smul_eq_mul]; ring
  · rw [ev_bt u ⟨b.1, b.2 ‹_›⟩, h _ _ (b.2 ‹_›), io_bU]
theorem t_zero {L : Tab} {i} {e : Pd} (h : L.word i e.w e.src = 0) : io X (L.term i e) = 0 := by rw [Tab.term, h, io_km g]; split <;> simp [tb_zero, io_bU, bK, io_0]
theorem sum_ok {L : Tab} {i u v} (a : Hold u (L.T i)) (b : Hold v (L.nx i)) : ∀ l : List Pd, (∀ e ∈ l, e.w < 512 ∧ (e.vw ≠ 0 → e.j < 64)) →
    io X (L.sum i l) = ev u (sv X 0 l) + ev v (sv X 1 l) + io X (Tab.sum ⟨0, fun _ _ => 0, L.X, L.pk, QuadByteHash.p12⟩ 0 l)
  | [], _ => by simp [sv, Tab.sum]
  | e :: l, h => by
    have : io X (L.term i e) = ev u (if e.src = 0 then vw X e else 0) + ev v (if e.src = 1 then vw X e else 0) + io X (Tab.term ⟨0, fun _ _ => 0, L.X, L.pk, QuadByteHash.p12⟩ 0 e) := by
      have x := vw_ok g a (h e (.head _)); have y := vw_ok g b (h e (.head _))
      obtain ⟨_, _, _, s, _⟩ := e
      match s with
      | 0 => rw [t_zero g (i := 0) rfl, if_pos rfl, if_neg zero_ne_one, map_zero, add_zero, add_zero]; exact x.symm
      | 1 => rw [t_zero g (i := 0) rfl, if_neg one_ne_zero, if_pos rfl, map_zero, zero_add, add_zero]; exact y.symm
      | 2 | 3 | 4 | 5 | _ + 6 => simp; rfl
    show io X (_ ^^^ L.sum i l) = ev u (_ + sv X 0 l) + ev v (_ + sv X 1 l) + io X (_ ^^^ Tab.sum _ 0 l)
    rw [io_xor, io_xor, map_add, map_add, this, sum_ok a b l fun x m => h x (.tail _ m)]; ring
theorem sum_z {x pk} : ∀ l : List Pd, (∀ e ∈ l, e.src < 3) → io X (Tab.sum ⟨0, fun _ _ => 0, x, pk, QuadByteHash.p12⟩ 0 l) = 0
  | [], _ => io_0
  | e :: l, h => by
    show io X (_ ^^^ Tab.sum _ 0 l) = _
    rw [io_xor, sum_z l fun x m => h x (.tail _ m), t_zero g (by have := h e (.head _); generalize e.src = s at this; interval_cases s <;> rfl), add_zero]
/-- The rows give the relation, given that the words w are bits (V's rows make them so) and the flags of x are 0 or 1 -/
theorem holds {r j pk cd x} {w : ℕ → ℕ → F} (b : ∀ n i, Bit (w n i)) (hb : ∀ j < 8, port x (11 + 6 * j) = 0 ∨ port x (11 + 6 * j) = 1) (h : (hcChild X Y r j pk cd).Rows x w) : (tabOf (r + j) pk x w).Holds := by
  set L := tabOf (r + j) pk x w
  have H : ∀ n, Hold (w n) (L.T n) := fun n a z l => by
    rw [show tb (L.T n a) z = _ from tb_ofB _ z 64 le_rfl]; obtain e | e := b n (z + 64 * a) <;> simp [e, l, bK]
  have wd : ∀ q < 128, ∀ n < 2 ^ (r + j), ∀ k < 3, ∑ c ∈ range 3, Y ^ c * io X ((if L.sum n (pk8 0 q 0) = 1 then L.sum n (pk8 1 q (3 * k + c)) ^^^ (if q / 16 ≤ 4 then lim (L.out n (q % 16)) (3 * k + c) else 0) else 0) ^^^ L.sum n (pk8 2 q (3 * k + c))) +
      (∑ m ∈ range (2 ^ (r + j)), ev (w m) (s3 X Y 2 2 k q) + if k = 0 ∧ q = 47 then ∑ j ∈ range 8, X ^ j * io X (port x (11 + 6 * j)) else 0) = 0 := fun q l n u k v => by
    have e := h k v n u q (by omega)
    have N : Hold (if n + 1 < 2 ^ (r + j) then w (n + 1) else 0) (L.nx n) := fun a z l => by
      rw [Tab.nx]; show _ = bK (tb (if n + 1 < 2 ^ (r + j) then _ else _) z); split; exacts [H _ a z l, by simp [tb_zero, bK]]
    have s := fun t ka => sum_ok g (H n) N (pk8 t q ka) fun e m => have := facts _ (pk8_mem m).2; ⟨this.1, this.2.1⟩
    have a0 := fun e (m : e ∈ pk8 0 q 0) => a_bits _ (pk8_mem m).2 (by omega)
    obtain ⟨β, a⟩ := a_bit L n _ fun e m => ⟨(a0 e m).2.1, (a0 e m).2.2.2⟩
    have a1 := s 0 0
    rw [a, io_bU, sv0 (s := 1) fun e m => by rw [(a0 e m).2.2.1]; omega, sum_z g _ fun e m => by rw [(a0 e m).2.2.1]; omega, map_zero, add_zero, add_zero] at a1
    have o : dt ((hcChild X Y r j pk cd).ou k) ((hcChild X Y r j pk cd).st (w n) (q % 16) 12) = ∑ c ∈ range 3, Y ^ c * io X (lim (L.out n (q % 16)) (3 * k + c)) := by
      rw [dt, sum_product, sum_congr rfl (g := fun a => if a < 4 ∧ a / 3 = k then Y ^ (a % 3) * io X (lim (L.out n (q % 16)) a) else 0) fun a _ => by
        simp only [RlS.ou]; split; swap; simp
        rw [io, mul_sum]; exact sum_congr rfl fun z m => by rw [p12_ok (L := L) rfl (H n) _ ⟨rfl, rfl⟩ _ a (And.left ‹_›) z (mem_range.mp m), mul_assoc]; rfl]
      interval_cases k <;> simp [sum_range_succ, lim, io_0]
    replace e : mle (rzl X 6) (fun _ => ev (w n) (sv X 0 (pk8 0 q 0)) * (ev (w n) (s3 X Y 0 1 k q) + ∑ c ∈ range 3, Y ^ c * io X (Tab.sum ⟨0, fun _ _ => 0, L.X, L.pk, QuadByteHash.p12⟩ 0 (pk8 1 q (3 * k + c))) +
        (if q / 16 ≤ 4 then 1 else 0) * dt ((hcChild X Y r j pk cd).ou k) ((hcChild X Y r j pk cd).st (w n) (q % 16) 12)) + ev (w n) (s3 X Y 0 2 k q) + ev (if n + 1 < 2 ^ (r + j) then w (n + 1) else 0) (s3 X Y 1 2 k q) +
        ∑ m ∈ range (2 ^ (r + j)), ev (w m) (s3 X Y 2 2 k q)) + (if k = 0 ∧ q = 47 then ∑ j ∈ range 8, X ^ j * io X (port x (11 + 6 * j)) else 0) = 0 := by
      refine Eq.trans (congrArg (· + _) (congrArg _ (funext fun z => ?_))) e
      simp only [RlS.tb, show ∀ a b, (hcChild X Y r j pk cd).C a b z q = s3 X Y a 2 b q from fun _ _ => if_pos l, show (hcChild X Y r j pk cd).A z q = _ from if_pos l, show (hcChild X Y r j pk cd).B k z q = _ from if_pos l, show (hcChild X Y r j pk cd).P x k q = _ from if_pos l]
      refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
      show _ = if n + 1 < 2 ^ (r + j) then _ else _; split; rfl; simp [ev_ap, ip]
    rw [RlS.mc, o, ← a1] at e
    rw [← e, ← add_assoc]; congr 2
    simp only [s3, map_sum, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib, a, bU_one]
    refine sum_congr rfl fun c _ => ?_
    rw [io_xor, io_ite, io_xor, s 1, s 2, sv0 (s := 1) (l := pk8 1 _ _) fun e m => (facts _ (pk8_mem m).2).2.2.1 (by have := (pk8_mem m).1; omega), sum_z g (pk8 2 _ _) fun e m => (facts _ (pk8_mem m).2).2.2.2 (by omega), map_zero]
    split; ring; rw [io_0]; ring
  have p47 : pk8 0 47 0 = [] ∧ ∀ ka < 9, pk8 2 47 ka = if ka = 0 then [⟨275, 0, 255, 2, 1⟩] else [] := by decide +kernel
  have z47 : ∀ n y, ∀ ka < 9, ((if L.sum n (pk8 0 47 0) = 1 then y else 0) ^^^ L.sum n (pk8 2 47 ka)) = 0 := fun n y ka l => by rw [p47.1, p47.2 ka l]; split_ifs with a <;> first | exact absurd a zero_one.mp | rfl | exact (by decide +kernel : (0 : U) ^^^ (km (.ofNat 1) (0 &&& bm 255) ^^^ 0) = 0)
  have bt : ∀ n < 2 ^ (r + j), ∀ p < 384, ∀ z < 64, let y := @br Bool ⟨xor⟩ ⟨false⟩ (fun k z => (vU (L.T n) k).toBitVec.getLsbD z) (fun a z => tb (L.T n a) z) p z; (y.1 && y.2.1) = y.2.2 := fun n u p l z v => by
    have e := h 0 (by omega) n u (128 + p) (by omega)
    obtain ⟨l6, c, c0, c1⟩ := rz_eq 6 X fun e => absurd (io_inj g (a := eb 0 ^^^ eb 1) (by rwa [io_xor, io_eb (by omega), io_eb (by omega), pow_zero, pow_one])) (by decide)
    refine (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ (bits0 g (β := fun z => let y := @br Bool ⟨xor⟩ ⟨false⟩ (fun k z => (vU (L.T n) k).toBitVec.getLsbD z) (fun a z => tb (L.T n a) z) p z; (y.1 && y.2.1) ^^ y.2.2) ((mul_eq_zero.mp (Eq.trans ?_ e)).resolve_left c0) z v)
    simp only [Tb.err, RlS.tb, hcChild, show ¬ 128 + p < 128 by omega, show ¬ (128 + p) / 2 ^ 4 ≤ 4 by omega, show 128 + p ≠ 47 by omega, if_false, if_true, and_self, and_false, one_ne_zero, false_and, two_ne_zero, Nat.add_sub_cancel_left,
      zero_mul, add_zero, show ∀ u : ℕ → F, ip 15 0 u = 0 from fun u => map_zero (ev u), ite_self, sum_const_zero, mle_eq, l6, mul_sum, ip.eq_1 6]
    refine sum_congr rfl fun z m => ?_
    have m := mem_range.mp m
    have := @br_map _ Bool _ _ ⟨xor⟩ ⟨false⟩ (fun a b => ev (w n) a = bK b) (map_zero _) (fun a b => (map_add ..).trans ((congrArg₂ _ a b).trans (bK_xor ..).symm)) _ _ _ _ (hv_ok (H n)) (fun a s z t => (ev_bt _ ⟨s, t⟩).trans (H n a z t)) p z ⟨l, m⟩
    rw [c1 z m, bK_xor, bK_and, ← this.1, ← this.2.1, ← this.2.2, mul_assoc]; rfl
  refine ⟨fun n u a la q lq ka lk => xor0.mp ?_, xor0.mp (io_inj g ?_), fun n u => ⟨vU (L.T n), by rw [vU, nv, dif_neg (by omega)]; rfl, fun k l => by rw [vU, nv, dif_neg (by omega), if_neg (by omega)]; rfl, fun e m => ?_, fun e m => ?_⟩, fun n u s ls k lk => ?_⟩
  · have pk : ∀ t, ∀ k < 8, pl t a q k = pk8 t (a + 16 * q) k := fun t k l => by rw [pk8, if_pos l, (dm la q).1, (dm la q).2]
    rw [pk _ _ (by omega), pk _ _ lk, pk _ _ lk]
    by_cases e : a + 16 * q = 47; exact e ▸ z47 n _ ka (by omega)
    have := wd (a + 16 * q) (by omega) n u (ka / 3) (by omega)
    rw [if_neg (mt And.right e), show s3 X Y 2 2 _ _ = 0 from sum_eq_zero fun c _ => by
      rw [sv0 fun x m z => by have := (pk8_mem m).1; have := congrArg Prod.fst (sum_alone _ (pk8_mem m).2 (.inl z)); dsimp only at this; omega, smul_zero]] at this
    have := g.ind _ (by simpa only [map_zero, sum_const_zero, add_zero] using this) (ka % 3) (by omega)
    rwa [Nat.div_add_mod, (dm la q).1, (dm la q).2] at this
  · have := wd 47 (by omega) 0 (by positivity) 0 (by omega)
    rw [sum_eq_zero fun c m => by rw [z47 _ _ _ (by have := mem_range.mp m; omega), io_0, mul_zero], zero_add, if_pos ⟨rfl, rfl⟩] at this
    rw [io_xor, ← this]; congr 1
    · show io X (L.stSum (2 ^ (r + j))) = _; generalize 2 ^ (r + j) = n
      induction n with
      | zero => exact io_0
      | succ n ih => rw [Tab.stSum, io_xor, ih, sum_range_succ, add_comm]; simp [s3, sum_range_succ, p47.2, sv, vw_ok g (H n), bms, km_1]
    · have : ∀ n ≤ 8, io X (L.beW n) = ∑ j ∈ range n, X ^ j * io X (port x (11 + 6 * j)) := fun n l => by
        induction n with
        | zero => exact io_0
        | succ n ih =>
          rw [Tab.beW, io_xor, ih (by omega), sum_range_succ, add_comm, io_ite, io_eb (by omega), mul_comm, ← io_bU (X := X), Tab.be, show L.X = port x from rfl]
          obtain e | e := hb n l <;> rw [e] <;> rfl
      exact this 8 le_rfl
  · have : ∀ e ∈ nodes, nd e.1 = e ∧ 480 < e.1 ∧ e.2.1 < e.1 ∧ e.2.2.1 < e.1 ∧ e.2.2.2 ∈ [7, 8, 12, 16] := by decide +kernel
    rw [vU, nv, dif_pos (by rw [(this e m).1]; exact (this e m).2), (this e m).1]
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    have l' : i < 624 := l.trans_eq (by decide +kernel)
    have pz : ∀ i < 256, 240 ≤ i → adds.getD i (1, 1, 1) = (0, 0, 0) := by decide +kernel
    by_cases pd : 240 ≤ i ∧ i < 256
    · rw [← List.getD_eq_getElem _ (1, 1, 1) l, pz i pd.2 pd.1, show vU (L.T n) 0 = 0 by rw [vU, nv, dif_neg (by omega)]; rfl]; unfold AddRow; decide
    refine UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun z v => ?_)
    have := bt n u (i / 2) (by omega) (z + 32 * (i % 2)) (by omega)
    simp only [br, show i / 2 < 120 ∨ 128 ≤ i / 2 by omega, if_true, show 2 * (i / 2) + (z + 32 * (i % 2)) / 32 = i by omega, show (z + 32 * (i % 2)) % 32 = z by omega, List.getD_eq_getElem _ _ l] at this
    have sh : ∀ y : UInt32, (y <<< 1).toBitVec.getLsbD z = @shl Bool ⟨false⟩ y.toBitVec.getLsbD z := fun y => by
      rw [show (y <<< 1).toBitVec = y.toBitVec <<< 1 from rfl, BitVec.getLsbD_shiftLeft, shl]; cases z <;> simp [v, -BitVec.getLsbD_eq_getElem] <;> rfl
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, sh, UInt32.toBitVec_xor, BitVec.getLsbD_xor, show ∀ a b : BitVec 32, (a ^^^ b).getLsbD = fun z => a.getLsbD z ^^ b.getLsbD z from fun _ _ => funext fun _ => BitVec.getLsbD_xor]
    exact this
  · refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun z => ?_)
    by_cases v : z < 64; swap; exact (tb_hi _ (by omega)).trans (tb_hi _ (by omega)).symm
    have := bt n u (120 + 4 * s + k) (by omega) z v
    simp only [br, show ¬ (120 + 4 * s + k < 120 ∨ 128 ≤ 120 + 4 * s + k) by omega, if_false, show (120 + 4 * s + k - 120) / 4 = s by omega, show (120 + 4 * s + k) % 4 = k by omega] at this
    show tb _ z = tb _ z
    rw [tb_and, tb_xor, tb_xor, tb_xor, tb_carry _ _ _ v, apply_ite (tb · 63), tb_zero]; exact this
theorem num {r pk cd} (h : r = 10 ∨ r = 12) : (hcChild X Y r 2 pk cd).Num := by
  have : ∀ r ∈ [10, 12], (sg' r 2).Perm (List.range (r + 2 + 4)) ∧ (sg r 2).length = r + 2 + 4 ∧ pick 0 (sg r 2) (sg' r 2) = List.range (r + 2 + 4) ∧ (kap r 2).Perm (List.range (10 + (r + 2))) := by decide
  exact ⟨g.y, rfl, this r (by simpa using h)⟩
#print axioms holds
#print axioms num
end LedgerRules.ChainCircuits.ChildRowRelation
