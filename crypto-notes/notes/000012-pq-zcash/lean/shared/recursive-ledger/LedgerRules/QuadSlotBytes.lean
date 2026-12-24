import LedgerRules.QuadHistorySlot
import LedgerRules.ByteHash
import LedgerRules.SafeNum
import LedgerRules.LiveGap
import Words.Keccak
/-! Byte instance of the history slot hQuad: file hashes by TurboSHAKE128 (one Keccak-p[1600,12] call), Nf split at the
    chaining value; the served form of a read row. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
namespace QuadByteHash
/-- KECCAK-p[1600, 12] of FIPS 202: 21 rate lanes in (pad included), capacity 0, four lanes out -/
def p12 (l : List UInt64) : W4 :=
  let a := Words.keccakP 12 fun i => if i < 21 then (l.getD i 0).toBitVec else 0
  ⟨.ofBitVec a[0]!, .ofBitVec a[1]!, .ofBitVec a[2]!, .ofBitVec a[3]!⟩
/-! The form on machine words, which proofs compute with and compiled programs run. -/
namespace Fast
def rc : Array UInt64 := #[0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A, 0x8000000080008081,
  0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def rot : Array UInt64 := #[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
@[inline] def rl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))   -- shifts are mod 64
def round (a : Array UInt64) (k : UInt64) : Array UInt64 :=
  let c := Array.ofFn (n := 5) fun x => a[x.1]! ^^^ a[x.1+5]! ^^^ a[x.1+10]! ^^^ a[x.1+15]! ^^^ a[x.1+20]!
  let b := Array.ofFn (n := 25) fun j => let i := (j.1%5 + 3*(j.1/5)) % 5 + 5*(j.1%5)
    rl (a[i]! ^^^ c[(i+4)%5]! ^^^ rl c[(i+1)%5]! 1) rot[i]!
  (Array.ofFn (n := 25) fun i => b[i.1]! ^^^ (~~~b[i.1/5*5 + (i.1+1)%5]! &&& b[i.1/5*5 + (i.1+2)%5]!)).modify 0 (· ^^^ k)
def p12 (l : List UInt64) : W4 :=
  let a := rc.foldl round (Array.ofFn (n := 25) fun i => if i.1 < 21 then l.getD i.1 0 else 0); ⟨a[0]!, a[1]!, a[2]!, a[3]!⟩
open Agree Agree.Lanes in
theorem round_eq (a : Array UInt64) (k : UInt64) : ∀ j < 25, ∀ z < 64,
    ubit (round a k)[j]! z = Lanes.round (fun j => ubit a[j]!) k.toNat j z := by
  have ro : ∀ j < 25, rot[j]! = .ofNat (Keccak.offsets.getD j 0) := by decide
  refine word_round (fun x r => rl x (.ofNat r)) (fun x r hr z hz => ubit_rot_ofNat x hr (toNat_sub hr) hz) (fun _ _ => rfl)
    (fun _ _ => rfl) fun j hj => ?_
  have h1 : j / 5 * 5 + (j + 1) % 5 < 25 := by omega
  have h2 : j / 5 * 5 + (j + 2) % 5 < 25 := by omega
  have m (x) : x % 5 < 5 := by omega
  rw [round, getElem!_modify _ _ (by simpa using hj)]
  simp only [← ro _ (source_lt _), getElem!_ofFn _ hj, getElem!_ofFn _ h1, getElem!_ofFn _ h2, getElem!_ofFn _ (m _)]
  rfl
end Fast
open Agree.Lanes in
@[csimp] theorem p12_eq_fast : @p12 = @Fast.p12 := by
  funext l
  have h := (foldl_eq (fun (a : Array UInt64) j => ubit a[j]!) _ _ (fun _ => True) (fun a k _ _ => ⟨trivial, Fast.round_eq a k⟩)
    (n := 12) (cs := Fast.rc.toList) (by decide) (by decide) (.ofFn (n := 25) fun i => if i.1 < 21 then l.getD i.1 0 else 0) trivial).2
  rw [Array.foldl_toList] at h
  rw [p12, Fast.p12]
  generalize Fast.rc.foldl Fast.round _ = a at h ⊢
  rw [← Words.eq_keccakP (l := (List.range 25).map fun j => a[j]!.toBitVec) (by rw [List.length_map, List.length_range])]
  · rfl
  · rw [Words.string_eq, ← str_congr (a := fun j => ubit (Array.ofFn (n := 25) fun i => if i.1 < 21 then l.getD i.1 0 else 0)[j]!)
      fun j hj _ _ => by rw [getElem!_ofFn _ hj]; split <;> rfl, ← h]
    exact str_congr fun j hj _ _ => by simp [hj, ubit]
-- RFC 9861: TurboSHAKE128(empty, 1F) begins 1E 41 5F 1C 59 83 AF F2
#guard (p12 (0x1F :: List.replicate 19 0 ++ [0x8000000000000000])).a == 0xF2AF83591C5F411E
end QuadByteHash

def l4 (x : W4) : List U := [x.a, x.b, x.c, x.d]
/-- last lanes: pos (7 B), then domain byte xor 0x80 -/
def posL : U := 0xab04000000000000
def posN : U := 0xab05000000000000
def posC (w lo f : U) : U := w + lo * 0x1000000 + f * 0x1000000000000 + 0xac00000000000000
/-- lanes of a call on tags 64, 65, 66; pk is the word that keys the tree calls (the chain id in the closed configuration) -/
def lanesQuad (pk : W4) (t : Nat) (xs : List W4) : List U :=
  if t = DomainTagNumber.record then l4 (xs.getD 0 .z) ++ ((xs.drop 2).flatMap l4 ++ [posC (xs.getD 1 .z).a (xs.getD 1 .z).b (xs.getD 1 .z).c])
  else l4 pk ++ (xs.flatMap l4 ++ [if t = DomainTagNumber.leaf then posL else posN])
structure WiredQuad (o : Ops W4) (pk : W4) (Kp : List U → W4) (Fin : W4 → U → W4) : Prop where
  lt : o.lt = W4.lt
  tree : ∀ (l : Nat) xs, o.H (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad) xs = Kp (l4 pk ++ (xs.flatMap l4 ++ [if l = 0 then posL else posN]))
  link : ∀ c w lo R f, linkQuad (val o) c w lo R f = Kp (l4 c ++ (R.flatMap l4 ++ [posC w lo f]))
  fin : ∀ P ka j, finOf (val o) P true ka j = Fin ka j
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4)
def kaB (mk : W4) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 64 0) (tagCv net chid DomainTagNumber.nf) mk .z
/-- last block: cv = ka, m_0 = j, counter 0, length 32, flags 10 -/
def finB (ka : W4) (j : U) : W4 := ByteBridge.cmp 0 (ByteBridge.lf 32 10) ka ⟨j, 0, 0, 0⟩ .z
def opsQuadK : Ops W4 := let b := opsB net chid
  { b with H := fun t xs =>
      if t = DomainTagNumber.leaf ∨ t = DomainTagNumber.quad ∨ t = DomainTagNumber.record then Kp (lanesQuad pk t xs)
      else if t = DomainTagNumber.ka then kaB net chid (xs.getD 0 .z)
      else if t = DomainTagNumber.fin then finB (xs.getD 0 .z) (xs.getD 1 .z).a else b.H t xs }
/-- The instance -/
def opsQuad : Ops W4 := opsQuadK net chid pk QuadByteHash.p12
theorem n2_quad (a b) : (val (opsQuadK net chid pk Kp)).n2 a b = ⟨a, b, 0, 0⟩ := pk_eq net chid a b 0 0
theorem opsQuad_other {t} (h : t < 64 ∨ 68 < t) (xs) : (opsQuadK net chid pk Kp).H t xs = (opsB net chid).H t xs := by
  simp only [opsQuadK, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka, DomainTagNumber.fin]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem opsQuad_wired : WiredQuad (opsQuadK net chid pk Kp) pk Kp finB := by
  refine ⟨rfl, fun l xs => ?_, fun c w lo R f => ?_, fun P ka j => ?_⟩
  · split <;> simp [opsQuadK, lanesQuad, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record]
  · unfold linkQuad; rw [show (val (opsQuadK net chid pk Kp)).pk w lo f ((val (opsQuadK net chid pk Kp)).cN 0) = ⟨w, lo, f, 0⟩ from pk_eq net chid w lo f 0]; simp [val, opsQuadK, lanesQuad]
  · simp only [finOf, ite_true, Alg.n]; rw [n2_quad]; simp [val, opsQuadK, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka, DomainTagNumber.fin]
theorem opsQuad_ka (mk) : kaOf (val (opsQuadK net chid pk Kp)) true mk = kaB net chid mk := by
  simp [kaOf, val, opsQuadK, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka]
theorem opsQuad_split {P : Par} (hP : P.Ok) : Split (opsQuadK net chid pk Kp) P true := by
  intro mk j
  rw [(opsQuad_wired net chid pk Kp).fin, opsQuad_ka]
  simp only [nfOf, uN, hP.on, Alg.z, Alg.n, n2_quad, Bool.false_eq_true, ite_false]
  refine Eq.trans ?_ (opsQuad_other net chid pk Kp (t := DomainTagNumber.nf) (.inl (by decide)) _).symm
  refine Eq.trans ?_ (hashT_short net chid (by simp) (by simp)).symm
  simp only [ByteBridge.chunk, finB, kaB, val, W4.z]
theorem opsQuad_ends : Ends (opsQuadK net chid pk Kp) := by
  have z : zero (opsQuadK net chid pk Kp) = ⟨0, 0, 0, 0⟩ := pk_eq net chid 0 0 0 0
  have u : oneQuad (val (opsQuadK net chid pk Kp)) = ⟨0-1, 0-1, 0-1, 0-1⟩ := pk_eq net chid _ _ _ _
  have e : (opsQuadK net chid pk Kp).lt = W4.lt := rfl
  have a : W4.toNat ⟨0, 0, 0, 0⟩ = 0 := by decide
  have b : W4.toNat ⟨0-1, 0-1, 0-1, 0-1⟩ = 2^256 - 1 := by decide
  intro x
  have := x.toNat_lt
  rw [z, u, e, W4.lt_iff, W4.lt_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => by have := mt W4.toNat_inj h; omega, fun h => by have := mt W4.toNat_inj h; omega⟩
theorem opsQuad_num : Safe.NumInj (opsQuadK net chid pk Kp) := fun _ _ a b e => num_inj net chid a b e
theorem opsQuad_ord : Gap.Ord (opsQuadK net chid pk Kp).lt := by
  have e : (opsQuadK net chid pk Kp).lt = W4.lt := rfl
  rw [e]
  refine ⟨fun a => by simp [W4.lt_iff], fun a b c => by simp only [W4.lt_iff, decide_eq_true_eq]; omega, fun a b n => ?_⟩
  have : a.toNat ≠ b.toNat := fun h => n (W4.toNat_inj h)
  simp only [W4.lt_iff, decide_eq_true_eq]; omega

/-- calls in range: four words; a record has w, lo < 2^24, f < 2^8 -/
inductive WfQuad : Nat → List W4 → Prop
  | leaf (a b c d) : WfQuad DomainTagNumber.leaf [a, b, c, d]
  | node (a b c d) : WfQuad DomainTagNumber.quad [a, b, c, d]
  | link (p a b c d) (w lo f : U) : w.toNat < 2^24 ∧ lo.toNat < 2^24 ∧ f.toNat < 2^8 → WfQuad DomainTagNumber.record [p, ⟨w, lo, f, 0⟩, a, b, c, d]
theorem posC_nat {w lo f : U} (a : w.toNat < 2^24 ∧ lo.toNat < 2^24 ∧ f.toNat < 2^8) :
    (posC w lo f).toNat = w.toNat + lo.toNat * 2^24 + f.toNat * 2^48 + 0xac * 2^56 := by
  simp only [posC, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
theorem w4_ext {x y : W4} : x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d := by cases x; cases y; simp
theorem posC_ne {w lo f : U} (a : w.toNat < 2^24 ∧ lo.toNat < 2^24 ∧ f.toNat < 2^8) : posC w lo f ≠ posL ∧ posC w lo f ≠ posN := by
  have l : posL.toNat < 0xac * 2^56 ∧ posN.toNat < 0xac * 2^56 := by decide
  have := posC_nat a
  exact ⟨fun q => by rw [q] at this; omega, fun q => by rw [q] at this; omega⟩
theorem lanes_tree (t a b c d) (h : t ≠ DomainTagNumber.record) :
    lanesQuad pk t [a, b, c, d] = [pk, a, b, c, d].flatMap l4 ++ [if t = DomainTagNumber.leaf then posL else posN] := by simp [lanesQuad, h]
theorem lanes_link (p a b c d w lo f) :
    lanesQuad pk DomainTagNumber.record [p, ⟨w, lo, f, 0⟩, a, b, c, d] = [p, a, b, c, d].flatMap l4 ++ [posC w lo f] := by simp [lanesQuad]
theorem five_inj {p a b c d p' a' b' c' d' : W4} {y y' : U} (e : [p, a, b, c, d].flatMap l4 ++ [y] = [p', a', b', c', d'].flatMap l4 ++ [y']) :
    (p = p' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d') ∧ y = y' := by
  simp [l4] at e; simp [w4_ext, e]
/-- The 21 lanes fix the call, across the three tags: a clash of calls is a clash of TurboSHAKE128 inputs. -/
theorem lanesQuad_inj {t t' xs xs'} (h : WfQuad t xs) (h' : WfQuad t' xs') (e : lanesQuad pk t xs = lanesQuad pk t' xs') :
    t = t' ∧ xs = xs' := by
  have ln : posL ≠ posN := by decide
  have l := fun a b c d => (lanes_tree pk DomainTagNumber.leaf a b c d (by decide)).trans (congrArg (_ ++ [·]) (ite_eq_left rfl))
  have n := fun a b c d => (lanes_tree pk DomainTagNumber.quad a b c d (by decide)).trans (congrArg (_ ++ [·]) (ite_eq_right (by decide)))
  cases h <;> cases h' <;> simp only [l, n, lanes_link] at e <;> obtain ⟨⟨e0, rfl, rfl, rfl, rfl⟩, q⟩ := five_inj e
  · exact ⟨rfl, rfl⟩
  · exact (ln q).elim
  · exact ((posC_ne ‹_›).1 q.symm).elim
  · exact (ln q.symm).elim
  · exact ⟨rfl, rfl⟩
  · exact ((posC_ne ‹_›).2 q.symm).elim
  · exact ((posC_ne ‹_›).1 q).elim
  · exact ((posC_ne ‹_›).2 q).elim
  · rename_i w lo f a _ w' lo' f' a'
    have := posC_nat a; rw [q, posC_nat a'] at this
    obtain ⟨rfl, rfl, rfl⟩ : w = w' ∧ lo = lo' ∧ f = f' := by simp only [← UInt64.toNat_inj]; omega
    exact ⟨rfl, e0 ▸ rfl⟩
theorem lanesQuad_len {t xs} (h : WfQuad t xs) : (lanesQuad pk t xs).length = 21 := by cases h <;> rfl

/-! A read row as served (format byte 0): prev, w, lo, leaf number a, gap u, then the leaf and one block a level, the record last. -/
structure Served where
  prev : W4
  (w lo a u : U)
  ws : List W4        -- 4 (e + 2) words, e + 1 = depth of the file
  deriving DecidableEq
def Served.e (s : Served) : Nat := s.ws.length / 4 - 2
/-- the row at any d >= e, on any m; blocks above the record repeat it -/
def Served.row (s : Served) (d m : Nat) (ka : W4) (go : Bool) (ex : Option Nat) : Row W4 U Bool :=
  ⟨(List.range (4*d+10)).map fun j => if j = 4*d+9 then ka else if j = 0 then s.prev else if j < 5 then s.ws.getD (j-1) .z
      else s.ws.getD (4 * min ((j-5)/4) s.e + 4 + (j-5)%4) .z, [s.lo, s.w, 0],
   (List.range (3*d+6+m)).map fun j => if 3*d+5 ≤ j then (if j = 3*d+5 then go else ex == some (j - (3*d+6)))
      else if j = 0 then true else if j < 3 then s.u.toNat == j
      else if 2*d+4 < j then decide (2*d+4 + s.e < j)
      else if j % 2 = 1 then s.a.toNat/4^((j-3)/2) % 2 == 1 else s.a.toNat/4^((j-3)/2) % 4 / 2 == 1, []⟩
def serve (o : Ops W4) (c : W4) (w lo : U) (ks : List W4) (i : Nat) : Served :=
  ⟨c, w, lo, .ofNat (i/3), .ofNat (i%3), (List.range (4 * depQuad ks + 8)).map fun k =>
    if k < 4 then seqQuad o ks (3*(i/3) + k) else nodeQuad o ks ((k-4)/4) (4*(i/3/4^((k-4)/4)/4) + k%4)⟩
theorem Served.row_shape (s : Served) (d m ka go ex) : (s.row d m ka go ex).shape = (4*d+10, 3, 3*d+6+m, 0) := by
  simp [Served.row, Row.shape]
/-- the served row is the builder's row, whatever d, m -/
theorem serve_row (o : Ops W4) (c w lo ks i d m ka go ex) (h : i < 2^64) :
    (serve o c w lo ks i).row d m ka go ex = mkRowQuad o d m c ka w lo go ex ks i := by
  have e : (serve o c w lo ks i).e = depQuad ks := by simp [Served.e, serve]; omega
  have a : (serve o c w lo ks i).a.toNat = i / 3 := by simp only [serve, UInt64.toNat_ofNat']; omega
  have u : (serve o c w lo ks i).u.toNat = i % 3 := by simp only [serve, UInt64.toNat_ofNat']; omega
  have g : ∀ k, k < 4 * depQuad ks + 8 → (serve o c w lo ks i).ws.getD k .z =
      if k < 4 then seqQuad o ks (3*(i/3) + k) else nodeQuad o ks ((k-4)/4) (4*(i/3/4^((k-4)/4)/4) + k%4) := fun k l => by
    simp [serve, List.getD_eq_getElem?_getD, l]
  simp only [Served.row, mkRowQuad, e, a, u]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  split; · rfl
  split; · rfl
  split
  · rw [g _ (by omega), ite_eq_left (by omega)]
  · rw [g _ (by omega), ite_eq_right (by omega)]
    generalize min ((j-5)/4) (depQuad ks) = l
    rw [show (4*l+4+(j-5)%4-4)/4 = l by omega, show (4*l+4+(j-5)%4)%4 = (j-5)%4 by omega]
/-- wire form: 64-bit little-endian lanes (8 B each, as W4.bytes) -/
def Served.enc (s : Served) : List U := l4 s.prev ++ ([s.w, s.lo, s.a, s.u] ++ s.ws.flatMap l4)
def unl : List U → Option (List W4)
  | [] => some []
  | a :: b :: c :: d :: r => (unl r).map (⟨a, b, c, d⟩ :: ·)
  | _ => none
def Served.dec (l : List U) : Option Served := match unl l with
  | some (p :: h :: ws) => some ⟨p, h.a, h.b, h.c, h.d, ws⟩
  | _ => none
theorem unl_l4 : ∀ ws : List W4, unl (ws.flatMap l4) = some ws
  | [] => rfl
  | x :: r => by simp [l4, unl, show unl (r.flatMap fun x => [x.a, x.b, x.c, x.d]) = some r from unl_l4 r, unl_l4 r]
theorem Served.dec_enc (s : Served) : dec s.enc = some s := by
  have : unl s.enc = _ := unl_l4 (s.prev :: ⟨s.w, s.lo, s.a, s.u⟩ :: s.ws)
  unfold dec; rw [this]
def Served.bytes (s : Served) : List UInt8 := (s.prev :: ⟨s.w, s.lo, s.a, s.u⟩ :: s.ws).flatMap W4.bytes
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.opsQuad_split
#print axioms LedgerRules.ChainCircuits.lanesQuad_inj
#print axioms LedgerRules.ChainCircuits.serve_row
