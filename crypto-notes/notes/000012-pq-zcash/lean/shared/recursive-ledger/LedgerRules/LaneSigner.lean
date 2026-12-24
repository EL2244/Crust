import LedgerRules.LaneSha256
import Forms.Slh128f
/-! The signer of the transparent pool, SLH-DSA-SHA2-128f of FIPS 205 (pure), and a form that compiled programs run. -/
namespace LedgerRules.ChainCircuits.TransparentLane.StatelessSigner
open Standards hiding Bytes
open Standards.Fips205
attribute [local instance] SLH_DSA_SHA2_128f
def std (x : Bytes) : Standards.Bytes := x.map (·.toBitVec)
def word (x : Bytes) : Option (𝔹 16) := if h : x.length = 16 then some (first 16 (std x) (by simp [std, h])) else none
theorem fits_std {ctx msg : Bytes} (h : 82 + ctx.length + msg.length < 2 ^ 61) : fits (2 + (std ctx).length + (std msg).length) :=
  decide_eq_true (show 64 + 16 + _ < _ by simp only [std, List.length_map]; omega)
/-- The public key. Seeds that are not 16 bytes give the empty string. -/
def keygen (ss ps : Bytes) : Bytes := ((slh_keygen (word ss) (some 0) (word ps)).map (·.2.bytes.toList.map .ofBitVec)).getD []
/-- Hedged by `rnd` if it has 16 bytes, else deterministic. Inputs that the standard refuses give the empty string. -/
def sign (ss prf pk ctx msg rnd : Bytes) : Bytes :=
  if h : 82 + ctx.length + msg.length < 2 ^ 61 then Option.getD (dflt := []) do
    let SK : PrivateKey := ⟨← word ss, ← word prf, ← PublicKeyCheck (std pk)⟩
    let SIG ← slh_sign (std msg) (std ctx) SK ((word rnd).elim .deterministic (.hedged <| some ·)) (fits_std h)
    return SIG.toList.map .ofBitVec
  else []
def verify (pk ctx msg sg : Bytes) : Bool :=
  if h : 82 + ctx.length + msg.length < 2 ^ 61 then
    (PublicKeyCheck (std pk)).any (slh_verify (std msg) (std sg) (std ctx) · (fits_std h)) else false
namespace Fast
open TransparentLane.Fast
def be (k n : Nat) : Bytes := (Codec.toLE k n).reverse
def num (b : Bytes) : Nat := Codec.ofLE b.reverse
abbrev Mid := Array UInt32
def mid (ps : Bytes) : Mid := shaBlk shaIV (ps ++ List.replicate 48 0).toArray 0
def th (m : Mid) (l t ty a b c : Nat) (x : Bytes) : Bytes := (shaFrom m 64 (be 1 l ++ be 8 t ++ be 1 ty ++ be 4 a ++ be 4 b ++ be 4 c ++ x)).take 16
def chain (m : Mid) (l t kp i : Nat) (x : Bytes) (s n : Nat) : Bytes := (List.range n).foldl (fun x j => th m l t 0 kp i (s + j) x) x
def digits (x : Bytes) : List Nat := let d := x.flatMap fun b => [b.toNat / 16, b.toNat % 16]; let c := (d.map (15 - ·)).sum; d ++ [c / 256, c / 16 % 16, c % 16]
def cut (n : Nat) (x : Bytes) : List Bytes := (List.range (x.length / n)).map fun i => (x.drop (n * i)).take n
def node (leaf : Nat → Bytes) (up : Nat → Nat → Bytes → Bytes) : Nat → Nat → Bytes
  | 0, i => leaf i | z + 1, i => up (z + 1) i (node leaf up z (2 * i) ++ node leaf up z (2 * i + 1))
def climb (up : Nat → Nat → Bytes → Bytes) (i : Nat) (x : Bytes) (au : List Bytes) : Bytes :=
  au.zipIdx.foldl (fun x (s, z) => up (z + 1) (i >>> (z + 1)) (if i >>> z % 2 = 0 then x ++ s else s ++ x)) x
def wleaf (m : Mid) (ss : Bytes) (l t kp : Nat) := th m l t 1 kp 0 0 ((List.range 35).flatMap fun i => chain m l t kp i (th m l t 5 kp i 0 ss) 0 15)
def rawKeygen (ss ps : Bytes) : Bytes := let m := mid ps; ps ++ node (wleaf m ss 21 0) (th m 21 0 2 0) 3 0
def split (r pk msg : Bytes) : List Nat × Nat × Nat := let sd := r ++ pk.take 16 ++ sha (r ++ pk ++ msg); let d := sha (sd ++ be 4 0) ++ sha (sd ++ be 4 1)
  ((List.range 33).map fun i => num (d.take 25) >>> (194 - 6 * i) % 64, num ((d.drop 25).take 8) % 2 ^ 63, (d.getD 33 0).toNat % 8)
def fromSig (m : Mid) (l t lf : Nat) (x : Bytes) (p : List Bytes) : Bytes := climb (th m l t 2 0) lf
  (th m l t 1 lf 0 0 (((digits x).zip p).zipIdx.flatMap fun ((d, s), i) => chain m l t lf i s d (15 - d))) (p.drop 35)
def forsPk (m : Mid) (t lf : Nat) (ix : List Nat) (f : List Bytes) : Bytes := th m 0 t 4 lf 0 0 ((ix.zip f).zipIdx.flatMap fun ((j, s), i) =>
  climb (th m 0 t 3 lf) (64 * i + j) (th m 0 t 3 lf 0 (64 * i + j) (s.take 16)) (cut 16 (s.drop 16)))
def pre (ctx msg : Bytes) : Bytes := 0 :: .ofNat ctx.length :: ctx ++ msg
def rawSign (ss prf pk ctx msg rnd : Bytes) : Bytes := let m := mid (pk.take 16); let M := pre ctx msg
  let pad (x : UInt8) := (prf ++ List.replicate 48 0).map (· ^^^ x); let r := (sha (pad 0x5c ++ sha (pad 0x36 ++ rnd ++ M))).take 16
  let (ix, t, lf) := split r pk M; let sk (j : Nat) := th m 0 t 6 lf 0 j ss
  let f := ix.zipIdx.map fun (j, i) => sk (64 * i + j) ++ (List.range 6).flatMap fun z => node (fun j => th m 0 t 3 lf 0 j (sk j)) (th m 0 t 3 lf) z ((64 * i + j) >>> z ^^^ 1)
  r ++ f.flatten ++ ((List.range 22).foldl (fun (o, x, t, lf) l =>
    let p := (digits x).zipIdx.map (fun (d, i) => chain m l t lf i (th m l t 5 lf i 0 ss) 0 d) ++ (List.range 3).map fun z => node (wleaf m ss l t) (th m l t 2 0) z (lf >>> z ^^^ 1)
    (o ++ p.flatten, fromSig m l t lf x p, t / 8, t % 8)) ([], forsPk m t lf ix f, t, lf)).1
def rawVerify (pk ctx msg sg : Bytes) : Bool := sg.length == 17088 && let m := mid (pk.take 16); let (ix, t, lf) := split (sg.take 16) pk (pre ctx msg)
  ((cut 608 (sg.drop 3712)).zipIdx.foldl (fun (x, t, lf) (p, l) => (fromSig m l t lf x (cut 16 p), t / 8, t % 8)) (forsPk m t lf ix (cut 112 ((sg.drop 16).take 3696)), t, lf)).1 == pk.drop 16
def keygen (ss ps : Bytes) : Bytes := if ss.length = 16 ∧ ps.length = 16 then rawKeygen ss ps else []
def sign (ss prf pk ctx msg rnd : Bytes) : Bytes :=
  if 82 + ctx.length + msg.length < 2 ^ 61 ∧ ss.length = 16 ∧ prf.length = 16 ∧ pk.length = 32 ∧ ctx.length ≤ 255 then
    rawSign ss prf pk ctx msg (if rnd.length = 16 then rnd else pk.take 16) else []
def verify (pk ctx msg sg : Bytes) : Bool :=
  82 + ctx.length + msg.length < 2 ^ 61 && pk.length = 32 && ctx.length ≤ 255 && rawVerify pk ctx msg sg
open Agree Agree.Slh Agree.Sha2

theorem be_u8 (k x) : Fast.be k x = u8 (Slh.be k x) :=
  eq_u8 (by rw [Fast.be, bytes8, List.map_reverse, ← bytes8, toLE_eq, Slh.be, toByte_eq, bytesBE,
    Vector.toList_reverse])

theorem num_u8 (X) : num (u8 X) = natOfBytesBE X := by
  rw [num, Codec.ofLE, u8, ← List.map_reverse, List.foldr_map]; rfl

theorem u8_append (X Y) : u8 (X ++ Y) = u8 X ++ u8 Y := List.map_append

theorem sha_u8 (X) : TransparentLane.Fast.sha (u8 X) = u8 (Slh.sha X) :=
  eq_u8 (by rw [TransparentLane.Fast.sha, shaFrom_eq _ Fips180.SHA256.H0 rfl, hashFrom_zero, bytes8_u8, Slh.sha])

theorem th_u8 (seed : 𝔹 16) (l t Y x y z X) :
    Fast.th (mid (u8 seed)) l t Y x y z (u8 X) = u8 (Slh.th seed l t Y x y z X) := by
  have e : u8 seed ++ List.replicate 48 0 = u8 (seed.toList ++ .replicate 48 0) := by simp [u8]
  rw [Fast.th, Slh.th, u8.eq_1 (List.take _ _), List.map_take, ← u8, Slh.sha, ← hashFrom_block _ (by simp), mid, e]
  simp only [be_u8, ← u8_append]
  refine congrArg _ (eq_u8 ?_)
  rw [shaFrom_eq _ _ (shaBlk_eq _ Fips180.SHA256.H0 rfl _ 0 (by simp [u8])), bytes8_u8, bytes8_u8]

theorem digits_u8 (X : Standards.Bytes) (hX : X.length = 16) (i) (hi : i < 35) :
    (digits (u8 X)).getD i 0 = digit (natOfBytesBE X) i := by
  have sum (X : Standards.Bytes) :
      ((X.flatMap fun b => [b.toNat / 16, b.toNat % 16]).map (15 - ·)).sum ≤ 30 * X.length := by
    induction X <;> simp_all; omega
  have := sum X
  rw [digit_bytes X hX i hi, digits, u8, List.flatMap_map]
  dsimp only
  rw [Nat.mod_eq_of_lt (a := _ / 256) (by omega)]; rfl

theorem cut_eq (n : Nat) (x : List UInt8) (k) (h : x.length / n = k) :
    cut n x = (List.range k).map fun i => (x.drop (n * i)).take n := by rw [cut, h]

/-- The note's functions under the state `m` after the seed, as a family. -/
abbrev lane (m : Mid) : Family (List UInt8) := .ofHash (Fast.th m) fun x i => (digits x).getD i 0

theorem climb_eq (m : Mid) (l t Y kp i x) (au : Nat → List UInt8) (h) :
    Fast.climb (Fast.th m l t Y kp) i x ((List.range h).map au) =
      (lane m).climb l t Y kp i x au h := by
  rw [Fast.climb, Family.climb, show ((List.range h).map au).zipIdx = (List.range h).map fun z => (au z, z) from
    List.ext_getElem (by simp) (by simp), List.foldl_map]
  simp only [Nat.shiftRight_eq_div_pow, apply_ite (Fast.th m l t Y kp _ _)]; rfl

theorem fromSig_eq (m : Mid) (l t lf) (x : List UInt8) (hx : x.length = 16) (g : Nat → List UInt8) :
    fromSig m l t lf x ((List.range 38).map g) = (lane m).layer l t lf x g := by
  have len : (digits x).length = 35 := by simp [digits, List.length_flatMap, List.map_const', hx]
  rw [fromSig, Family.layer, ← climb_eq, show ((digits x).zip ((List.range 38).map g)).zipIdx = (List.range 35).map
    fun i => (((digits x).getD i 0, g i), i) from List.ext_getElem (by simp [len]) fun i hi _ => by
      simp [len] at hi; simp [len, hi], List.flatMap_map]
  simp only [Fast.chain, Family.chain, List.range'_eq_map_range, List.foldl_map, List.flatMap_def]
  rfl

theorem forsPk_eq (m : Mid) (t lf) (ix : Nat → Nat) (S : List UInt8) (h : S.length = 17088) :
    forsPk m t lf ((List.range 33).map ix) (cut 112 ((S.drop 16).take 3696)) =
      (lane m).fors t lf ix fun j => (S.drop (16 * (1 + j))).take 16 := by
  rw [forsPk, cut_eq _ _ 33 (by simp [h]), List.zip_map', show ∀ f : Nat → Nat × List UInt8, ((List.range 33).map f).zipIdx =
    (List.range 33).map fun i => (f i, i) from fun f => List.ext_getElem (by simp) (by simp), List.flatMap_map,
    List.flatMap_def, Family.fors]
  refine congrArg (fun x : List (List UInt8) => Fast.th m 0 t 4 lf 0 0 x.flatten)
    (List.map_congr_left fun i hi => ?_)
  have := List.mem_range.1 hi
  dsimp only
  rw [← climb_eq, cut_eq _ _ 6 (by simp [h]; omega)]
  simp only [List.drop_take, List.take_take, List.drop_drop]
  refine congr (congrArg _ (congrArg _ ?_)) (List.map_congr_left fun j hj => ?_)
  · congr 2 <;> omega
  · have := List.mem_range.1 hj
    congr 2 <;> omega

theorem pre_u8 (M ctx : Standards.Bytes) (hc : ctx.length ≤ 255) :
    Fast.pre (u8 ctx) (u8 M) = u8 (Slh.be 1 0 ++ Slh.be 1 ctx.length ++ ctx ++ M) := by
  simp only [u8_append, ← be_u8]
  simp [Fast.pre, Fast.be, Codec.toLE, u8, Nat.mod_eq_of_lt (show ctx.length < 256 by omega)]

theorem split_u8 (R M : Standards.Bytes) (seed root : 𝔹 16) :
    Fast.split (u8 R) (u8 (seed.toList ++ root.toList)) (u8 M) =
      let D := hmsg R seed root M; ((List.range 33).map (index D), tree D, Slh.leaf D) := by
  generalize hD : hmsg R seed root M = D
  have e (i) : ((u8 D).getD i 0).toNat = (D.getD i 0).toNat := by
    simp only [u8, List.getD_eq_getElem?_getD, List.getElem?_map]; cases D[i]? <;> rfl
  rw [Fast.split, show (u8 (seed.toList ++ root.toList)).take 16 = u8 seed by
    rw [u8_append, List.take_left' (by simp [u8])]]
  simp only [be_u8, ← u8_append, sha_u8, ← List.append_assoc]
  rw [show Slh.sha _ ++ Slh.sha _ = D by simp only [← hD, hmsg, List.append_assoc], e]
  simp only [u8, ← List.map_take, ← List.map_drop]
  simp only [← u8.eq_1, num_u8]; rfl

/-- For contexts of at most 255 bytes, and messages that SHA-256 takes. -/
theorem rawVerify_eq (M SIG ctx : Standards.Bytes) (PK : PublicKey) (pre) (hc : ctx.length ≤ 255) :
    rawVerify (u8 PK.bytes) (u8 ctx) (u8 M) (u8 SIG) = slh_verify M SIG ctx PK pre := by
  have pk : PK.bytes.toList = PK.seed.toList ++ PK.root.toList := by simp [PublicKey.bytes]
  have seed : (u8 PK.bytes).take 16 = u8 PK.seed := by rw [pk, u8_append, List.take_left' (by simp [u8, n_eq])]
  have root : (u8 PK.bytes).drop 16 = u8 PK.root := by rw [pk, u8_append, List.drop_left' (by simp [u8, n_eq])]
  have flat (X : Standards.Bytes) : X.flatMap (fun b => [UInt8.ofBitVec b]) = u8 X := by simp [u8, List.flatMap_singleton', List.map_eq_flatMap]
  rw [slh_verify, if_neg (by omega), Bool.eq_iff_iff, sha2_verify_iff (fun b => [UInt8.ofBitVec b])
    (fun X Y e => by rw [← bytes8_u8 X, ← flat, e, flat, bytes8_u8]) _ _ _ _ (th' := Fast.th (mid (u8 PK.seed)))
    (digit' := fun x i => (digits x).getD i 0) (σ := fun j => ((u8 SIG).drop (16 * j)).take 16)
    (fun _ _ _ _ _ _ X _ => by rw [flat, flat, th_u8]) (fun X hX i hi => by rw [flat, digits_u8 X hX i hi])
    fun _ j _ => by rw [flat, u8, u8, List.map_take, List.map_drop], rawVerify, Bool.and_eq_true, beq_iff_eq, flat,
    show (u8 SIG).length = SIG.length from List.length_map _]
  refine and_congr_right fun hl => ?_
  have sp := split_u8 (SIG.take 16) (Slh.be 1 0 ++ Slh.be 1 ctx.length ++ ctx ++ M) PK.seed PK.root
  rw [← pre_u8 M ctx hc, ← pk, u8, List.map_take, ← u8] at sp
  generalize hmsg (SIG.take 16) PK.seed PK.root (Slh.be 1 0 ++ Slh.be 1 ctx.length ++ ctx ++ M) = D at sp ⊢
  have len : (u8 SIG).length = 17088 := (List.length_map _).trans hl
  have th16 (l t Y x y z X) : (Fast.th (mid (u8 PK.seed)) l t Y x y z X).length = 16 := by
    rw [eq_u8 (x := X) rfl, th_u8]; simp [u8, Slh.th, length_sha]
  have loop (L : List Nat) (hL : ∀ l ∈ L, l < 22) (x : List UInt8) (hx : x.length = 16) (t lf) : (L.foldl (fun s l =>
      (fromSig (mid (u8 PK.seed)) l s.2.1 s.2.2 s.1 (cut 16 ((((u8 SIG).drop 3712).drop (608 * l)).take 608)), s.2.1 / 8,
        s.2.1 % 8)) (x, t, lf)).1 = (L.foldl (fun s l => ((lane (mid (u8 PK.seed))).layer l s.2.1 s.2.2 s.1 fun j =>
          ((u8 SIG).drop (16 * (232 + 38 * l + j))).take 16, s.2.1 / 8, s.2.1 % 8)) (x, t, lf)).1 := by
    induction L generalizing x t lf with
    | nil => rfl
    | cons l L ih =>
      obtain ⟨h, hL⟩ := List.forall_mem_cons.1 hL
      rw [List.foldl_cons, List.foldl_cons, cut_eq _ _ 38 (by simp [len]; omega), List.map_congr_left
        (g := fun j => ((u8 SIG).drop (16 * (232 + 38 * l + j))).take 16) fun j hj => by
          have := List.mem_range.1 hj
          simp only [List.drop_take, List.take_take, List.drop_drop]; congr 2 <;> omega, fromSig_eq _ _ _ _ _ hx]
      refine ih hL _ ?_ _ _
      rw [Family.layer, Family.climb, List.range_succ (n := 2), List.foldl_append, List.foldl_cons, List.foldl_nil]
      split <;> exact th16 ..
  simp only [sp, seed, root, beq_iff_eq, forsPk_eq _ _ _ _ _ len, Family.root]
  rw [cut_eq _ _ 22 (by simp [len]), show ∀ f : Nat → List UInt8, ((List.range 22).map f).zipIdx =
    (List.range 22).map fun i => (f i, i) from fun f => List.ext_getElem (by simp) (by simp), List.foldl_map]
  exact iff_of_eq (congrArg (· = _) (loop _ (fun _ => List.mem_range.1) _ (th16 ..) _ _))

variable (ss seed : 𝔹 16)

theorem F_u8 (l t Y x y z) (a : 𝔹 16) :
    Fast.th (mid (u8 seed)) l t Y x y z (u8 a) = u8 (F seed (address l t Y x y z) a) := by
  rw [th_u8, ← sha2_F]; rfl

theorem H_u8 (l t Y x y z) (a b : 𝔹 16) :
    Fast.th (mid (u8 seed)) l t Y x y z (u8 a ++ u8 b) = u8 (H seed (address l t Y x y z) (a ++ b)) := by
  rw [← u8_append, th_u8, ← sha2_H]; rfl

theorem flatten_u8 {k m : Nat} (g : Fin k → 𝔹 m) (g' : Nat → List UInt8) (h : ∀ i : Fin k, g' i = u8 (g i)) :
    (List.range k).flatMap g' = u8 (Vector.ofFn g).flatten := by
  have : (Vector.ofFn g).flatten.toList = (List.ofFn g).flatMap (·.toList) := by
    simp [Vector.flatten, Vector.toList, List.flatMap_def, Function.comp_def]
  rw [this, u8, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) fun i hi _ => by simpa [u8] using h ⟨i, by simpa using hi⟩)

theorem T_u8 (l t Y x y z) {k : Nat} (M : 𝔹 (k * 16)) (h) :
    Fast.th (mid (u8 seed)) l t Y x y z (u8 M) = u8 (T k seed (address l t Y x y z) M h) := by
  rw [th_u8]
  refine congrArg _ (Eq.symm ((trunc_eq _ _ (by simp)).trans ?_))
  simp only [toList_c, toList_toByte_zero, Slh.th, List.append_assoc]; rfl

theorem steps_u8 (l t kp i s n) (X : 𝔹 16) :
    Fast.chain (mid (u8 seed)) l t kp i (u8 X) s n = u8 (steps seed l t 0 kp i s X n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fast.chain, List.range_succ, List.foldl_append, ← Fast.chain, ih, steps, ← F_u8]; rfl

theorem climb_u8 (l t Y x i) {k} (auth : Vector (𝔹 16) k) (au) (e : ∀ j (h : j < k), au j = u8 auth[j]) (X : 𝔹 16) (j hj) :
    Fast.climb (Fast.th (mid (u8 seed)) l t Y x) i (u8 X) ((List.range j).map au) =
      u8 (Fips205.climb seed l t Y x auth i X j hj) := by
  rw [climb_eq]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Family.climb, List.range_succ, List.foldl_append, ← Family.climb, ih (by omega), Fips205.climb, List.foldl_cons,
      List.foldl_nil, e j hj]
    split <;> exact H_u8 ..

theorem node_u8 (l t z i) : node (wleaf (mid (u8 seed)) (u8 ss) l t) (Fast.th (mid (u8 seed)) l t 2 0) z i =
    u8 (xmssNode ss seed l t i z) := by
  induction z generalizing i with
  | zero =>
    rw [node, wleaf, xmssNode, wots_pkGen_eq, Fips205.compress, ← T_u8]
    exact congrArg _ (flatten_u8 _ _ fun c => by rw [F_u8, steps_u8]; rfl)
  | succ z ih => rw [node, ih, ih, H_u8]; rfl

theorem rawKeygen_eq (prf : 𝔹 16) : rawKeygen (u8 ss) (u8 seed) = u8 (slh_keygen_internal ss prf seed).2.bytes := by
  rw [rawKeygen, node_u8, root_keygen, ← u8_append, PublicKey.bytes, Vector.toList_cast, Vector.toList_append]; rfl

theorem layer_u8 (l t) (lf : Fin (2 ^ h')) (X : 𝔹 16) :
    let p := (digits (u8 X)).zipIdx.map (fun (d, i) => Fast.chain (mid (u8 seed)) l t lf i
      (Fast.th (mid (u8 seed)) l t 5 lf i 0 (u8 ss)) 0 d) ++ (List.range 3).map fun z =>
        node (wleaf (mid (u8 seed)) (u8 ss) l t) (Fast.th (mid (u8 seed)) l t 2 0) z (lf.val >>> z ^^^ 1)
    p.flatten = u8 (xmss_sign X ss lf seed (address l t 0 0 0 0)) ∧
      fromSig (mid (u8 seed)) l t lf (u8 X) p = u8 (xmssNode ss seed l t 0 3) := by
  have len : (digits (u8 X)).length = 35 := by
    simp [digits, List.length_flatMap, List.map_const', show (u8 X).length = 16 by simp [u8]]
  have l35 : Fips205.len = 35 := (numbers rfl).2.2.2.2.2.2.2.2.2
  have dg (c : Fin Fips205.len) : (digits (u8 X)).getD c 0 = (wots_msg X)[c].val := by
    rw [digits_u8 _ (by simp) _ (l35 ▸ c.isLt), wots_msg_eq rfl]
  have zi : (digits (u8 X)).zipIdx = (List.range Fips205.len).map fun i => ((digits (u8 X)).getD i 0, i) :=
    List.ext_getElem (by simp [len, l35]) fun i hi _ => by simp [len] at hi; simp [len, hi]
  intro p
  constructor
  · rw [xmss_sign_eq, wots_sign_eq, Vector.toList_cast, Vector.toList_append, u8_append, List.flatten_append, zi,
      List.map_map, ← List.flatMap_def, ← List.flatMap_def]
    exact congr (congrArg _ (flatten_u8 _ _ fun c => by simp only [Function.comp, F_u8, steps_u8, dg]; rfl))
      (flatten_u8 _ _ fun c => by rw [node_u8, Nat.shiftRight_eq_div_pow])
  · rw [fromSig, List.drop_left' (by simp [len]), ← List.append_nil (digits _), List.zip_append (by simp),
      List.zip_nil_left, List.append_nil, show (List.zip _ _).zipIdx = (List.range Fips205.len).map fun i =>
        (((digits (u8 X)).getD i 0, Fast.chain (mid (u8 seed)) l t lf i
          (Fast.th (mid (u8 seed)) l t 5 lf i 0 (u8 ss)) 0 ((digits (u8 X)).getD i 0)), i) from
        List.ext_getElem (by simp [len, l35]) fun i hi _ => by simp [len] at hi; simp [len, hi], List.flatMap_map,
      flatten_u8 (fun c => steps seed l t 0 lf c 0 (secret ss seed l t lf c) 15) _ fun c => by
        have : (wots_msg X)[c].val < 16 := (wots_msg X)[c].isLt
        have e := steps_add seed l t 0 lf c 0 (secret ss seed l t lf c) (wots_msg X)[c] (15 - (wots_msg X)[c])
        rw [Nat.zero_add, Nat.add_sub_cancel' (by omega)] at e
        simp only [F_u8, steps_u8, dg, ← e]; rfl, T_u8 _ _ _ _ _ _ _ _ sizes.2.1,
      climb_u8 seed _ _ _ _ _ (.ofFn fun z : Fin 3 => xmssNode ss seed l t (lf / 2 ^ z.val ^^^ 1) z) _
        (fun z _ => by rw [node_u8, Nat.shiftRight_eq_div_pow, Vector.getElem_ofFn]) _ _ (Nat.le_refl _)]
    have := Fips205.climb_eq seed l t TREE 0 (xmssNode ss seed l t)
      (.ofFn fun z : Fin 3 => xmssNode ss seed l t (lf / 2 ^ z.val ^^^ 1) z) lf (fun _ _ => rfl)
      (fun _ hj => Vector.getElem_ofFn hj) 3 (Nat.le_refl _)
    rw [Nat.div_eq_of_lt (b := 2 ^ 3) lf.isLt] at this
    rw [← this, xmssNode, wots_pkGen_eq]; rfl

theorem fors_u8 (t lf) (D : 𝔹 m) :
    let sk (j : Nat) := Fast.th (mid (u8 seed)) 0 t 6 lf 0 j (u8 ss)
    let f := ((List.range 33).map (index D)).zipIdx.map fun (j, i) => sk (64 * i + j) ++ (List.range 6).flatMap fun z =>
      node (fun j => Fast.th (mid (u8 seed)) 0 t 3 lf 0 j (sk j)) (Fast.th (mid (u8 seed)) 0 t 3 lf) z
        ((64 * i + j) >>> z ^^^ 1)
    let A := address 0 t FORS_TREE lf 0 0
    f.flatten = u8 (fors_sign (Fips205.split D).1 ss seed A) ∧ forsPk (mid (u8 seed)) t lf ((List.range 33).map (index D)) f =
      u8 (fors_pkFromSig (fors_sign (Fips205.split D).1 ss seed A) (Fips205.split D).1 seed A) := by
  intro sk f A
  have nd (z i) : node (fun j => Fast.th (mid (u8 seed)) 0 t 3 lf 0 j (sk j))
      (Fast.th (mid (u8 seed)) 0 t 3 lf) z i = u8 (forsNode ss seed 0 t 3 lf i z) := by
    induction z generalizing i with
    | zero => simp only [node, sk, F_u8]; rfl
    | succ z ih => rw [node, ih, ih, H_u8]; rfl
  have lv := (split_eq rfl D).1
  have ef : f = (List.range 33).map fun i => u8 (PRF seed ss (address 0 t FORS_PRF lf 0 (64 * i + index D i))) ++
      u8 (Vector.ofFn fun z : Fin 6 => forsNode ss seed 0 t 3 lf ((64 * i + index D i) / 2 ^ z.val ^^^ 1) z).flatten :=
    List.ext_getElem (by simp [f]) fun i _ _ => by
      simp only [f, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, sk, F_u8]
      exact congrArg _ (flatten_u8 _ _ fun z => by rw [← Nat.shiftRight_eq_div_pow, ← nd]; simp only [sk, F_u8])
  constructor
  · rw [ef, fors_sign_eq, Vector.toList_cast, ← List.flatMap_def]
    exact flatten_u8 _ _ fun c => by rw [lv, ← u8_append, ← Vector.toList_append]; rfl
  · rw [fors_pkFromSig_fors_sign, ← T_u8, forsPk, ef, List.zip_map', show ∀ f : Nat → Nat × List UInt8,
      ((List.range 33).map f).zipIdx = (List.range 33).map fun i => (f i, i) from
      fun f => List.ext_getElem (by simp) (by simp), List.flatMap_map]
    refine congrArg _ (flatten_u8 _ _ fun c => ?_)
    have lt : index D c < 64 := Nat.mod_lt _ (by decide)
    dsimp only
    rw [List.take_left' (by simp [u8, n_eq]), List.drop_left' (by simp [u8, n_eq]), cut_eq _ _ 6 (by simp [u8, n_eq]), F_u8,
      climb_u8 seed _ _ _ _ _ (.ofFn fun z : Fin 6 => forsNode ss seed 0 t 3 lf ((64 * c + index D c) / 2 ^ z.val ^^^ 1) z)
        _ (fun z hz => ?_) _ _ (Nat.le_refl _)]
    · refine congrArg (fun x : 𝔹 16 => u8 x.toList) ((Fips205.climb_eq seed 0 t 3 lf (forsNode ss seed 0 t 3 lf) _ _
        (fun _ _ => rfl) (fun _ hj => Vector.getElem_ofFn hj) 6 (Nat.le_refl _)).trans ?_)
      rw [show (64 * c + index D c) / 2 ^ 6 = c by omega]; rfl
    · generalize Vector.ofFn _ = v
      rw [u8, ← List.map_drop, ← List.map_take, ← u8]
      refine congrArg _ (List.ext_getElem (by simp [n_eq]; omega) fun i hi _ => ?_)
      have : i < 16 := by simp at hi; omega
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      refine (Vector.getElem_flatten (n := 6) (m := 16) ..).trans ?_
      simp only [show (16 * z + i) / 16 = z by omega, show (16 * z + i) % 16 = i by omega]

/-- The hedged variant, for every key and random string, contexts of at most 255 bytes, and messages that SHA-256
takes. -/
theorem rawSign_eq (SK : PrivateKey) (M ctx : Standards.Bytes) (rnd : 𝔹 16) (pre) (hc : ctx.length ≤ 255) :
    some (rawSign (u8 SK.seed) (u8 SK.prf) (u8 SK.PK.bytes) (u8 ctx) (u8 M) (u8 rnd)) =
      (slh_sign M ctx SK (.hedged (some rnd)) pre).map (u8 ·.toList) := by
  obtain ⟨ss, prf, seed, root⟩ := SK
  have pk : (PublicKey.mk seed root).bytes.toList = seed.toList ++ root.toList := by simp [PublicKey.bytes]
  simp only [slh_sign, if_neg (Nat.not_lt.2 hc), Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some,
    Option.some.injEq, slh_sign_internal, Id.run_pure, address_zero, setTreeAddress_address, setTypeAndClear_address,
    setKeyPairAddress_address, Vector.toList_cast, Vector.toList_append, u8_append]
  have pad (c : UInt8) : (u8 prf ++ List.replicate 48 0).map (· ^^^ c) = u8 (Rfc2104.padded 64 prf c.toBitVec) := by
    simp [u8, Rfc2104.padded, n_eq]
  simp only [rawSign, pre_u8 M ctx hc, pk, show (u8 (seed.toList ++ root.toList)).take 16 = u8 seed by
    rw [u8_append, List.take_left' (by simp [u8, n_eq])], pad, ← u8_append, sha_u8]
  generalize hR : PRF_msg prf rnd _ _ = R
  rw [show (u8 (Slh.sha _)).take 16 = u8 R by rw [← hR, sha2_PRF_msg, u8, ← List.map_take, List.append_assoc]; rfl, split_u8]
  generalize hD : H_msg R seed root _ _ = D
  have cut (D : Standards.Bytes) : index (D.take 34) = index D ∧ Slh.tree (D.take 34) = Slh.tree D ∧
      Slh.leaf (D.take 34) = Slh.leaf D := ⟨funext fun _ => by simp [index, List.take_take],
    by simp [Slh.tree, List.drop_take, List.take_take], by simp [Slh.leaf, List.getElem?_take]⟩
  dsimp only
  rw [← (cut _).1, ← (cut _).2.1, ← (cut _).2.2, ← sha2_H_msg _ _ _ _ (by
    rw [show List.length _ = 2 + ctx.length + M.length by simp; omega]; exact pre), hD]
  obtain ⟨-, e2, e3⟩ := split_eq rfl D
  obtain ⟨f1, f2⟩ := fors_u8 ss seed (Fips205.split D).2.1 (Fips205.split D).2.2 D
  simp only [← e2, ← e3, f1, f2, u8_append, ht_sign_eq, Vector.toList_cast]
  generalize fors_pkFromSig _ _ _ _ = X
  generalize (Fips205.split D).2.1.val = t, (Fips205.split D).2.2 = lf
  refine congrArg _ (.trans ?_ (flatten_u8 (k := 22) _ (fun j => u8 (xmss_sign (signedAt ss seed X t j) ss
    (leafAt t lf j) seed (address j (treeAt t j) 0 0 0 0))) fun _ => rfl))
  generalize hF : (fun (_ : List UInt8 × List UInt8 × Nat × Nat) (_ : Nat) => _) = step
  suffices ∀ j, (List.range j).foldl step ([], u8 X, t, lf) = ((List.range j).flatMap fun j => u8 (xmss_sign
    (signedAt ss seed X t j) ss (leafAt t lf j) seed (address j (treeAt t j) 0 0 0 0)), u8 (signedAt ss seed X t j),
    treeAt t j, (leafAt t lf j).val) from congrArg Prod.fst (this 22)
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a, b⟩ := layer_u8 ss seed j (treeAt t j) (leafAt t lf j) (signedAt ss seed X t j)
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, ← hF, List.flatMap_append,
      List.flatMap_singleton, treeAt_succ, Nat.shiftRight_eq_div_pow, leafAt, val_mod]
    simp only [a, b]
    rfl

end Fast
open TransparentLane.Fast
theorem u8_std (x : Bytes) : u8 (std x) = x := (eq_u8 rfl).symm
theorem std_u8 (X) : std (u8 X) = X := bytes8_u8 X
theorem word_u8 (X : 𝔹 16) : word (u8 X) = some X := by
  rw [word, dif_pos (by simp [u8])]; exact congrArg _ (Vector.toList_inj.1 (by simp [std_u8, List.take_of_length_le]))
theorem exists_word {x : Bytes} (h : x.length = 16) : ∃ X : 𝔹 16, x = u8 X :=
  ⟨first 16 (std x) (by simp [std, h]), by rw [toList_first, List.take_of_length_le (by simp [std, h]), u8_std]⟩
theorem check_bytes (PK : PublicKey) : PublicKeyCheck PK.bytes = some PK := by
  obtain ⟨s, r⟩ := PK
  rw [PublicKeyCheck, dif_pos (by simp)]
  refine congrArg _ (congr (congrArg _ ?_) ?_) <;> ext1 i hi <;> simp [PublicKey.bytes, List.getElem_append, hi]
theorem exists_key {x : Bytes} (h : x.length = 32) : ∃ PK : PublicKey, x = u8 PK.bytes := by
  obtain ⟨s, hs⟩ := exists_word (x := x.take 16) (by simp [h])
  obtain ⟨r, hr⟩ := exists_word (x := x.drop 16) (by simp [h])
  exact ⟨⟨s, r⟩, by rw [← List.take_append_drop 16 x, hs, hr, ← Fast.u8_append]; simp [PublicKey.bytes]⟩
theorem check_none {x : Bytes} (h : x.length ≠ 32) : PublicKeyCheck (std x) = none := dif_neg fun e => h ((List.length_map _).symm.trans e)
@[csimp] theorem verify_eq_fast : @verify = @Fast.verify := by
  funext pk ctx msg sg
  rw [verify, Fast.verify]
  split
  case isFalse h => simp [h]
  rename_i h
  by_cases hk : pk.length = 32
  case neg => simp [check_none hk, hk]
  obtain ⟨PK, rfl⟩ := exists_key hk
  rw [std_u8, check_bytes, Option.any_some]
  by_cases hc : ctx.length ≤ 255
  · rw [← Fast.rawVerify_eq _ _ _ _ _ (by simpa [std] using hc), u8_std, u8_std, u8_std]; simp [h, hk, hc]
  · rw [slh_verify, if_pos (by simpa [std] using hc)]; simp [hc]
theorem keygen_u8 (S P Q : 𝔹 16) : keygen (u8 S) (u8 P) = u8 (slh_keygen_internal S Q P).2.bytes := by
  rw [keygen, word_u8, word_u8, root_keygen, ← root_keygen S P 0]; rfl
theorem len_key {ss ps : Bytes} (h : ss.length = 16) (h' : ps.length = 16) : (keygen ss ps).length = 32 := by
  obtain ⟨S, rfl⟩ := exists_word h; obtain ⟨P, rfl⟩ := exists_word h'
  rw [keygen_u8 S P 0]; simp [u8]; rfl
theorem sign_u8 (SK : PrivateKey) {ctx msg : Bytes} (rnd) (h : 82 + ctx.length + msg.length < 2 ^ 61) (hc : ctx.length ≤ 255) :
    sign (u8 SK.seed) (u8 SK.prf) (u8 SK.PK.bytes) ctx msg rnd = u8 (slh_sign_internal
      (toByte 0 1 ++ toByte (std ctx).length 1 ++ std ctx ++ std msg) SK (word rnd) (by simpa [← Nat.add_assoc] using fits_std h)) := by
  rw [sign, dif_pos h, word_u8, word_u8, std_u8, check_bytes]
  have : ¬ (std ctx).length > 255 := by simpa [std] using hc
  cases word rnd <;> simp only [slh_sign, if_neg this] <;> rfl
theorem word_none {x : Bytes} (h : x.length ≠ 16) : word x = none := dif_neg h
@[csimp] theorem keygen_eq_fast : @keygen = @Fast.keygen := by
  funext ss ps
  rw [Fast.keygen]
  split
  · next h =>
    obtain ⟨S, rfl⟩ := exists_word h.1; obtain ⟨P, rfl⟩ := exists_word h.2
    rw [keygen_u8 S P 0, Fast.rawKeygen_eq]
  · next h =>
    rcases Decidable.not_and_iff_not_or_not.1 h with h | h <;> rw [keygen, word_none h]
    · rfl
    · cases word ss <;> rfl
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by
  funext ss prf pk ctx msg rnd
  rw [Fast.sign]
  split
  · next h =>
    obtain ⟨h, h1, h2, h3, hc⟩ := h
    obtain ⟨S, rfl⟩ := exists_word h1; obtain ⟨Q, rfl⟩ := exists_word h2; obtain ⟨PK, rfl⟩ := exists_key h3
    have hc' : (std ctx).length ≤ 255 := by simpa [std] using hc
    have e (r) := Fast.rawSign_eq ⟨S, Q, PK⟩ (std msg) (std ctx) r (fits_std h) hc'
    simp only [u8_std, slh_sign, if_neg (Nat.not_lt.2 hc')] at e
    rw [sign_u8 ⟨S, Q, PK⟩ rnd h hc]
    split
    · next hr => obtain ⟨r, rfl⟩ := exists_word hr; rw [word_u8]; exact (Option.some.inj (e r)).symm
    · next hr =>
      rw [word_none hr, show (u8 PK.bytes).take 16 = u8 PK.seed by
        rw [PublicKey.bytes, Vector.toList_cast, Vector.toList_append, Fast.u8_append, List.take_left' (by simp [u8]; rfl)]]
      exact (Option.some.inj (e PK.seed)).symm
  · next h =>
    rw [sign]
    split
    case isFalse => rfl
    by_cases h1 : ss.length = 16
    case neg => rw [word_none h1]; rfl
    by_cases h2 : prf.length = 16
    case neg => rw [word_none h2]; cases word ss <;> rfl
    by_cases h3 : pk.length = 32
    case neg => rw [check_none h3]; cases word ss <;> cases word prf <;> rfl
    have : (std ctx).length > 255 := by simp [std]; omega
    simp only [slh_sign, if_pos this]
    cases word ss <;> cases word prf <;> cases PublicKeyCheck (std pk) <;> rfl
/-- Every signature under a generated key verifies. -/
theorem correct {ss prf ps ctx msg : Bytes} (h1 : ss.length = 16) (h2 : prf.length = 16) (h3 : ps.length = 16)
    (h : 82 + ctx.length + msg.length < 2 ^ 61) (hc : ctx.length ≤ 255) (rnd) :
    verify (keygen ss ps) ctx msg (sign ss prf (keygen ss ps) ctx msg rnd) = true := by
  obtain ⟨S, rfl⟩ := exists_word h1; obtain ⟨Q, rfl⟩ := exists_word h2; obtain ⟨P, rfl⟩ := exists_word h3
  rw [keygen_u8 S P Q, show sign (u8 S) (u8 Q) (u8 (slh_keygen_internal S Q P).2.bytes) ctx msg rnd = _ from
    sign_u8 (slh_keygen_internal S Q P).1 rnd h hc, verify, dif_pos h, std_u8, std_u8, check_bytes, Option.any_some, slh_verify,
    if_neg (by simpa [std] using hc)]
  exact slh_verify_internal_slh_sign_internal ..
end LedgerRules.ChainCircuits.TransparentLane.StatelessSigner
