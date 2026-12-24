import Proof.Twin.DsaApi
import Proof.Math.DsaSign
import Witness.Claims.Hash
/-!
# Inputs on which ML-DSA succeeds

A polynomial with coefficients in [0, q) is held as one number, so that the kernel evaluates sampling and one attempt of signing.
-/
namespace PQ.Dsa.Run
open Spec Spec.Dsa Math.Dsa Fast
open Spec.Keccak (little sponge)

/-- Evaluates `x` before it is passed on. -/
noncomputable def now {β : Type} (x : Nat) (k : Nat → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun n _ => k n.succ) x

theorem now_eq {β : Type} (x) (k : Nat → β) : now x k = k x := by cases x <;> rfl

/-- Evaluates `b` apart, so that no kernel takes the whole way in one loop. -/
noncomputable def apart (b : Bool) : Bool := Bool.rec false true b

theorem apart_eq (b) : apart b = b := by cases b <;> rfl

noncomputable def nows : List Nat → (List Nat → Bool) → Bool
  | [], k => k []
  | x :: r, k => now x fun x => apart (nows r fun l => k (x :: l))

theorem nows_eq : ∀ l k, nows l k = k l
  | [], _ => rfl
  | _ :: r, _ => by simp only [nows, now_eq, apart_eq, nows_eq r]

noncomputable def hashes (rate : Nat) (n : Nat) : List Bytes → (List Bytes → Bool) → Bool
  | [], k => k []
  | m :: r, k => hashed rate 0x1f m n fun x => apart (hashes rate n r fun l => k (x :: l))

theorem hashes_eq {rate : Nat} (h : 0 < rate) (n) : ∀ l k, hashes rate n l k = k (l.map fun m => take (sponge rate 0x1f m) n)
  | [], _ => rfl
  | _ :: r, _ => by simp only [hashes, apart_eq, hashed_eq h, hashes_eq h n r, List.map_cons]

theorem hashed_H (m n k) : hashed 136 0x1f m n k = k (H m n) := hashed_eq (by decide) ..

/-! ## Polynomials as numbers -/

def get (x i : Nat) : Int := digit 23 x i
def put (f : Nat → Int) : Nat := join 23 ((List.range 256).map fun i => (f i).toNat)
def of (x : Nat) : Poly := poly (get x)

theorem get_join {l : List Int} (h : ∀ v ∈ l, 0 ≤ v ∧ v < q) (i) : get (join 23 (l.map (·.toNat))) i = l.getD i 0 := by
  rw [get, digit_join fun x hx => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; have := h v hv; rw [q_cast] at this; omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : l[i]? with
  | none => rfl
  | some v => simpa using (h v (List.mem_of_getElem? e)).1

theorem get_put {f : Nat → Int} (h : ∀ i < 256, 0 ≤ f i ∧ f i < q) {i} (hi : i < 256) : get (put f) i = f i := by
  have := get_join (l := (List.range 256).map f) (fun v hv => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv; exact h j (List.mem_range.1 hj)) i
  simpa [put, Function.comp_def, hi] using this

theorem of_put {f : Nat → Int} (h : ∀ i < 256, 0 ≤ f i ∧ f i < q) : of (put f) = poly f :=
  poly_ext fun i hi => by rw [of, at_poly _ hi, at_poly _ hi, get_put h hi]

theorem mod_range (x : Int) : 0 ≤ x % q ∧ x % q < q := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

def roots : Nat := put fun m => zetaN m

theorem get_roots {m} (h : m < 256) : get roots m = zeta m := by
  rw [roots, get_put (f := fun m => zetaN m) (fun i _ => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (Nat.mod_lt _ (by decide))⟩) h]
  simp only [zeta, zetas, zetaN, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h]; rfl

def fwd (z : Nat) (f : Nat → Int) (len : Nat) : Nat := put fun i =>
  let r := get z (128 / len + i / (2 * len))
  if i % (2 * len) < len then (f i + r * f (i + len) % q) % q else (f (i - len) - r * f i % q) % q

def bwd (z : Nat) (f : Nat → Int) (len : Nat) : Nat := put fun i =>
  let r := -get z (256 / len - 1 - i / (2 * len))
  if i % (2 * len) < len then (f i + f (i + len)) % q else r * ((f (i - len) - f i) % q) % q

theorem of_fwd (f) {len} (hl : len ∈ lens) : of (fwd roots f len) = forward (poly f) len := by
  rw [fwd, of_put fun i _ => by dsimp only; split <;> exact mod_range _, forward]
  refine poly_ext fun i hi => ?_
  have p := layer_places len hl i hi
  simp only [at_poly _ hi, get_roots p.1]
  split
  · rename_i c; rw [at_poly _ (p.2.1 c).1]
  · rw [at_poly _ (show i - len < 256 by omega)]

theorem of_bwd (f) {len} (hl : len ∈ lens) : of (bwd roots f len) = backward (poly f) len := by
  rw [bwd, of_put fun i _ => by dsimp only; split <;> exact mod_range _, backward]
  refine poly_ext fun i hi => ?_
  have p := layer_places len hl i hi
  have : 256 / len - 1 - i / (2 * len) < 256 := Nat.lt_of_le_of_lt (Nat.sub_le ..) (by have := Nat.div_le_self 256 len; omega)
  simp only [at_poly _ hi, get_roots this]
  split
  · rename_i c; rw [at_poly _ (p.2.1 c).1]
  · rw [at_poly _ (show i - len < 256 by omega)]

attribute [local irreducible] fwd bwd roots forward backward of take

noncomputable def layers (step : (Nat → Int) → Nat → Nat) : List Nat → Nat → Nat
  | [], x => x
  | len :: r, x => now x fun x => layers step r (step (get x) len)

theorem of_layers {step} {F : Poly → Nat → Poly} : ∀ {l : List Nat}, (∀ f, ∀ len ∈ l, of (step f len) = F (poly f) len) →
    ∀ x, of (layers step l x) = l.foldl F (of x)
  | [], _, _ => rfl
  | _ :: r, h, x => by
    rw [layers, now_eq, of_layers fun f n hn => h f n (List.mem_cons_of_mem _ hn), h _ _ List.mem_cons_self, List.foldl_cons, of]

noncomputable def nttN (z : Nat) (f : Nat → Int) : Nat := layers (fwd z) [64, 32, 16, 8, 4, 2, 1] (fwd z f 128)

noncomputable def invN (z x : Nat) : Nat :=
  now (layers (bwd z) [1, 2, 4, 8, 16, 32, 64, 128] x) fun x => put fun i => 8347681 * get x i % q

theorem of_nttN (f) : of (nttN roots f) = ntt (poly f) := by
  rw [nttN, of_layers (F := forward) fun f n hn => of_fwd f (List.mem_cons_of_mem _ hn), of_fwd f (by decide), ntt_layers, lens]; simp only [List.foldl_cons]

theorem of_invN (x) : of (invN roots x) = nttInv (of x) := by
  rw [invN, now_eq, of_put fun _ _ => mod_range _, nttInv_layers, ← of_layers (F := backward) fun f n hn => of_bwd f (by revert n; decide)]
  exact poly_ext fun i hi => by rw [at_map _ _ hi, of, at_poly _ hi, at_poly _ hi]

def rowN (a y : List Nat) : Nat := put fun i => (a.zip y).foldl (fun w x => (w + get x.1 i * get x.2 i % q) % q) 0

theorem of_rowN (a y : List Nat) :
    of (rowN a y) = ((a.map of).zip (y.map of)).foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) 0 := by
  have (i) (hi : i < 256) : ∀ (l : List (Nat × Nat)) (w : Poly), 0 ≤ w.at i ∧ w.at i < q →
      let v := l.foldl (fun w x => (w + get x.1 i * get x.2 i % q) % q) (w.at i)
      (0 ≤ v ∧ v < q) ∧ v = ((l.map (Prod.map of of)).foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) w).at i := fun l => by
    induction l with
    | nil => exact fun _ h => ⟨h, rfl⟩
    | cons x l ih =>
      intro w _
      have e : (addNTT w (multiplyNTT (of x.1) (of x.2))).at i = (w.at i + get x.1 i * get x.2 i % q) % q := by
        simp only [addNTT, multiplyNTT, at_map2 _ _ _ hi, of, at_poly _ hi]
      have := ih (addNTT w (multiplyNTT (of x.1) (of x.2))) (by rw [e]; exact mod_range _)
      rw [e] at this; simpa only [List.map_cons, List.foldl_cons, Prod.map] using this
  have z (i) (hi : i < 256) := this i hi (a.zip y) 0 (by rw [at_zero]; decide)
  simp only [at_zero] at z
  rw [rowN, of_put fun i hi => (z i hi).1, List.zip_map]
  exact poly_ext fun i hi => by rw [at_poly _ hi, (z i hi).2]

/-! ## The matrix -/

def entry (ρ : Bytes) (r s : Nat) : Bytes := ρ ++ integerToBytes s 1 ++ integerToBytes r 1
def entryN (b : Bytes) : Nat := join 23 ((fill [] (triples b)).map (·.toNat))

noncomputable def rows (ρ : Bytes) (l : Nat) : List Nat → (List (List Nat) → Bool) → Bool
  | [], k => k []
  | r :: t, k => hashes 168 1008 ((List.range l).map (entry ρ r)) fun b => b.all (fun x => 256 ≤ (triples x).length) &&
      nows (b.map entryN) fun row => rows ρ l t fun A => k (row :: A)

def matrix [Perm] (ρ : Bytes) (l : Nat) (t : List Nat) : List (List Nat) :=
  t.map fun r => (List.range l).map fun s => entryN (take (shake128 (entry ρ r s)) 1008)

theorem rows_ok {ρ l} : ∀ {t k}, rows ρ l t k = true →
    (∀ r ∈ t, ∀ s < l, 256 ≤ (triples (take (shake128 (entry ρ r s)) 1008)).length) ∧ k (matrix ρ l t) = true
  | [], _, h => ⟨nofun, h⟩
  | r :: t, k, h => by
    simp only [rows, hashes_eq (show 0 < 168 by decide), nows_eq, Bool.and_eq_true, List.all_map, List.all_eq_true, List.mem_range,
      Function.comp, decide_eq_true_eq, List.map_map] at h
    have := rows_ok h.2
    exact ⟨List.forall_mem_cons.2 ⟨h.1, this.1⟩, this.2⟩

theorem mapM_range {α : Type} {f : Nat → Option α} {g : Nat → α} : ∀ {n : Nat}, (∀ i < n, f i = some (g i)) →
    (List.range n).mapM f = some ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_range fun i hi => h i (by omega)]
    simp [h n (by omega)]

theorem expandA_full [Perm] {P ρ} (h : FullA P ρ) : expandA P ρ = some ((matrix ρ P.l (List.range P.k)).map (·.map of)) := by
  simp only [matrix, List.map_map, Function.comp_def]
  refine mapM_range fun r hr => mapM_range fun s hs => ?_
  have := h r hr s hs
  have e := rejNTTPoly_eq (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) 336
  rw [show 3 * 336 = 1008 from rfl] at e
  rw [e (by rw [length_fill, List.length_nil]; omega), entry]
  refine congrArg some (poly_ext fun i hi => ?_)
  rw [ofList_at _ hi, of, at_poly _ hi, entryN, get_join]
  exact fun v hv => triples_range _ v (List.mem_of_mem_take hv)

/-! ## The first attempt with s₁ = s₂ = t₀ = 0 -/

def width (P : Params) : Nat := 1 + bitlen (P.γ1 - 1)
def mask (P : Params) (v i : Nat) : Int := P.γ1 - (digit (width P) v i : Nat)
def highWidth (P : Params) : Nat := bitlen ((q - 1) / (2 * P.γ2) - 1)
def highN (P : Params) (w : Nat) : Nat :=
  join (highWidth P) ((List.range 256).map fun i => (highBits P.γ2 (get w i)).toNat % 2 ^ highWidth P)
def under (n : Nat) (f : Nat → Int) : Bool := (List.range 256).all fun i => (f i).natAbs < n

theorem under_ok {n f} (h : under n f = true) : ∀ i < 256, (f i).natAbs < n := by simpa [under] using h

noncomputable def full (P : Params) (c : Bytes) : Bool := hashed 136 0x1f c 272 fun b => (ballWalk P.τ b).1 == 256

theorem full_ok {P c} (h : full P c = true) : FullC P c := by
  rw [full, hashed_H, beq_iff_eq] at h; exact h

noncomputable def accepts (P : Params) (z : Nat) (A : List (List Nat)) (μ ρ : Bytes) (k : Bytes → Bool) : Bool :=
  hashes 136 (32 * width P) ((List.range P.l).map fun r => ρ ++ integerToBytes (0 + r) 2) fun v => nows (v.map little) fun y =>
  y.all (fun v => under (P.γ1 - P.β) (mask P v)) && nows (y.map fun v => nttN z (mask P v)) fun y =>
  nows (A.map fun a => invN z (rowN a y)) fun w => w.all (fun w => under (P.γ2 - P.β) fun i => lowBits P.γ2 (get w i)) &&
  nows (w.map (highN P)) fun h => hashed 136 0x1f (μ ++ h.flatMap (integerToBytes · (32 * highWidth P))) (P.lam / 4) fun c =>
  full P c && k c

theorem windowSum_zero (os) : windowSum os 0 = 0 := poly_ext fun k hk => by
  have : ∀ t, spread 0 t = 0 := fun t => by simp [spread, at_zero]
  simp [windowSum, at_poly _ hk, at_zero, this]

theorem sampled {P : Params} (v : Valid P) {c} (h : FullC P c) :
    ∃ os, sampleInBall P c = some (ofOffsets os) ∧ os.length = P.τ ∧ ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512 :=
  let ⟨a, b, d, _⟩ := sampleInBall_eq (P := P) (by rcases v with rfl | rfl | rfl <;> decide) (n := 272) (by decide) (ite_eq_left h)
  ⟨_, a, b, d⟩

theorem accepts_ok {P : Params} (v : Valid P) {A μ ρ k} {s : SecretKey} (hA : A.length = P.k)
    (h1 : s.s1 = (List.range P.l).map fun _ => 0) (h2 : s.s2 = (List.range P.k).map fun _ => 0) (h0 : s.t0 = (List.range P.k).map fun _ => 0)
    (h : accepts P roots A μ ρ k = true) : let c := commitHash P (A.map (·.map of)) μ ρ 0
    FullC P c ∧ k c = true ∧ ∃ r, attempt P s (A.map (·.map of)) μ ρ 0 = some (some (c ++ r)) := by
  let y (j : Nat) := little (H (ρ ++ integerToBytes (0 + j) 2) (32 * width P))
  let w (i : Nat) := invN roots (rowN (A.getD i []) ((List.range P.l).map fun j => nttN roots (mask P (y j))))
  have eA : A = (List.range P.k).map (A.getD · []) := List.ext_getElem (by simp [hA]) fun i h1 h2 => by simp [h1]
  have hy : expandMask P ρ 0 = (List.range P.l).map fun j => poly (mask P (y j)) :=
    List.map_congr_left fun j _ => poly_ext fun i hi => by
      rw [bitUnpack_at _ _ _ hi, at_poly _ hi, show bitlen (P.γ1 - 1 + P.γ1) = width P by rcases v with rfl | rfl | rfl <;> decide]; rfl
  have hw : (matrixVectorNTT (A.map (·.map of)) ((expandMask P ρ 0).map ntt)).map nttInv = (List.range P.k).map fun i => of (w i) := by
    rw [hy]; conv => lhs; rw [eA]
    simp only [matrixVectorNTT, List.map_map, Function.comp_def, w, of_invN, of_rowN, of_nttN]
  rw [accepts, hashes_eq (by decide), eA] at h
  simp only [nows_eq, hashed_H, Bool.and_eq_true, List.map_map, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.flatMap_map] at h
  have hc : commitHash P (A.map (·.map of)) μ ρ 0 =
      H (μ ++ (List.range P.k).flatMap fun i => integerToBytes (highN P (w i)) (32 * highWidth P)) (P.lam / 4) := by
    simp only [commitHash, hw, each_range, w1Encode, List.flatMap_map, simpleBitPack, pack_eq]
    refine congrArg (fun f => H (μ ++ (List.range P.k).flatMap f) _) (funext fun i => congrArg (fun l => integerToBytes (join _ l) _) ?_)
    exact List.map_congr_left fun j hj => by rw [at_map _ _ (List.mem_range.1 hj), of, at_poly _ (List.mem_range.1 hj)]; rfl
  obtain ⟨sy, sw, fc, hk⟩ : (∀ j < P.l, under (P.γ1 - P.β) (mask P (y j)) = true) ∧
    (∀ i < P.k, under (P.γ2 - P.β) (fun j => lowBits P.γ2 (get (w i) j)) = true) ∧ _ := h
  have fc : FullC P (commitHash P (A.map (·.map of)) μ ρ 0) := hc ▸ full_ok fc
  refine ⟨fc, hc ▸ hk, ?_⟩
  obtain ⟨os, ball, count, range⟩ := sampled v fc
  have zero {n} (h : 0 < n) : Below n 0 := fun k _ => by rw [at_zero]; exact h
  have tilde : commitHash P (A.map (·.map of)) μ ρ 0 =
      H (μ ++ w1Encode P ((List.range P.k).map fun i => (of (w i)).map (highBits P.γ2))) (P.lam / 4) := by rw [commitHash, hw, each_range]
  let a : Attempt P s (A.map (·.map of)) μ ρ 0 :=
    { s1 _ := 0, s2 _ := 0, t0 _ := 0, y j := poly (mask P (y j)), w i := of (w i), os, valid := v, hs1 := h1, hs2 := h2, ht0 := h0
      small1 _ _ := zero (by omega), small2 _ _ := zero (by omega), small0 _ _ := zero (by omega), hy, hw, count, range
      smally j hj i hi := by rw [at_poly _ hi]; have := under_ok (sy j hj) i hi; exact Nat.lt_of_lt_of_le this (by omega)
      ball := tilde ▸ ball }
  have low (i) (hi : i < P.k) : Below (P.γ2 - P.β) (a.low i) := fun j hj => by
    simpa only [Attempt.low, a, windowSum_zero, at_map2 _ _ _ hj, at_map _ _ hj, at_zero, of, at_poly _ hj, Int.sub_zero] using
      under_ok (sw i hi) j hj
  have first : a.First := ⟨low, fun i hi j hj => by
    simpa only [Attempt.z, a, windowSum_zero, at_map2 _ _ _ hj, at_zero, at_poly _ hj, Int.add_zero] using under_ok (sy i hi) j hj⟩
  have none : (List.range P.k).map a.h = ((List.range P.k).map fun _ => 0).map ofMask := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => poly_ext fun j hj => ?_
    have := low i (List.mem_range.1 hi) j hj
    rw [Function.comp, ofMask_zero, at_zero, Attempt.h, hints, at_poly _ hj, show a.e i = 0 from windowSum_zero _, at_zero]
    exact ite_eq_right (by omega)
  have second : a.Second := ⟨fun i _ => (show a.e i = 0 from windowSum_zero _) ▸ zero (by rcases v with rfl | rfl | rfl <;> decide), by
    rw [none, ones_ofMask]; simp [show places 0 = [] by simp [places]]⟩
  exact ⟨_, by rw [a.result, ite_eq_left ⟨first, second⟩, sigEncode, List.append_assoc, tilde]; rfl⟩

/-! ## Keys and signatures -/

def times (n : Nat) (z : Bytes) : Bytes := (List.range n).flatMap fun _ => z

theorem length_times (n z) : (times n z).length = z.length * n := by rw [times, length_flatMap _ fun _ => rfl, List.length_range]

theorem part_times {a z : Bytes} {n o l i : Nat} (r : Bytes) (hi : i < n) (hl : z.length = l) (ho : o = a.length + l * i) :
    part (a ++ (times n z ++ r)) o l = z := by
  have := pieces_flatMap (fun _ : Nat => z) (fun _ => hl) r (List.range n)
  rw [List.length_range, ← times, ← List.drop_left (l₁ := a) (l₂ := _ ++ r), pieces_drop] at this
  simpa [hi, ho] using congrArg (·[i]?) this

def zeros (n : Nat) : Bytes := List.replicate n 0
theorem length_zeros (n) : (zeros n).length = n := List.length_replicate
def seed (P : Params) : Bytes := (seeds P (zeros 32)).take 32

/-- The private key with K = a, …, a and tr = s₁ = s₂ = t₀ = 0. -/
def secret (P : Params) (a : Byte) : Bytes :=
  seed P ++ List.replicate 32 a ++ zeros 64 ++ (times (P.l + P.k) (bitPack 0 P.η P.η) ++ (times P.k (bitPack 0 4095 4096) ++ []))

/-- The public key with t₁ = 0. -/
def open' (P : Params) (ρ : Bytes) : Bytes := ρ ++ (times P.k (zeros 320) ++ [])

/-- The signature with z = 0 and no hints. -/
def blankSig (P : Params) (c : Bytes) : Bytes := c ++ (times P.l (bitPack 0 (P.γ1 - 1) P.γ1) ++ zeros (P.ω + P.k))

def tilde (P : Params) (μ : Bytes) : Bytes := H (μ ++ times P.k (zeros (32 * highWidth P))) (P.lam / 4)

theorem length_H (m n) : (H m n).length = n := by simp [H, shake256Take, take]
theorem length_seed (P) : (seed P).length = 32 := by simp [seed, seeds, length_H]

theorem secret_facts {P : Params} (v : Valid P) (a) : let sk := secret P a
    sk.length = skBytes P ∧ part sk 0 32 = seed P ∧ part sk 32 32 = List.replicate 32 a ∧ part sk 64 64 = zeros 64 ∧ InRange P sk ∧
    (skDecode P sk).s1 = (List.range P.l).map (fun _ => 0) ∧ (skDecode P sk).s2 = (List.range P.k).map (fun _ => 0) ∧
    (skDecode P sk).t0 = (List.range P.k).map fun _ => 0 := by
  have l0 := length_seed P
  have l1 : (bitPack 0 P.η P.η).length = sBytes P.η := by rw [length_bitPack, sBytes, Nat.two_mul]
  have l2 : (bitPack 0 4095 4096).length = 416 := by rw [length_bitPack]; decide
  have l3 : (seed P ++ List.replicate 32 a ++ zeros 64).length = 128 := by simp [l0, zeros]
  have s {i o} (hi : i < P.l + P.k) (ho : o = 128 + sBytes P.η * i) : bitUnpack (part (secret P a) o (sBytes P.η)) P.η P.η = 0 := by
    rw [secret, part_times _ hi l1 (by rw [l3, ho]), bitUnpack_pack fun _ _ => by rw [at_zero]; rcases v with rfl | rfl | rfl <;> decide]
  refine ⟨by simp only [secret, List.length_append, l3, length_times, l1, l2, skBytes, List.length_nil]; omega, ?_, ?_, ?_,
    fun n hn k _ => by rw [shortOf, s hn rfl, at_zero]; exact Nat.succ_pos _, ?_⟩
  · simp [secret, part, l0]
  · simp [secret, part, l0]
  · rw [secret, part, List.append_assoc, List.drop_left' (by simp [l0]), List.take_left' (by simp [zeros])]
  · rw [skDecode_eq P _ (n := sBytes P.η) rfl]
    refine ⟨List.map_congr_left fun i hi => s (by have := List.mem_range.1 hi; omega) rfl,
      List.map_congr_left fun i hi => s (i := P.l + i) (by have := List.mem_range.1 hi; omega) (by rw [Nat.mul_add, Nat.mul_comm P.l]; omega),
      List.map_congr_left fun i hi => ?_⟩
    rw [secret, ← List.append_assoc _ (times _ _), part_times _ (List.mem_range.1 hi) l2 (by
      rw [List.length_append, l3, length_times, l1, Nat.mul_comm (P.l + P.k)]), bitUnpack_pack fun _ _ => by rw [at_zero]; decide]

theorem ntt_zero : ntt 0 = 0 := by
  have : ∀ len, forward 0 len = 0 := fun _ => poly_ext fun i hi => by rw [forward, at_poly _ hi]; simp [at_zero]
  simp only [ntt_layers, lens, List.foldl, this]

theorem nttInv_zero : nttInv 0 = 0 := by
  have : ∀ len, backward 0 len = 0 := fun _ => poly_ext fun i hi => by rw [backward, at_poly _ hi]; simp [at_zero]
  simp only [nttInv_layers, List.foldl, this]
  exact poly_ext fun i hi => by rw [at_map _ _ hi]; simp [at_zero]

theorem map_zero {f : Int → Int} (h : f 0 = 0) : (0 : Poly).map f = (0 : Poly) := poly_ext fun i hi => by rw [at_map _ _ hi, at_zero, h]
theorem map2_zero {f : Int → Int → Int} (a : Poly) (h : ∀ x, f x 0 = 0) : Poly.map2 f a 0 = 0 :=
  poly_ext fun i hi => by rw [at_map2 _ _ _ hi, at_zero, h]
theorem both_zero {f : Int → Int → Int} (h : f 0 0 = 0) : Poly.map2 f 0 0 = 0 := poly_ext fun i hi => by rw [at_map2 _ _ _ hi, at_zero, h]

theorem multiply_zero (a : Poly) : multiplyNTT a 0 = 0 := map2_zero _ (by simp)

theorem row_zero (n : Nat) : ∀ a : List Poly,
    (a.zip ((List.range n).map fun _ => (0 : Poly))).foldl (fun w x => addNTT w (multiplyNTT x.1 x.2)) 0 = 0 := fun a => by
  have : ∀ l : List (Poly × Poly), (∀ x ∈ l, x.2 = 0) → l.foldl (fun w x => addNTT w (multiplyNTT x.1 x.2)) 0 = 0 := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      simp only [List.foldl_cons, h1, multiply_zero, show addNTT 0 0 = 0 from both_zero rfl]
      exact ih h2
  exact this _ fun x hx => let ⟨_, _, e⟩ := List.mem_map.1 (List.of_mem_zip hx).2; e.symm

theorem verify_blank {P : Params} (v : Valid P) {ρ c : Bytes} (μ) (lρ : ρ.length = 32) (lc : c.length = P.lam / 4) (hA : FullA P ρ)
    (hc : FullC P c) : part (open' P ρ) 0 32 = ρ ∧ part (blankSig P c) 0 (P.lam / 4) = c ∧
      verifyMu P (open' P ρ) μ (blankSig P c) = some (c == tilde P μ) := by
  have e1 : part (open' P ρ) 0 32 = ρ := by simp [open', part, lρ]
  have e2 : part (blankSig P c) 0 (P.lam / 4) = c := by simp [blankSig, part, lc]
  have l1 : (bitPack 0 (P.γ1 - 1) P.γ1).length = zBytes P.γ1 := by rw [length_bitPack]; rcases v with rfl | rfl | rfl <;> decide
  have t : ((List.range P.k).map fun i => simpleBitUnpack (part (open' P ρ) (32 + 320 * i) 320) 1023) = (List.range P.k).map fun _ => 0 :=
    List.map_congr_left fun i hi => poly_ext fun j hj => by
      rw [open', part_times (l := 320) _ (List.mem_range.1 hi) (length_zeros _) (by rw [lρ]), simpleBitUnpack_at _ _ hj, at_zero,
        show little (zeros 320) = 0 by decide +kernel]; simp [digit]
  have z : ((List.range P.l).map fun i => bitUnpack (part (blankSig P c) (P.lam / 4 + zBytes P.γ1 * i) (zBytes P.γ1)) (P.γ1 - 1) P.γ1) =
      (List.range P.l).map fun _ => 0 := List.map_congr_left fun i hi => by
    rw [blankSig, part_times _ (List.mem_range.1 hi) l1 (by rw [lc]),
      bitUnpack_pack fun _ _ => by rw [at_zero]; rcases v with rfl | rfl | rfl <;> decide]
  have h : hintBitUnpack P ((blankSig P c).drop (P.lam / 4 + P.l * zBytes P.γ1)) = some ((List.range P.k).map fun _ => 0) := by
    rw [blankSig, ← List.append_assoc, List.drop_left' (by rw [List.length_append, lc, length_times, l1, Nat.mul_comm]), hintBitUnpack_eq,
      show unpackHints P.k P.ω (zeros (P.ω + P.k)) = some ((List.range P.k).map fun _ => 0) by rcases v with rfl | rfl | rfl <;> decide +kernel]
    simp only [Option.map_some, List.map_map, Function.comp_def, ofMask_zero]
  obtain ⟨os, ball, -⟩ := sampled v hc
  have n : normGe ((List.range P.l).map fun _ => 0) (P.γ1 - P.β) = false := Bool.eq_false_iff.2 fun q => by
    obtain ⟨_, _, _, _, q⟩ := (normGe_range ..).1 q
    rw [at_zero] at q; revert q; rcases v with rfl | rfl | rfl <;> decide
  have w : w1Encode P ((List.range P.k).map fun _ => 0) = times P.k (zeros (32 * highWidth P)) := by
    simp only [w1Encode, List.flatMap_map, simpleBitPack, pack_eq, at_zero, times]
    rcases v with rfl | rfl | rfl <;> decide +kernel
  refine ⟨e1, e2, ?_⟩
  simp only [verifyMu, pkDecode_eq, sigDecode_eq P _ (n := zBytes P.γ1) rfl, e1, e2, t, z, h, expandA_full hA, ball, Option.bind_eq_bind,
    Option.bind_some, n, matrixVectorNTT, scalarVectorNTT, matrix, each_range, List.map_map, Function.comp_def, ntt_zero, row_zero,
    map_zero (f := (· * 2 ^ d)) (by simp), multiply_zero, each2_range,
    both_zero (f := (· - ·)) rfl, nttInv_zero, both_zero (f := useHint P.γ2) (by rcases v with rfl | rfl | rfl <;> decide), w]
  rfl

/-! ## Evaluation -/

def message : Bytes := mu (zeros 64) [] []
def digest (pk : Bytes) : Bytes := H (H pk 64 ++ formatted [] []) 64

noncomputable def signs (P : Params) (a b : Byte) : Bool :=
  hashed 136 0x1f (zeros 32 ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128 fun x =>
  hashes 136 544 ((List.range (P.l + P.k)).map fun n => (x.drop 32).take 64 ++ integerToBytes n 2) fun s =>
  s.all (fun z => 256 ≤ (halves P.η z).length) && now roots fun z => rows (x.take 32) P.l (List.range P.k) fun A =>
  hashed 136 0x1f (zeros 64 ++ formatted [] []) 64 fun μ =>
  hashed 136 0x1f (List.replicate 32 a ++ zeros 32 ++ μ) 64 fun ρ => accepts P z A μ ρ fun c =>
  hashed 136 0x1f (List.replicate 32 b ++ zeros 32 ++ μ) 64 fun ρ => accepts P z A μ ρ fun c' => c != c'

noncomputable def tilded (P : Params) (ρ : Bytes) (k : Bytes → Bool) : Bool :=
  hashed 136 0x1f (open' P ρ) 64 fun tr => hashed 136 0x1f (tr ++ formatted [] []) 64 fun μ =>
  hashed 136 0x1f (μ ++ times P.k (zeros (32 * highWidth P))) (P.lam / 4) k

noncomputable def verifies (P : Params) : Bool :=
  hashed 136 0x1f (zeros 32 ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128 fun x =>
  tilded P (x.take 32) fun c => full P c && tilded P (zeros 32) fun c' => c != c'

theorem signs44 : signs mldsa44 6 8 = true := by decide +kernel
theorem signs65 : signs mldsa65 4 7 = true := by decide +kernel
theorem signs87 : signs mldsa87 4 6 = true := by decide +kernel
theorem verifies_all : verifies mldsa44 = true ∧ verifies mldsa65 = true ∧ verifies mldsa87 = true := by decide +kernel
theorem rows_zero : rows (zeros 32) 7 (List.range 8) (fun _ => true) = true := by decide +kernel

theorem zero_full {P : Params} (v : Valid P) : FullA P (zeros 32) := fun r hr s hs =>
  (rows_ok rows_zero).1 r (by rcases v with rfl | rfl | rfl <;> revert r <;> decide) s (by rcases v with rfl | rfl | rfl <;> revert s <;> decide)

/-- Signing must succeed with the result σ. -/
def Signed (P : Params) (sk σ : Bytes) : Prop :=
  sk.length = skBytes P ∧ InRange P sk ∧ FullA P (part sk 0 32) ∧ part sk 64 64 = zeros 64 ∧ ¬Refuses P sk message (zeros 32) ∧
    signMu P sk message (zeros 32) = some σ

theorem signed_of {P : Params} (v : Valid P) {a c r} (hA : FullA P (seed P)) {A} (eA : expandA P (seed P) = some A)
    (hc : FullC P (commitHash P A message (H (List.replicate 32 a ++ zeros 32 ++ message) 64) 0))
    (h : attempt P (skDecode P (secret P a)) A message (H (List.replicate 32 a ++ zeros 32 ++ message) 64) 0 = some (some (c ++ r))) :
    Signed P (secret P a) (c ++ r) := by
  obtain ⟨l, e0, e1, e2, ir, -⟩ := secret_facts v a
  refine ⟨l, ir, e0 ▸ hA, e2, ?_, ?_⟩
  · rintro (q | q | ⟨A', n, q, before, last⟩)
    · exact q ir
    · exact q (e0 ▸ hA)
    · rw [e0, eA] at q; cases q
      rw [e1] at before last
      cases n with
      | zero => exact last.elim nofun fun q => q (by simpa using hc)
      | succ n => have := before 0 (by omega); rw [Nat.zero_mul, h] at this; cases this
  · have d := skDecode_eq P (secret P a) (n := sBytes P.η) rfl
    have f0 : (skDecode P (secret P a)).ρ = seed P := by rw [d]; exact e0
    have f1 : (skDecode P (secret P a)).K = List.replicate 32 a := by rw [d]; exact e1
    simp only [signMu, f0, f1, eA, Option.bind_eq_bind, Option.bind_some]
    exact signLoop_eq 0 0 nofun (by simpa using h)

theorem signs_ok {P : Params} (v : Valid P) {a b} (h : signs P a b = true) :
    ¬FallsShort P (zeros 32) ∧ ∃ σ σ', Signed P (secret P a) σ ∧ Signed P (secret P b) σ' ∧ σ ≠ σ' := by
  simp only [signs, hashed_H, hashes_eq (show 0 < 136 by decide), now_eq, Bool.and_eq_true, List.map_map, List.all_map, List.all_eq_true,
    List.mem_range, Function.comp_def, decide_eq_true_eq] at h
  obtain ⟨hA, k⟩ := rows_ok h.2
  have hA : FullA P (seed P) := fun r hr => hA r (List.mem_range.2 hr)
  have len : (matrix (seed P) P.l (List.range P.k)).length = P.k := by simp [matrix]
  obtain ⟨-, -, -, -, -, a1, a2, a0⟩ := secret_facts v a
  obtain ⟨-, -, -, -, -, b1, b2, b0⟩ := secret_facts v b
  obtain ⟨c1, k, r, s⟩ := accepts_ok v len a1 a2 a0 k
  obtain ⟨c2, k, r', s'⟩ := accepts_ok v len b1 b2 b0 k
  refine ⟨fun q => q ⟨hA, h.1⟩, _, _, signed_of v hA (expandA_full hA) c1 s, signed_of v hA (expandA_full hA) c2 s', fun e => ?_⟩
  exact bne_iff_ne.1 k (List.append_inj_left e (by simp only [commitHash, length_H]))

/-- Key generation from the zero seed succeeds, and two keys give different signatures. -/
theorem signing {P : Params} (v : Valid P) :
    ¬FallsShort P (zeros 32) ∧ ∃ sk sk' σ σ', Signed P sk σ ∧ Signed P sk' σ' ∧ σ ≠ σ' := by
  rcases id v with rfl | rfl | rfl
  · exact (signs_ok v signs44).imp_right fun h => ⟨_, _, h⟩
  · exact (signs_ok v signs65).imp_right fun h => ⟨_, _, h⟩
  · exact (signs_ok v signs87).imp_right fun h => ⟨_, _, h⟩

/-- A signature of the empty message that must be accepted under one key and is invalid under another. -/
theorem verifying {P : Params} (v : Valid P) : ∃ pk pk' σ, pk.length = pkBytes P ∧ pk'.length = pkBytes P ∧ σ.length = sigBytes P ∧
    FullA P (part pk 0 32) ∧ FullA P (part pk' 0 32) ∧ FullC P (part σ 0 (P.lam / 4)) ∧
    verifyMu P pk (digest pk) σ = some true ∧ verifyMu P pk' (digest pk') σ = some false := by
  have h : verifies P = true := by rcases v with rfl | rfl | rfl <;> simp only [verifies_all]
  simp only [verifies, tilded, hashed_H, Bool.and_eq_true] at h
  have hA : FullA P (seed P) := (not_not.1 (signing v).1).1
  have hc : FullC P (tilde P (digest (open' P (seed P)))) := full_ok h.1
  obtain ⟨e1, e2, a⟩ := verify_blank v (digest (open' P (seed P))) (length_seed P) (length_H ..) hA hc
  obtain ⟨e3, -, b⟩ := verify_blank v (digest (open' P (zeros 32))) (length_zeros 32) (length_H ..) (zero_full v) hc
  have l {ρ : Bytes} (h : ρ.length = 32) : (open' P ρ).length = pkBytes P := by simp [open', length_times, h, length_zeros, pkBytes]
  refine ⟨_, _, _, l (length_seed P), l (length_zeros 32), ?_, e1.symm ▸ hA, e3.symm ▸ zero_full v, e2.symm ▸ hc,
    a.trans (congrArg some (beq_self_eq_true _)), b.trans (congrArg some (beq_eq_false_iff_ne.2 (bne_iff_ne.1 h.2)))⟩
  simp only [blankSig, List.length_append, length_times, length_bitPack, length_H, length_zeros]
  rcases v with rfl | rfl | rfl <;> decide

/-- A signature with malformed hints is invalid. -/
theorem malformed {P : Params} (v : Valid P) (pk μ) : verifyMu P pk μ (List.replicate (sigBytes P) 255) = some false := by
  have : unpackHints P.k P.ω ((List.replicate (sigBytes P) 255).drop (P.lam / 4 + P.l * zBytes P.γ1)) = none := by
    rcases v with rfl | rfl | rfl <;> decide +kernel
  simp only [verifyMu, sigDecode_eq P _ (n := zBytes P.γ1) rfl, hintBitUnpack_eq, this, Option.map_none]; rfl

theorem out_of_range {P : Params} (v : Valid P) : ¬InRange P (List.replicate (skBytes P) 255) := fun h => by
  have := h 0 (by rcases v with rfl | rfl | rfl <;> decide) 0 (by decide)
  rw [shortOf, bitUnpack_at _ _ _ (by decide)] at this
  revert this; rcases v with rfl | rfl | rfl <;> decide +kernel

end PQ.Dsa.Run
