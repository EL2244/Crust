import Proof.Kem.Expect
import Proof.Kem.RulesSound
/-! # The expected atoms are the values of FIPS 203 -/
namespace PQ.Kem
open Top Spec Spec.Kem Math.Dsa
open Spec.Keccak (little lanes permute squeeze absorbBlock absorb pad sponge byte)
variable [Perm]

attribute [local irreducible] permute Spec.Kem.ntt nttInv samplePolyCBD byteEncode byteDecode multiplyNTTs

variable {τ ρ : List Bytes} {T : Target} {α β : Type}

theorem length_block (a b) : (absorbBlock a b).length = 25 := length_permute _

def Makes (T : Target) (m : Make α) (τ : List Bytes) (Q : List Bytes → α → Prop) : Prop :=
  ∀ S, Ok T τ S → ∃ ρ, Ok T (τ ++ ρ) (m S).2 ∧ Q (τ ++ ρ) (m S).1

theorem Makes.pure {a : α} {Q} (h : Q τ a) : Makes T (.pure a) τ Q := fun _ k => ⟨[], by simpa [Make.pure] using k, by simpa [Make.pure] using h⟩

theorem Makes.bind {m : Make α} {f : α → Make β} {Q R} (h : Makes T m τ Q) (k : ∀ ρ a, Q (τ ++ ρ) a → Makes T (f a) (τ ++ ρ) R) :
    Makes T (m.bind f) τ R := fun S o => by
  obtain ⟨ρ, a, b⟩ := h S o
  obtain ⟨ρ', c, d⟩ := k ρ _ b _ a
  exact ⟨ρ ++ ρ', List.append_assoc .. ▸ c, List.append_assoc .. ▸ d⟩

theorem Makes.mono {m : Make α} {Q R} (h : Makes T m τ Q) (k : ∀ ρ a, Q (τ ++ ρ) a → R (τ ++ ρ) a) : Makes T m τ R :=
  fun S o => let ⟨ρ, a, b⟩ := h S o; ⟨ρ, a, k _ _ b⟩

def Each (Q : Nat → List Bytes → α → Prop) (τ : List Bytes) : List Nat → List α → Prop
  | [], [] => True
  | i :: r, a :: l => Q i τ a ∧ Each Q τ r l
  | _, _ => False

theorem Makes.each {f : Nat → Make α} {Q : Nat → List Bytes → α → Prop} (mono : ∀ i τ a ρ, Q i τ a → Q i (τ ++ ρ) a) :
    ∀ {l : List Nat} {τ}, (∀ i ∈ l, ∀ ρ, Makes T (f i) (τ ++ ρ) (Q i)) → Makes T (.each f l) τ (Each Q · l)
  | [], _, _ => .pure trivial
  | i :: r, τ, h => .bind (by simpa using h i (by simp) []) fun ρ a p =>
      .bind (each mono fun j hj ρ' => List.append_assoc .. ▸ h j (by simp [hj]) _) fun _ _ q => .pure ⟨mono _ _ _ _ p, q⟩

omit [Perm] in
theorem Each.at {Q : Nat → List Bytes → α → Prop} (d : α) : ∀ {r l} (j : Nat) {i}, Each Q τ r l → r[j]? = some i → Q i τ (l.getD j d)
  | _ :: _, _ :: _, 0, _, h, e => by cases e; exact h.1
  | _ :: _, _ :: _, j + 1, _, h, e => h.2.at d j e

/-- The string is these bytes. -/
def Sd (τ : List Bytes) (x : Str) (b : Bytes) : Prop := x.below τ.length = true ∧ x.opt τ = b.map some

omit [Perm] in
theorem Sd.mt {x b} (h : Sd τ x b) : Mt τ x b := ⟨h.1, h.2 ▸ Fit.some.2 rfl⟩
omit [Perm] in
theorem Sd.bytes {x b} (h : Sd τ x b) : x.bytes τ = b := by rw [Str.bytes_eq, h.2]; simp [Function.comp_def]
omit [Perm] in
theorem Sd.of {x b} (m : Mt τ x b) (s : x.solid = true) : Sd τ x b := ⟨m.below, m.eq s ▸ Str.opt_solid s⟩
omit [Perm] in
theorem Sd.mono {x b} (h : Sd τ x b) (ρ) : Sd (τ ++ ρ) x b := ⟨(h.mt.mono ρ).below, (Str.opt_mono h.1).trans h.2⟩
omit [Perm] in
theorem Sd.append {x b y c} (h : Sd τ x b) (k : Sd τ y c) : Sd τ (x ++ y) (b ++ c) :=
  ⟨(h.mt.append k.mt).below, by rw [Str.opt_append, h.2, k.2, List.map_append]⟩
omit [Perm] in
theorem Sd.norm {x b} (h : Sd τ x b) : Sd τ x.norm b := ⟨h.mt.norm.below, (Str.opt_norm x).trans h.2⟩
omit [Perm] in
theorem Sd.slice {x b} (h : Sd τ x b) (o n) : Sd τ (slice x o n) ((b.drop o).take n) :=
  Sd.norm ⟨(h.mt.part o n).below, by rw [Str.part, Str.opt_take, Str.opt_drop, h.2, List.map_take, List.map_drop]⟩
omit [Perm] in
theorem Sd.byte (v : Nat) : Sd τ [.const v 1] [BitVec.ofNat 8 v] := .of (Mt.const v 1) rfl
omit [Perm] in
theorem Sd.zeros (n : Nat) : Sd τ [.const 0 n] (List.replicate n 0) := .of (by simpa [List.map_const'] using Mt.const (τ := τ) 0 n) rfl
omit [Perm] in
theorem Sd.len {x b} (h : Sd τ x b) : x.len = b.length := h.mt.length.symm

omit [Perm] in
theorem Sd.part {x b} (h : Sd τ x b) (o n) : Sd τ (Kem.slice x o n) (Spec.Kem.slice b o (o + n)) := by
  rw [Spec.Kem.slice, List.drop_take, Nat.add_sub_cancel_left]; exact h.slice o n

omit [Perm] in
theorem Each.cat {f : Nat → Bytes} : ∀ {r l}, Each (fun i τ x => Sd τ x (f i)) τ r l → Sd τ l.flatten (r.flatMap f)
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, h => h.1.append h.2.cat

omit [Perm] in
theorem solid_norm : ∀ {l : Str}, (∀ o ∈ l.opt τ, o.isSome) → l.norm.solid = true
  | [], _ => rfl
  | p :: r, h => by
    have ih := solid_norm (l := r) fun o ho => h o (List.mem_append_right _ ho)
    rw [Str.norm]
    unfold Str.push
    cases z : Nat.beq p.len 0
    · have : (p.byte τ 0).isSome := h _ (List.mem_append_left _ (List.mem_map.2 ⟨0, by
        simpa [Nat.pos_iff_ne_zero] using Nat.ne_of_beq_eq_false z, rfl⟩))
      generalize Str.norm r = t at *
      simp only [Bool.cond_false]
      split
      any_goals exact ih
      · rename_i s t _; cases s.a.beq t.a && (s.lo + s.n).beq t.lo <;> exact ih
      all_goals cases p <;> simp_all [Piece.byte]
    · exact ih

omit [Perm] in
theorem Sd.solid {x b} (h : Sd τ x b) : x.norm.solid = true := solid_norm (τ := τ) (by simp [h.2])

omit [Perm] in
theorem Whole.sd {s x} (h : Whole τ s x) : Sd τ s (stateBytes x) := .of h.mt (by obtain ⟨_, rfl, _⟩ := h; rfl)

theorem absorb_ok {a b x y} (hx : x.length = 25) (ha : Sd τ a (stateBytes x)) (s : a.solid = true) (hb : Sd τ b y) :
    Makes T (·.absorb a b) τ (Whole · · (absorbBlock x y)) := fun _ h =>
  let ⟨ρ, p, _, q⟩ := h.absorb' hx ha.mt hb.mt; ⟨ρ, p, q s (hb.append (.zeros _)).solid⟩

theorem absorbAll_ok {f : Nat → Str} {g : Nat → Bytes} : ∀ (l : List Nat) {τ a x}, l ≠ [] → x.length = 25 → Sd τ a (stateBytes x) → a.solid = true →
    (∀ i, Sd τ (f i) (g i)) → Makes T (absorbAll (l.map f) a) τ (Whole · · (l.foldl (fun a i => absorbBlock a (g i)) x))
  | [_], _, _, _, _, hx, ha, s, h => .bind (absorb_ok hx ha s (h _)) fun _ _ w => .pure w
  | _ :: j :: r, _, _, _, _, hx, ha, s, h => .bind (absorb_ok hx ha s (h _)) fun ρ _ w =>
      absorbAll_ok (j :: r) (by simp) (length_block ..) (Whole.sd w) (by obtain ⟨_, rfl, _⟩ := w; rfl) fun i => (h i).mono ρ

theorem absorbed_ok {rate suffix m b} (r : 0 < rate) (h : Sd τ m b) :
    Makes T (absorbed rate suffix m) τ (Whole · · (absorb rate (pad rate (BitVec.ofNat 8 suffix) b))) := by
  have p : Sd τ (padded rate suffix m) (pad rate (BitVec.ofNat 8 suffix) b) := by
    simp only [padded, pad, h.len]
    split
    · exact h.append (BitVec.ofNat_or ▸ Sd.byte (suffix ||| 0x80) :)
    · exact ((h.append (.byte _)).append (.zeros _)).append (.byte 0x80)
  have l : rate ≤ (pad rate (BitVec.ofNat 8 suffix) b).length := by
    have := Nat.mod_le b.length rate
    have := Nat.mod_lt b.length r
    simp only [pad]; split <;> simp <;> omega
  rw [absorbed, p.len, absorb]
  refine absorbAll_ok _ (by simpa using ⟨by omega, l⟩) (by decide) ?_ rfl fun i => p.slice _ _
  rw [show stateBytes Keccak.zero = List.replicate 200 0 by decide +kernel]; exact .zeros 200

theorem first_block {a : Keccak.State} {rate n : Nat} (h : n ≤ rate) (k : n ≤ 200) :
    ((stateBytes a).drop 0).take n = take (squeeze rate a) n := by
  rw [List.drop_zero, take_state k]
  exact List.map_congr_left fun i hi => by
    have := List.mem_range.1 hi
    simp [squeeze, Nat.div_eq_of_lt (show i < rate by omega), Nat.mod_eq_of_lt (show i < rate by omega), Nat.repeat]

theorem hash_ok {rate suffix n m b} (r : 0 < rate) (hn : n ≤ rate) (k : n ≤ 200) (h : Sd τ m b) :
    Makes T (hash rate suffix n m) τ (Sd · · (take (sponge rate (BitVec.ofNat 8 suffix) b) n)) :=
  .bind (absorbed_ok r h) fun _ _ w => .pure (first_block hn k ▸ (Whole.sd w).slice 0 n)

theorem length_absorb (rate : Nat) (p : Bytes) : (absorb rate p).length = 25 := by
  rw [absorb]; generalize p.length / rate = c
  cases c with
  | zero => rfl
  | succ c => rw [List.range_succ, List.foldl_append]; exact length_block ..

theorem prf_ok {η σ s b} (hη : η = 2 ∨ η = 3) (h : Sd τ σ s) : Makes T (prf η σ b) τ (Sd · · (PRF η s b)) := by
  refine .bind (absorbed_ok (by decide) (h.append (.byte b))) fun _ _ w => ?_
  rcases hη with rfl | rfl
  · exact .pure (first_block (rate := 136) (n := 128) (by decide) (by decide) ▸ (Whole.sd w).slice 0 128 :)
  · rw [ite_eq_right (by decide)]
    refine .bind (absorb_ok (length_absorb ..) (Whole.sd w) (by obtain ⟨_, rfl, _⟩ := w; rfl) (b := []) (y := []) ⟨rfl, rfl⟩) fun ρ _ v => .pure ?_
    have := ((((Whole.sd w).mono ρ).slice 0 136).append (((Whole.sd v).slice 0 56).append (y := []) (c := []) ⟨rfl, rfl⟩)).norm
    rw [absorb_nil (length_absorb ..), first_block (rate := 136) (by decide) (by decide), List.drop_zero, take_state (by decide)] at this
    rw [PRF, shake256Take, take_blocks _ 136 56]
    refine this.imp id fun e => e.trans (congrArg _ ?_)
    rw [List.append_nil]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    simp only [shake256, sponge, squeeze, show (136 + i) / 136 = 1 by omega, show (136 + i) % 136 = i by omega]; rfl

theorem noiseOf_ok {η σ s o n} (hη : η = 2 ∨ η = 3) (h : Sd τ σ s) :
    Makes T (noiseOf η σ o n) τ fun τ l => ∀ i < n, Is τ (at' l i) (Spec.Kem.noise η s (o + i)) :=
  (Makes.each (Q := fun i τ t => Is τ t (Spec.Kem.noise η s (o + i))) (fun _ _ _ ρ h => h.mono ρ) fun _ _ ρ =>
    .bind (prf_ok hη (h.mono ρ)) fun _ y x => .pure (a := PT.cbd η y) ⟨x.1, by rw [PT.eval, x.bytes]; rfl⟩).mono
      fun _ _ e i hi => e.at _ i (List.getElem?_range hi)

theorem bytesOfX_ok {x : KX} {b n} (bl : x.below τ.length = true) (s : x.Sat T τ b) (one : ∀ y, x.Sat T τ y → y = b) (l : b.length = n) :
    Makes T (bytesOfX x n) τ (Sd · · b) := fun _ h =>
  let ⟨ρ, a, m⟩ := h.internMt (entry_ok bl s) one l; ⟨ρ, a, .of m rfl⟩

theorem pack_ok {t f} (h : Is τ t f) (l : f.length = 256) : Makes T (bytesOfX (.pack12 t) 384) τ (Sd · · (byteEncode12 f)) :=
  bytesOfX_ok h.1 (h.2 ▸ rfl) (fun _ e => h.2 ▸ e) (Math.Kem.length_byteEncode 12 (by simp [l]))

theorem squeeze_ok {t f d} (h : Is τ t f) (l : f.length = 256) : Makes T (bytesOfX (.squeeze d t) (32 * d)) τ (Sd · · (squeezed d f)) :=
  bytesOfX_ok h.1 (h.2 ▸ rfl) (fun _ e => h.2 ▸ e) (Math.Kem.length_byteEncode d (by simp [l]))

omit [Perm] in
theorem loop_ends {s t a out} (h : SampleLoop s t a out) (e : a = (Math.Kem.accepted s (2 * t)).take 256) :
    ∃ n, 256 ≤ (found s n).length := by
  induction h with
  | @done t a c =>
    refine ⟨t, ?_⟩
    obtain ⟨r, k⟩ := Math.Kem.accepted_prefix s (2 * t) (110 * t)
    have := congrArg List.length (found_eq s t)
    rw [show 2 * (56 * t) = 2 * t + 110 * t by omega, k] at this
    simp [e] at c this; omega
  | @turn t a _ c _ ih =>
    have : (Math.Kem.accepted s (2 * t)).length < 256 := by simp [e] at c; omega
    exact ih (by rw [e, List.take_of_length_le (by omega), Math.Kem.step_eq s t this])

theorem matrix_ok {k ρ' r A} (hk : 0 < k) (h : Sd τ ρ' r) (e : Expands k r A) :
    Makes T (matrix k ρ') τ fun τ l => ∀ i < k, ∀ j < k, Is τ (at' l (i * k + j)) (A i j) := by
  refine (Makes.each (Q := fun n τ t => Is τ t (A (n / k) (n % k))) (fun _ _ _ ρ h => h.mono ρ) fun n hn ρ => ?_).mono fun _ _ e i hi j hj => ?_
  · refine .bind (absorbed_ok (by decide) ((h.mono ρ).append ((Sd.byte _).append (.byte _)))) fun ρ₂ _ ⟨a, ea, l, s⟩ S o => ?_
    subst ea
    have loop := e (n / k) (Nat.div_lt_of_lt_mul (List.mem_range.1 hn)) (n % k) (Nat.mod_lt _ hk)
    have st : stream (τ ++ ρ ++ ρ₂) a = shake128 (r ++ [BitVec.ofNat 8 (n % k), BitVec.ofNat 8 (n / k)]) := by rw [stream, s, lanes_stateBytes (length_absorb ..)]; rfl
    exact ⟨[[]], o.push (entry_ok (by simpa [KX.below, atomOf, atom] using l) (st ▸ loop_ends loop (by simp [Math.Kem.accepted]) :)),
      Is.mono ⟨by simpa [PT.under, atomOf, atom] using l, by show entryOf (stream _ a) = _; rw [st]; exact entryOf_eq loop⟩ _⟩
  · have := e.at .zero (i * k + j) (List.getElem?_range (by
      have := Nat.mul_le_mul_right k (show i + 1 ≤ k from hi); rw [Nat.succ_mul] at this; omega))
    rwa [Nat.mul_comm, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero, Nat.mul_comm] at this

/-! ## Lengths -/

theorem Is.ntt {t f} (h : Is τ t f) : Is τ (.ntt t) (ntt f) := ⟨h.1, by rw [PT.eval, h.2]⟩
theorem Is.inv {t f} (h : Is τ t f) : Is τ (.inv t) (nttInv f) := ⟨h.1, by rw [PT.eval, h.2]⟩
theorem Is.add {s t f g} (h : Is τ s f) (k : Is τ t g) : Is τ (.add s t) (add f g) :=
  ⟨by simp [PT.under, h.1, k.1], by rw [PT.eval, h.2, k.2]⟩
theorem Is.sub {s t f g} (h : Is τ s f) (k : Is τ t g) : Is τ (.sub s t) (sub f g) :=
  ⟨by simp [PT.under, h.1, k.1], by rw [PT.eval, h.2, k.2]⟩
theorem Is.expand {x b} (h : Sd τ x b) (d) : Is τ (.expand d x) (expanded d b) := ⟨h.1, by rw [PT.eval, h.bytes]⟩
theorem Is.decode {x b} (h : Sd τ x b) : Is τ (.decode12 x) (byteDecode12 b) := ⟨h.1, by rw [PT.eval, h.bytes]⟩

omit [Perm] in
theorem length_mul (f g : Poly) : (multiplyNTTs f g).length = 256 := by simp [multiplyNTTs, List.length_flatMap, List.map_const']
omit [Perm] in
theorem length_dot (k f g) : (dot k f g).length = 256 := by
  unfold dot
  induction k with
  | zero => exact List.length_replicate
  | succ k ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, add, List.length_zipWith, length_mul] at *; omega
omit [Perm] in
theorem length_ntt {f : Poly} (h : f.length = 256) : (ntt f).length = 256 := by rw [Math.Kem.ntt_layers f h]; simp [Math.Kem.lens]
omit [Perm] in
theorem length_inv {f : Poly} (h : f.length = 256) : (nttInv f).length = 256 := by rw [Math.Kem.nttInv_layers f h]; simp [Math.Kem.lens]
theorem length_noise (η s n) : (Spec.Kem.noise η s n).length = 256 := by rw [Spec.Kem.noise, Math.Kem.cbd_eq]; simp
omit [Perm] in
theorem length_expanded (d b) : (expanded d b).length = 256 := by simp [expanded]
omit [Perm] in
theorem length_add {f g : Poly} (h : f.length = 256) (k : g.length = 256) : (add f g).length = 256 := by simp [add, h, k]
omit [Perm] in
theorem length_sub {f g : Poly} (h : f.length = 256) (k : g.length = 256) : (sub f g).length = 256 := by simp [sub, h, k]

omit [Perm] in
theorem dot_congr {k} {f g f' g' : Nat → Poly} (h : ∀ i < k, multiplyNTTs (f i) (g i) = multiplyNTTs (f' i) (g' i)) : dot k f g = dot k f' g' := by
  unfold dot
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih fun i hi => h i (by omega), h k (by omega)]

omit [Perm] in
theorem mul_comm' (f g : Poly) : multiplyNTTs f g = multiplyNTTs g f := by
  simp only [multiplyNTTs, baseCaseMultiply]
  congr 1; funext i
  have add : ∀ a b : Zq, a + b = b + a := fun a b => Fin.ext (by rw [Fin.val_add, Fin.val_add, Nat.add_comm])
  rw [Fin.mul_comm f[2 * i]!, Fin.mul_comm f[2 * i + 1]!, Fin.mul_comm f[2 * i]!, Fin.mul_comm f[2 * i + 1]!, add (g[2 * i + 1]! * f[2 * i]!)]

omit [Perm] in
theorem flat_congr {l : List Nat} {f g : Nat → Bytes} (h : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

omit [Perm] in
theorem dot_range (k : Nat) (f g : Nat → Poly) : dot k f (((List.range k).map g)[·]!) = dot k f g :=
  dot_congr fun j hj => by simp [hj]

omit [Perm] in
theorem range_at (f : Nat → Poly) {k i : Nat} (h : i < k) : ((List.range k).map f)[i]! = f i := by simp [h]

/-! ## The algorithms -/

def Fine (P : Params) : Prop := 0 < P.k ∧ (P.η₁ = 2 ∨ P.η₁ = 3) ∧ P.η₂ = 2

def Matrix (τ : List Bytes) (k : Nat) (l : List PT) (A : Spec.Kem.Matrix) : Prop := ∀ i < k, ∀ j < k, Is τ (at' l (i * k + j)) (A i j)
theorem Matrix.mono {k l A} (h : Matrix τ k l A) (ρ) : Matrix (τ ++ ρ) k l A := fun i hi j hj => (h i hi j hj).mono ρ

variable {P : Params}

theorem g_ok {m b} (h : Sd τ m b) : Makes T (hash 72 6 64 m) τ fun τ g => Sd τ (slice g 0 32) (G b).1 ∧ Sd τ (slice g 32 32) (G b).2 :=
  (hash_ok (by decide) (by decide) (by decide) h).mono fun _ _ g => ⟨g.slice 0 32, by
    have := g.slice 32 32
    rwa [List.take_of_length_le (by simp [take])] at this⟩

theorem h_ok {m b} (h : Sd τ m b) : Makes T (hash 136 6 32 m) τ (Sd · · (H b)) := hash_ok (by decide) (by decide) (by decide) h
theorem j_ok {m b} (h : Sd τ m b) : Makes T (hash 136 0x1f 32 m) τ (Sd · · (J b)) := hash_ok (by decide) (by decide) (by decide) h

theorem keyPair_ok (f : Fine P) {seed s A} (h : Sd τ seed s) (l : s.length = 64) (e : Expands P.k (seeds P (s.take 32)).1 A) :
    Makes T (keyPair P seed) τ fun τ x => Sd τ x.1 (keyGenWith P A (s.take 32) (s.drop 32)).1 ∧
      Sd τ x.2.1 (keyGenWith P A (s.take 32) (s.drop 32)).2 ∧ Matrix τ P.k x.2.2.1 A ∧ Sd τ x.2.2.2 (seeds P (s.take 32)).1 := by
  refine .bind (g_ok ((h.slice 0 32).append (.byte _))) fun ρ₁ g hg => .bind (matrix_ok f.1 hg.1 e) fun ρ₂ M hM =>
    .bind (noiseOf_ok f.2.1 (hg.2.mono _)) fun ρ₃ y hy => .bind (noiseOf_ok f.2.1 ((hg.2.mono _).mono _)) fun ρ₄ z hz =>
    .bind (Makes.each (fun _ _ _ ρ h => Sd.mono h ρ) fun i hi ρ => pack_ok
      (.add (.dot (fun j hj => (((hM i (List.mem_range.1 hi) j hj).mono _).mono _).mono _) fun j hj => (((hy j hj).mono _).mono _).ntt)
        ((hz i (List.mem_range.1 hi)).mono _).ntt) (length_add (length_dot ..) (length_ntt (length_noise ..)))) fun ρ₅ t ht =>
    .bind (Makes.each (fun _ _ _ ρ h => Sd.mono h ρ) fun i hi ρ => pack_ok ((((hy i (List.mem_range.1 hi)).mono _).mono _).mono _).ntt
      (length_ntt (length_noise ..))) fun ρ₆ d hd => ?_
  have ek : Sd (τ ++ ρ₁ ++ ρ₂ ++ ρ₃ ++ ρ₄ ++ ρ₅ ++ ρ₆) (cat (t ++ [slice g 0 32])) (keyGenWith P A (s.take 32) (s.drop 32)).1 := by
    have := ((ht.cat.mono ρ₆).append (((((hg.1.mono ρ₂).mono ρ₃).mono ρ₄).mono ρ₅).mono ρ₆)).norm
    rw [cat, glue, List.flatten_append, List.flatten_singleton]
    refine this.imp id fun e => e.trans (congrArg _ ?_)
    simp only [keyGenWith, pkeKeyGen, seeds, List.flatMap_map, List.drop_zero, Nat.zero_add]
    congr 1
    refine flat_congr fun i hi => ?_
    rw [range_at _ (List.mem_range.1 hi), dot_range]
  refine .bind (h_ok ek) fun ρ₇ x hx => .pure ⟨ek.mono _, ?_, ((((Matrix.mono hM _).mono _).mono _).mono _).mono _,
    (((((hg.1.mono _).mono _).mono _).mono _).mono _).mono _⟩
  have z := (((((((h.slice 32 32).mono ρ₁).mono ρ₂).mono ρ₃).mono ρ₄).mono ρ₅).mono ρ₆).mono ρ₇
  rw [List.take_of_length_le (by simp [l])] at z
  have := ((hd.cat.mono ρ₇).append ((ek.mono ρ₇).append (hx.append z))).norm
  generalize cat (t ++ [slice g 0 32]) = ek at *
  simpa [cat, glue, keyGenWith, pkeKeyGen, seeds, List.flatMap_map] using this

theorem encrypt_ok (f : Fine P) {M A ek m r k b s} (hM : Matrix τ P.k M A) (hk : Sd τ ek k) (hm : Sd τ m b) (hr : Sd τ r s) :
    Makes T (encrypt P M ek m r) τ (Sd · · (pkeEncrypt P A k b s)) := by
  refine .bind (noiseOf_ok f.2.1 hr) fun ρ₁ y hy => .bind (noiseOf_ok (.inl rfl) (hr.mono _)) fun ρ₂ z hz =>
    .bind (Makes.each (fun _ _ _ ρ h => Sd.mono h ρ) fun i hi ρ => squeeze_ok
      (.add (.inv (.dot (fun j hj => (((hM j hj i (List.mem_range.1 hi)).mono _).mono _).mono _) fun j hj => (((hy j hj).mono _).mono _).ntt))
        ((hz i (Nat.lt_succ_of_lt (List.mem_range.1 hi))).mono _)) (length_add (length_inv (length_dot ..)) (length_noise ..))) fun ρ₃ u hu =>
    .bind (squeeze_ok (.add (.add (.inv (.dot (fun j _ => .decode (((((hk.mono _).mono _).mono _)).part _ _)) fun j hj => (((hy j hj).mono _).mono _).ntt))
        ((hz _ (Nat.lt_succ_self _)).mono _)) (.expand (((hm.mono _).mono _).mono _) 1))
      (length_add (length_add (length_inv (length_dot ..)) (length_noise ..)) (length_expanded ..))) fun ρ₄ v hv => .pure ?_
  have := ((hu.cat.mono ρ₄).append hv).norm
  rw [cat, glue, List.flatten_append, List.flatten_singleton]
  refine this.imp id fun e => e.trans (congrArg _ ?_)
  simp only [pkeEncrypt, List.flatMap_map, Nat.zero_add, f.2.2, Nat.two_mul, squeezed, expanded, piece, dot_range]

theorem encapsulate_ok (f : Fine P) {M A ek m h k b s} (hM : Matrix τ P.k M A) (hk : Sd τ ek k) (hm : Sd τ m b) (hh : Sd τ h s) :
    Makes T (encapsulate P M ek m h) τ fun τ x => Sd τ x.1 (G (b ++ s)).1 ∧ Sd τ x.2 (pkeEncrypt P A k b (G (b ++ s)).2) :=
  .bind (g_ok (hm.append hh)) fun _ _ g => .bind (encrypt_ok f (hM.mono _) (hk.mono _) (hm.mono _) g.2) fun _ _ c => .pure ⟨g.1.mono _, c⟩

omit [Perm] in
theorem Sd.ek {x b} (h : Sd τ x b) : Sd τ (Kem.slice x (384 * P.k) (ekSize P)) (ekOf P b) := by
  have := h.part (384 * P.k) (ekSize P)
  rwa [show 384 * P.k + ekSize P = 768 * P.k + 32 by unfold ekSize; omega] at this

omit [Perm] in
theorem piece_slice (d : Bytes) {k i : Nat} (h : i < k) : piece (Spec.Kem.slice d 0 (384 * k)) 384 i = piece d 384 i := by
  simp only [piece, Spec.Kem.slice, List.drop_zero, List.take_take]; congr 2; omega

theorem decapsulate_ok (f : Fine P) {kept M A dk c h d b} (hM : Matrix τ P.k M A) (hd : Sd τ dk d) (hc : Sd τ c b) (hh : Sd τ h (hashOf P d)) :
    Makes T (decapsulate P kept M dk c h) τ (Sd · · (decapsWith P A d b)) := by
  have u := fun i => (Is.expand (hc.part (32 * P.du * i) (32 * P.du)) P.du).ntt
  have s := fun i => Is.decode (hd.part (384 * i) 384)
  let U := fun i => PT.ntt (.expand P.du (slice c (32 * P.du * i) (32 * P.du)))
  let V := fun i => PT.decode12 (slice dk (384 * i) 384)
  have w : Is τ (if kept then PT.dot P.k U V else PT.dot P.k V U) (dot P.k (fun i => byteDecode12 (piece (Spec.Kem.slice d 0 (384 * P.k)) 384 i))
      fun i => ntt (expanded P.du (piece b (32 * P.du) i))) := by
    split
    · exact (Is.dot (k := P.k) (fun i _ => u i) fun i _ => s i).imp id (·.trans (dot_congr fun i hi => by rw [piece_slice d hi, mul_comm']; rfl))
    · exact (Is.dot (k := P.k) (fun i _ => s i) fun i _ => u i).imp id (·.trans (dot_congr fun i hi => by rw [piece_slice d hi]; rfl))
  have v := hc.part (32 * P.du * P.k) (32 * P.dv)
  rw [show 32 * P.du * P.k + 32 * P.dv = 32 * (P.du * P.k + P.dv) by rw [Nat.mul_add, Nat.mul_assoc]] at v
  unfold decapsulate
  refine .bind (squeeze_ok (d := 1) (.sub (.expand v P.dv) w.inv) (length_sub (length_expanded ..) (length_inv (length_dot ..)))) fun ρ₁ m hm =>
    .bind (encapsulate_ok f (hM.mono _) ((hd.ek (P := P)).mono _) hm (hh.mono _)) fun ρ₂ x hx =>
    .bind (j_ok (((((hd.part (768 * P.k + 64) 32).append hc).mono _).mono _))) fun ρ₃ j hj => ?_
  have k := hx.1.mono ρ₃
  have c' := hx.2.mono ρ₃
  have c₀ := ((hc.mono ρ₁).mono ρ₂).mono ρ₃
  have sat : (KX.select x.1 j c x.2).Sat T (τ ++ ρ₁ ++ ρ₂ ++ ρ₃) (decapsWith P A d b) := by
    simp only [KX.Sat, k.bytes, hj.bytes, c₀.bytes, c'.bytes, decapsWith, ne_eq, ite_not]; rfl
  refine bytesOfX_ok (by simp only [KX.below, k.1, hj.1, c₀.1, c'.1, Bool.and_self]) sat (fun _ e => Eq.trans e (Eq.symm sat)) ?_
  rw [show decapsWith P A d b = _ from sat, k.bytes, hj.bytes]
  split <;> simp [J, G, shake256Take, sha3, take]

end PQ.Kem
