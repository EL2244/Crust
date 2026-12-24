import Refine.Pingo.Witness.Seeds
import Refine.Pingo.Proof.Steps.Facts
import Refine.Pingo.Proof.Draws.Joined
import Refine.Pingo.Proof.Engine
import Refine.Pingo.Proof.Steering.Own
import Pingo.Scores.Twist.Main
import Pingo.Witness.Proper
/-! # A key, and calls outside that meet their laws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Witness

theorem fits (hn : ℕ) (h : hn ≤ 2 ^ 17) : hn ≤ Usize.max := by have := usize_big; omega
/-- A list of n equal items, for n up to 2^17. -/
def same {T : Type} (n : ℕ) (x : T) : alloc.vec.Vec T := .from (.replicate (min n (2 ^ 17)) x) (fits _ (by simp))
theorem same_val {T : Type} {n : ℕ} (x : T) (h : n ≤ 2 ^ 17) : (same n x).val = .replicate n x := by
  rw [same, alloc.vec.Vec.from_val, Nat.min_eq_left h]
theorem rep_get {T : Type} [Inhabited T] {n i : ℕ} (x : T) (h : i < n) : (List.replicate n x)[i]! = x := by
  rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
def zeros (N : Usize) : Std.Array U8 N := .repeat N 0#u8
/-- Each vector lies along its first place. -/
def vectors₀ : Squares.Vectors := ⟨fun t i => if i = t then 2 ^ 33 else 0⟩
def rotation₀ : latent.rotation.Rotation := ⟨.from ((List.range 33154).map fun n => if ∃ t < 257, n = t * (515 - t) / 2 then 17179869184#i64 else 0#i64)
  (fits _ (by simp)), same 257 295147905179352825856#i128, 0#u128⟩
def twist₀ : latent.Twist := ⟨0#u64, rotation₀⟩
theorem turns : IsRotation rotation₀ vectors₀ := by
  have part (t i : Fin 257) : vectors₀.part t i = if i = t then 2 ^ 33 else 0 := by
    simp only [Squares.Vectors.part, vectors₀]; split_ifs with c e e <;> first | rfl | exact absurd e.ge c
  have sq (t : Fin 257) : vectors₀.square t = 2 ^ 66 := by simp [Squares.Vectors.square, part]
  have mir (t i : Fin 257) : vectors₀.mirror t i = if i = t then 2 ^ 34 else 0 := by
    have : vectors₀.sign t = 1 := by simp [Squares.Vectors.sign, vectors₀]
    rw [Squares.Vectors.mirror, part, this, sq, show (Squares.isqrt (4 * 2 ^ 66) + 1) / 2 = 2 ^ 33 by decide +kernel]
    split_ifs <;> norm_num
  refine ⟨fun t => by rw [sq]; omega, by simp only [sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num, ?_, ?_, fun t i h => ?_⟩
  · have : (fun t : Fin 257 => ∑ i, vectors₀.mirror t i ^ 2) = fun _ => 2 ^ 68 := funext fun t => by simp [mir]
    have v : (295147905179352825856#i128).val = 2 ^ 68 := by simp
    have e : rotation₀.squares.val = .replicate 257 295147905179352825856#i128 := same_val _ (by norm_num)
    have g (n : ℕ) (x : I128) (y : ℤ) (h : x.val = y) : IntsAre (.replicate n x) fun _ : Fin n => y := by
      rw [IntsAre, ints, List.map_replicate, List.ofFn_const, h]
    rw [this, e]; exact g _ _ _ v
  · rw [alloc.vec.Vec.length, show rotation₀.vectors.val = List.map _ _ from alloc.vec.Vec.from_val _ _, List.length_map, List.length_range]; norm_num
  · have ht := t.2; have hi := i.2
    rw [Fin.le_def] at h
    have two (s : ℕ) (hs : s < 257) : 2 * (s * (515 - s) / 2) + s * s = 515 * s := by
      have : 2 ∣ s * (515 - s) := by
        rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
        exacts [Dvd.dvd.mul_right ⟨k, rfl⟩ _, Dvd.dvd.mul_left ⟨257 - k, by omega⟩ _]
      rw [Nat.mul_div_cancel' this, ← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    have e := two t ht
    generalize hn : t.val * (515 - t.val) / 2 = n at e
    have lt : n + (i.val - t.val) < 33154 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt ht
      have : i.val - t.val ≤ u := by omega
      generalize i.val - t.val = d at this
      nlinarith
    rw [mir, show rotation₀.vectors.val = List.map _ _ from alloc.vec.Vec.from_val _ _, getElem!_pos _ _ (by simpa using lt), List.getElem_map,
      List.getElem_range]
    split_ifs with c1 c2 c2
    · rfl
    · obtain ⟨s, hs, e'⟩ := c1
      have f := two s hs
      rw [← e'] at f
      obtain ⟨d, hd⟩ : ∃ d, i.val = t.val + (d + 1) := ⟨i.val - t.val - 1, by have : i.val ≠ t.val := fun h => c2 (Fin.ext h); omega⟩
      rw [hd, Nat.add_sub_cancel_left] at f
      rcases Nat.lt_or_ge t.val s with c | c <;> [obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt c; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le c] <;>
        exfalso <;> nlinarith
    · exact absurd ⟨t.val, ht, by rw [c2, hn]; omega⟩ c1
    · rfl

/-- The matrix reads mirrors and signs alone, which a rotation fixes. -/
theorem matrix_congr {w : latent.rotation.Rotation} {T U : Squares.Vectors} (h : IsRotation w T) (g : IsRotation w U) : T.matrix = U.matrix := by
  have m : T.mirror = U.mirror := funext fun t => funext fun i => by
    by_cases c : t ≤ i
    · exact (h.2.2.2.2 t i c).symm.trans (g.2.2.2.2 t i c)
    · have : i ≠ t := fun e => c e.ge
      simp [Squares.Vectors.mirror, Squares.Vectors.part, c, this]
  have s (V : Squares.Vectors) (t : Fin 257) : V.sign t = if 0 ≤ V.mirror t t then 1 else -1 := by
    have : 0 ≤ (Squares.isqrt (4 * V.square t) + 1) / 2 := Int.ediv_nonneg (by have := Int.sqrt_nonneg (4 * V.square t); unfold Squares.isqrt; omega) (by norm_num)
    simp only [Squares.Vectors.mirror, Squares.Vectors.part, Squares.Vectors.sign, le_refl, if_true]
    generalize (Squares.isqrt (4 * V.square t) + 1) / 2 = r at this
    split_ifs <;> first | rfl | omega
  have e : T.sign = U.sign := funext fun t => by rw [s, s, m]
  funext i j
  simp only [Squares.Vectors.matrix, Squares.Vectors.column]
  unfold Squares.Vectors.reflect Squares.Vectors.eighth
  rw [m, e]
instance : Nonempty Squares.Vectors := ⟨vectors₀⟩
def entries32 (M : Fin 257 → Fin 257 → ℤ) : alloc.vec.Vec I32 :=
  .from ((List.ofFn fun i => List.ofFn (M i)).flatten.map fun v => ⟨BitVec.ofInt 32 v⟩) (fits _ (by
    rw [List.length_map, List.length_flatten, List.map_ofFn, show (List.length ∘ fun i => List.ofFn (M i)) = fun _ => 257 from
      funext fun _ => List.length_ofFn, List.ofFn_const, List.sum_replicate]; norm_num))
/-- Floats that leave each value to the program, and the model's matrix. -/
@[reducible] def world : Ext := { idle with
  latent_Twist_matrix w := ok (entries32 (epsilon fun T : Squares.Vectors => IsRotation w.rotation T).matrix) }
theorem proposes : @Proposes world := fun _ _ => (spec_ok (0#i64, 0#i64, true)).2 nofun
theorem matrices : @Matrices world := fun _ _ _ _ w T _ h v => (spec_ok _).2 (by
  rw [matrix_congr (epsilon_spec (p := fun T : Squares.Vectors => IsRotation w.rotation T) ⟨T, h⟩) h, entries32, alloc.vec.Vec.from_val, ints,
    List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  have := abs_lt.1 (Ow.matrix_lt T h.1 v i j)
  show (BitVec.ofInt 32 (T.matrix i j)).toInt = T.matrix i j
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega)
/-- The laws of the two calls that read floats hold together. -/
theorem floats : ∃ _ : Ext, Proposes ∧ Matrices := ⟨world, proposes, matrices⟩
instance : Nonempty Scores.KeptWords := Scores.printedHolds.1
/-- The values of an engine, and those of the code's own under a key. -/
structure Core where
  start : Bytes → ℕ → ℕ → Option (engine.Engine × Bytes)
  step : engine.Engine → Bytes → Option (Except Abort (engine.Engine × Bytes ⊕ List ℕ × Bytes))
  verdict : engine.Engine → Bool
  live : engine.Engine → ℕ → Prop
def Core.Own (c : Core) (key : key.Key) : Prop :=
  (∀ O : Outside, MeetsEngine key { O with start := c.start, step := c.step, verdict := c.verdict } c.live) ∧
  (∀ pid b s, (pid.length = 64 → 0 < b * s → b * s ≤ 2 ^ 16 → (c.start pid b s).isSome) ∧ ∀ y ∈ c.start pid b s, c.live y.1 (b * s)) ∧
  ∀ e n x, c.live e n → ∃ r ∈ c.step e x, match r with
    | .ok (.inl y) => c.live y.1 n
    | .ok (.inr d) => d.1.length = n ∧ (∀ v ∈ d.1, v < 2 ^ 13) ∧ d.2.length = 64
    | .error _ => True
theorem exists_core (hw : Words64) {Γ : Family} {key : key.Key} {K : Signer Γ} (h : IsKey key K) : ∃ c : Core, c.Own key := by
  obtain ⟨a, b, c, d, h⟩ := Eng.ownEngine hw Γ key K h
  exact ⟨⟨a, b, c, d⟩, h⟩
variable (c : Core)
def apart : Outside where
  start := c.start
  step := c.step
  verdict := c.verdict
  fix _ _ := none
  twist _ _ _ _ := some twist₀
  void _ := false
  matrix _ _ _ := 0
  latent _ _ _ _ := none
  nonce _ _ _ _ := none
  steer _ _ := none
/-- The values of a rotation and a steering, and those of the code's own under a key. -/
structure Rest where
  twist : Bytes → ℕ → ℕ → ℕ → Option latent.Twist
  void : latent.Twist → Bool
  matrix : latent.Twist → Fin 257 → Fin 257 → ℤ
  steer : Bytes → List ℕ → Option Pick
  toW : latent.Twist → Scores.printed.W
def Rest.on (ρ : Rest) (O : Outside) : Outside := { O with twist := ρ.twist, void := ρ.void, matrix := ρ.matrix, steer := ρ.steer }
def Rest.vec (ρ : Rest) (w : latent.Twist) : Squares.Vectors := Scores.vectors (ρ.toW w).2
def Rest.Own (ρ : Rest) (key : key.Key) (r : Coin.Row) (k : Common.KeyOnly.Public) : Prop :=
  (∀ (O : Outside) live, MeetsEngine key O live → @MeetsRest world key (ρ.on O) live) ∧
  (∀ tr b k p, ∀ w ∈ ρ.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (ρ.vec w) ∧
    Scores.printed.shift (ρ.toW w) = w.shift.val ∧ Scores.printed.matrix (ρ.toW w) = ρ.matrix w ∧ (Scores.printed.void (ρ.toW w) ↔ ρ.void w = true)) ∧
  (∀ mu x, Common.fixed shake (Pingo.steer (.spec r.active r.dev2) k mu x) =
    pure ((ρ.steer mu (List.ofFn fun c => (x c).val)).map World.pickOf)) ∧
  ∀ mu l, ∀ c ∈ ρ.steer mu l, JointTest.Fit (World.pickOf c).c
/-- The engine, the rotation, the steering and the draws are the code's own. -/
def outside (ρ : Rest) (r : Coin.Row) (S : Shaped) (A : Common.Mat) : Outside := own (ρ.on (apart c)) r ρ.vec (fun _ => S) A
variable {c}
theorem rest {key : key.Key} {ρ : Rest} {r k} (hc : c.Own key) (hρ : ρ.Own key r k) : @MeetsRest world key (ρ.on (apart c)) c.live :=
  hρ.1 _ _ (hc.1 (apart c))
theorem meets (hw : Words64) {Γ : Family} (key : key.Key) (K : Signer Γ) (hr : OnRow key.group.val.d Γ.row) (hc : c.Own key) {ρ : Rest} {k}
    (hρ : ρ.Own key Γ.row k) (S A) (hk : ∀ t, some t ∈ key.turns.val → Prompt ∧ IsGroup key.group.val A ∧ IsShape t.shape Γ.row S) :
    @Meets Γ world key K (outside c ρ Γ.row S (Fips204.toMat A)) c.live :=
  @joined_draws world hw Γ key K (ρ.on (apart c)) c.live _ _ _ hr (rest hc hρ)
    (fun _ _ _ _ w h => ⟨(hρ.2.1 _ _ _ _ w h).1, (hρ.2.1 _ _ _ _ w h).2.1⟩) fun _ t h => hk t (List.mem_of_getElem? h)
def fixed₀ : latent.Fixed := ⟨.new _, .repeat _ 0#i64, 0#u64⟩
def latent₀ : glaze.latent.Latent := ⟨15#usize, 106959287044857083980685829656805376#i128, same 257 0#i128⟩
/-- Draws that give fixed values and read nothing, in the place of the code's own. -/
def constant (c : Core) (st : Bytes → List ℕ → Option Pick) : Outside := { apart c with
  fix _ i := some (fixed₀, i), latent _ _ _ i := some (latent₀, i), nonce _ _ _ i := some ((0, .replicate 1536 0), i), steer := st }

/-- The model's family on the first row. -/
def family : Family := Pingo.Witness.zeroKey (ρ := Coin.rows[0]) (List.getElem_mem _)
def width₀ : gauss.width.Width := ⟨0#usize, zeros _, 0#usize, 0#u32, .repeat _ (zeros _)⟩
def shape₀ : gauss.Shape := ⟨width₀, width₀, 0#usize, 0#usize⟩
def group₀ (d : params.Derived) : key.Group where
  d := d
  kid := zeros _
  «public» := ⟨params.FORMAT, zeros _, ⟨0#usize, 0#usize, .repeat _ (.repeat _ (.repeat _ 0#u32))⟩, .new _, .new _, .new _, zeros _⟩
  fraction := .new _
  steering := ⟨.new _, .new _, .repeat _ (.new _), .new _, 0#u8, 0#i32⟩
  samplers := ⟨.repeat _ 0#i64, shape₀, ⟨.repeat _ 0#i64, .repeat _ 0#i64, 0#u128, 0#u128⟩⟩
  ramp := ⟨0#usize, 0#usize, .repeat _ 0#u64, 0#i64, shape₀, shape₀⟩
  sid := zeros _
  salt := zeros _
  did := zeros _

theorem exists_seeds (hw : Words64) : ∃ (d : params.Derived) (set : alloc.vec.Vec Usize) (s : seeds.Seeds) (σ : _), OnRow d family.row ∧
    nats set.val = List.ofFn (fun p : Fin 5 => p.val) ∧
    IsSeeds family.places s (4 : Fin 5) (fun U : Sets 5 2 => word (Seeds.group (Function.Embedding.refl (Fin 5)) U)) σ := by
  have big := usize_big
  have hc : Counts family.places := fun _ => rfl
  obtain ⟨d, hd⟩ : ∃ d, OnRow d family.row := by
    have h := derives.1
    generalize params.ROWS.val = l at h
    cases h with | cons h _ => obtain ⟨d, -, -, hd⟩ := spec_imp_exists h; exact ⟨d, hd⟩
  let set : alloc.vec.Vec Usize := .from [0#usize, 1#usize, 2#usize, 3#usize, 4#usize] (by simp; omega)
  have hs : nats set.val = List.ofFn fun p : Fin 5 => p.val := by simp [set, nats, List.ofFn_succ]
  obtain ⟨r, -, h1, h2⟩ := spec_imp_exists ((makes (laws hw) hw 5 family.places hc).1 5 2 (.refl _) (alloc.vec.Vec.deref set) 2#usize 4#usize
    (same 6 (zeros _)) (by norm_num) (by simpa using hs) rfl)
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (h1 (by simp [SizesOfRow]) (by simp) (by
    show (same _ _).val.length = _
    rw [same_val _ (by norm_num)]; rfl))
  obtain ⟨-, hm, -, j, σ, h⟩ := h2 s rfl
  have hj : j = (4 : Fin 5) := Fin.ext (by rw [← h.2.2.1, hm]; rfl)
  subst hj
  exact ⟨d, set, s, σ, hd, hs, h⟩
def turn₀ : key.Turn := ⟨same 5 (.repeat _ 0#u32), ⟨same 11 (.repeat _ 0#i64), 1024#i64, .repeat _ 0#i64, .repeat _ 0#i128, .repeat _ 0#i128⟩⟩
theorem shape_is (r : Coin.Row) : IsShape turn₀.shape r ⟨1024, 0, 0, 0⟩ := by
  have w0 : Relation.whole (0 : Fin 128 → ℤ) = fun _ => 0 := funext fun m => by simp [Relation.whole]
  have z {ty} (o : IScalar ty) (h : o.val = 0) : IntsAre (Array.repeat 256#usize o).val fun _ : Fin 256 => 0 := by
    rw [IntsAre, Array.repeat_val, ints, List.map_replicate, List.ofFn_const, h]; rfl
  refine ⟨⟨rfl, ?_, fun j => ?_, w0 ▸ z _ rfl, w0 ▸ z _ rfl⟩, by simp, fun g n _ _ t => by simp [pulled, w0, Relation.spin]⟩
  · show (same _ _).val.length = _
    rw [same_val _ (by norm_num)]; rfl
  · rw [turn₀, same_val _ (by norm_num), rep_get _ j.2]; exact z _ rfl
def matrix₀ : mldsa.ring.Matrix := ⟨6#usize, 5#usize, .repeat _ (.repeat _ (.repeat _ 0#u32))⟩
def rows₀ : Vector (Vector Fips204.Rq 5) 6 := .ofFn fun r => Mldsa.vq (matrix₀.rows.val[r.val]!).val 5
/-- The public key with the matrix rows₀ of zeros, a seed of zero and t of zero. -/
def key₀ : Common.KeyOnly.Public := ⟨⟨0, Fips204.toMat rows₀⟩, 0⟩
def public₀ (p : glaze.fips.Public) (tr : Digest) : glaze.fips.Public :=
  { p with format := params.FORMAT, a := matrix₀, t0 := same 6 (.repeat _ 0#i64), tr := tr }
/-- A key with the samplers x of its row, a matrix and t0 of zero, and the table T. -/
def fitted (key : key.Key) (x : nonce.Samplers) (tr : Digest) (T : steer.Table) : pingo.key.Key :=
  { key with group := ⟨{ key.group.val with samplers := x, «public» := public₀ key.group.val.public tr, steering := T }⟩ }
theorem matrix_is : Mldsa.IsMatrix matrix₀ rows₀ := by
  refine ⟨rfl, rfl, by norm_num, by norm_num, fun r => ⟨?_, by simp [rows₀]⟩⟩
  have := r.2
  show Mldsa.AllRed (matrix₀.rows.val[r.val]!).val 5
  rw [matrix₀, Array.repeat_val, rep_get (n := (8#usize).val) _ (by simp; omega), Array.repeat_val]
  refine ⟨by simp, fun i hi k hk => ?_⟩
  rw [rep_get (n := (7#usize).val) _ (by simp; omega), Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; decide
theorem public_is (p tr) : IsPublicKey (public₀ p tr) key₀ := by
  have e : (public₀ p tr).t0.val = .replicate 6 (.repeat _ 0#i64) := same_val _ (by norm_num)
  refine ⟨⟨rows₀, matrix_is, rfl⟩, by rw [alloc.vec.Vec.length, e]; rfl, fun i => ?_⟩
  have := i.2
  rw [e, rep_get _ (by omega), Array.repeat_val, rep_get (n := (256#usize).val) (i := i.val % 256) _ (Nat.mod_lt i.val (by decide : 0 < 256))]
  show (0 : ℤ) = Common.modpm ((0 : Fq).val : ℤ) 8192
  rw [ZMod.val_zero]; rfl
theorem exists_fit (hw : Words64) (key : key.Key) {r} (h : OnRow key.group.val.d r) (tr : Digest) : ∃ x T ρ,
    IsGroup (fitted key x tr T).group.val rows₀ ∧ Rest.Own ρ (fitted key x tr T) r key₀ := by
  let _ := world
  obtain ⟨x, hx⟩ := (nonces hw key.group.val _ h).1
  have d2 : ∀ r ∈ Coin.rows.take 10, 0 < r.dev2 ∧ r.dev2 ≤ 50000 := by decide +kernel
  obtain ⟨T, hT, -⟩ := spec_imp_exists (steers hw _ _ _ r.dev2 h.1.dev2 (d2 r h.2).1 (d2 r h.2).2 (public_is key.group.val.public tr))
  obtain ⟨a, b, c, d, e, f⟩ := ownRest proposes matrices hw (fitted key x tr T) r key₀ h (public_is _ tr) hT
  exact ⟨x, T, ⟨a, b, c, d, e⟩, ⟨hx, rfl, matrix_is⟩, f⟩
theorem key_fit {Γ : Family} {key : key.Key} {K : Signer Γ} (h : IsKey key K) (x T) : IsKey (fitted key x key.group.val.public.tr T) K :=
  ⟨h.row, h.names, h.set, h.seeds, h.pairs, h.turns⟩
/-- The last of five signers, with a share and kappa of zero in each turn. -/
def signer (σ : Sets family.row.T family.row.f → Bytes) : Signer family :=
  ⟨.refl (Fin 5), (4 : Fin 5), bytes (zeros 64#usize).val, bytes (zeros 64#usize).val, σ, fun _ => bytes (zeros 32#usize).val, fun _ => some (0, 0), 0, 0⟩
theorem signer_key (hw : Words64) : ∃ (key : key.Key) (σ : _), IsKey key (signer σ) ∧ ∀ t ∈ key.turns.val, t = some turn₀ := by
  obtain ⟨d, set, s, σ, hd, hs, h⟩ := exists_seeds hw
  have hc : Counts family.places := fun _ => rfl
  refine ⟨⟨⟨group₀ d⟩, set, 4#usize, s, same 5 (zeros _), same 5 (some turn₀)⟩,
    σ, ⟨⟨hd, hc⟩, ⟨rfl, rfl⟩, ⟨hs, rfl⟩, h, ?_, ?_, fun n hn => ?_⟩, fun t ht => by
      rw [same_val _ (by norm_num)] at ht; exact List.eq_of_mem_replicate ht⟩
  · rw [same_val _ (by norm_num), List.map_replicate]; exact (List.ofFn_const 5 _).symm
  · show (same _ _).val.length = _
    rw [same_val _ (by norm_num)]; rfl
  · have hn : n < 5 := hn
    rw [same_val _ (by norm_num), getElem!_pos (List.replicate _ _) _ (by simpa using hn), List.getElem_replicate]
    have e : turn₀.share.val = .replicate 5 (.repeat _ 0#u32) := same_val _ (by norm_num)
    refine ⟨by rw [alloc.vec.Vec.length, e]; rfl, ?_, funext fun x => ?_, ?_, by simp⟩
    · refine ⟨by rw [e, List.length_replicate], fun i hi k hk => ?_⟩
      rw [e, rep_get _ hi, Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; decide
    · have := x.2
      rw [flat, e, rep_get _ (by omega), Array.repeat_val, rep_get (n := (256#usize).val) (i := x.val % 256) _ (Nat.mod_lt x.val (by decide : 0 < 256))]; rfl
    · have : Relation.whole (0 : Fin 128 → ℤ) = fun _ => 0 := funext fun m => by simp [Relation.whole]
      rw [this, IntsAre, turn₀, Array.repeat_val, ints, List.map_replicate, List.ofFn_const]; rfl
/-- The last of five signers holds a key with no share. It is idle in the first block. -/
theorem exists_key (hw : Words64) : ∃ (key : key.Key) (K : Signer family), IsKey key K ∧ ¬ family.Active 0 K.j ∧ (∀ t ∈ key.turns.val, t = none) ∧
    K.kid = .replicate 64 0 ∧ List.ofFn K.party = [0, 1, 2, 3, 4] ∧ K.j.val = 4 := by
  obtain ⟨d, set, s, σ, hd, hs, h⟩ := exists_seeds hw
  have hc : Counts family.places := fun _ => rfl
  refine ⟨⟨⟨group₀ d⟩, set, 4#usize, s, same 5 (zeros _), same 5 none⟩,
    ⟨.refl (Fin 5), (4 : Fin 5), bytes (zeros 64#usize).val, bytes (zeros 64#usize).val, σ, fun _ => bytes (zeros 32#usize).val, fun _ => none, 0, 0⟩,
    ⟨⟨hd, hc⟩, ⟨rfl, rfl⟩, ⟨hs, rfl⟩, h, ?_, ?_, fun n hn => ?_⟩, ?_, fun t ht => ?_,
    by show bytes (zeros 64#usize).val = _; rw [zeros, Array.repeat_val, bytes, List.map_replicate]; rfl, rfl, rfl⟩
  · rw [same_val _ (by norm_num), List.map_replicate, List.ofFn_const]; rfl
  · show (same _ _).val.length = _
    rw [same_val _ (by norm_num)]; rfl
  · have hn : n < 5 := hn
    rw [same_val _ (by norm_num), getElem!_pos (List.replicate _ _) _ (by simpa using hn), List.getElem_replicate]
    trivial
  · rintro ⟨⟨a, ha⟩, e⟩
    have ha : a < 3 := ha
    have : (0 % 5 + a) % 5 = 4 := congrArg Fin.val e
    omega
  · rw [same_val _ (by norm_num)] at ht; exact List.eq_of_mem_replicate ht

/-- The ranges of the draws can be met, apart from Prompt: a rotation, and a group and a shape on the first row. -/
theorem ranges (hw : Words64) : ∃ (G : key.Group) (s : shape.Shape) (w : latent.rotation.Rotation), OnRow G.d family.row ∧
    (∃ A, IsGroup G A) ∧ (∃ S, IsShape s family.row S) ∧ ∃ T, IsRotation w T := by
  obtain ⟨key, K, h, -⟩ := exists_key hw
  obtain ⟨x, T, -, hx, -⟩ := exists_fit hw key h.row.1 (zeros _)
  exact ⟨(fitted key x (zeros _) T).group.val, turn₀.shape, rotation₀, h.row.1, ⟨_, hx⟩, ⟨_, shape_is _⟩, _, turns⟩

end Witness

end Refine.Pingo
