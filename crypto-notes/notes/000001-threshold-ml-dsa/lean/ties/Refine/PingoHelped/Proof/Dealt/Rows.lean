import Refine.PingoHelped.Proof.Dealt.Ops
import Refine.Pingo.Proof.Names.Hashes
import Refine.Pingo.Proof.Bodies.Lanes
/-! # The rows -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open AdjoinRoot (of)
open dealt ControlFlow

open Glaze (Fed firstKept)
open relation.rows (Entries Halves)
namespace Pt
variable {α β γ δ σ : Type}

/-- mapM over a range, as a fold. -/
theorem mapM_fold (g : ℕ → Dr α) (n i : ℕ) : (List.range n).mapM g i =
    (List.range' 0 n).foldlM (fun (y : List α × ℕ) t => (g t y.2).map fun q => (y.1 ++ [q.1], q.2)) ([], i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldlM_append, ← ih, List.range_succ, List.mapM_append]
    show ((List.range n).mapM g i >>= _) = _
    cases (List.range n).mapM g i with
    | none => rfl
    | some y =>
      simp only [List.mapM_cons, List.mapM_nil, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul]
      show ((g n y.2 >>= _) >>= _) = (Option.map _ (g n y.2) >>= _)
      cases g n y.2 <;> rfl
/-- A loop on 0..n that runs g t in turn t. -/
theorem mapM_runs (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : ℕ → Dr α) (R : List α → ℕ → σ → Prop)
    (post : γ → List α × ℕ → Prop) (n : Usize) (s : σ) (i : ℕ) (h0 : R [] i s)
    (hs : ∀ (k : Usize) it it' s xs j, k.val < n.val → nextOf it = .ok (some k, it') → xs.length = k.val → R xs j s →
      Runs (body (it, s)) (g k.val j) fun r q => ∃ s', r = cont (it', s') ∧ R (xs ++ [q.1]) q.2 s')
    (hd : ∀ it it' s xs j, nextOf it = .ok (none, it') → xs.length = n.val → R xs j s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y (xs, j) ⦄) :
    Runs (loop body (⟨0#usize, n⟩, s)) ((List.range n.val).mapM g i) post := by
  rw [mapM_fold]
  refine Runs.index_loop body _ (fun k s t => t.1.length = k ∧ R t.1 t.2 s) post 0#usize n s ([], i) (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' s ⟨xs, j⟩ - hk e ⟨h1, h2⟩
    have := hs k it it' s xs j hk e h1 h2
    dsimp only
    cases d : g k.val j with
    | none => simpa [d, Runs] using this
    | some q =>
      rw [d] at this
      refine spec_mono this ?_
      rintro _ ⟨s', rfl, h⟩
      exact ⟨s', rfl, by simpa using h1, h⟩
  · rintro it it' s ⟨xs, j⟩ e ⟨h1, h2⟩
    exact hd it it' s xs j e h1 h2
theorem mapM_length {g : ℕ → Dr α} {n i y} (h : (List.range n).mapM g i = some y) : y.1.length = n := by
  induction n generalizing y with
  | zero => cases h; rfl
  | succ n ih =>
    rw [mapM_fold, List.range'_concat, List.foldlM_append, ← mapM_fold] at h
    obtain ⟨z, e, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.foldlM_cons, List.foldlM_nil] at h
    obtain ⟨_, e', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    cases h
    simp [ih e]
/-- A rejection loop that goes on after a candidate is kept. -/
theorem kept_then (body : σ → Result (ControlFlow σ γ)) (w : ℕ) (keep : Bytes → Option α) (f : Flow) (At : σ → ℕ → Prop)
    (k : α × ℕ → Option δ) (post : γ → δ → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hs : ∀ s j, At s j → body s ⦃ r => ∃ s', r = cont s' ∧ match keep (read f j w) with
      | some v => Runs (loop body s') (k (v, j + w)) post
      | none => At s' (j + w) ⦄) :
    Runs (loop body s) (firstKept w keep f i >>= k) post := by
  unfold Glaze.firstKept
  split
  · rename_i h
    have key : ∀ t j s v, At s j → keep (read f (j + w * t) w) = some v → (∀ u < t, ¬ (keep (read f (j + w * u) w)).isSome) →
        Runs (loop body s) (k (v, j + w * (t + 1))) post := by
      intro t
      induction t with
      | zero =>
        intro j s v a e _
        have := hs s j a
        rw [Nat.mul_zero, Nat.add_zero] at e
        simp only [e] at this
        obtain ⟨_, e', s', rfl, q⟩ := spec_imp_exists this
        rw [Glaze.loop_turn, e']
        simpa using q
      | succ t ih =>
        intro j s v a e m
        have := hs s j a
        have n : keep (read f j w) = none := by simpa using m 0 (by omega)
        simp only [n] at this
        obtain ⟨_, e', s', rfl, q⟩ := spec_imp_exists this
        rw [Glaze.loop_turn, e', bind_tc_ok]
        have := ih (j + w) s' v q (by rw [← e]; congr 2; ring) fun u hu => by
          have := m (u + 1) (by omega)
          rwa [show j + w * (u + 1) = j + w + w * u by ring] at this
        rwa [show j + w + w * (t + 1) = j + w * (t + 1 + 1) by ring] at this
    exact key _ i s _ h0 (Option.some_get _).symm fun u hu => Nat.find_min h hu
  · rename_i h
    refine Glaze.loop_div body (fun s => ∃ t, At s (i + w * t)) ?_ s ⟨0, by simpa using h0⟩
    rintro s ⟨t, a⟩
    have := hs s _ a
    have n : keep (read f (i + w * t) w) = none := by
      by_contra c
      exact h ⟨t, Option.isSome_iff_ne_none.2 c⟩
    simp only [n] at this
    refine spec_mono this ?_
    rintro _ ⟨s', rfl, q⟩
    exact ⟨s', rfl, t + 1, by rwa [show i + w * (t + 1) = i + w * t + w by ring]⟩

theorem b32 {v : ℤ} (h : |v| < 2 ^ 31) : Int.bmod v (2 ^ 32) = v := by
  have := abs_lt.1 h; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
theorem b64 {v : ℤ} (h : |v| < 2 ^ 63) : Int.bmod v (2 ^ 64) = v := by
  have := abs_lt.1 h; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
theorem b128 {v : ℤ} (h : |v| < 2 ^ 127) : Int.bmod v (2 ^ 128) = v := by
  have := abs_lt.1 h; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
theorem sub32 (x y : I32) (h : |x.val - y.val| < 2 ^ 31) : (core.num.I32.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I32.wrapping_sub_val_eq]; exact b32 h
theorem mul32 (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; exact b32 h
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact b64 h
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact b64 h
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact b128 h
theorem sub128 (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I128.wrapping_sub_val_eq]; exact b128 h
theorem shl128 (x : I128) (k : I32) (n : ℕ) (e : k.val = n) (hn : n < 128) (h : |x.val * 2 ^ n| < 2 ^ 127) :
    x <<< k ⦃ r => r.val = x.val * 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, e, Int.toNat_natCast, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  exact b128 h

theorem hc32 {ty} (u : UScalar ty) (h : u.val < 2 ^ 31) : (UScalar.hcast .I32 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact b32 (by rw [Nat.abs_cast]; omega)
theorem hc64 {ty} (u : UScalar ty) (h : u.val < 2 ^ 63) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact b64 (by rw [Nat.abs_cast]; omega)
theorem hc128 {ty} (u : UScalar ty) (h : u.val < 2 ^ 127) : (UScalar.hcast .I128 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact b128 (by rw [Nat.abs_cast]; omega)
theorem uc {ty tu} (x : IScalar ty) (h0 : 0 ≤ x.val) (h : x.val < 2 ^ 32) (hu : 32 ≤ UScalarTy.numBits tu) : ((IScalar.hcast tu x).val : ℤ) = x.val := by
  have : (2 : ℤ) ^ 32 ≤ 2 ^ tu.numBits := pow_le_pow_right₀ (by norm_num) hu
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h0 (by omega)]; omega

/-! ## Entries of a matrix -/

/-- The next byte that e gives is byte j of f. -/
def At (e : Entries) (f : Flow) (j : ℕ) : Prop := e.at.val ≤ 136 ∧ Gives e.s f (j + (136 - e.at.val)) ∧
  ∀ k, e.at.val ≤ k → (h : k < e.block.val.length) → byte e.block.val[k] = f (j + (k - e.at.val))
theorem entries_new {x l ps} (h : Fed x l ps) (masked : Slice U8) (hm : masked.length < 2 ^ 56) : Entries.new x masked ⦃ a e =>
    let f := stream cshake l (ps ++ [bytes masked.val]); bytes a.val = read f 0 64 ∧ At e f 64 ⦄ := by
  unfold Entries.new
  step as ⟨y, ey⟩
  rw [ey]
  step with Glaze.fed_string h masked (by simp only [Slice.length] at hm; omega) as ⟨y1, h1⟩
  step with Glaze.fed_finish h1 as ⟨s, hs⟩
  step as ⟨a, back, ea, eb⟩
  have la : a.val.length = 64 := by rw [ea]; simp
  step with Mldsa.squeeze_spec s a hs as ⟨s2, b, g1, g2, g3⟩
  rw [la] at g1 g2 g3
  have B : relation.rows.BLOCK.val = 136 := by simp [relation.rows.BLOCK]
  refine ⟨by rw [eb, Glaze.back_val _ _ g1, g2], by simp [B], by simpa [B] using g3, fun k hk h => ?_⟩
  simp only [B] at hk; simp at h; omega
/-- One turn of the loop that fills a row. -/
theorem row_turn {e f j} (h : At e f j) (out : Slice I32) (i : Usize) (hi : i.val < out.length) :
    Entries.row_loop.body e out i ⦃ r => ∃ e' x i', r = cont (e', out.set i x, i') ∧ At e' f (j + 1) ∧
      if (f j).val < 255 then i'.val = i.val + 1 ∧ x.val = (((f j).val % 5 : ℕ) : ℤ) - 2 else i' = i ⦄ := by
  have B : relation.rows.BLOCK.val = 136 := by simp [relation.rows.BLOCK]
  unfold Entries.row_loop.body
  dsimp only
  rw [if_pos (by scalar_tac)]
  refine spec_bind (Pₘ := fun y : mldsa.keccak.Stream × Std.Array U8 136#usize × Usize => y.2.2.val < 136 ∧ At ⟨y.1, y.2.1, y.2.2⟩ f j) ?_ ?_
  · split
    · rename_i c
      have c : e.at.val = 136 := by rw [c, B]
      step as ⟨a, back, ea, eb⟩
      have la : a.val.length = 136 := by rw [ea]; simp
      step with Mldsa.squeeze_spec e.s a h.2.1 as ⟨s2, b, g1, g2, g3⟩
      rw [la] at g1 g2 g3
      rw [c] at g2 g3
      refine ⟨by simp, by simp, by simpa using g3, fun k _ hk => ?_⟩
      have vb : (back b).val = b.val := by rw [eb, Glaze.back_val _ _ g1]
      have hk' : k < 136 := by simpa using hk
      have := congrArg (·[k]?) g2
      simp only [bytes, Mldsa.read, List.getElem?_map, List.getElem?_ofFn, dif_pos hk', List.getElem?_eq_getElem (g1 ▸ hk')] at this
      simpa [vb] using this
    · rename_i c
      have c : e.at.val ≠ 136 := fun q => c (by scalar_tac)
      have := h.1
      exact (spec_ok _).2 ⟨by dsimp only; omega, h⟩
  rintro ⟨s, a, k⟩ ⟨hk, -, g2, g3⟩
  dsimp only at hk g2 g3
  simp only [uncurry_apply_pair]
  step as ⟨u, hu⟩
  have vu : u.val = (f j).val := by have := g3 k.val le_rfl (by simpa using hk); rw [hu, ← byte_val, this]; simp
  have bu := (f j).isLt
  step as ⟨b, hb⟩
  have vb : b.val = (f j).val := by rw [hb, hc32 _ (by omega), vu]
  step as ⟨k1, hk1⟩
  step as ⟨i5, h5⟩
  have v5 : i5.val = b.val * 205 := by rw [h5, mul32 _ _ (by simp; rw [abs_of_nonneg] <;> omega)]; simp
  step as ⟨i6, h6⟩
  have v6 : i6.val = b.val / 5 := by rw [h6, v5, Scalar.shr_eq]; omega
  step as ⟨i7, h7⟩
  have v7 : i7.val = b.val / 5 * 5 := by rw [h7, mul32 _ _ (by simp; rw [abs_of_nonneg] <;> omega), v6]; simp
  step as ⟨i8, h8⟩
  have v8 : i8.val = b.val % 5 := by rw [h8, sub32 _ _ (by rw [abs_lt]; omega), v7]; omega
  step as ⟨i9, h9⟩
  have v9 : i9.val = b.val % 5 - 2 := by rw [h9, sub32 _ _ (by simp; rw [abs_lt]; omega), v8]; simp
  step as ⟨o1, ho⟩
  step as ⟨i10, h10⟩
  have v10 : i10.val = b.val - 255 := by rw [h10, sub32 _ _ (by simp; rw [abs_lt]; omega)]; simp
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  have v12 : i12.val = if (f j).val < 255 then 1 else 0 := by
    rw [h12, Scalar.i32_and_low _ _ (k := 1) (by norm_num) (by simp), h11, v10, Scalar.shr_eq]; split <;> omega
  step as ⟨i13, h13⟩
  rw [← h13] at v12
  step as ⟨i14, h14⟩
  have v14 : i14.val = if (f j).val < 255 then 1 else 0 := by
    have : (i14.val : ℤ) = i13.val := by
      rw [h14]; exact uc _ (by split_ifs at v12 <;> omega) (by split_ifs at v12 <;> omega) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)
    split_ifs at v12 ⊢ <;> omega
  have lo : out.length ≤ Usize.max := out.property
  step with Usize.add_spec (x := i) (y := i14) (by split_ifs at v14 <;> omega) as ⟨i15, h15⟩
  refine ⟨_, i9, i15, by rw [ho], ⟨by dsimp only; omega, by dsimp only; rwa [show j + 1 + (136 - k1.val) = j + (136 - k.val) by omega], fun q hq l => ?_⟩, ?_⟩
  · dsimp only at hq l ⊢
    rw [g3 q (by omega) l]; congr 1; omega
  · split_ifs at v14 ⊢
    · exact ⟨by omega, by rw [v9, vb]; simp⟩
    · exact UScalar.eq_of_val_eq (by omega)
theorem row_runs {e f j} (h : At e f j) (out : Slice I32) : Runs (Entries.row e out) (rowOf f out.length j) fun r y =>
    At r.1 f y.2 ∧ ints r.2.val = y.1 ∧ r.2.length = out.length ∧ ∀ v ∈ y.1, |v| ≤ 2 := by
  unfold Entries.row Entries.row_loop rowOf
  obtain ⟨g, hg⟩ : ∃ g : Dr ℤ, firstKept 1 (fun b => if number b < 255 then some (((number b % 5 : ℕ) : ℤ) - 2) else none) f = g := ⟨_, rfl⟩
  simp only [hg]
  have key : ∀ n e j (o : Slice I32) (i : Usize), At e f j → o.length = out.length → i.val + n = out.length → (∀ v ∈ (ints o.val).take i.val, |v| ≤ 2) →
      Runs (loop (fun (e, o, i) => Entries.row_loop.body e o i) (e, o, i))
        (((List.replicate n ()).mapM (fun _ => g) j).map fun y => ((ints o.val).take i.val ++ y.1, y.2)) fun r y =>
        At r.1 f y.2 ∧ ints r.2.val = y.1 ∧ r.2.length = out.length ∧ ∀ v ∈ y.1, |v| ≤ 2 := by
    intro n
    induction n with
    | zero =>
      intro e j o i a lo hi hv
      rw [Glaze.loop_turn]
      simp only [Entries.row_loop.body]
      rw [if_neg (by scalar_tac), bind_tc_ok]
      rw [List.take_of_length_le (by simp only [ints_length, Slice.length] at *; omega)] at hv ⊢
      exact Runs.ok ⟨a, by simp, lo, by simpa using hv⟩
    | succ n ih =>
      intro e j o i a lo hi hv
      have e1 : (((List.replicate (n + 1) ()).mapM (fun _ => g) j).map fun y => ((ints o.val).take i.val ++ y.1, y.2)) = g j >>= fun q =>
          ((List.replicate n ()).mapM (fun _ => g) q.2).map fun y => ((ints o.val).take i.val ++ [q.1] ++ y.1, y.2) := by
        rw [List.replicate_succ, List.mapM_cons]
        show Option.map _ (g j >>= _) = _
        cases g j with
        | none => rfl
        | some q =>
          show Option.map _ ((List.replicate n ()).mapM (fun _ => g) q.2 >>= _) = Option.map _ ((List.replicate n ()).mapM (fun _ => g) q.2)
          cases (List.replicate n ()).mapM (fun _ => g) q.2 with
          | none => rfl
          | some y => simp; rfl
      rw [e1]
      nth_rewrite 1 [← hg]
      refine kept_then _ 1 _ f (fun s j => At s.1 f j ∧ s.2.1.length = out.length ∧ s.2.2 = i ∧ (ints s.2.1.val).take i.val = (ints o.val).take i.val)
        _ _ _ j ⟨a, lo, rfl, rfl⟩ ?_
      rintro ⟨e', o', i'⟩ j' ⟨a', lo', ei, t'⟩
      dsimp only at a' lo' ei t' ⊢
      subst ei
      refine spec_mono (row_turn a' o' i' (by omega)) ?_
      rintro _ ⟨e2, x, i2, rfl, a2, c⟩
      refine ⟨_, rfl, ?_⟩
      have nb : number (read f j' 1) = (f j').val := by simp [Mldsa.read, number]
      have li : i'.val < (ints o'.val).length := by simp only [ints_length, Slice.length] at *; omega
      have st : ints (o'.set i' x).val = (ints o'.val).set i'.val x.val := by simp [ints, List.map_set]
      rw [nb]
      split_ifs at c ⊢
      · have tk : (ints (o'.set i' x).val).take i2.val = (ints o.val).take i'.val ++ [x.val] := by
          rw [c.1, st, List.take_add_one, List.take_set_of_le le_rfl, t', List.getElem?_set_self li]; rfl
        have := ih e2 (j' + 1) (o'.set i' x) i2 a2 (by simpa using lo') (by omega) (by
          rw [tk]; intro v hv'
          rcases List.mem_append.1 hv' with q | q
          · exact hv v q
          · rw [List.mem_singleton.1 q, c.2, abs_le]; omega)
        rwa [tk, c.2] at this
      · exact ⟨a2, by simpa using lo', c, by rw [st, List.take_set_of_le le_rfl, t']⟩
  have := key out.length e j out 0#usize h rfl (by simp) (by simp)
  have same (l : List ℕ) : l.mapM (fun _ => g) = (List.replicate l.length ()).mapM (fun _ => g) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, List.replicate_succ, List.mapM_cons, List.mapM_cons, ih]
  rw [same, List.length_range]
  simpa using this

/-! ## Sums on halves -/

/-- h holds the residues v in two halves of 40 bits. -/
def IsHalves (h : Halves) (v : List Fp) : Prop := ∃ lo hi : List ℤ, ints h.1.val = lo ∧ ints h.2.val = hi ∧ lo.length = v.length ∧ hi.length = v.length ∧
  ∀ i < v.length, 0 ≤ lo[i]! ∧ lo[i]! < 2 ^ 40 ∧ 0 ≤ hi[i]! ∧ hi[i]! < 2 ^ 40 ∧ ((hi[i]! * 2 ^ 40 + lo[i]! : ℤ) : Fp) = v[i]!
theorem halves_new {x : Slice fp.Fp} {v} (h : AreFp x.val v) : Halves.new x ⦃ r => IsHalves r v ⦄ := by
  unfold Halves.new Halves.new_loop
  have lx := h.length_eq
  have := x.property
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec I64 × alloc.vec.Vec I64 => IsHalves r v) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun k (r : alloc.vec.Vec I64 × alloc.vec.Vec I64) => IsHalves r (v.take k)) _ _ _ _ (by simp)
    ⟨[], [], rfl, rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi en ⟨lo, up, rfl, rfl, l1, l2, hv⟩
    have hi : i.val < v.length := by simpa [lx] using hi
    simp only [ints_length, List.length_take, Nat.min_eq_left hi.le] at l1 l2 hv
    simp only [Halves.new_loop.body, en, bind_tc_ok, uncurry_apply_pair, fp.Fp.value]
    step as ⟨w, hw⟩
    obtain ⟨w1, w2⟩ : IsFp w v[i.val]! := hw ▸ forall_get h _ _
    have w1 : UScalar.val w < 2 ^ 80 := w1.trans (by norm_num [p])
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have v3 : i3.val = 2 ^ 40 := by rw [h3]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have v5 : i5.val = UScalar.val w % 2 ^ 40 := by
      rw [h5, Scalar.and_low (k := 40) (by omega), h2, UScalar.cast_val_eq]; exact Nat.mod_mod_of_dvd _ (by norm_num [UScalarTy.numBits])
    step as ⟨i6, h6⟩
    have v6 := h6 ▸ hc64 i5 (by omega)
    step as ⟨a1, ha⟩
    step as ⟨w', hw'⟩
    obtain rfl : w = w' := hw.trans hw'.symm
    step as ⟨i8, h8⟩
    rw [Nat.shiftRight_eq_div_pow] at h8
    step as ⟨i9, h9⟩
    have v9 := h9 ▸ hc64 i8 (by omega)
    step as ⟨b1, hb⟩
    refine ⟨_, rfl, _, _, rfl, rfl, by simp [ha, l1]; omega, by simp [hb, l2]; omega, fun k hk => ?_⟩
    simp only [List.length_take] at hk
    simp only [ha, hb, ints, List.map_append, List.map_cons, List.map_nil]
    by_cases c : k < i.val
    · have := hv k c
      simp only [ints] at this
      rw [List.getElem!_append_left _ _ _ (by simpa [l1]), List.getElem!_append_left _ _ _ (by simpa [l2]), List.getElem!_take_of_lt _ _ _ (by omega)]
      rwa [List.getElem!_take_of_lt _ _ _ c] at this
    · obtain rfl : k = i.val := by omega
      rw [List.getElem!_append_right _ _ _ (by simp [l1]), List.getElem!_append_right _ _ _ (by simp [l2]), List.getElem!_take_of_lt _ _ _ (by omega)]
      simp only [List.length_map, l1, l2, Nat.sub_self, List.getElem!_cons_zero]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [← w2, show i9.val * 2 ^ 40 + i6.val = (UScalar.val w : ℕ) by omega]; simp [fpOf]
  · rintro it it' ⟨a, b⟩ en hr
    simp only [Halves.new_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lx])] at hr⟩
theorem dot_sum {R : Type} [Ring R] [Inhabited R] (r : List ℤ) (x : List R) (h : r.length = x.length) :
    dot r x = ∑ i ∈ Finset.range x.length, ((r[i]! : ℤ) : R) * x[i]! := by
  rw [dot, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  simp only [List.length_ofFn] at h2
  simp [List.getElem?_eq_getElem (show j < r.length by omega)]
theorem int_get {ty} (x : Slice (IScalar ty)) (i : Usize) (hi : i.val < x.length) : Slice.index_usize x i ⦃ r => r.val = (ints x.val)[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos _ _ (by simpa using hi)]; simp [ints]
theorem halves_sum (hw : Words64) {h v} (hh : IsHalves h v) (row : Slice I32) (hl : row.length = v.length) (hs : v.length < 2 ^ 21)
    (hr : ∀ a ∈ ints row.val, |a| ≤ 2) : Halves.sum h row ⦃ r => IsFp r (dot (ints row.val) v) ⦄ := by
  obtain ⟨a, b⟩ := h
  obtain ⟨lo, up, e1, e2, l1, l2, hv⟩ := hh
  dsimp only at e1 e2
  have la : a.val.length = v.length := by rw [← l1, ← e1, ints_length]
  have lb : b.val.length = v.length := by rw [← l2, ← e2, ints_length]
  unfold Halves.sum
  simp only [uncurry_apply_pair]
  step as ⟨x, hx, _⟩
  step as ⟨y, hy, _⟩
  have ex : ints x.val = lo := by rw [hx, ← e1]; simp [List.slice, hl, ← la]
  have ey : ints y.val = up := by rw [hy, ← e2]; simp [List.slice, hl, ← lb]
  have r2 (i : ℕ) (hi : i < v.length) : |(ints row.val)[i]!| ≤ 2 := by
    have : i < (ints row.val).length := by simpa [hl] using hi
    rw [getElem!_pos (ints row.val) i this]; exact hr _ (List.getElem_mem this)
  have term (i : ℕ) (hi : i < v.length) (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 ^ 40) : |(ints row.val)[i]! * z| ≤ 2 ^ 41 := by
    have := r2 i hi
    rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (ints row.val)[i]!]
  refine spec_bind (Pₘ := fun s : I64 × I64 => s.1.val = ∑ i ∈ Finset.range v.length, (ints row.val)[i]! * lo[i]! ∧
    s.2.val = ∑ i ∈ Finset.range v.length, (ints row.val)[i]! * up[i]!) ?_ ?_
  · unfold Halves.sum_loop
    refine index_loop _ (fun k (s : I64 × I64) => (s.1.val = ∑ i ∈ Finset.range k, (ints row.val)[i]! * lo[i]! ∧
      s.2.val = ∑ i ∈ Finset.range k, (ints row.val)[i]! * up[i]!) ∧ |s.1.val| ≤ k * 2 ^ 41 ∧ |s.2.val| ≤ k * 2 ^ 41) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨c, d⟩ hi en ⟨⟨s1, s2⟩, b1, b2⟩
      have hi : i.val < v.length := by simpa [hl] using hi
      dsimp only at s1 s2 b1 b2
      obtain ⟨p1, p2, p3, p4, -⟩ := hv _ hi
      have t1 := term _ hi _ p1 p2
      have t2 := term _ hi _ p3 p4
      simp only [Halves.sum_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      step with int_get row i (by omega) as ⟨r, er⟩
      step with int_get x i (by have := congrArg List.length ex; simp only [ints_length, Slice.length] at *; omega) as ⟨x1, ex1⟩
      step with int_get row i (by omega) as ⟨r', er'⟩
      step with int_get y i (by have := congrArg List.length ey; simp only [ints_length, Slice.length] at *; omega) as ⟨y1, ey1⟩
      rw [ex] at ex1; rw [ey] at ey1
      have m1 : (core.num.I64.wrapping_mul (IScalar.cast .I64 r) x1).val = (ints row.val)[i.val]! * lo[i.val]! := by
        have : (IScalar.cast .I64 r).val = r.val := by simp
        rw [mul64 _ _ (by rw [this, er, ex1]; omega), this, er, ex1]
      have m2 : (core.num.I64.wrapping_mul (IScalar.cast .I64 r') y1).val = (ints row.val)[i.val]! * up[i.val]! := by
        have : (IScalar.cast .I64 r').val = r'.val := by simp
        rw [mul64 _ _ (by rw [this, er', ey1]; omega), this, er', ey1]
      have u1 := abs_add_le c.val ((ints row.val)[i.val]! * lo[i.val]!)
      have u2 := abs_add_le d.val ((ints row.val)[i.val]! * up[i.val]!)
      refine ⟨(_, _), rfl, ?_⟩
      dsimp only
      rw [add64 _ _ (by rw [m1]; omega), add64 _ _ (by rw [m2]; omega), m1, m2]
      exact ⟨by rw [Finset.sum_range_succ, ← s1], by rw [Finset.sum_range_succ, ← s2], by push_cast; omega, by push_cast; omega⟩
    · rintro it it' ⟨c, d⟩ en ⟨s, -⟩
      simp only [Halves.sum_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [hl] using s⟩
  rintro ⟨c, d⟩ ⟨s1, s2⟩
  dsimp only at s1 s2
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  have bc : |c.val| ≤ 2 ^ 63 := by have := c.hBounds; rw [abs_le]; simp at this ⊢; omega
  have bd : |d.val| ≤ 2 ^ 63 := by have := d.hBounds; rw [abs_le]; simp at this ⊢; omega
  have cd : (IScalar.cast .I128 d).val = d.val := by simp
  have cc : (IScalar.cast .I128 c).val = c.val := by simp
  rw [abs_le] at bc bd
  step with shl128 _ 40#i32 40 (by simp) (by norm_num) (by rw [cd, abs_lt]; omega) as ⟨s, hs'⟩
  refine spec_mono (fsigned hw _ (d.val * 2 ^ 40 + c.val) (by rw [add128 _ _ (by rw [hs', cd, cc, abs_lt]; omega), hs', cd, cc]) (by rw [abs_lt]; omega))
    fun r hr' => IsFp.eq hr' ?_
  rw [dot_sum _ _ (by simpa using hl), s1, s2, Finset.sum_mul, ← Finset.sum_add_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (hv i (Finset.mem_range.1 hi)).2.2.2.2]; push_cast; ring

theorem xof_two {s l} (hs : Named s l) (a b : Slice U8) (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61) :
    pingo.hash.xof s (Std.Array.make 2#usize [a, b]).to_slice ⦃ d => Gives d (stream cshake l [bytes a.val, bytes b.val]) 0 ⦄ := by
  refine spec_mono (Bd.xof_spec hs _ fun x hx => ?_) fun d hd => by simpa [parts] using hd
  have : x = a ∨ x = b := by simpa using hx
  rcases this with rfl | rfl <;> assumption
variable (hw : Words64)
include hw
theorem weights_runs {s l} (hs : Named s l) (h : Digest) (sums : Slice U8) (hl : Short sums) (n : Usize) (hn : n.val < 2 ^ 31) :
    Runs (relation.rows.weights s h sums n) (weights l (bytes h.val) (bytes sums.val) n.val) fun r y =>
      bytes r.1.val = y.1 ∧ AreK r.2.val y.2 ∧ y.2.length = n.val := by
  unfold relation.rows.weights weights
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  refine spec_mono (xof_two hs h.to_slice sums (by simp) (by simp only [Short] at hl; omega)) fun d hd => ?_
  rw [to_slice_val] at hd
  generalize stream cshake l [bytes h.val, bytes sums.val] = f at hd ⊢
  obtain ⟨⟨a, back⟩, e0, ea, eb⟩ := spec_imp_exists (Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8))
  simp only [lift, ok.injEq] at e0
  rw [e0]
  simp only [uncurry_apply_pair]
  have la : a.val.length = 64 := by rw [ea]; simp
  refine Runs.step ?_
  refine spec_mono (Mldsa.squeeze_spec d a hd) ?_
  rintro ⟨s2, b⟩ ⟨g1, g2, g3⟩
  rw [la] at g1 g2 g3
  simp only [uncurry_apply_pair]
  refine Runs.map (Q := fun r y => AreK r.val y.1 ∧ y.1.length = n.val) ?_ fun r y _ hr => (spec_ok _).2 ⟨by rw [eb, Glaze.back_val _ _ g1, g2], hr⟩
  unfold relation.rows.weights_loop
  refine mapM_runs _ _ (fun xs j (s : mldsa.keccak.Stream × alloc.vec.Vec fp.Ext) => Gives s.1 f j ∧ AreK s.2.val xs) _ n _ _ ⟨by simpa using g3, .nil⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk en lx ⟨q1, q2⟩
    simp only [relation.rows.weights_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id_apply (x := drawK f j)]
    refine Runs.map (kdraw hw q1) ?_
    rintro ⟨e, s1⟩ y - ⟨w1, w2⟩
    simp only [uncurry_apply_pair]
    step with vec_push q2 w1 (by omega) as ⟨o1, ho⟩
    exact ⟨_, rfl, w2, ho⟩
  · rintro it it' ⟨s, o⟩ xs j en lx ⟨-, q2⟩
    simp only [relation.rows.weights_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q2, lx⟩
theorem gaps_runs {fixed l ps} (h : Fed fixed l ps) (masked : Slice U8) (hm : masked.length < 2 ^ 56) {x y : Slice fp.Fp} {u v} (z : Slice I64)
    (hx : AreFp x.val u) (hy : AreFp y.val v) (lx : u.length < 2 ^ 21) (ly : 96 ≤ v.length) (lz : 96 ≤ z.length) :
    Runs (relation.rows.gaps fixed masked x y z) (gaps l ps (bytes masked.val) u v (ints z.val)) fun r g =>
      bytes r.1.val = g.1 ∧ AreFp r.2.val.val g.2 ∧ g.2.length = 96 := by
  unfold relation.rows.gaps gaps
  have R : relation.rows.ROWS.val = 96 := by simp [relation.rows.ROWS]
  have lu := hx.length_eq
  refine Runs.step ?_
  refine spec_mono (entries_new h masked hm) ?_
  rintro ⟨a, e⟩ ⟨g1, g2⟩
  generalize stream cshake l (ps ++ [bytes masked.val]) = f at g1 g2 ⊢
  refine Runs.step ?_
  step with halves_new hx as ⟨hv, hh⟩
  refine Runs.step ?_
  step as ⟨row, _, lrow⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine Runs.map (Q := fun r y => AreFp r.val.val y.1 ∧ y.1.length = 96) ?_ fun r y _ hr => (spec_ok _).2 ⟨g1, hr⟩
  unfold relation.rows.gaps_loop
  rw [← R]
  refine mapM_runs _ _ (fun xs j (s : Entries × alloc.vec.Vec I32 × zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) =>
    At s.1 f j ∧ s.2.1.length = u.length ∧ AreFp s.2.2.val.val xs) _ _ _ _ ⟨g2, by simpa [lu] using lrow, .nil⟩ ?_ ?_
  · rintro k it it' ⟨e, row, o⟩ xs j hk en lx' ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    simp only [relation.rows.gaps_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have := row_runs q1 row.slice
    rw [show row.slice.length = u.length from q2] at this
    show Runs _ (rowOf f u.length j >>= fun q => some (v[k.val]! + dot q.1 u - ((ints z.val)[k.val]! : ℤ), q.2)) _
    refine Runs.bind this ?_
    rintro ⟨e1, s1⟩ q - ⟨w1, w2, w3, w4⟩
    dsimp only at w1 w2 w3
    simp only [uncurry_apply_pair]
    refine Runs.some ?_
    step with slice_get hy k _ rfl (by omega) as ⟨f0, h0⟩
    step with halves_sum hw hh (alloc.vec.Vec.deref ⟨s1⟩) (by simpa using w3) lx (by simpa [w2] using w4) as ⟨f1, h1⟩
    step with fadd hw h0 h1 as ⟨f2, h2⟩
    step with int_get z k (by omega) as ⟨c, hc⟩
    have bc : |c.val| ≤ 2 ^ 63 := by have := c.hBounds; rw [abs_le]; simp at this ⊢; omega
    step with fsigned hw (IScalar.cast .I128 c) c.val (by simp) (by omega) as ⟨f3, h3⟩
    step with fsub hw h2 h3 as ⟨f4, h4⟩
    step with vec_push q3 h4 (by omega) as ⟨o1, ho⟩
    refine ⟨_, rfl, w1, by simpa using w3, ?_⟩
    simpa [w2, hc, AreFp] using ho
  · rintro it it' ⟨e, row, o⟩ xs j en lx' ⟨-, -, q3⟩
    simp only [relation.rows.gaps_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q3, lx'⟩
end Pt

end Refine.PingoHelped.Dealt
