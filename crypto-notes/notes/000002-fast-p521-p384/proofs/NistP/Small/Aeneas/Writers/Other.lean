import NistP.Small.Aeneas.Writers.Sim
/-! # The steps that only other methods take -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {E : Env} {w : World} {α β γ δ : Type} [Abs β α] [Abs δ γ]

theorem hcast_val (x : I32) (h : 0 ≤ x.val) : (IScalar.hcast .Usize x).val = x.val.toNat := by
  have : x.val < 2 ^ 31 := by scalar_tac
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt h (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega)]
theorem nat.ok (x : I32) : Sim E w (.ok (IScalar.hcast .Usize x)) (nat (abs x)) fun _ => w := by
  unfold nat; split; rename_i h
  exacts [.num ((spec_ok _).2 (hcast_val x h)), .fail]
theorem nat.sim (x : I32) : Sim E w (lift (IScalar.hcast .Usize x)) (nat (abs x)) fun _ => w := nat.ok x
theorem number.sim (x : windows.Windows) (i : Usize) : Sim E w (windows.Windows.number x i) (number (abs x) (abs i)) fun _ => w :=
  Sim.bind (index.sim x.chain i) nat.ok
theorem size.sim (x : I32) : Sim E w (core.num.I32.unsigned_abs x) (size (abs x)) fun _ => w := .num (by
  have : x.val.natAbs < 4294967296 := by scalar_tac
  unfold core.num.I32.unsigned_abs; have := UScalar.tryMk_eq .U32 x.val.natAbs; split at this <;> simp_all [abs] <;> omega)
theorem log.sim (x : U32) : Sim E w (core.num.U32.ilog2 x) (log (abs x)) fun _ => w := .when fun h => by
  have h : 0 < x.val := Nat.blt_eq ▸ h
  have : x.val.log2 < 4294967296 := (Nat.log2_le_self _).trans_lt (by scalar_tac)
  unfold core.num.U32.ilog2; rw [if_neg h.ne']; have := UScalar.tryMk_eq .U32 x.val.log2; split at this <;> simp_all [abs] <;> omega
theorem subD.sim (x y : U32) : Sim E w (x - y) (sub (abs x) (abs y)) fun _ => w := .when fun h => spec_mono (UScalar.sub_spec (Nat.ble_eq ▸ h)) fun _ q => q.1
theorem shrD.sim (x y : U32) : Sim E w (x >>> y) (shr (abs x) (abs y)) fun _ => w :=
  .when fun h => spec_mono (UScalar.ShiftRight_spec x y (Nat.blt_eq ▸ h)) fun _ q => q.1
theorem nextD.sim (r : core.ops.range.Range U32) : Sim E w (core.iter.range.IteratorRange.next core.iter.range.StepU32 r) (next (abs r)) fun _ => w := by
  obtain ⟨a, b⟩ := r
  show Sim E w _ (_root_.cond (Nat.blt a.val b.val) _ _) _
  unfold core.iter.range.IteratorRange.next
  cases h : Nat.blt a.val b.val
  · have h : ¬ a.val < b.val := by simpa [← Nat.blt_eq] using h
    refine .spec ?_; simp [core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt, h, abs]
  · have h : a.val < b.val := Nat.blt_eq ▸ h
    have : a.val < U32.max := by scalar_tac
    rw [Bool.cond_true, force_eq]; refine .spec ?_
    simp [core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked, core.cmp.impls.PartialOrdU32.lt, h, this, abs]
theorem xor.sim {ty} (x y : UScalar ty) : Sim E w (lift (x ^^^ y)) (num (abs x ^^^ abs y)) fun _ => w := .num (by simp [lift, abs])
theorem drop63.sim (x : U64) : Sim E w (x <<< 63#i32) (num (abs x * 2 ^ 63 % 2 ^ 64)) fun _ => w :=
  .num (spec_mono (UScalar.ShiftLeft_IScalar_spec x 63#i32 _ (by decide) (by decide) rfl) fun _ q => q.1.trans (by simp [abs, Nat.shiftLeft_eq, U64.size, U64.numBits]))
theorem steps.sim : Sim E w chains.STEPS steps fun _ => w := .ok (by
  simp only [abs, Array.make_val, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show _ = (x % 256 % 2 ^ 64, [x >>> 8 % 2 ^ 8, x >>> 16 % 2 ^ 8, x >>> 24 % 2 ^ 8, x >>> 32 % 2 ^ 8])
  rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; rfl) rfl

theorem value_nl (l : List U64) : value (nl l) = Aeneas.num l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [num_cons, ← ih]; rfl
theorem nine_eq (r : Nine) {x} (h : Aeneas.num r.val = x % 2 ^ 576) : nine x = abs r := by
  have q (l : List U64) (i) (hi : i < l.length) : Aeneas.num l / 2 ^ (64 * i) % 2 ^ 64 = l[i].val := by
    induction l generalizing i with
    | nil => cases hi
    | cons a l ih =>
      have := a.hBounds
      rw [num_cons]; cases i with
      | zero => simp [UScalarTy.numBits] at this ⊢
      | succ i =>
        rw [List.getElem_cons_succ, ← ih i (by simpa using hi), Nat.mul_succ, pow_add, mul_comm (2 ^ (64 * i)), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (a := a.val) (by simpa [UScalarTy.numBits] using this), zero_add]
  refine List.ext_getElem (by simp [nine, abs]) fun i h1 h2 => ?_
  have hi : i < 9 := by simpa [nine] using h1
  simp only [nine, abs, List.getElem_map, List.getElem_range]
  rw [← q _ i (by simpa using hi), h, show 576 = 64 * i + (576 - 64 * i) by omega, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem below576 (r : Nine) : Aeneas.num r.val < 2 ^ 576 := by simpa using num_lt r.val
theorem addW.sim (x y : Nine) : Sim E w (modulus.add x y) (addW (abs x) (abs y)) fun _ => w :=
  .spec (spec_mono (add_spec x y) fun r h => nine_eq r (by rw [h]; exact congrArg (· % _) (congrArg₂ _ (value_nl _).symm (value_nl _).symm)))
theorem subW.sim (x y : Nine) : Sim E w (modulus.sub x y) (subW (abs x) (abs y)) fun _ => w :=
  .spec (spec_mono (sub_spec x y) fun r ⟨h, k⟩ => by
    have a := below576 r.1; have b := below576 x; have c := below576 y
    show (nine (value (nl _) + _ - value (nl _)), if value (nl _) < value (nl _) then 1 else 0) = (abs r.1, r.2.val)
    rw [value_nl, value_nl, h, nine_eq r.1 (by rw [h] at k; split at k <;> omega)])
theorem reduceW.sim (x m : Nine) : Sim E w (modulus.reduce x m) (reduceW (abs x) (abs m)) fun _ => w :=
  .spec (spec_mono (reduce_spec x m) fun r h => nine_eq r (by
    show _ = (if value (nl _) < value (nl _) then value (nl _) else value (nl _) - value (nl _)) % _
    rw [value_nl, value_nl, ← h, Nat.mod_eq_of_lt (below576 r)]))
theorem mulW.sim (x y : Nine) (s : Slice U64) (n : Usize) : Sim E w (modulus.mul x y s n) (mulW (abs x) (abs y) ((nl s.val).take 10) (abs n)) fun _ => w := by
  unfold mulW; dsimp only; split; swap; exact .fail
  rename_i h
  rw [show value (((nl s.val).take 10).take 9) = Aeneas.num (s.val.take 9) by rw [← value_nl, nl, nl, List.map_take, List.take_take]; rfl, show value (abs x) = _ from value_nl _, show value (abs y) = _ from value_nl _] at h ⊢
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l⟩ := h
  have a : 10 ≤ s.val.length := by simpa [nl] using a
  refine .spec (spec_mono (mul_spec x y s n a b c) fun r q => nine_eq r ?_)
  obtain ⟨u, v⟩ := q _ rfl d e (by simpa [nl, show 9 < s.val.length by omega] using f) g i
  rw [Nat.mod_eq_of_lt (j.trans (e.trans (Nat.pow_lt_pow_right (by decide) (by decide))))]
  exact Nat.ModEq.eq_of_lt_of_lt ((Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow_right _ (Odd.coprime_two_right (Nat.odd_iff.2 k))) (v.trans l.symm))) u j
theorem first.sim (s : Slice U64) : Sim E w (modulus.array 9#usize core.marker.CopyU64 core.default.DefaultU64 windows.Windows.constants.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 s)
    (first ((nl s.val).take 10)) fun _ => w := .cond fun h => by
  have h : 9 ≤ s.val.length := by simpa [nl] using h
  refine spec_mono (array_spec _ _ _ _ _ (fun j x => x = s.val[j]!) (by simp [core.default.DefaultU64]) fun i hi => ?_) fun a k => ?_
  · show windows.Windows.constants.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call _ _ ⦃ _ ⦄
    unfold windows.Windows.constants.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
    have : i.val < 9 := hi
    step*; simp [*, show i.val < s.val.length by omega]
  · refine List.ext_getElem (by simp [abs, nl, h]) fun i h1 h2 => ?_
    have hi : i < 9 := by simpa [abs] using h2
    have := k i hi
    simp_all [abs, nl, show i < s.val.length by omega]
theorem halves.sim (s : Nine) : Sim E w (modulus.array 9#usize core.marker.CopyU64 core.default.DefaultU64 windows.Windows.constants.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64 s)
    (Shadow.ok ((abs s : List ℕ).map (· / 2))) fun _ => w := .spec <| by
  refine spec_mono (array_spec _ _ _ _ _ (fun j x => x.val = (s.val[j]!).val / 2) (by simp [core.default.DefaultU64]) fun i hi => ?_) fun a k => ?_
  · show windows.Windows.constants.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call _ _ ⦃ _ ⦄
    unfold windows.Windows.constants.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call
    have : i.val < 9 := hi
    step*; simp [*, Nat.shiftRight_eq_div_pow]
  · refine List.ext_getElem (by simp [abs]) fun i h1 h2 => ?_
    have hi : i < 9 := by simpa [abs] using h2
    have := k i hi
    simp_all [abs]
theorem bytes.sim (s : Std.Array U8 4#usize) : Sim E w (modulus.array 4#usize core.marker.CopyUsize core.default.DefaultUsize windows.Program.play.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize s)
    (Shadow.ok (abs s)) fun _ => w := .spec <| by
  refine spec_mono (array_spec _ _ _ _ _ (fun j x => x.val = (s.val[j]!).val) (by simp [core.default.DefaultUsize]) fun i hi => ?_) fun a k => ?_
  · show windows.Program.play.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call _ _ ⦃ _ ⦄
    unfold windows.Program.play.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call
    have : i.val < 4 := hi
    step*; simp [*]
  · refine List.ext_getElem (by simp [abs]) fun i h1 h2 => ?_
    have hi : i < 4 := by simpa [abs] using h2
    have := k i hi
    simp_all [abs]
theorem Sim.tail {n} {c : Std.Array U64 n} {a : Usize} {g : Slice U64 → Result β} {f v} (k : ∀ s, Sim E w (g s) (f ((nl s.val).take 10)) v) :
    Sim E w (Bind.bind (core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U64)) c ⟨a⟩) g) (Bind.bind (tail ((nl c.val).take 50) (abs a)) f) v := fun s x t H e => by
  replace e : M.bind _ _ _ = _ := e
  cases h : Nat.ble (abs a + 10) ((nl c.val).take 50).length <;> simp only [M.bind, Shadow.tail, h, Bool.cond_true, Bool.cond_false, Shadow.fail, Shadow.ok, reduceCtorEq] at e
  have h : a.val + 10 ≤ 50 ∧ a.val + 10 ≤ c.val.length := by simpa [abs, nl] using h
  have _ : a.val ≤ c.val.length := by omega
  step as ⟨u, hu, _⟩
  exact k u s x t H (by rw [List.drop_take, List.take_take, min_eq_left (by simp only [abs]; omega)] at e; rw [nl, hu]; simpa [abs, nl, List.map_drop] using e)
theorem Sim.flat {n m} {c : Std.Array (Std.Array U64 n) m} {g : Slice U64 → Result β} {f v} (hn : n.val * m.val < 1000) (k : ∀ s, Sim E w (g s) (f (nl s.val)) v) :
    Sim E w (Bind.bind (lift (Array.to_slice c)) fun s => Bind.bind (core.slice.SliceArray.as_flattened s) g) (Bind.bind (flat (abs c)) f) v := fun s x t H e => by
  have len : ((c.to_slice.val.map (·.val)).flatten).length ≤ Usize.max := by
    have : ((c.val.map (·.val)).map List.length).sum = m.val * n.val := by simp [Function.comp_def]
    rw [List.length_flatten, Array.val_to_slice, this, mul_comm]; scalar_tac
  simp only [lift, bind_tc_ok, core.slice.SliceArray.as_flattened, dif_pos len]
  replace e : f (abs c : List (List ℕ)).flatten s = _ := e
  exact k _ s x t H (by simpa [nl, abs, List.map_flatten, Function.comp_def] using e)
theorem putW.sim {m f t} (d : Slice U64) (a : Usize) (x : Slice U64) : Sim E ⟨m, f, t, d.val⟩ (modulus.put d a x) (putW (abs d) (abs a) (nl x.val)) (upd true ⟨m, f, t, d.val⟩) := by
  rintro ⟨l, o, r⟩ _ u ⟨g, I, h1, h2, h3, z, h4⟩ e
  simp only [putW, abs, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, nl, List.length_map] at e
  obtain ⟨⟨h, j⟩, -, rfl⟩ := e
  dsimp only at *
  step as ⟨y, hy⟩
  have e : nl (d.val.take a.val) = o := by rw [nl, List.map_take, show d.val.map _ = _ from h4.symm, h, List.take_left]
  refine ⟨g, I, ?_, h2, h3, ?_⟩ <;> simp only [upd, hy]
  · simp; scalar_tac
  · rw [← e]; simp [nl]

end NistP.Small.Aeneas.Shadow
