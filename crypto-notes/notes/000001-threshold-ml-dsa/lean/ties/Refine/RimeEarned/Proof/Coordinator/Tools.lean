import Refine.RimeEarned.Proof.Desk
import Refine.RimeEarned.Proof.Coordinator.Present
/-! # Tools for the coordinator: reads, refusals and the least party that fails -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}

theorem try_ok (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
/-- The operator ? on a result that stands for the first line of a do block. -/
theorem try_bind {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)} {n : β → Except Why δ}
    (hb : ∀ e, k (.Break (.Err e)) = ok (.Err e)) (hk : ∀ a b, s = .ok b → P a b → k (.Continue a) ⦃ (Gives Q · (n b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= k) ⦃ (Gives Q · (s >>= n)) ⦄ := by
  cases r <;> cases s
  · exact h.elim
  · rw [try_ok, bind_tc_ok]; exact hk _ _ rfl h
  · rw [try_err, bind_tc_ok, hb, spec_ok]; exact h
  · exact h.elim

theorem slice_index [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos]
theorem vec_index [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos]
theorem vec_index_mut [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) a i
      ⦃ y back => y = a.val[i.val]! ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  step as ⟨y, back, hy, hb⟩
  exact ⟨by rw [hy, getElem!_pos], fun z => by rw [hb]; simp⟩
theorem vec_mut [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_mut_usize i ⦃ y back => y = a.val[i.val]! ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  simpa using vec_index_mut a i h
theorem slice_part (s : Slice T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by show a.val ≤ b.val; omega) hb) fun _ e => by
    rw [e.1, List.slice, part]; congr 1; show b.val - a.val = n; omega
theorem vec_part (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  slice_part s.slice a b n h hb
theorem slice_to (s : Slice T) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ y => y.val = s.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b⟩ s hb) fun _ e => by rw [e.1, List.slice]; simp
theorem slice_from (s : Slice T) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ y => y.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s ha) fun _ e => e.1
theorem vec_to (s : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ y => y.val = s.val.take b.val ⦄ := slice_to s.slice b hb
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ y => y.val = s.val.drop a.val ⦄ := slice_from s.slice a ha
theorem part_length (l : List T) (a n : ℕ) (h : a + n ≤ l.length) : (part l a n).length = n := by simp [part]; omega
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by rw [part, part, bytes_take, bytes_drop]
theorem nats_part {ty} (l : List (UScalar ty)) (a n : ℕ) : nats (part l a n) = part (nats l) a n := by
  simp [part, nats, List.map_take, List.map_drop]
theorem part_get [Inhabited T] (l : List T) (a n p : ℕ) (h : p < n) : (part l a n)[p]! = l[a + p]! := by
  simp [part, List.getElem!_eq_getElem?_getD, h]
theorem nats_get {ty} (l : List (UScalar ty)) {p : ℕ} (h : p < l.length) : (nats l)[p]! = (l[p]!).val := by
  rw [getElem!_pos (nats l) p (by simpa), getElem!_pos l p h]; simp [nats]
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < v.length) : (owned v)[j]! = bytes (v[j]!).val := by
  rw [getElem!_pos (owned v) j (by rwa [owned_length]), getElem!_pos v j h]; simp [owned]
theorem get_set [Inhabited T] (l : List T) (i j : ℕ) (z : T) (h : i < l.length) : (l.set i z)[j]! = if j = i then z else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem get_concat [Inhabited T] (l : List T) (j : ℕ) (z : T) : (l ++ [z])[j]! = if j = l.length then z else l[j]! := by
  split
  · subst j; simp
  · rename_i c
    by_cases h : j < l.length
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [getElem!_neg (l ++ [z]) j (by simp; omega), getElem!_neg l j h]
theorem bne_val {a b : Usize} : (a != b) = true ↔ a.val ≠ b.val := ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
theorem zero_of {f : Usize} (h : f.val = 0) : f = 0#usize := by scalar_tac
theorem slen (s : Slice T) : (Slice.len s).val = s.val.length := by simp
theorem pair_val : view.PAIR.val = 128 := by simp [view.PAIR]
theorem seed_val : view.SEED.val = 48 := by simp [view.SEED]

/-- A loop that writes place i of a list at turn i, in any holder of lists. -/
theorem fill_list [Inhabited T] {σ : Type} (v : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (b : Usize) (s : σ) (hb : b.val = (v s).length)
    (hs : ∀ (i : Usize) it it' (y : σ), i.val < b.val → nextOf it = ok (some i, it') → (v y).length = (v s).length → (v y)[i.val]! = (v s)[i.val]! →
      body (it, y) ⦃ r => ∃ z u, P i.val u ∧ v z = (v y).set i.val u ∧ r = cont (it', z) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (v r).length = (v s).length ∧ ∀ j < b.val, P j (v r)[j]! ⦄ := by
  refine index_loop body (fun k y => (v y).length = (v s).length ∧ (∀ j < k, P j (v y)[j]!) ∧ ∀ j, k ≤ j → (v y)[j]! = (v s)[j]!) _ _ b s
    (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' y hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨z, u, hu, hz, rfl⟩
    refine ⟨_, rfl, by rw [hz]; simpa using h0, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hz, get_set _ _ _ _ (by omega)]
    · split
      · subst j; exact hu
      · exact h1 j (by omega)
    · rw [if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' y e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' y e) fun _ h => ⟨y, h, h0, h1⟩

/-! ## The least party that fails -/
theorem least_zero (P : ℕ → Prop) : least P 0 = 0 := rfl
theorem least_succ (P : ℕ → Prop) (k : ℕ) : least P (k + 1) = if least P k = 0 ∧ ¬ P (k + 1) then k + 1 else least P k := by
  unfold least
  rw [List.range'_concat, List.find?_append]
  cases h : (List.range' 1 k).find? (¬ P ·) with
  | none => by_cases c : P (k + 1) <;> simp [c, Nat.add_comm]
  | some j =>
    have := List.mem_range'_1.1 (List.mem_of_find?_eq_some h)
    simp; omega
theorem least_eq_zero {P : ℕ → Prop} {k : ℕ} : least P k = 0 ↔ ∀ l, 1 ≤ l → l ≤ k → P l := by
  induction k with
  | zero => simp [least_zero]; omega
  | succ k ih =>
    rw [least_succ]
    split
    · rename_i c; exact ⟨by omega, fun h => absurd (h _ (by omega) le_rfl) c.2⟩
    · rename_i c
      refine ⟨fun h l a b => ?_, fun h => ih.2 fun l a b => h l a (by omega)⟩
      rcases Nat.lt_or_eq_of_le b with d | rfl
      · exact ih.1 h l a (by omega)
      · by_contra n; exact c ⟨h, n⟩
theorem least_le (P : ℕ → Prop) (k : ℕ) : least P k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [least_succ]; split <;> omega
theorem least_congr {P Q : ℕ → Prop} {k : ℕ} (h : ∀ l, 1 ≤ l → l ≤ k → (P l ↔ Q l)) : least P k = least Q k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [least_succ, least_succ, ih fun l a b => h l a (by omega), h (k + 1) (by omega) le_rfl]
theorem find_least (P : ℕ → Prop) (k : ℕ) :
    (List.range k).find? (¬ P ·) = let f := least (fun l => P (l - 1)) k; if f = 0 then none else some (f - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.find?_append, ih, least_succ, Nat.add_sub_cancel]
    generalize least (fun l => P (l - 1)) k = f
    by_cases c : f = 0
    · by_cases d : P k <;> simp [c, d]
    · simp [c]
/-- The call names the signer at the least place that fails. -/
theorem require_spec {s : Group} {t : Desk} (sg : Slice U16) (hs : nats sg.val = s.ρ.members t.set ∧ sg.val.length = s.ρ.T) {P : ℕ → Prop}
    (f : Usize) (h : f.val = least (fun l => P (l - 1)) s.ρ.T) :
    coordinator.require sg f ⦃ (Gives (fun _ _ => f.val = 0 ∧ ∀ a < s.ρ.T, P a) · (t.names s P)) ⦄ := by
  have le := least_le (fun l => P (l - 1)) s.ρ.T
  unfold coordinator.require Desk.names
  rw [find_least, ← h]
  dsimp only
  split <;> rename_i c
  · have c : f.val = 0 := by scalar_tac
    rw [if_pos c, spec_ok]
    exact ⟨c, fun a ha => least_eq_zero.1 (h ▸ c) (a + 1) (by omega) ha⟩
  · have c : f.val ≠ 0 := by scalar_tac
    rw [if_neg c]
    step as ⟨i, hi⟩
    refine spec_bind (slice_index sg i (by omega)) fun y hy => (spec_ok _).2 ?_
    rw [gives_err, ← hs.1, nats_get _ (by omega), ← hi, ← hy]; rfl
/-- require with the operator ?, against the line that names a signer. -/
theorem fits_bind {γ δ : Type} {Q : γ → δ → Prop} {s : Group} {t : Desk} (sg : Slice U16)
    (hs : nats sg.val = s.ρ.members t.set ∧ sg.val.length = s.ρ.T) {P : ℕ → Prop} (f : Usize) (hf : f.val = least (fun l => P (l - 1)) s.ρ.T)
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) Unit → Result (Res γ)} {n : Unit → Except Why δ}
    (hb : ∀ e, k (.Break (.Err e)) = ok (.Err e)) (hk : f.val = 0 → (∀ a < s.ρ.T, P a) → k (.Continue ()) ⦃ (Gives Q · (n ())) ⦄) :
    (coordinator.require sg f >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k) ⦃ (Gives Q · (t.names s P >>= n)) ⦄ :=
  spec_bind (require_spec sg hs f hf) fun _ hr => try_bind hr hb fun _ _ _ z => hk z.1 z.2
theorem all_of_places {v : List Bytes} {n : ℕ} (hl : v.length = n) {P : Bytes → Prop} (h : ∀ a < n, P v[a]!) : ∀ b ∈ v, P b := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  simpa [getElem!_pos v i hi] using h i (hl ▸ hi)
/-- The step that notes place l + 1, which fails. -/
theorem note_spec {β : Type} {P : ℕ → Prop} (l : Usize) (hl : l.val < 17) {f : Usize} (hf : f.val = least P l.val) (c : f = 0#usize)
    (n : ¬ P (l.val + 1)) (k : Usize → β) {Q : β → Prop} (h : ∀ y : Usize, y.val = least P (l.val + 1) → Q (k y)) :
    (do let y ← l + 1#usize; ok (k y)) ⦃ Q ⦄ := by
  step as ⟨y, hy⟩
  exact h y (by rw [least_succ, if_pos ⟨by rw [← hf, c]; rfl, n⟩]; omega)
theorem least_keep {P : ℕ → Prop} {l : ℕ} {f : Usize} (hf : f.val = least P l) (c : ¬ f = 0#usize ∨ P (l + 1)) : f.val = least P (l + 1) := by
  rw [least_succ, if_neg, hf]
  rintro ⟨a, b⟩
  rcases c with c | c
  · exact c (by rw [← hf] at a; scalar_tac)
  · exact b c
end Refine.RimeEarned.Co
