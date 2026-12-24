import Refine.FrazilLarge.Statement.Batch
import Refine.FrazilLarge.Proof.Facts
import Refine.Frazil.Proof.Batch.Frame
import Refine.Frazil.Proof.Tables.Factors
import Refine.Frazil.Proof.Tables.Laws
import Refine.LargeEngine.Proof.Program.Kit
/-! # Loops, words and the small scripts -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.Frazil.Tables (Ops Form slice vector close rows «alias» halves Runs calls form)
open Refine.Frazil.Tables.Proof
open Refine.LargeEngine.Build (word_eq vec_eq word_of_val vec_of_val)
open frazil.tables (Table Constants Terms Value)
open ControlFlow

/-! ## Loops -/
section
variable {ι α β : Type}
/-- A loop that pushes g i in turn i. -/
theorem build_loop (g : ℕ → α) (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (b : Usize)
    (v : alloc.vec.Vec α) (hv : v.val = [])
    (hs : ∀ (i : Usize) it it' w, i.val < b.val → nextOf it = ok (some i, it') → w.val.length < Usize.max →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ w'.val = w.val ++ [g i.val] ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) = ok (done w)) :
    loop body (⟨0#usize, b⟩, v) = ok (vec ((List.range b.val).map g)) := by
  refine Build.eq_ok (spec_mono (index_loop body (fun k w => w.val = (List.range k).map g) (fun w => w.val = (List.range b.val).map g) _ b v (by simp) hv
    (fun i it it' w hi nx h => ?_) fun it it' w nx h => by rw [hd it it' w nx, spec_ok]; exact ⟨w, rfl, h⟩) fun _ => vec_eq)
  refine spec_mono (hs i it it' w hi nx (by rw [h, List.length_map, List.length_range]; scalar_tac)) ?_
  rintro _ ⟨w', rfl, e⟩
  exact ⟨w', rfl, by rw [e, h, List.range_succ, List.map_append]; rfl⟩
/-- A loop that makes the calls of f on item i and pushes what they give. -/
theorem map_loop [Inhabited ι] (R : α → β → Prop) (l : List ι) (f : ι → Calls β)
    (body : Span × Builder × alloc.vec.Vec α → Result (ControlFlow (Span × Builder × alloc.vec.Vec α) (Builder × alloc.vec.Vec α)))
    (a b : Usize) (c : Builder) (v : alloc.vec.Vec α) (hl : a.val + l.length = b.val) (room : v.val.length + l.length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' c (w : alloc.vec.Vec α), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → w.val.length < Usize.max →
      Sim (body (it, c, w)) (f l[i.val - a.val]! c) fun r s => ∃ x w', r = cont (it', s.2, w') ∧ w'.val = w.val ++ [x] ∧ R x s.1)
    (hd : ∀ it it' c w, nextOf it = ok (none, it') → body (it, c, w) = ok (done (c, w))) :
    Sim (loop body (⟨a, b⟩, c, v)) (l.mapM f c) fun r s => r.1 = s.2 ∧ ∃ m, r.2.val = v.val ++ m ∧ List.Forall₂ R m s.1 ∧ m.length = l.length := by
  have e : l = (List.range' a.val l.length).map fun i => l[i - a.val]! := List.ext_getElem (by simp) fun i h _ => by simp [h]
  rw [mapM_eq]
  conv => enter [2, 3]; rw [e]
  rw [List.foldlM_map, foldlM_run]
  refine Sim.loop _ _ (fun k (s : Builder × alloc.vec.Vec α) t => a.val ≤ k ∧ s.1 = t.2 ∧ ∃ m, s.2.val = v.val ++ m ∧ List.Forall₂ R m t.1 ∧
    m.length = k - a.val) _ b ?_ ?_ _ a _ _ hl ⟨le_rfl, rfl, [], by simp, .nil, by simp⟩
  · rintro i it it' ⟨c, w⟩ ⟨t, _⟩ hi nx ⟨lo, rfl, m, h1, h2, h3⟩
    rw [run_map]
    refine .right (hs i it it' c w lo hi nx (by rw [h1, List.length_append]; omega)) ?_
    rintro _ s ⟨x, w', rfl, e, r⟩
    exact ⟨_, rfl, _, rfl, by omega, rfl, m ++ [x], by rw [e, h1, List.append_assoc], List.rel_append h2 (.cons r .nil), by simp; omega⟩
  · rintro it it' ⟨c, w⟩ t nx ⟨_, h, m, h1, h2, h3⟩
    exact ⟨_, hd it it' c w nx, h, m, h1, h2, by omega⟩
theorem map_of {γ : Type} {φ : α → γ} {ψ : β → γ} {m l} (h : List.Forall₂ (fun a b => φ a = ψ b) m l) : m.map φ = l.map ψ := by
  induction h <;> simp [*]
theorem flatMapM_eq (l : List ι) (f : ι → Calls (List β)) : l.flatMapM f = l.foldlM (fun out i => (out ++ ·) <$> f i) [] := by
  suffices h : ∀ acc, (acc ++ ·) <$> l.flatMapM f = l.foldlM (fun out i => (out ++ ·) <$> f i) acc by simpa using h []
  induction l with
  | nil => simp
  | cons i l ih => intro acc; simp [← ih]
theorem mapM_length (l : List ι) (f : ι → Calls β) : ∀ c r, l.mapM f c = ok r → r.1.length = l.length := by
  induction l with
  | nil => intro c r e; obtain rfl : ([], c) = r := by simpa [run_pure] using e
           rfl
  | cons i l ih =>
    intro c r e
    rw [List.mapM_cons, run_bind] at e
    obtain ⟨x, -, e⟩ := bind_inv e
    obtain ⟨y, e', e⟩ := bind_inv (x := l.mapM f x.2) e
    obtain rfl : (x.1 :: y.1, y.2) = r := by simpa [run_pure] using e
    exact congrArg (· + 1) (ih _ _ e')
theorem Sim.to_eq {x y : Result α} (h : Sim x y Eq) : x = y := by simpa using Sim.eq (f := id) h
theorem pair_eq (x : Result (α × β)) : (do let (a, b) ← x; ok (a, b)) = x := bind_pure x
theorem push_ok (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) : v.push x ⦃ w => w.val = v.val ++ [x] ⦄ := alloc.vec.Vec.push_spec v x h
theorem slice_eq {s : Slice α} {l : List α} (h : s.val = l) : s = slice l := h ▸ (slice_val s).symm
theorem vector_eq {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vector l := h ▸ (vector_val v).symm
theorem make_slice {n : Usize} (l : List α) (h) : (Array.make n l h).to_slice = slice l := slice_eq (by simp [Array.make])
end

/-! ## Words and gates -/
theorem long_eq {x : U64} {n : ℕ} (h : x.val = n) : x = long n := by
  obtain ⟨x⟩ := x
  subst h
  exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
theorem long_zero : long 0 = 0#u64 := (long_eq (x := 0#u64) rfl).symm
theorem long_one : long 1 = 1#u64 := (long_eq (x := 1#u64) rfl).symm
theorem shl_spec (i : Usize) (h : i.val < 64) : (1#u64 <<< i) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; exact Nat.pow_lt_pow_right one_lt_two h)
theorem no_form : large_engine.program.Form.Insts.CoreDefaultDefault.default = ok ⟨.new _, none, none⟩ := by
  simp [large_engine.program.Form.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default]
abbrev builder := Builder.Insts.FrazilTablesGatesWire
theorem keep_eq (c : Builder) (v : alloc.vec.Vec (Wire × Wire)) (x) : Builder.Insts.FrazilTablesGatesWire.keep c v x = keep v.val x c := by
  rw [keep, vector_val]; exact pair_eq _
theorem calls_eq : calls builder = gates := by
  unfold calls gates
  congr 1
  · funext l one c
    show Builder.Insts.FrazilTablesGatesWire.sum c _ one = _
    unfold Builder.Insts.FrazilTablesGatesWire.sum Builder.Insts.FrazilTablesGatesWire.sum_loop
    dsimp only
    rw [build_loop (fun i => ((slice l).val[i]!, 1#u64)) _ _ _ ?_ (fun i it it' w hi nx _ => ?_) fun it it' w nx => ?_]
    · simp only [bind_tc_ok, Std.lift, pair_eq, sum]
      congr 1
      · refine Slice.ext _ _ ?_
        have := (slice l).property
        rw [Rust.deref_val, LargeEngine.vec, dif_pos (by simpa using this)]
        refine List.ext_getElem (by simp [slice]) fun i h1 h2 => ?_
        have : i < Usize.max ∧ i < l.length := by simpa [slice] using h2
        simp [slice, long_one, this]
      · cases one <;> exact long_eq (by simp)
    · rfl
    · simp only [Builder.Insts.FrazilTablesGatesWire.sum_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨x, hx⟩
      step as ⟨w', hw⟩
      exact ⟨w', rfl, by rw [hw, hx, getElem!_pos]⟩
    · simp only [Builder.Insts.FrazilTablesGatesWire.sum_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
  · funext l x c
    exact pair_eq _

/-! ## Bits, weights, lifts and runs -/
variable [W : Fact Words64]
theorem bits_sim (b : Builder) (count lanes : Usize) (h : count.val * lanes.val < 2 ^ 60) :
    Sim (Builder.bits b count lanes) (bits count.val lanes.val b) fun a s => a.1.val = s.1 ∧ a.1.val.length = count.val ∧ a.2 = s.2 := by
  have big := Build.umax
  unfold Builder.bits Builder.bits_loop bits
  refine .step (Usize.mul_spec (x := count) (y := lanes) (by omega)) fun n hn => ?_
  rw [run_bind, source, ← word_eq hn]
  refine .bind' (.refl _) ?_
  rintro ⟨all, c⟩ _ rfl
  refine .left (map_loop Eq _ _ _ 0#usize count c _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac) ?_ ?_) ?_
  · intro i it it' c w _ hi nx l
    have := Nat.mul_le_mul_right lanes.val hi.le
    simp only [Builder.bits_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine .step (Usize.mul_spec (x := i) (y := lanes) (by omega)) fun j hj => ?_
    rw [show (List.range count.val)[i.val - (0#usize).val]! = i.val by simp [hi], part, ← word_eq hj, word_of_val]
    exact .left (.refl _) fun ⟨x, c'⟩ _ e => e ▸ spec_bind (push_ok w x l) fun w' hw => (spec_ok _).2 ⟨x, w', rfl, hw, rfl⟩
  · intro it it' c w nx
    simp only [Builder.bits_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
  · rintro ⟨c, v⟩ s ⟨h1, m, h2, h3, h4⟩
    obtain rfl : m = s.1 := by simpa using h3
    exact (spec_ok _).2 ⟨h2, by rw [show v.val = s.1 from h2, h4, List.length_range], h1⟩
omit W in
theorem weighed_eq (b : Builder) (l : Lifted) (w : U64) : Builder.weighed b l w = weighed l w.val b := by
  simp only [Builder.weighed, weighed, ← long_eq rfl]
  exact (bind_congr (m := Result) fun _ => rfl).trans (bind_pure _)
omit W in
theorem raise_loop_eq (sums b ρ lanes further out i) : Builder.raise_loop sums b ρ lanes further out i =
    Builder.raise_loop.body ρ lanes further sums b out i >>= fun r => match r with
      | cont x => Builder.raise_loop x.1 x.2.1 ρ lanes further x.2.2.1 x.2.2.2
      | done x => ok x := by
  unfold Builder.raise_loop
  rw [loop.eq_def]
  exact bind_congr (m := Result) fun r => by cases r <;> rfl
omit W in
/-- What form asks of the terms. -/
def Closes (further : Option Wire) (t : Terms Wire) : Prop := Short t 256 ∧ (t.one = true → t.linear.val ≠ [] ∨ further ≠ none)
theorem raise_loop_sim (ρ : Ring) (hρ : bitsOf ρ ≤ 64) (low : ℕ) (lanes : Usize) (further : Option Wire) : ∀ (forms : List (Terms Wire)) (n : ℕ)
    (sums : alloc.vec.Vec (Terms Wire)) (b : Builder) (out : alloc.vec.Vec (Wire × Wire)) (i : Usize), sums.val = forms.reverse →
    (∀ t ∈ forms, Closes further t) → i.val = low + n → i.val + forms.length ≤ bitsOf ρ → out.val.length + forms.length < 2 ^ 30 →
    Sim (Builder.raise_loop sums b ρ lanes further out i) ((((forms.map form).zipIdx n).mapM fun x : Form Wire × ℕ => do
      let y ← close gates x.1 further
      weighed (← lift ρ (bitsOf ρ - (low + x.2)) (some ⟨vec y.1, y.2, none⟩) lanes.val) (2 ^ (low + x.2))) b) fun a s =>
      a.1 = s.2 ∧ a.2.val = out.val ++ s.1 ∧ s.1.length = forms.length := by
  have big := Build.umax
  intro forms
  induction forms with
  | nil =>
    intro n sums b out i hs _ _ _ _
    rw [raise_loop_eq]
    obtain ⟨⟨o, v⟩, e, h1, -⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global sums)
    rw [hs] at h1
    obtain rfl : o = none := h1
    simp only [Builder.raise_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact .ret ⟨rfl, by simp, rfl⟩
  | cons t forms ih =>
    intro n sums b out i hs hc hi room ho
    rw [List.length_cons] at room ho
    rw [raise_loop_eq]
    obtain ⟨⟨o, v⟩, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global sums)
    rw [hs, List.reverse_cons] at h1 h2
    obtain rfl : o = some t := by simpa using h1
    rw [List.dropLast_concat] at h2
    simp only [Builder.raise_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.map_cons, List.zipIdx_cons, List.mapM_cons, bind_assoc_eq, bind_assoc,
      run_bind]
    have c := hc t List.mem_cons_self
    rw [← calls_eq]
    refine .bind' (form_sim builder b t further (by have := c.1.2; omega) fun o => .inr (c.2 o)) ?_
    rintro ⟨⟨ps, l⟩, c1⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc_eq]
    refine .step (LargeEngine.Calls.Ring.bits_spec ρ) fun m hm => .step (Usize.sub_spec (x := m) (y := i) (by omega)) fun j hj => ?_
    rw [lift, ← word_eq (show j.val = bitsOf ρ - (low + n) by omega), word_of_val, vec_of_val]
    refine .bind' (.refl _) ?_
    rintro ⟨y, c2⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc_eq]
    refine .step (shl_spec i (by omega)) fun w hw => ?_
    rw [weighed_eq, hw, hi]
    refine .bind' (.refl _) ?_
    rintro ⟨x, c3⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc_eq]
    refine .step (push_ok out x (by omega)) fun out' ho' => .step (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun k hk => ?_
    rw [bind_tc_ok, calls_eq]
    refine .right (ih (n + 1) v c3 out' k h2 (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by scalar_tac) (by scalar_tac) (by simp [ho']; omega)) ?_
    rintro a s ⟨a1, a2, a3⟩
    exact ⟨_, rfl, a1, by rw [a2, ho', List.append_assoc]; rfl, congrArg (· + 1) a3⟩
theorem lift_sim (b : Builder) (ρ : Ring) (low lanes : Usize) (sums : alloc.vec.Vec (Terms Wire)) (further : Option Wire)
    (out : alloc.vec.Vec (Wire × Wire)) (hρ : bitsOf ρ ≤ 64) (hc : ∀ t ∈ sums.val, Closes further t) (room : low.val + sums.val.length ≤ bitsOf ρ)
    (ho : out.val.length < 2 ^ 29) : Sim (Builder.lift b (ρ, low, lanes) sums further out) (raised ρ low.val lanes.val (sums.val.map form) further b)
      fun a s => a.1 = s.2 ∧ a.2.val = out.val ++ s.1 ∧ s.1.length = sums.val.length := by
  unfold Builder.lift Builder.raise
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  exact raise_loop_sim ρ hρ low.val lanes further sums.val 0 _ b out low (by simp [alloc.vec.Vec.val, core.slice.Slice.reverse]) hc rfl room (by omega)

theorem by_set_eq (b : Builder) (parts : Slice (Wire × Usize)) (sets : Usize) (hs : sets.val < 2 ^ 30) (hl : parts.val.length < 2 ^ 30)
    (hp : ∀ x ∈ parts.val, x.2.val < 2 ^ 30) : Builder.by_set b parts sets = bySet (parts.val.map fun x => (x.1, x.2.val)) sets.val b := by
  have big := Build.umax
  have room : sets.val * parts.val.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hs.le hl.le
  refine Sim.to_eq ?_
  unfold Builder.by_set Builder.by_set_loop0 bySet
  refine .step (Usize.mul_spec (x := sets) (y := parts.len) (by simp; omega)) fun _ _ => ?_
  rw [run_bind, flatMapM_eq, List.range_eq_range', foldlM_run]
  refine .bind' (Sim.loop _ _ (fun k (s : Builder × alloc.vec.Vec Wire) t => s.1 = t.2 ∧ s.2.val = t.1 ∧ t.1.length = k * parts.val.length)
    (fun (s : Builder × alloc.vec.Vec Wire) t => s.1 = t.2 ∧ s.2.val = t.1) sets ?_ ?_ _ 0#usize _ _ (by simp) ⟨rfl, rfl, by simp⟩) ?_
  · rintro i it it' ⟨c, v⟩ ⟨_, _⟩ hi nx ⟨rfl, rfl, lv⟩
    have := Nat.mul_le_mul_right parts.val.length (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    simp only [Builder.by_set_loop0.body, Builder.by_set_loop0_loop0, nx, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (map_loop Eq _ _ _ 0#usize parts.len c v (by simp) (by simp at lv ⊢; omega) ?_ ?_) ?_
    · intro k it it' c w _ hk nx l
      replace hk : k.val < parts.val.length := hk
      have := Nat.mul_le_mul hi.le (hp _ (List.getElem_mem hk)).le
      simp only [Builder.by_set_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, Build.sidx parts k hk, Build.unc]
      refine .step (Usize.mul_spec (x := i) (y := parts.val[k.val].2) (by omega)) fun j hj => ?_
      rw [getElem!_pos _ _ (by simpa using hk), part]
      simp only [List.getElem_map, show k.val - (0#usize).val = k.val from rfl, ← word_eq hj, word_of_val]
      exact .left (.refl _) fun ⟨x, c'⟩ _ e => e ▸ spec_bind (push_ok w x l) fun w' hw => (spec_ok _).2 ⟨x, w', rfl, hw, rfl⟩
    · intro it it' c w nx
      simp only [Builder.by_set_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    · rintro ⟨c', v'⟩ s ⟨h1, m, h2, h3, h4⟩
      obtain rfl : m = s.1 := by simpa using h3
      exact .ret ⟨_, rfl, h1, h2, by rw [List.length_append, h4, List.length_map, Nat.succ_mul, ← lv]⟩
  · rintro it it' ⟨c, v⟩ t nx h
    exact ⟨(c, v), by simp only [Builder.by_set_loop0.body, nx, bind_tc_ok, uncurry_apply_pair], h.1, h.2.1⟩
  · rintro ⟨c, v⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
    simp only [uncurry_apply_pair, join, ← slice_eq (Rust.deref_val v)]
    rw [pair_eq]; exact .refl _

end Refine.FrazilLarge.Script
