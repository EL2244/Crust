import NistP.Small.Aeneas.Writers.Model
import NistP.Small.Aeneas.Numbers
/-! # The translation does what its shadow does, where that succeeds -/
namespace NistP.Small.Aeneas.Shadow
open _root_.Aeneas _root_.Aeneas.Std WP fastp

class Abs (β : Type) (α : outParam Type) where
  abs : β → α
export Abs (abs)
instance {ty} : Abs (UScalar ty) ℕ := ⟨UScalar.val⟩
instance {ty} : Abs (IScalar ty) ℤ := ⟨IScalar.val⟩
instance : Abs Bool Bool := ⟨id⟩
instance : Abs (Slice U64) Unit := ⟨fun _ => ()⟩
instance {α β γ δ} [Abs β α] [Abs δ γ] : Abs (β × δ) (α × γ) := ⟨fun x => (abs x.1, abs x.2)⟩
instance {α β : Type} : Abs (β → α) Unit := ⟨fun _ => ()⟩
instance {α β} [Abs β α] : Abs (Option β) (Option α) := ⟨fun | some x => some (abs x) | none => none⟩
instance {α β γ δ} [Abs β α] [Abs δ γ] : Abs (ControlFlow β δ) (ControlFlow α γ) := ⟨fun | .cont x => .cont (abs x) | .done x => .done (abs x)⟩
instance {α β n} [Abs β α] : Abs (Std.Array β n) (List α) := ⟨fun x => x.val.map abs⟩
instance (priority := high) : Abs machine.Memory Unit := ⟨fun _ => ()⟩
instance {α β} [Abs β α] : Abs (core.ops.range.Range β) (Range α) := ⟨fun x => ⟨abs x.start, abs x.end⟩⟩
instance : Abs machine.Run Run := ⟨fun x => ⟨x.at.val, x.n.val⟩⟩
instance : Abs comb.Shape Shape := ⟨fun x => ⟨x.columns.val, x.teeth.val, x.count.val, x.secret, x.sides.val, x.once, x.offset.val, abs x.at, x.join.val, x.shift.val⟩⟩
def routes (x : field.Field) : Bool := !(x.kind matches .P384 | .P521 | .Narrow384 | .Narrow521)
instance : Abs field.Field Field := ⟨fun x => ⟨routes x, x.kind matches .Ifma384 | .Ifma521, x.kind matches .Avx2384, x.unit.val, x.entry.val, x.last.val, x.bits.val, x.limbs.val, x.passes.val⟩⟩
instance : Abs routines.Routine Routine := ⟨fun x => ⟨x.number.val, x.stack.val⟩⟩
instance : Abs comb.Parameters Parameters := ⟨fun x => ⟨x.method.val, abs x.shapes, (nl x.constants.val).take 50⟩⟩
instance : Abs windows.Windows Windows := ⟨fun x => ⟨abs x.chain, x.tables.val, x.teeth.val, x.columns.val, x.width.val, x.gap.val⟩⟩
instance : Abs comb.Program Program := ⟨fun x => ⟨(), (nl (x.op.val.take x.length.val)).reverse, abs x.field, x.live, x.length.val, x.top.val⟩⟩

/-- What the shadow does not see: memory and field of the program, the tables, and the words for programs. -/
structure World where
  m : machine.Memory
  f : field.Field
  t : List U64
  d : List U64

/-- The world after a result.  The flag says that a slice is the words for programs. -/
class Upd (β : Type) where
  upd : Bool → World → β → World
export Upd (upd)
instance (priority := low) {β} : Upd β := ⟨fun _ w _ => w⟩
instance : Upd comb.Program := ⟨fun _ w p => ⟨p.m, p.field, w.t, w.d⟩⟩
instance : Upd (Slice U64) := ⟨fun b w s => match b with | true => ⟨w.m, w.f, w.t, s.val⟩ | false => ⟨w.m, w.f, s.val, w.d⟩⟩
instance {α β} [Upd α] [Upd β] : Upd (α × β) := ⟨fun b w x => upd b (upd b w x.1) x.2⟩
instance {α β} [Upd α] [Upd β] : Upd (ControlFlow α β) := ⟨fun b w => fun | .cont x => upd b w x | .done x => upd b w x⟩

structure Env where
  f : field.Field
  I : List Event → machine.Memory → List U64 → Prop
  size : ℕ
  run : ∀ q l m t, I (.run q :: l) m t → ∀ prog u a b out, q <+: nl prog.val → out.length = 0 → system.Field.run f prog m u (a, b) out ⦃ y => I l y.2.1 t ⦄
  table : ∀ (x n : machine.Run) (e size : Usize) off secret l m t, I (.table [x.at.val, n.at.val, 1, off, e.val, size.val, Bool.toNat secret] :: l) m t → x.n.val = 1 → n.n.val = 1 →
    off ≤ t.length ∧ ∀ s : Slice U64, s.val = t.drop off → field.Field.table f m x n s e size secret ⦃ s' => s'.length = s.length ∧ I l m (t.take off ++ s'.val) ⦄

def Env.Holds (E : Env) (s : St) (w : World) : Prop :=
  w.f = E.f ∧ E.I s.todo w.m w.t ∧ w.d.length = E.size ∧ s.room ≤ E.size ∧ s.room < 2 ^ 32 ∧ s.saved <+: nl w.d

def Sim (E : Env) (w : World) {α β} [Abs β α] (y : Result β) (x : M α) (v : β → World) : Prop :=
  ∀ s a t, E.Holds s w → x s = some (a, t) → y ⦃ b => a = abs b ∧ E.Holds t (v b) ⦄

variable {E : Env} {w : World} {α β γ δ : Type} [Abs β α] [Abs δ γ]

theorem Sim.bind {y : Result β} {x u} {g : β → Result δ} {f v} (h : Sim E w y x u) (k : ∀ b, Sim E (u b) (g b) (f (abs b)) v) :
    Sim E w (Bind.bind y g) (Bind.bind x f) v := fun s c t H e => by
  have e : M.bind x f s = some (c, t) := e
  unfold M.bind at e
  split at e
  · rename_i a s' ex
    exact spec_bind (h s a s' H ex) fun b ⟨q, H'⟩ => k b s' c t H' (q ▸ e)
  · cases e
theorem Sim.ok {b : β} {a v} (h : a = abs b) (k : v b = w) : Sim E w (.ok b) (ok a) v := fun s c t H e => by
  cases e; simp [h, k, H]
theorem Sim.ite {c d} [Decidable c] [Decidable d] {y z : Result β} {x x' v} (h : c ↔ d) (k : Sim E w y x v) (l : Sim E w z x' v) :
    Sim E w (if c then y else z) (if d then x else x') v := by
  by_cases q : c
  · rwa [if_pos q, if_pos (h.1 q)]
  · rwa [if_neg q, if_neg (mt h.2 q)]
theorem Sim.use {y : Result β} {x x' u v} (h : Sim E w y x u) (e : x' = x) (k : ∀ b, u b = v b) : Sim E w y x' v := by
  rw [e, ← funext k]; exact h
theorem Sim.fail {y : Result β} {v} : Sim E w y fail v := fun _ _ _ _ e => nomatch e
theorem Sim.loop [Upd β] [Upd δ] (md) {g : β → Result (ControlFlow β δ)} {f} (h : ∀ b, Sim E (upd md w b) (g b) (f (abs b)) (upd md w)) :
    ∀ n b, Sim E (upd md w b) (Std.loop g b) (loop f n (abs b)) (upd md w)
  | 0, _ => .fail
  | n + 1, b => by
    unfold Std.loop
    exact Sim.bind (h b) fun | .cont c => Sim.loop md h n c | .done _ => .ok rfl rfl

/-- A step that leaves state and world alone. -/
theorem Sim.pure {y : Result β} {x : M α} (h : ∀ s a t, x s = some (a, t) → t = s ∧ y ⦃ b => a = abs b ⦄) : Sim E w y x fun _ => w :=
  fun s a t H e => by obtain ⟨rfl, k⟩ := h s a t e; exact spec_mono k fun _ q => ⟨q, H⟩
theorem Sim.cond {y : Result β} {c : Bool} {a} (h : c → y ⦃ b => a = abs b ⦄) : Sim E w y (cond c (Shadow.ok a) Shadow.fail) fun _ => w :=
  .pure fun s a t e => by cases c <;> cases e; exact ⟨rfl, h rfl⟩
theorem Sim.spec {y : Result β} {a} (h : y ⦃ b => a = abs b ⦄) : Sim E w y (Shadow.ok a) fun _ => w := Sim.cond (c := true) fun _ => h
theorem Sim.when {ty} {y : Result (UScalar ty)} {c : Bool} {a} (h : c → y ⦃ b => b.val = a ⦄) : Sim E w y (when' c a) fun _ => w := by
  unfold when' num; rw [force_eq]; exact .cond fun q => spec_mono (h q) fun _ => .symm
theorem Sim.num {ty} {y : Result (UScalar ty)} {a} (h : y ⦃ b => b.val = a ⦄) : Sim E w y (num a) fun _ => w := Sim.when (c := true) fun _ => h
theorem Sim.below {ty} {y : Result (UScalar ty)} {l a} (h : a < l → y ⦃ b => b.val = a ⦄) : Sim E w y (below l a) fun _ => w := by
  unfold Shadow.below; rw [force_eq]; exact .cond fun q => spec_mono (h (Nat.blt_eq ▸ q)) fun _ => .symm

theorem small {a : ℕ} (h : a < 4294967296) : a ≤ UScalar.max .Usize ∧ a < UScalar.size .Usize := by
  have := System.Platform.numBits_eq; rcases this with e | e <;> simp [UScalar.max, UScalar.size, UScalarTy.numBits, Usize.max, Usize.size, Usize.numBits, e] <;> omega
theorem bits {a : ℕ} (h : a < 32) : a < UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]; omega

theorem add.sim (x y : Usize) : Sim E w (x + y) (add (abs x) (abs y)) fun _ => w := .below fun h => UScalar.add_spec (small h).1
theorem addQ.sim (x y : U64) : Sim E w (x + y) (add (abs x) (abs y)) fun _ => w := .below fun h => UScalar.add_spec (by simp only [abs] at h; scalar_tac)
theorem mul.sim (x y : Usize) : Sim E w (x * y) (mul (abs x) (abs y)) fun _ => w := .below fun h => UScalar.mul_spec (small h).1
theorem sub.sim (x y : Usize) : Sim E w (x - y) (sub (abs x) (abs y)) fun _ => w := .when fun h => spec_mono (UScalar.sub_spec (Nat.ble_eq ▸ h)) fun _ q => q.1
theorem div.sim (x y : Usize) : Sim E w (x / y) (div (abs x) (abs y)) fun _ => w :=
  .when fun h => exists_imp_spec (UScalar.div_spec x (Nat.ne_of_gt (Nat.blt_eq ▸ h)))
theorem rem.sim (x y : Usize) : Sim E w (x % y) (rem (abs x) (abs y)) fun _ => w := .when fun h => UScalar.rem_spec x (Nat.ne_of_gt (Nat.blt_eq ▸ h))
theorem divCeil.sim (x y : Usize) : Sim E w (core.num.Usize.div_ceil x y) (divCeil (abs x) (abs y)) fun _ => w := .when fun h => div_ceil_spec x y (Nat.blt_eq ▸ h)
theorem shr.sim (x y : Usize) : Sim E w (x >>> y) (shr (abs x) (abs y)) fun _ => w :=
  .when fun h => spec_mono (UScalar.ShiftRight_spec x y (bits (Nat.blt_eq ▸ h))) fun _ q => q.1
theorem shl.sim (x y : Usize) : Sim E w (x <<< y) (shl (abs x) (abs y)) fun _ => w := by
  unfold shl; cases h : Nat.blt (abs y) 32; exact .fail
  exact .below fun k => spec_mono (UScalar.ShiftLeft_spec x y _ (bits (Nat.blt_eq ▸ h)) rfl) fun _ q => q.1.trans (Nat.mod_eq_of_lt (small k).2)
theorem shlI.sim (x : Usize) (y : I32) : Sim E w (x <<< y) (shlI (abs x) (abs y)) fun _ => w := by
  unfold shlI; split; rename_i h
  · have := bits (a := 31) (by decide)
    exact .below fun k => spec_mono (UScalar.ShiftLeft_IScalar_spec x y _ h.1 (by have : y.val < 32 := h.2; omega) rfl) fun _ q => q.1.trans (Nat.mod_eq_of_lt (small k).2)
  · exact .fail
theorem shlQ.sim (x : U64) (y : I32) : Sim E w (x <<< y) (shlQ (abs x) (abs y)) fun _ => w := by
  unfold shlQ; split; rename_i h
  · exact .below fun k => spec_mono (UScalar.ShiftLeft_IScalar_spec x y _ h.1 h.2 rfl) fun _ q => q.1.trans (Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits, abs] using k))
  · exact .fail
theorem subQ.sim (x y : U64) : Sim E w (x - y) (sub (abs x) (abs y)) fun _ => w := .when fun h => spec_mono (UScalar.sub_spec (Nat.ble_eq ▸ h)) fun _ q => q.1
theorem castU.sim (x : U64) : Sim E w (lift (UScalar.cast .Usize x)) (below 4294967296 (abs x)) fun _ => w := .below fun h => by
  simp only [lift, spec_ok, abs, UScalar.cast_val_eq] at h ⊢
  exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega)
theorem shlW.sim (x : U64) (y : Usize) : Sim E w (x <<< y) (shlW (abs x) (abs y)) fun _ => w := by
  unfold shlW; cases h : Nat.blt (abs y) 64
  · exact .fail
  · exact .below fun k => spec_mono (UScalar.ShiftLeft_spec x y _ (Nat.blt_eq ▸ h) rfl) fun _ q => q.1.trans (Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits, abs] using k))
theorem or.sim {ty} (x y : UScalar ty) : Sim E w (lift (x ||| y)) (num (abs x ||| abs y)) fun _ => w := .num (by simp [lift, abs])
theorem and.sim {ty} (x y : UScalar ty) : Sim E w (lift (x &&& y)) (num (abs x &&& abs y)) fun _ => w := .num (by simp [lift, abs])
theorem cast.sim (x : Usize) : Sim E w (lift (UScalar.cast .U64 x)) (num (abs x)) fun _ => w := .num (by simp [lift, abs])
theorem bool.sim (x : Bool) : Sim E w (lift (UScalar.cast_fromBool .Usize x)) (num (Bool.toNat (abs x))) fun _ => w := .num (by simp [lift, abs])
theorem boolQ.sim (x : Bool) : Sim E w (lift (UScalar.cast_fromBool .U64 x)) (num (Bool.toNat (abs x))) fun _ => w := .num (by simp [lift, abs])
theorem less.sim (x y : Usize) : Sim E w (lift (core.num.Usize.saturating_sub x y)) (num (abs x - abs y)) fun _ => w :=
  .num (by 
    simp only [lift, spec_ok]; show (BitVec.ofNat _ _).toNat = x.val - y.val
    have := x.hBounds; rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt (by omega)])
theorem min.sim (x y : Usize) : Sim E w (core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y) (num (min (abs x) (abs y))) fun _ => w :=
  .num (spec_mono (core.cmp.Ord.min.trait_default_Usize.spec x y) fun _ q => by simp [q, abs])
theorem index.sim {n} (a : Std.Array β n) (i : Usize) : Sim E w (a.index_usize i) (index (abs a) (abs i)) fun _ => w := by
  unfold index; split; rename_i x h
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact .spec (spec_mono (Array.index_usize_spec a i (by simpa [abs] using l)) fun _ q => by simp [q, abs])
  · exact .fail
theorem update.sim {n} (a : Std.Array β n) (i : Usize) (x) : Sim E w (a.update i x) (update (abs a) (abs i) (abs x)) fun _ => w :=
  .cond fun h => spec_mono (Array.update_spec a i x (by simpa [abs] using h)) fun _ q => by simp [q, abs, List.map_set]
theorem next.sim (r : core.ops.range.Range Usize) : Sim E w (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) (next (abs r)) fun _ => w := by
  obtain ⟨a, b⟩ := r
  show Sim E w _ (_root_.cond (Nat.blt a.val b.val) _ _) _
  cases h : Nat.blt a.val b.val
  · exact .spec (spec_mono (core.iter.range.IteratorRange.next_Usize_none_spec _ (by simpa [Nat.blt_eq, ← Bool.not_eq_true] using h)) fun ⟨_, _⟩ ⟨p, q⟩ => by simp_all [abs])
  · rw [Bool.cond_true, force_eq]
    exact .spec (spec_mono (core.iter.range.IteratorRange.next_Usize_some_spec _ (Nat.blt_eq ▸ h)) fun ⟨_, _⟩ ⟨p, q⟩ => by simp_all [abs])
theorem nextI.sim (r : core.ops.range.Range I32) : Sim E w (core.iter.range.IteratorRange.next core.iter.range.StepI32 r) (nextI (abs r)) fun _ => w := by
  obtain ⟨a, b⟩ := r
  unfold nextI core.iter.range.IteratorRange.next
  split <;> rename_i h <;> replace h : _ := show _ from h <;> simp only [abs] at h <;> refine .spec ?_
  · have : a.val < I32.max := by scalar_tac
    simp [core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked, core.cmp.impls.PartialOrdI32.lt, h, this, abs]
  · simp [core.iter.range.IScalarStep, core.cmp.impls.PartialOrdI32.lt, h, abs]
/-- Where programs are only written, the tables do not count. -/
def Env.Blind (E : Env) : Prop := ∀ l m t u, E.I l m t → E.I l m u
theorem Sim.forget {b : β} {a v} (B : E.Blind) (h : a = abs b) (m : (v b).m = w.m) (f : (v b).f = w.f) (d : (v b).d = w.d) : Sim E w (.ok b) (Shadow.ok a) v :=
  fun s c t ⟨p, q, r⟩ e => by cases e; exact (spec_ok _).2 ⟨h, f ▸ p, m ▸ B _ _ _ _ q, d ▸ r⟩
theorem empty.sim (B : E.Blind) : Sim E w (lift (Array.to_slice_mut (Std.Array.empty U64))) (ok ((), ())) fun y => ⟨w.m, w.f, y.1.val, w.d⟩ := .forget B rfl rfl rfl rfl

theorem routed.sim (f : field.Field) : Sim E w (field.Field.routed f) (routed (abs f)) fun _ => w := .spec (by
  unfold field.Field.routed; cases k : f.kind <;> simp [abs, routes, k])
theorem divides.sim (f : field.Field) : Sim E w (field.Field.divides f) (divides (abs f)) fun _ => w := .spec (by
  unfold field.Field.divides; cases k : f.kind <;> simp [abs, k])
theorem opens.sim (f : field.Field) : Sim E w (field.Kind.Insts.CoreCmpPartialEqKind.eq f.kind .Avx2384) (opens (abs f)) fun _ => w := .spec (by
  unfold field.Kind.Insts.CoreCmpPartialEqKind.eq; cases k : f.kind <;> simp [abs, k, field.Kind.read_discriminant, ← IScalar.eq_equiv] <;> simp [IScalar.eq_equiv])
theorem run.sim (a n : Usize) : Sim E w (comb.run a n) (run (abs a) (abs n)) fun _ => w := .ok rfl rfl
theorem elems.sim (N cp df) (inst : core.ops.function.Fn machine.Run Usize machine.Run) (p) (hd : df.default = .ok ⟨0#usize, 0#usize⟩) (h : ∀ i, inst.call p i = comb.Run.elem p i) :
    Sim E w (modulus.array N cp df inst p) (elems (abs N) (abs p)) fun _ => w := .cond fun q => by
  have q : p.at.val + N.val < 4294967296 := Nat.blt_eq ▸ q
  have : Inhabited machine.Run := ⟨p⟩
  refine spec_mono (array_spec N cp df inst p (fun i r => abs r = Run.mk (p.at.val + i) 1) (by simp [hd]) fun i hi => ?_) fun a k => ?_
  · rw [h]; unfold comb.Run.elem comb.run
    exact spec_bind (UScalar.add_spec (small (by omega)).1) fun r e => by simp [abs, e]
  · refine List.ext_getElem (by simp [abs]) fun i h1 h2 => ?_
    have hi : i < N.val := by simpa [abs] using h1
    have := k i hi
    rw [getElem!_pos _ _ (by simpa using hi)] at this
    simp only [abs, List.getElem_map, List.getElem_range] at this ⊢; exact this.symm

theorem take_set {α} {l : List α} {n x} (h : n < l.length) : (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl]; simp [h]
theorem word.sim {t d} (p : comb.Program) (x : U64) : Sim E ⟨p.m, p.field, t, d⟩ (comb.Program.word p x) (word (abs p) (abs x)) (upd false ⟨p.m, p.field, t, d⟩) := by
  show Sim E _ _ (_root_.cond (Nat.blt p.length.val 512) _ _) _
  cases h : Nat.blt p.length.val 512; exact .fail
  replace h : p.length.val < 512 := Nat.blt_eq ▸ h
  rw [Bool.cond_true, force_eq]; rintro s _ _ H ⟨⟩
  unfold comb.Program.word
  step*
  exact ⟨by simp [abs, *, take_set, nl], H⟩
theorem flush.sim {t d} (p : comb.Program) : Sim E ⟨p.m, p.field, t, d⟩ (comb.Program.flush p) (flush (abs p)) (upd false ⟨p.m, p.field, t, d⟩) := by
  rintro ⟨l, s, r⟩ a u ⟨f, I, H⟩ e
  match l, e with
  | .run q :: l, e =>
    simp only [flush, abs, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨h, rfl⟩, rfl, rfl⟩ := e
    unfold comb.Program.flush
    step
    simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry]
    refine spec_bind (f ▸ E.run _ l _ _ I _ _ _ _ _ ?_ rfl) fun ⟨_, _, _⟩ k => by simpa [abs, nl, Env.Holds, upd] using And.intro f ⟨k, H⟩
    simp only [Array.val_to_slice, a_post, List.reverse_cons, List.reverse_reverse]
    refine (List.prefix_iff_eq_take.2 ?_)
    simp [nl, List.map_take, h.le, take_set, h, machine.END]
theorem downBy (i c : Usize) (k : ℕ) (e : c.val = 2 ^ k - 1) : (i &&& ~~~c).val = i.val / 2 ^ k * 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have := i.hBounds
  rw [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  show ((UScalar.bv i &&& ~~~UScalar.bv c).getLsbD j) = _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  show (i.val.testBit j && (_ && !Nat.testBit c.val j)) = _
  rw [e, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ j
  · by_cases l : j < UScalarTy.Usize.numBits
    · simp [h]; exact fun _ => l
    · simp [h, l, Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l)))]
  · simp [h, Nat.lt_of_not_le h]
theorem down (i : Usize) : (i &&& ~~~7#usize).val = i.val / 8 * 8 := downBy i _ 3 rfl
theorem down4.sim (i : Usize) : Sim E w (lift (i &&& ~~~3#usize)) (num (abs i / 4 * 4)) fun _ => w := .num ((spec_ok _).2 (downBy i _ 2 rfl))
theorem down16.sim (i : Usize) : Sim E w (lift (i &&& ~~~15#usize)) (num (abs i / 16 * 16)) fun _ => w := .num ((spec_ok _).2 (downBy i _ 4 rfl))
theorem Sim.skip {ε} {c : ε} {g : ε → Result β} {x v} (h : Sim E w (g c) x v) : Sim E w (Bind.bind (lift c) g) x v := by rwa [lift, bind_tc_ok]
theorem take.sim {t d} (p : comb.Program) (a n : Usize) : Sim E ⟨p.m, p.field, t, d⟩ (comb.Program.take p a n) (take (abs p) (abs a) (abs n)) (upd false ⟨p.m, p.field, t, d⟩) := by
  rintro s r u H e
  simp only [take, abs, M.bind, add, below, num, force_eq] at e
  cases h : Nat.blt (a.val + 7) 4294967296 <;> simp only [h, Bool.cond_true, Bool.cond_false, Shadow.fail, Shadow.ok, reduceCtorEq] at e
  generalize hc : (bif Nat.ble 8 n.val then (a.val + 7) / 8 * 8 else a.val) = c at e
  cases k : Nat.blt (c + n.val) 4294967296 <;> simp only [k, Bool.cond_true, Bool.cond_false, Shadow.fail, Shadow.ok, reduceCtorEq] at e
  cases e
  rw [Nat.blt_eq] at h k
  unfold comb.Program.take comb.run
  refine spec_bind (Pₘ := fun f => f.val = c) ?_ fun f q => ?_
  · split <;> rename_i g
    · have g : Nat.ble 8 n.val := Nat.ble_eq ▸ g
      refine spec_bind (UScalar.add_spec (small h).1) fun i e => ?_
      simp only [lift, bind_tc_ok, spec_ok, ← hc, g, Bool.cond_true, down, e]; rfl
    · have g : Nat.ble 8 n.val = false := by simpa [← Bool.not_eq_true] using g
      simp [← hc, g]
  · have := (small k).1
    step as ⟨i, e⟩
    refine spec_bind (Pₘ := fun t => t.val = max p.top.val i.val) (by split <;> simp only [spec_ok] <;> scalar_tac) fun t u => ?_
    step*
    exact ⟨by simp [abs, *], H⟩
theorem save.sim {t} (p : comb.Program) (d : Slice U64) (a : Usize) :
    Sim E ⟨p.m, p.field, t, d.val⟩ (curve.Program.save p d a) (save (abs p) (abs d) (abs a)) (upd true ⟨p.m, p.field, t, d.val⟩) := by
  rintro ⟨l, o, r⟩ a u ⟨f, I, h1, h2, h3, h4⟩ e
  simp only [save, abs, force_eq, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨h, k, j⟩, rfl, rfl⟩ := e
  dsimp only at *
  unfold curve.Program.save
  have := (small (a := a.val + p.length.val) (by omega)).1
  step*
  obtain ⟨z, h4⟩ := h4
  have e : nl (d.val.take a.val) = o := by rw [nl, List.map_take, show d.val.map _ = _ from h4.symm, h, List.take_left]
  refine ⟨by simp [abs, nl, *], f, I, ?_, h2, h3, ?_⟩ <;> simp only [upd, words1_post, s_post1]
  · simp; scalar_tac
  · rw [← e]; simp [nl, s_post, List.slice]
/-- A step whose place in y is later. -/
theorem Sim.peel {ε ζ} [Abs ζ ε] {b : Result ζ} {x f} {y : Result β} {v} (h : Sim E w b x fun _ => w) (k : ∀ c, b = .ok c → Sim E w y (f (abs c)) v) : Sim E w y (Bind.bind x f) v :=
  fun s c t H e => by
    have e : M.bind x f s = some (c, t) := e
    unfold M.bind at e
    split at e
    · rename_i a s' ex
      obtain ⟨z, p, rfl, H'⟩ := spec_imp_exists (h s a s' H ex)
      exact k z p s' c t H' e
    · cases e
theorem table.sim {m f d} (t : Slice U64) (x n : machine.Run) (off e size : Usize) (secret : Bool) {y : Result δ} {g : Slice U64 → Result δ} {k v}
    (hy : ∀ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U64) t ⟨off⟩ = .ok (s, back) →
      y = do let u ← field.Field.table f m x n s e size secret; g (back u)) (hk : ∀ u, Sim E ⟨m, f, u.val, d⟩ (g u) (k ()) v) :
    Sim E ⟨m, f, t.val, d⟩ y (Bind.bind (table (abs x) (abs n) [off.val, e.val, size.val, secret.toNat]) k) v := by
  rintro ⟨l, s, r⟩ a z ⟨g, I, H⟩ q
  match l, q with
  | .table c :: l, q =>
    replace q : M.bind _ _ _ = _ := q
    by_cases p : x.n.val = 1 ∧ n.n.val = 1 ∧ c = [x.at.val, n.at.val, 1, off.val, e.val, size.val, secret.toNat] <;> simp only [M.bind, table, abs, p, if_false, and_self, if_true, reduceCtorEq] at q
    obtain ⟨hx, hn, rfl⟩ := p
    obtain ⟨k, j⟩ := E.table x n e size _ secret l m _ I hx hn
    obtain ⟨⟨s, back⟩, q', h1, h2, h3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨off⟩ t k)
    rw [hy s back q']
    refine spec_bind (g ▸ j s h1) fun u ⟨a, b⟩ => hk _ ⟨l, _, r⟩ _ _ ⟨g, ?_, H⟩ q
    have : (back u).val = t.val.take off.val ++ u.val := by
      have : u.val.length = t.val.length - off.val := a.trans h2
      rw [h3]; simp [List.setSlice!, this]; rw [← this, List.take_length, List.drop_eq_nil_of_le (by have : off.val ≤ t.val.length := k; omega), List.append_nil]
    show E.I l m (back u).val
    exact this ▸ b

end NistP.Small.Aeneas.Shadow
