import Meta.Kinds
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Spec.Cost.Code
/-! What the functions under the verifiers return, as far as tags depend on it. -/
open Aeneas Aeneas.Std Result sylvanite_core
set_option maxRecDepth 100000
namespace Sylvanite.Leak
open Cost Impl Hash Final Fips202

theorem Ret.of_spec {α} {m : Result α} {P} (h : WP.spec m P) : Ret m P := fun a e => by
  obtain ⟨b, e', p⟩ := WP.spec_imp_exists h
  cases Result.ok_injective (e.symm.trans e'); exact p

theorem Ret.imp {α} {m : Result α} {P : α → Prop} {h : Prop} (k : h → Ret m P) : Ret m fun a => h → P a :=
  fun a e x => k x a e

/-- All entries are at most `n`. -/
def Small {α} (f : α → Usize) (n : ℕ) (l : List α) : Prop := ∀ x ∈ l, (f x).val ≤ n

/-- A transcript that starts with a tag of kind `k`. -/
def Starts (m : List Byte) (k : ℕ) : Prop := 8 ≤ m.length ∧ kindOf m = k

theorem Starts.append {m k} (h : Starts m k) (r) : Starts (m ++ r) k :=
  ⟨by simp; have := h.1; omega, by rw [← h.2]; simp [kindOf, wordAt, List.take_append_of_le_length h.1]⟩

abbrev absorbed {O} (t : @transcript.Transcript (Hasher.oracle O).toHashState) : List Byte :=
  @transcript.Transcript.h (Hasher.oracle O).toHashState t

/-- The condition on a proof system's parameters that the tags need: `sys` is 64 or 128 and `logn` is at most 30. -/
def Sys (p : nizk_decs.Decs) : Prop := (p.sys.val = 64 ∨ p.sys.val = 128) ∧ p.logn.val ≤ 30

def Mild (s : params.Suite) : Prop :=
  s.client.log_d.val ≤ 30 ∧ s.pk.log_d.val ≤ 30 ∧ s.client.grind.val < 64 ∧ s.client.ell.val ≤ 28

namespace Gives
variable (O : Bytes → Block)

theorem tags.tag (s k i) : Ret (tags.tag s k i) fun t => kd t = k.val ∧ t.val % 2 ^ 32 = i.val :=
  .of_spec (WP.spec_mono (tag_spec' s k i) fun t e => by
    have : t.val = _ := (congrArg BitVec.toNat e).trans (toNat_tg (by scalar_tac) (by scalar_tac) (by scalar_tac))
    have := k.hBounds; have := i.hBounds
    simp only [kd]; scalar_tac)

theorem nizk_decs.dtag (p k i) : Ret (nizk_decs.dtag p k i) fun t =>
    (Sys p → k.val < 8 → kd t = p.sys.val + k.val) ∧ (i.val = 0 → t.val % 2 ^ 32 = 0) := by
  unfold sylvanite_core.nizk_decs.dtag; kwalk
  rename_i e
  refine ⟨fun h l => e.1.trans (by
    rw [UScalar.val_or]; generalize k.val = j at l; rcases h.1 with x | x <;> rw [x] <;> interval_cases j <;> rfl), fun h => e.2.trans (by simp [UScalar.cast_val_eq, h])⟩

theorem HDiv.hDiv (a b : Usize) : Ret (a / b) fun r => r.val ≤ a.val := fun r e => by
  by_cases h : b.val = 0
  · have : b.bv = 0 := BitVec.eq_of_toNat_eq h
    simp [_root_.HDiv.hDiv, UScalar.div, this] at e
  · obtain ⟨z, e', v⟩ := UScalar.div_spec a h
    cases Result.ok_injective (e.symm.trans e'); exact v ▸ Nat.div_le_self ..
theorem HAdd.hAdd (a b : Usize) : Ret (a + b) fun r => r.val = a.val + b.val := fun r e => by
  have := UScalar.add_equiv a b
  rw [e] at this; simp at this; exact this.2.1
theorem HSub.hSub (a b : U64) : Ret (a - b) fun r => r.val ≤ a.val := fun r e => by
  have := UScalar.sub_equiv a b
  rw [e] at this; simp at this; omega
theorem HShiftLeft.hShiftLeft {t} (a : UScalar t) (b : U32) :
    Ret (a <<< b) fun r => r.val ≤ a.val * 2 ^ b.val := fun r e => by
  change UScalar.shiftLeft a b.val = _ at e
  unfold UScalar.shiftLeft at e
  split at e
  · cases Result.ok_injective e
    change (a.bv <<< b.val).toNat ≤ _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le ..
  · simp at e
theorem sylvanite_ct.public64 (a) : Ret (sylvanite_ct.public64 a) (· = a) := .pure rfl
theorem Slice.index_usize {α} (v : Slice α) (i) : Ret (v.index_usize i) (· ∈ v.val) := fun r e => by
  unfold Std.Slice.index_usize at e
  split at e
  · simp at e
  · cases Result.ok_injective e; exact List.mem_of_getElem? ‹_›
theorem alloc.vec.Vec.index {α} (v : alloc.vec.Vec α) (i) :
    Ret (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) (· ∈ v.val) :=
  Slice.index_usize v.slice i
theorem alloc.vec.Vec.index_mut {α} (v : alloc.vec.Vec α) (i) :
    Ret (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i)
      fun r => ∀ x, ∀ y ∈ (r.2 x).val, y = x ∨ y ∈ v.val := fun r e => by
  obtain ⟨⟨o, b⟩, e₁, e⟩ := bind_eq_ok e
  obtain ⟨_, -, e₁⟩ := bind_eq_ok e₁
  cases Result.ok_injective e₁; cases Result.ok_injective e
  exact fun x y h => (List.mem_or_eq_of_mem_set (l := v.val) (i := i.val) (by simpa [Std.alloc.vec.Vec.val] using h)).symm
theorem alloc.vec.Vec.push {α} (v : alloc.vec.Vec α) (x) : Ret (v.push x) (·.val = v.val ++ [x]) := fun r e => by
  unfold Std.alloc.vec.Vec.push at e
  dsimp only at e
  split at e
  · cases Result.ok_injective e; simp
  · simp at e
theorem merkle.at (t i) : Ret (merkle.at t i) fun r => t.val % 2 ^ 32 = 0 → i.val < 2 ^ 32 → kd r = kd t := by
  unfold sylvanite_core.merkle.at; kwalk
  have := t.hBounds
  simp only [kd, core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, UScalar.size, UScalarTy.numBits] at *
  omega

theorem xof.Stream.new (t s i) : Ret (xof.Stream.new t s i) (·.tag = t) := .pure rfl
theorem xof.Stream.refill (x) : Ret (@xof.Stream.refill (Hasher.oracle O) x) (·.tag = x.tag) := by
  unfold sylvanite_core.xof.Stream.refill; kwalk; rfl
theorem xof.Stream.Insts.Sylvanite_coreXofXof.word (x) :
    Ret (@xof.Stream.Insts.Sylvanite_coreXofXof.word (Hasher.oracle O) x) (·.2.tag = x.tag) := by
  unfold sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word; kwalk <;> simp_all
theorem xof.Xof.word (x) : Ret (xof.Xof.word (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x) (·.2.tag = x.tag) :=
  xof.Stream.Insts.Sylvanite_coreXofXof.word O x

theorem Hasher.new : Ret (@Hasher.new (Hasher.oracle O)) (· = []) := .pure rfl
theorem Hasher.absorb (m x) : Ret (@Hasher.absorb (Hasher.oracle O) m x) fun r => ∀ k, Starts m k → Starts r k :=
  .pure fun _ h => h.append _
theorem Hasher.absorb_word (m x) : Ret (@Hasher.absorb_word (Hasher.oracle O) m x) fun r =>
    (∀ k, Starts m k → Starts r k) ∧ (m = [] → Starts r (kd x)) :=
  .pure ⟨fun _ h => h.append _, by
    rintro rfl
    exact ⟨(length_bytesOfLane _).ge, by
      rw [kindOf, List.nil_append, ← List.append_nil (bytesOfLane _), wordAt_zero]; rfl⟩⟩
theorem transcript.Transcript.new (t) :
    Ret (@transcript.Transcript.new (Hasher.oracle O) t) fun r => Starts (absorbed r) (kd t) := by
  unfold sylvanite_core.transcript.Transcript.new; kwalk; grind
theorem transcript.Transcript.field (t x) :
    Ret (@transcript.Transcript.field (Hasher.oracle O) t x) fun r => ∀ k, Starts (absorbed t) k → Starts (absorbed r) k := by
  unfold sylvanite_core.transcript.Transcript.field; kwalk; grind
theorem transcript.Transcript.field_digest_loop (s x i) :
    Ret (@transcript.Transcript.field_digest_loop (Hasher.oracle O) s x i) fun r => ∀ k, Starts s k → Starts r k := by
  refine .loop (fun y => ∀ k, Starts s k → Starts y.1 k) (fun _ h => h) ?_
  kwalk <;> simp only [After] <;> grind
theorem transcript.Transcript.field_digest (t x) : Ret (@transcript.Transcript.field_digest (Hasher.oracle O) t x)
    fun r => ∀ k, Starts (absorbed t) k → Starts (absorbed r) k := by
  unfold sylvanite_core.transcript.Transcript.field_digest; kwalk; grind
theorem phash.start (cx k i kid info) :
    Ret (@phash.start (Hasher.oracle O) cx k i kid info) fun r => Starts (absorbed r) k.val := by
  unfold sylvanite_core.phash.start; kwalk; grind

theorem transcript.uniform_loop (x q m r t) :
    Ret (transcript.uniform_loop (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x q m r t) (·.2.tag = x.tag) := by
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_
  kwalk <;> simp_all [After]
theorem transcript.uniform (x q b) : Ret (transcript.uniform (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x q b) (·.2.tag = x.tag) := by
  unfold sylvanite_core.transcript.uniform; kwalk; simp_all
theorem transcript.fresh_loop (x v m r t) : Ret (transcript.fresh_loop (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x v m r t)
    fun y => y.2.tag = x.tag ∧ (r = none → ∀ c ∈ y.1, c.val ≤ m.val) := by
  refine .loop (fun y => y.1.tag = x.tag ∧ (r = none → ∀ c ∈ y.2.1, c.val ≤ m.val)) ⟨rfl, by simp_all⟩ ?_
  kwalk <;> simp_all [After, UScalar.cast_val_eq]
  exact fun _ => (Nat.mod_le ..).trans Nat.and_le_right
theorem transcript.fresh (x l v) : Ret (transcript.fresh (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x l v)
    fun y => y.2.tag = x.tag ∧ ∀ c ∈ y.1, c.val ≤ 2 ^ l.val := by
  unfold sylvanite_core.transcript.fresh; kwalk; simp_all; grind
theorem transcript.insert_sorted_loop (v x i) : Ret (transcript.insert_sorted_loop v x i)
    fun y => ∀ c ∈ y.1.val, c ∈ v.val := by
  refine .loop (fun y => ∀ c ∈ y.1.val, c ∈ v.val) (fun _ h => h) ?_
  kwalk <;> simp only [After] <;> grind
theorem transcript.insert_sorted (v x) : Ret (transcript.insert_sorted v x) fun y => ∀ c ∈ y.val, c = x ∨ c ∈ v.val := by
  unfold sylvanite_core.transcript.insert_sorted; kwalk; grind
theorem transcript.positions_loop (x l n v b i) : Ret (transcript.positions_loop (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x l n v b i)
    fun y => Small id (2 ^ l.val) v.val → Small id (2 ^ l.val) y.2.1.val := by
  refine .imp fun h => .loop (fun y => Small id (2 ^ l.val) y.2.1.val) h ?_
  kwalk <;> simp only [After, Small] at * <;> grind
theorem transcript.positions (x l n) : Ret (transcript.positions (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) x l n)
    fun y => ∀ v ∈ y.1, Small id (2 ^ l.val) v.val := by
  unfold sylvanite_core.transcript.positions; kwalk <;> simp_all [Small]
theorem transcript.queries (t h n g l m) : Ret (@transcript.queries (Hasher.oracle O) t h n g l m)
    fun y => ∀ v ∈ y, Small id (2 ^ l.val) v.val := by
  unfold sylvanite_core.transcript.queries; kwalk <;> simp_all
theorem nizk_decs.read_opened (z p pf o h h') : Ret (@nizk_decs.read_opened (Hasher.oracle O) z p pf o h h')
    fun y => ∀ v ∈ y, Small id (2 ^ p.logn.val) v.pos.val := by
  unfold sylvanite_core.nizk_decs.read_opened; kwalk <;> simp_all <;> grind

theorem merkle.heap_leaves_loop (pos l n cur k) : Ret (merkle.heap_leaves_loop pos l n cur k) fun y =>
    ∀ b, Small id b pos.val → Small Prod.fst (n.val + b) cur.val → Small Prod.fst (n.val + b) y.val := by
  refine fun y e b h h' => Ret.loop (P := fun y => Small Prod.fst (n.val + b) y.val)
    (fun y => Small Prod.fst (n.val + b) y.1.val) h' ?_ y e
  kwalk <;> simp only [After, Small] at * <;> grind
theorem merkle.heap_leaves (l pos ls) : Ret (merkle.heap_leaves l pos ls) fun y =>
    Small id (2 ^ l.val) pos.val → Small Prod.fst (2 ^ (l.val + 1)) y.val := by
  unfold sylvanite_core.merkle.heap_leaves; kwalk
  rename_i e₁ _ e h
  exact fun x hx => (e _ h nofun x hx).trans (by simp at *; omega)
theorem merkle.root_level_loop (t cur s p next o k) :
    Ret (@merkle.root_level_loop (Hasher.oracle O) t cur s p next o k) fun y =>
      ∀ b, Small Prod.fst b cur.val → Small Prod.fst b next.val → Small Prod.fst b y.2.1.val := by
  refine fun y e b h h' => Ret.loop (P := fun y => Small Prod.fst b y.2.1.val)
    (fun y => Small Prod.fst b y.2.1.val) h' ?_ y e
  kwalk <;> simp only [After, Small] at * <;> grind
theorem merkle.root_level (t cur s p) : Ret (@merkle.root_level (Hasher.oracle O) t cur s p) fun y =>
    ∀ b, Small Prod.fst b cur.val → ∀ v ∈ y, Small Prod.fst b v.1.val := by
  unfold sylvanite_core.merkle.root_level; kwalk <;> simp [Small] at * <;> grind

theorem nizk.params_a (s z) : Ret (nizk.params_a s z) fun p => Mild s →
    Sys p.decs ∧ p.decs.sys.val = 64 ∧ p.decs.grind.val < 64 ∧ p.decs.ell.val ≤ 28 := by
  unfold sylvanite_core.nizk.params_a; kwalk
  rename_i h
  exact ⟨⟨by simp [tags.SYS_CLIENT], by simp [UScalar.cast_val_eq]; have := h.1; omega⟩, by simp [tags.SYS_CLIENT], h.2.2⟩
theorem nizk.params_pk (s z c) : Ret (nizk.params_pk s z c) fun p => s.pk.log_d.val ≤ 30 →
    Sys p.b.decs ∧ p.b.decs.sys.val = 128 := by
  unfold sylvanite_core.nizk.params_pk; kwalk
  exact ⟨⟨by simp [tags.SYS_PK], by simp [UScalar.cast_val_eq]; omega⟩, by simp [tags.SYS_PK]⟩
end Gives

/-- What the tags need of a context. -/
def Tame (cx : params_ctx.Ctx) : Prop := Sys cx.pa.decs ∧ cx.s.pk.log_d.val ≤ 30 ∧
  cx.pa.decs.sys.val = 64 ∧ cx.pa.decs.grind.val < 64 ∧ cx.pa.decs.ell.val ≤ 28

namespace Gives
theorem suites.suite (id) : Ret (suites.suite id) fun y => ∀ s ∈ y, Mild s := by
  unfold sylvanite_core.suites.suite; kwalk
  all_goals first | (cases ‹_ ∈ some _›; unfold Mild; decide +kernel) | cases ‹_ ∈ none›
theorem params_ctx.Ctx.new (s) : Ret (params_ctx.Ctx.new s) fun cx => Mild s → Tame cx := by
  unfold sylvanite_core.params_ctx.Ctx.new; kwalk <;> simp_all [Tame, Mild]
theorem api.context_for_key (id n) : Ret (api.context_for_key id n) fun y => ∀ cx ∈ y, Tame cx := by
  unfold sylvanite_core.api.context_for_key; kwalk <;> simp_all
end Gives
end Sylvanite.Leak
