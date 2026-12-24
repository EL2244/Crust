import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngine.Proof.Digits
import Refine.Frazil.Proof.Chained.If
import Rust.SeedEngineProgram.Funs
/-! # The gates on bits of the builder

The circuits of three crates take as given that the gates of Program give true values. Values are read in a record in the clear, which
names a bit x w l for lane l of each wire and u p l for each public vector. No rule on sizes or names is asked, so refused programs are
covered too. -/
noncomputable section
namespace Refine.SeedEngine.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Batch Refine.Frazil.Chained
open seed_engine.program hiding Ring Unit
abbrev Bit := ZMod 2
variable (x u : ℕ → ℕ → Bit)

/-- The bit that a gate gives in lane l. -/
def gate (l : ℕ) : Op → Option Bit
  | .Xor a b => some (x a.val l + x b.val l)
  | .Not a => some (1 + x a.val l)
  | .And a p => some (x a.val l * u p.val l)
  | .Flip a p => some (x a.val l + u p.val l)
  | .Sum s one => some ((s.val.map (x ·.val l)).sum + one.toNat)
  | .Concat s => (s.val.flatMap fun y => (List.range y.2.2.val).map fun i => x y.1.val (y.2.1.val + i))[l]?
  | _ => none
/-- The record is true of each gate. -/
def Gated (P : Plan) : Prop := ∀ w, ∀ n ∈ P.nodes.val[w]?, ∀ l, ∀ v ∈ gate x u l n.op, x w l = v
/-- The call has added one wire with this gate to the plan, returns its name, and has changed nothing else in the plan. -/
def Adds (c : Program) (op : Op) (r : Wire × Program) : Prop :=
  r.1.val = c.plan.nodes.val.length ∧ ∃ n v, n.op = op ∧ v.val = c.plan.nodes.val ++ [n] ∧ r.2.plan = { c.plan with nodes := v }

/-- Each of the six calls that returns adds its gate. -/
def Calls : Prop := ∀ c r,
  (∀ a b, Program.xor c a b = ok r → Adds c (.Xor a b) r) ∧ (∀ a, Program.not c a = ok r → Adds c (.Not a) r) ∧
  (∀ a p, Program.and c a p = ok r → Adds c (.And a p) r) ∧ (∀ a p, Program.flip c a p = ok r → Adds c (.Flip a p) r) ∧
  (∀ s one, Program.sum_of c s one = ok r → ∃ v, v.val = s.val ∧ Adds c (.Sum v one) r) ∧
  ∀ s, Program.concat c s = ok r → ∃ v, v.val = s.val ∧ Adds c (.Concat v) r
/-- The bits of count lanes, as the specification of the engine holds them. -/
def lanes (count : ℕ) (y : ℕ → Bit) : Vec := .k ((List.range count).map fun l => ((y l).val : K))
/-- On wires that keep the rules of a plan, a gate is the local operation of the specification, which parties apply to points and values. -/
def Agrees : Prop := ∀ P w x u, NodeOk P w → let n := node P w; (gate x u 0 n.op).isSome →
  linear n (fun a => lanes (node P a).count.val (x a)) (fun p => lanes (shown P p).count.val (u p)) =
    lanes n.count.val fun l => (gate x u l n.op).getD 0

variable {x u} {c : Program}
theorem Adds.gated {op r} (h : Adds c op r) (g : Gated x u r.2.plan) :
    Gated x u c.plan ∧ r.2.plan.lines = c.plan.lines ∧ ∀ l, ∀ v ∈ gate x u l op, x r.1.val l = v := by
  obtain ⟨e, n, v, rfl, hv, hp⟩ := h
  rw [hp] at g ⊢
  refine ⟨fun w m hm => g w m ?_, rfl, g _ n (by simp [e, hv])⟩
  have := (List.getElem?_eq_some_iff.1 hm).1
  simpa [hv, List.getElem?_append_left this] using hm

theorem need_if (h) : If (Program.need c h) fun d => d.plan = c.plan := If.done rfl
theorem here_if (w) : If (Program.here c w) fun d => d.plan = c.plan :=
  If.skip fun _ => If.skip fun _ => If.skip fun _ => need_if _
theorem bits_if (w n) : If (Program.bits c w n) fun d => d.plan = c.plan :=
  If.skip fun _ => If.skip fun _ => If.skip fun _ => need_if _
theorem node_if {d : Program} (e : d.plan = c.plan) (ring count ready known op) : If (Program.node d ring count ready known op) (Adds c op) := by
  refine If.skip fun _ => (need_if _).next fun d' e' => If.skip fun slot => If.bind fun v hv => If.bind fun i hi => If.done ?_
  have hv' : v.val = d'.plan.nodes.val ++ [⟨ring, count, ready, known, false, slot, false, op⟩] := by
    unfold alloc.vec.Vec.push at hv
    simp only at hv
    split at hv
    · rw [← ok_eq hv]; simp
    · simp at hv
  have hi' := UScalar.sub_equiv (alloc.vec.Vec.len v) 1#usize
  rw [hi] at hi'
  refine ⟨?_, _, v, rfl, by rw [hv', e', e], by simp [e', e]⟩
  have : (alloc.vec.Vec.len v).val = c.plan.nodes.val.length + 1 := by simp [hv', e', e]
  obtain ⟨-, h, -⟩ : _ ∧ _ ∧ _ := hi'
  simp only at h ⊢
  scalar_tac
theorem public_if (a p op) : If (Program.with_public c a p op) (Adds c op) :=
  If.skip fun _ => (bits_if _ _).next fun _ e₁ => (here_if _).next fun _ e₂ => If.skip fun _ => If.skip fun _ => (need_if _).next fun _ e₃ =>
    If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => node_if (e₃.trans (e₂.trans e₁)) ..

theorem calls : Calls := fun c r => by
  refine ⟨fun a b => If.out ?_, fun a => If.out ?_, fun a p => (public_if a p _).out, fun a p => (public_if a p _).out,
    fun s one => If.out (P := fun r => ∃ v, v.val = s.val ∧ Adds c (.Sum v one) r) ?_,
    fun s => If.out (P := fun r => ∃ v, v.val = s.val ∧ Adds c (.Concat v) r) ?_⟩
  · exact If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => (bits_if _ _).next fun _ e₁ => (bits_if _ _).next fun _ e₂ =>
      (here_if _).next fun _ e₃ => (here_if _).next fun _ e₄ => If.skip fun _ => If.skip fun _ => If.skip fun _ =>
      node_if (e₄.trans (e₃.trans (e₂.trans e₁))) ..
  · exact If.skip fun _ => (bits_if _ _).next fun _ e₁ => (here_if _).next fun _ e₂ => If.skip fun _ => If.skip fun _ => If.skip fun _ =>
      node_if (e₂.trans e₁) ..
  · refine If.skip fun _ => If.skip fun count => If.next (P := fun y => y.1.plan = c.plan) ?_ fun ⟨d, _, _⟩ e => If.bind fun v hv =>
      (node_if e ..).mono fun r h => ⟨v, ?_, h⟩
    · refine If.loop _ (fun y => y.2.1.plan = c.plan) _ (fun ⟨i, d, _, _⟩ e => If.skip fun ⟨o, _⟩ => ?_) _ rfl
      cases o with
      | none => exact If.done e
      | some i =>
        exact If.skip fun _ => (bits_if _ _).next fun _ e₁ => If.skip fun _ => (here_if _).next fun _ e₂ => If.skip fun _ =>
          If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done (e₂.trans (e₁.trans e))
    · rw [(If.of (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)).out hv]; rfl
  · refine If.next (P := fun y => y.1.plan = c.plan) ?_ fun ⟨d, _, _, _⟩ e => If.bind fun v hv =>
      (node_if e ..).mono fun r h => ⟨v, ?_, h⟩
    · refine If.loop _ (fun y => y.2.1.plan = c.plan) _ (fun ⟨i, d, _, _, _⟩ e => If.skip fun ⟨o, _⟩ => ?_) _ rfl
      cases o with
      | none => exact If.done e
      | some i =>
        exact If.skip fun ⟨_, _, _⟩ => If.skip fun ⟨_, _, _⟩ => If.skip fun ⟨_, _, _⟩ => If.skip fun _ => If.skip fun _ =>
          If.skip fun _ => If.skip fun _ => (need_if _).next fun _ e₁ => (here_if _).next fun _ e₂ => If.skip fun _ =>
          If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done (e₂.trans (e₁.trans e))
    · rw [(If.of (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)).out hv]; rfl

theorem gate_congr {y v op l} (h : ∀ a ∈ operands op, x a = y a) (k : ∀ p ∈ coefficients op, u p = v p) : gate x u l op = gate y v l op := by
  cases op <;> simp only [gate, operands, coefficients, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.forall_mem_map] at h k ⊢
  case Sum s _ => rw [List.map_congr_left fun a ha => congrFun (h a ha) l]
  case Concat s => rw [List.flatMap_congr fun a ha => by rw [h a ha]]
  all_goals simp [h, k]

theorem agrees : Agrees := fun P w x u h => by
  have add (a b : Bit) : ((a + b).val : K) = a.val + b.val := by simp [ZMod.natCast_val, ZMod.cast_add (m := 2)]
  have mul (a b : Bit) : ((a * b).val : K) = a.val * b.val := by simp [ZMod.natCast_val, ZMod.cast_mul (m := 2)]
  have plus k (a b : ℕ → Bit) : (lanes k a).add (lanes k b) = lanes k fun l => a l + b l := by simp [lanes, Vec.add, List.zipWith_map, add]
  have const k (b : Bool) : Vec.k (List.replicate k (bitK b)) = lanes k fun _ => b.toNat := by
    cases b <;> simp [lanes, bitK, ZMod.val_one, List.map_const']
  obtain ⟨-, -, -, -, h⟩ := h
  simp only [linear]
  generalize node P w = n at h ⊢
  intro hn
  cases e : n.op <;> simp only [e, gate, Option.getD_some, Option.isSome_none, Bool.false_eq_true] at h hn ⊢
  case Xor a b => rw [h.2.1.2, h.2.2.2, plus]
  case Not a => rw [h.2.2, show (1 : K) = bitK true by simp [bitK], const, plus]; simp [add_comm]
  case And a p => rw [h.2.1.2, h.2.2.1.2.2.1]; simp [lanes, Vec.mul, List.zipWith_map, mul]
  case Flip a p => rw [h.2.1.2, h.2.2.1.2.2.1, plus]
  case Sum s one =>
    suffices ∀ (s : List Wire) y, (∀ a ∈ s, (node P a.val).count = n.count) →
        s.foldl (fun sum a => Vec.add sum (lanes (node P a.val).count.val (x a.val))) (lanes n.count.val y) =
          lanes n.count.val fun l => (s.map (x ·.val l)).sum + y l by
      rw [const, this _ _ fun a ha => (h.2.2 a ha).2]
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      intro y hs
      rw [List.foldl_cons, hs a (by simp), plus, ih _ fun b hb => hs b (by simp [hb])]
      congr 1; funext l; simp; ring
  case Concat s =>
    have part (y) (hy : y ∈ s.val) : ((lanes (node P y.1.val).count.val (x y.1.val)).ks.drop y.2.1.val).take y.2.2.val =
        ((List.range y.2.2.val).map fun i => x y.1.val (y.2.1.val + i)).map fun b : Bit => (b.val : K) := by
      have := (h.2.2 y hy).2
      refine List.ext_getElem (by simp [lanes, Vec.ks]; omega) fun i _ _ => by simp [lanes, Vec.ks]
    rw [List.flatMap_congr part, ← List.map_flatMap, ← h.2.1, lanes]
    refine congrArg _ (List.ext_getElem (by simp [List.length_flatMap]) fun i h₁ _ => ?_)
    simp only [List.length_map] at h₁
    simp [List.getElem?_eq_getElem h₁]

end Refine.SeedEngine.Laws
