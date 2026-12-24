import ConstructionCore
/-! Entries as five fields with an operand, their canonical forms, and the entries of the model. -/
namespace ViolationRecursion.SelfIncriminating

inductive Kind | free | const | key | dig | gate
/-- an entry (type,out,u,v,op) -/
structure Raw (T : ℕ) where
  kind : Kind
  out : Bool
  u : Fin T
  v : Fin T
  op : Fin T

variable {T K k d : ℕ} {YI NI PI CT Pa Wt : Type}

/-- bit n of a string, and 0 out of range -/
def bitAt (s : Fin k → Bool) (n : ℕ) : Bool := if h : n < k then s ⟨n, h⟩ else false
/-- Con on five fields -/
def Raw.con (s : Fin k → Bool) (dg : Fin d → Bool) (r : Raw T) (a : I3 → Bool) : Bool :=
  (a .one == match r.kind with
    | .free => a .one | .const => r.op.val.testBit 0 | .key => bitAt s r.op | .dig => bitAt dg r.op
    | .gate => !(a .two && a .three)) && (!r.out || a .one)
def Raw.p (r : Raw T) (g : Fin T) : I3 → Fin T
  | .one => g | .two => r.u | .three => r.v
/-- the entry of the model that five fields stand for -/
def Raw.parse (k d : ℕ) (r : Raw T) : Entry T (Fin k) (Fin d) :=
  ⟨match r.kind with
    | .free => .free | .const => .const (r.op.val.testBit 0)
    | .key => if h : r.op < k then .key ⟨r.op, h⟩ else .const false
    | .dig => if h : r.op < d then .dig ⟨r.op, h⟩ else .const false
    | .gate => .gate, r.out, r.u, r.v⟩
/-- operands can name both bits, every bit of the key string and every bit of a root -/
structure Fits (T k d : ℕ) : Prop where
  two : 2 ≤ T
  key : k ≤ T
  dig : d ≤ T
/-- the canonical five fields of an entry of the model -/
def Entry.canon (F : Fits T k d) (e : Entry T (Fin k) (Fin d)) : Raw T :=
  match e.ty with
  | .free => ⟨.free, e.out, e.u, e.v, ⟨0, by have := F.two; omega⟩⟩
  | .const b => ⟨.const, e.out, e.u, e.v, ⟨b.toNat, by have := F.two; have := b.toNat_le; omega⟩⟩
  | .key i => ⟨.key, e.out, e.u, e.v, i.castLE F.key⟩
  | .dig i => ⟨.dig, e.out, e.u, e.v, i.castLE F.dig⟩
  | .gate => ⟨.gate, e.out, e.u, e.v, ⟨0, by have := F.two; omega⟩⟩

theorem parse_canon (F : Fits T k d) (e : Entry T (Fin k) (Fin d)) : (e.canon F).parse k d = e := by
  obtain ⟨t, o, u, v⟩ := e
  cases t with
  | const b => cases b <;> simp [Entry.canon, Raw.parse]
  | key i => simp [Entry.canon, Raw.parse]
  | dig i => simp [Entry.canon, Raw.parse]
  | _ => rfl
theorem con_parse (s : Fin k → Bool) (dg : Fin d → Bool) (r : Raw T) (a : I3 → Bool) :
    Con s dg (r.parse k d) a = r.con s dg a := by
  obtain ⟨t, o, u, v, op⟩ := r
  cases t with
  | key => by_cases h : op.val < k <;> simp [Con, Raw.con, Raw.parse, Ty.val, bitAt, h]
  | dig => by_cases h : op.val < d <;> simp [Con, Raw.con, Raw.parse, Ty.val, bitAt, h]
  | _ => rfl

section
variable (F : Fits T k d) (X : Sys T K (Fin k) (Fin d) YI NI PI CT Pa Wt)
  (Open : (Fin d → Bool) → Fin T → Raw T → Pa → Prop)

/-- Viol on five fields, where the root is opened to the fields that form gives -/
def violWith (form : Raw T → Raw T) (s : Fin k → Bool) (dg h : Fin d → Bool) (g : Fin T) (r : Raw T) (p0 : Pa)
    (c : I3 → CT) (pa : I3 → Pa) : Prop :=
  Open dg g (form r) p0 ∧ (∀ i, X.OpenC h (r.p g i) (c i) (pa i)) ∧ r.con s dg (fun i => X.Dec s (c i)) = false
/-- the model opens a root to the canonical form of an entry -/
def OpensCanon : Prop := ∀ dg g e p, X.OpenW dg g e p ↔ Open dg g (e.canon F) p

variable {F X Open}
/-- with openings to canonical forms, a claim on five fields is violating exactly when the model's claim is -/
theorem viol_canon (H : OpensCanon F X Open) (s : Fin k → Bool) (dg h : Fin d → Bool) (g : Fin T) (r : Raw T) (p0 : Pa)
    (c : I3 → CT) (pa : I3 → Pa) :
    violWith X Open (fun r => (r.parse k d).canon F) s dg h g r p0 c pa ↔ X.Viol s dg h ⟨g, r.parse k d, p0, c, pa⟩ := by
  have hp : ∀ i, (r.parse k d).p g i = r.p g i := fun i => by cases i <;> rfl
  simp only [violWith, Sys.Viol, H dg g, con_parse, hp]
/-- a root that binds five fields at g binds the model's entry -/
theorem bind_canon (H : OpensCanon F X Open) {dg : Fin d → Bool} {g : Fin T}
    (b : ∀ r r' p p', Open dg g r p → Open dg g r' p' → r = r') : X.BindW dg g := fun e e' p p' o o' => by
  rw [← parse_canon F e, b _ _ p p' ((H ..).1 o) ((H ..).1 o'), parse_canon]
/-- Opening to the fields as given is not a property of the model's claim: under a root that binds a gate entry with
operand 1, a violating claim stops being violating when the operand is set to 0, and the model's entry is the same. -/
theorem raw_opening_differs (F : Fits T k d) {s : Fin k → Bool} {dg h : Fin d → Bool} {g : Fin T} {r : Raw T} {p0 : Pa}
    {c : I3 → CT} {pa : I3 → Pa} (hk : r.kind = .gate) (ho : r.op.val = 1)
    (b : ∀ r r' p p', Open dg g r p → Open dg g r' p' → r = r') (hv : violWith X Open id s dg h g r p0 c pa) :
    ((r.parse k d).canon F).parse k d = r.parse k d ∧
      ¬ violWith X Open id s dg h g ((r.parse k d).canon F) p0 c pa := by
  refine ⟨parse_canon .., fun hw => ?_⟩
  have e := congrArg (fun x : Raw T => x.op.val) (b _ _ _ _ hv.1 hw.1)
  obtain ⟨t, o, u, v, op⟩ := r
  cases hk
  simp only [id] at e ho
  rw [ho] at e
  exact absurd e (by simp [Raw.parse, Entry.canon])
end

namespace WiredExample
theorem fits : Fits 128 1 1 := ⟨by decide, by decide, by decide⟩
/-- the toy's hash, on five fields -/
def openRaw (dg : U → Bool) (g : Fin 128) (r : Raw 128) (p : Unit) : Prop := ∃ e, r = e.canon fits ∧ X.OpenW dg g e p
/-- the toy, which meets WF, opens to canonical forms, and its table's root binds five fields at 0 -/
theorem opens_canon : OpensCanon fits X openRaw ∧
    ∀ r r' p p', openRaw X.dgs 0 r p → openRaw X.dgs 0 r' p' → r = r' := by
  refine ⟨fun dg g e p => ⟨fun o => ⟨e, rfl, o⟩, fun ⟨e', h, o⟩ => ?_⟩, ?_⟩
  · rw [← parse_canon fits e, h, parse_canon]; exact o
  · rintro _ _ p p' ⟨e, rfl, o⟩ ⟨e', rfl, o'⟩
    rw [(binds_zero fun _ => true).1 e e' p p' o o']
def oddGate : Raw 128 := ⟨.gate, false, 1, 1, 1⟩
/-- the premises of raw_opening_differs hold for a root that opens to oddGate alone -/
theorem odd_gate_violates :
    violWith X (fun _ _ r _ => r = oddGate) id sk X.dgs X.dgs 2 oddGate () (fun _ => false) (fun _ => ()) ∧
    ¬ violWith X (fun _ _ r _ => r = oddGate) id sk X.dgs X.dgs 2 ((oddGate.parse 1 1).canon fits) ()
      (fun _ => false) (fun _ => ()) := by
  have hv : violWith X (fun _ _ r _ => r = oddGate) id sk X.dgs X.dgs 2 oddGate () (fun _ => false) (fun _ => ()) :=
    ⟨rfl, fun i h => by cases i <;> exact absurd h (by decide), rfl⟩
  exact ⟨hv, (raw_opening_differs fits rfl rfl (fun _ _ _ _ a b => a.trans b.symm) hv).2⟩
end WiredExample

#print axioms parse_canon
#print axioms con_parse
#print axioms viol_canon
#print axioms bind_canon
#print axioms raw_opening_differs
#print axioms WiredExample.opens_canon
#print axioms WiredExample.odd_gate_violates
end ViolationRecursion.SelfIncriminating
