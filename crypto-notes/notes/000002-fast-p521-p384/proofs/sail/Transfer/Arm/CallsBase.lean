import Transfer.Arm.LinkSmall
import Transfer.SmallArm
import Transfer.Way.Static
/-! # What the calls of all entries share -/
noncomputable section
namespace SailArm.Code.Small
open NistP Isa Isa.Core Isa.Link NistP.Small NistP.Small.A64 Compose Compose.Arm
set_option maxRecDepth 100000

/-! ## Statements (trusted) -/

/-- A link of the object, its address, and the words that the core makes of the addresses to which the routines return; none of these words is the address of another instruction. -/
structure Seat where
  (c : Choice) (base : W) (ws : ℕ → W)
  placed : Placed machine (object.link c) base
  inj : Inj machine (plan.placed (places (object.link c) base) ws)
abbrev Seat.sym (Y : Seat) : Sym → W := plan.placed (places (object.link Y.c) Y.base) Y.ws
/-- Sail in the mode m, on a core that signs return addresses or not -/
abbrev sail (Y : Seat) (sve : Bool) (m : ℕ) : Cpu := Signed Arm.plan machine (object.link Y.c) Y.base Y.ws (features sve m)

/-! ## Proofs -/

theorem within (h : Arm.Allowed sve m i) : ∀ x, machine.code[i]? = some x → ∀ f ∈ Small.allowed x, f ∈ features sve m := fun x hx => by
  obtain ⟨y, hy, a⟩ := h; cases hx.symm.trans hy
  simp only [Compose.Arm.allowed, Bool.and_eq_true, Bool.or_eq_true] at a; exact allowed_in a.1 a.2
theorem out {c base} (r : Placed machine (object.link c) base) (h : Away (object.link c) base a) : Out machine (places (object.link c) base) a := fun i hi e => by
  have := (checked.room r hi).1; have := (checked.short c).1.1; have := h.2
  rw [e, show places (object.link c) base (.code i) = base + BitVec.ofNat 64 (object.labels.getD i 0) from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this; omega
theorem last : plan.special (plan.leave + 1) = false ∧ (machine.code[plan.leave + 1]?.map Small.allowed) = some [] := by decide +kernel
theorem Seat.follows (Y : Seat) (sve) : Arm.Follows Arm.plan (sail Y sve) Y.sym (view sve) := ⟨Y.inj, envOf_loaded (Inj.of Y.inj (view_sub sve).2.1), fun h β x s c o l a b may Q hq G =>
  signed checked Y.placed fixed_apart (fun i k => Or.elim k (fun k => ordinary k.2 (within k.1)) fun (k : i = plan.leave + 1) => ordinary (k ▸ last.1) fun x hx f hf => by
    subst k; have := (congrArg (Option.map Small.allowed) hx).symm.trans last.2
    cases (Option.some.inj this : Small.allowed x = []) ▸ hf) (link_signed static (Code.inj (checked.linked Y.placed)) Y.inj h β x s c o l a b may Q hq G)⟩

theorem Seat.base' (Y : Seat) : Arm.Follows Arm.plan (sail Y false) Y.sym NistP.Small.A64.base := view_base ▸ Y.follows false
theorem Seat.machine' (Y : Seat) : Arm.Follows Arm.plan (sail Y true) Y.sym machine := by have := Y.follows true; rwa [view_machine] at this

/-- On a core that does not sign, whatever holds of a call that returns with the instructions of the mode m holds on Sail. -/
theorem carried_plain {c base} (r : Placed machine (object.link c) base) (sve) {m : A64.Mode} {g : Small.Call} (e : g.entry ∈ plan.entries) (h : ∀ env, Loaded env (view sve) → Offered env (view sve) g m) :
    CarriedAs false (Unsigned (object.link c) base (features sve m.1)) (places (object.link c) base) (view sve) (aapcs m.2) g :=
  have L := inj (checked.linked r)
  have l := envOf_loaded (Inj.of L (view_sub sve).2.1)
  carried_as (env := envOf (view sve) (places (object.link c) base)) l fun β x s k o y a b may Q hq G B =>
    link_plain (Away := Away (object.link c) base) (E := fun s may Q => s.rip = places (object.link c) base (.code g.entry) → Unsigned (object.link c) base (features sve m.1) s may Q) L (fun _ => out r)
      (fun s may Q G _ => (unsigned checked r fixed_apart e).mono (fun _ _ _ k => unsigned_within (within k)) s may Q G) (h _ l) β x s k o y a b may Q hq G B ((opened o).1 ▸ a.1) B

end SailArm.Code.Small
