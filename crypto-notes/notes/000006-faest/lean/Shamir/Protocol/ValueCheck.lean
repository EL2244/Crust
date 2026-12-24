import Shamir.Protocol.ValueAgree
import Rep3.Protocol.Value
/-! The values of a check in step V5. -/
namespace Faest.Shamir.Val
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Secret CheckStep CheckFacts)
open List (finRange range)
open Paths Full
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat} {sent : Sent n}
local notation "at'" => pos C.settings P.inputs

variable {a b : List Instr}

theorem unwritten (g : F.Good C P D) (h : F.branch C = a ++ .check :: b) {it} (role : it.isRole = true) (t : it.tag = some a.length)
    (ns : ∀ m, m < last C.settings a → it ∉ needs a.length (C.settings.plan a) m) (r j) : (F.state r j).share it = fun _ => 0 := by
  refine (g.untaken role (fun s id _ w => ?_) j).1
  obtain ⟨a', b', m, h', l, -, -, u, -⟩ := g.takes_place w
  obtain ⟨rfl, -⟩ := split_unique (h.symm.trans h') (Option.some.inj (t.symm.trans (needs_role u).2))
  exact ns m l u

/-- Step r is one of the rounds of step V5 in the check after a. -/
def AtVerify (C : Choice n) (P : Program) (a : List Instr) (r : Nat) : Prop :=
  start C.settings P.inputs a (last C.settings a) < r ∧ r ≤ verifyAt C.settings P.inputs a

theorem atVerify (C : Choice n) (P : Program) (a) : AtVerify C P a (verifyAt C.settings P.inputs a) := ⟨by unfold verifyAt; omega, Nat.le_refl _⟩

theorem AtVerify.main {r m} (hr : AtVerify C P a r) (l : m < last C.settings a) : mainAt C.settings P.inputs a m < start C.settings P.inputs a (last C.settings a) ∧
    takeAt C.settings P.inputs a m < mainAt C.settings P.inputs a m ∧ start C.settings P.inputs a (last C.settings a) < r :=
  ⟨main_lt_start _ _ _ l, take_lt_main .., hr.1⟩

theorem AtVerify.pos {r} (hr : AtVerify C P a r) : at' a + 4 ≤ r := by
  have := hr.main (m := 0) (by unfold last; omega)
  rw [take_zero] at this; omega

section
variable (g : F.Good C P D) (h : F.branch C = a ++ .check :: b) {r : Nat} (hr : AtVerify C P a r)
  {i : Fin n} (x : F.reach sent r i)
include g h hr x

theorem all_reach {j} (hj : F.Honest j) : F.reach sent (start C.settings P.inputs a (last C.settings a)) j :=
  Order.barrier (g.checkAt h).compare (Order.mono hr.1 x) hj

theorem agreed_verify (nc : ¬ F.Coll sent) : F.Agreed r := by
  have e : F.op _ = _ := (g.checkAt h).compare
  refine Agreed.keep (agreed_compare g e (Order.mono hr.1 x) nc) (Nat.le_of_lt hr.1) fun u l l' => ?_
  by_cases z : u = start C.settings P.inputs a (last C.settings a)
  · rw [z, e]; rfl
  · have y := hr.2
    unfold verifyAt at y
    cases w : C.settings.parts a (last C.settings a) <;> simp only [w, two, ite_true, Bool.false_eq_true, ite_false] at y
    · omega
    · rw [show u = start C.settings P.inputs a (last C.settings a) + 1 by omega, show F.op _ = _ from (g.checkAt h).spreadVerify w]; rfl

omit x in
theorem tosses_eq {s} (l : s ≤ (C.settings.plan a).folds.length + 1) {j} (hj : F.Honest j) :
    (F.state r j).tosses a.length s = ((G.values j (.toss a.length (C.settings.plan a) s (C.settings.parts a (2 * s)))
      (F.inbox (mainAt C.settings P.inputs a (2 * s)) j)).getD · 0) := by
  have e : F.op _ = _ := (g.checkAt h).toss s l
  have := hr.main (m := 2 * s) (by unfold last; omega)
  rw [g.tosses_stable e (by omega), state_succ hj, e]
  simp only [Me.update, and_self, ite_true]; rfl

theorem tosses_agree {j} (hj : F.Honest j) : (F.state r j).tosses a.length = (F.state r i).tosses a.length := by
  have hi : F.Honest i := Order.honest x
  funext s
  by_cases l : s ≤ (C.settings.plan a).folds.length + 1
  · have e : F.op _ = _ := (g.checkAt h).toss s l
    have := hr.main (m := 2 * s) (by unfold last; omega)
    have ok {k} (hk : F.Honest k) : F.passes (mainAt C.settings P.inputs a (2 * s)) k = true :=
      (Order.mono (s := mainAt C.settings P.inputs a (2 * s) + 1) (by omega) (all_reach g h hr x hk)).2.2.1
    rw [tosses_eq g h hr l hj, tosses_eq g h hr l hi, ← e, g.sameValues _ j i hj hi (by rw [e]; nofun) (by rw [e]; nofun) (ok hj) (ok hi)]
  · have no (t p c) (_ : t < r) : F.op t ≠ .toss a.length p s c := fun e => by
      obtain ⟨a', b', h', -, q, rfl, l', -⟩ := g.place e
      obtain ⟨rfl, -⟩ := split_unique (h.symm.trans h') q
      exact l l'
    rw [F.tosses_zero no, F.tosses_zero no]

theorem not_stops : (C.settings.plan a).stops ((F.state r i).tosses a.length 0) = false := by
  have e : F.op _ = _ := (g.checkAt h).toss 0 (by omega)
  have := hr.main (m := 2 * 0) (by unfold last; omega)
  have ok := accepts_of_passes (Order.mono (s := mainAt C.settings P.inputs a (2 * 0) + 1) (by omega) x).2.2.1
  simp only [Me.accepts, e, Bool.and_eq_true, Bool.not_eq_true'] at ok
  rw [tosses_eq g h hr (by omega) (Order.honest x)]
  exact ok.2

theorem verify_wires (nu : ¬ F.Uncert sent) (w) (d : Defined P.inputs a w) : F.Consistent (F.sharing r (.wire w)) :=
  wires_consistent g h (by have := hr.pos; omega) (fun _ => ⟨_, .inl ⟨rfl, by unfold last; omega, .inl rfl, rfl⟩, hr.pos⟩) x nu w d

theorem result_consistent (nc : ¬ F.Coll sent) (nu : ¬ F.Uncert sent) {p} (m : p ∈ products a) :
    F.Consistent (F.sharing r (.wire (.result p.name))) := by
  cases k : p.masked
  · exact verify_wires g h hr x nu _ ⟨p, m, rfl, k⟩
  · have f := Three.Val.fine (h ▸ g.wellFormed) m
    refine ((verify_wires g h hr x nu (.mask p.name) ⟨_, f.2 k⟩).add (g.consistent_unit ((F.state r i).pub p.name))).congr fun j hj => ?_
    funext q
    rw [masked_result g h m k (by have := hr.pos; omega), agreed_verify g h hr x nc j i hj (Order.honest x)]

theorem cells_consistent (nc : ¬ F.Coll sent) (nu : ¬ F.Uncert sent) (c) : F.Consistent (F.cells r a.length (unchecked a) c) := by
  have ag := agreed_verify g h hr x nc
  have op {p l} (m : p ∈ unchecked a) (ml : l ∈ p.operands) : F.Consistent fun j k => p.field.proj (gets F r l j k) :=
    (consistent_gets g ag ((Three.Val.fine (h ▸ g.wellFormed) (Three.Val.unchecked_sub m)).1 l ml) (verify_wires g h hr x nu)).map
      (additive_proj _)
  unfold cells
  cases c with
  | x t =>
    simp only [Me.memory, Memory.load]
    cases z : (unchecked a)[t]? with
    | none => exact .zero
    | some p => exact op (List.mem_of_getElem? z) (by simp [Product.operands])
  | y t =>
    simp only [Me.memory, Memory.load]
    cases z : (unchecked a)[t]? with
    | none => exact .zero
    | some p => exact op (List.mem_of_getElem? z) (by simp [Product.operands])
  | z t =>
    simp only [Me.memory, Memory.load]
    cases z : (unchecked a)[t]? with
    | none => exact .zero
    | some p =>
      simp only [Option.elim, get_val]
      exact (result_consistent g h hr x nc nu (Three.Val.unchecked_sub (List.mem_of_getElem? z))).add
        (op (List.mem_of_getElem? z) (by simp [Product.operands]))
  | part l =>
    by_cases y : l < 2 * (C.settings.plan a).length
    · have lm : 2 * (C.settings.plan a).folds.length + 1 < last C.settings a := by unfold last; omega
      have tk := g.takes_at h lm (mem_needs.2 (.inr (.inr ⟨l, rfl, y, rfl⟩)))
      have := hr.main lm
      exact (taken_consistent g tk (by omega) x nu).congr fun j _ => g.taken_stable tk (by omega) nofun j
    · refine Consistent.zero.congr fun j _ => unwritten g h (it := .part a.length l) rfl rfl (fun m _ u => ?_) r j
      have := mem_needs.1 u
      simp at this; omega
  | reshared s slot =>
    by_cases y : s ≤ (C.settings.plan a).folds.length ∧ slot ∈ (C.settings.plan a).slots s
    · have e : F.op _ = _ := (g.checkAt h).reshare s y.1
      have lm : 2 * s + 1 < last C.settings a := by unfold last; omega
      have tk := g.takes_at h lm (mem_needs.2 (.inr (.inl ⟨s, slot, rfl, y.2, rfl⟩)))
      have o := hr.main lm
      have od := main_odd C.settings P.inputs a (m := 2 * s + 1) (by omega)
      rw [od] at e o
      have c := taken_consistent g tk (by omega) x nu
      have hi := Order.honest x
      refine (c.add (g.consistent_unit ((F.inbox (takeAt C.settings P.inputs a (2 * s + 1) + 1) i).total .big
        (.sum (((C.settings.plan a).slots s).idxOf slot))))).congr fun j hj => ?_
      have w := (published_eq g _ j i hj hi (published_compare (g.checkAt h).compare (Order.mono hr.1 x) nc hj)).2 _ _ _ _ _ o.1 e _
        (List.idxOf_lt_length_iff.2 y.2)
      show (F.state r j).share _ = _
      rw [g.reshared_stable tk (by omega), state_succ hj, e, ← w]
      simp only [Me.update, y.2, and_self, ite_true, Me.drawn, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim, me_i]
      rfl
    · refine Consistent.zero.congr fun j _ => unwritten g h (it := .reshared a.length s slot) rfl rfl (fun m l u => ?_) r j
      have := mem_needs.1 u
      unfold last at l
      simp at this; exact y ⟨by omega, this.2⟩

theorem memory_load (nc : ¬ F.Coll sent) (t) :
    F.memory r a.length (unchecked a) (.x t) = Memory.load (unchecked a) (· (clear F r i)) (.x t) ∧
    F.memory r a.length (unchecked a) (.y t) = Memory.load (unchecked a) (· (clear F r i)) (.y t) ∧
    F.memory r a.length (unchecked a) (.z t) = Memory.load (unchecked a) (· (clear F r i)) (.z t) := by
  have ag := agreed_verify g h hr x nc
  unfold memory cells
  simp only [Me.memory, Memory.load]
  cases z : (unchecked a)[t]? with
  | none => exact ⟨worth_zero, worth_zero, worth_zero⟩
  | some p =>
    have op {l} (ml : l ∈ p.operands) : F.worth (fun j k => p.field.proj (gets F r l j k)) = p.field.proj (l (clear F r i)) := by
      rw [worth_map (additive_proj _), worth_gets g ag (Order.honest x)
        ((Three.Val.fine (h ▸ g.wellFormed) (Three.Val.unchecked_sub (List.mem_of_getElem? z))).1 l ml).1]
    refine ⟨op (by simp [Product.operands]), op (by simp [Product.operands]), ?_⟩
    simp only [Option.elim, get_val]
    exact (worth_add _ _).trans (congrArg _ (op (by simp [Product.operands])))

theorem in_fields (nc : ¬ F.Coll sent) (T) :
    Three.InFields (unchecked a) fun t => F.errors r a.length (C.settings.plan a) (unchecked a) T (.z t) := fun t => by
  obtain ⟨e1, e2, e3⟩ := memory_load g h hr x nc t
  simp only [errors, e1, e2, e3, Memory.load]
  cases z : (unchecked a)[t]? with
  | none => simp
  | some p =>
    have m : p ∈ products (F.branch C) := by
      rw [h, Three.Val.products_append]; exact List.mem_append_left _ (Three.Val.unchecked_sub (List.mem_of_getElem? z))
    have := g.worth_mem p.field (x := F.sharing r (.wire (.result p.name))) fun j _ => g.result_field m r j
    simp only [Option.elim, Subfield.proj_add, Subfield.proj_proj, Subfield.proj_mul, clear, this]

theorem secret_verify (hc : CheckStep) (nc : ¬ F.Coll sent) (nu : ¬ F.Uncert sent) {c}
    (e : F.op r = .verify a.length (C.settings.plan a) (unchecked a) c ∨ F.op r = .spread (.verify a.length (C.settings.plan a) (unchecked a) c)) (k) :
    F.Consistent (F.secret r i k) ∧ F.worth (F.secret r i k) =
      Three.Val.entry (C.settings.plan a) ((F.state r i).tosses a.length) k (F.memory r a.length (unchecked a)) := by
  have cf := hc _ _ (g.plan h)
  have sec (j) (hj : F.Honest j) : F.secret r i k j = fun q =>
      Three.Val.entry (C.settings.plan a) ((F.state r i).tosses a.length) k ((F.me r j).memory a.length (unchecked a) q) := by
    rw [← tosses_agree g h hr x hj]
    rcases e with e | e <;>
    · simp only [secret, e, Me.secrets, Three.Val.entry, List.getD_eq_getElem?_getD, List.getElem?_map, me_toLocal]
      cases ((C.settings.plan a).revealed ((F.state r j).tosses a.length))[k]? <;> rfl
  exact ⟨(consistent_secret (Three.Val.entry_additive cf _ k) (cells_consistent g h hr x nc nu)).congr sec,
    by rw [g.worth_congr sec, worth_secret (Three.Val.entry_additive cf _ k)]⟩

omit x in
theorem defect_zero (hc : CheckStep) (nc : ¬ F.Coll sent) (nu : ¬ F.Uncert sent) {c}
    (e : F.op r = .verify a.length (C.settings.plan a) (unchecked a) c) (x : F.reach sent (r + 1) i) :
    (C.settings.plan a).defect ((F.state r i).tosses a.length) (F.memory r a.length (unchecked a)) = 0 := by
  have cf := hc _ _ (g.plan h)
  have ok := x.2.2.1
  refine (Three.Val.defect_iff cf (v := ((G.values i (F.op r) (F.inbox r i)).getD · 0)) fun l y => ?_).1 ?_
  · cases c
    · have nf : F.forces r i = false := forces_of_not_opening (by rw [e]; rfl) i
      have s := secret_verify g h hr x.1 hc nc nu (.inl e)
      rw [g.values_secret (by rw [e]; rfl) (by rw [e]; rfl) nf (fun k => (s k).1) ok (by rw [e]; exact y), (s l).2]
    · obtain ⟨t, rfl, e'⟩ := g.before_parts (r := r) (by rw [e]; rfl)
      rw [e] at e'
      obtain ⟨a', b', h', q, -, -, l1, l2, -⟩ := g.verify_place (r := t) (by rw [e']; rfl)
      obtain ⟨rfl, -⟩ := split_unique (h.symm.trans h') q
      have s := secret_verify g h ⟨l1, l2⟩ x.1.1 hc nc nu (.inr e')
      have first (j) (hj : F.H j = true) : F.passes t j = true := by
        by_cases z : j = i
        · exact z ▸ x.1.2.2.1
        · have := x.2.2.2 j (by
            have := g.laws.planes
            have : 0 < G.scheme.batch := Nat.mul_pos this (Nat.succ_pos _)
            have : 0 < G.groups i (F.op (t + 1)) := by
              simp only [e, Committee.groups, Committee.shows, Committee.width, Op.parts, true_or, ite_true]
              exact Nat.div_pos (by omega) this
            have m := (G.plane_mem (op := F.op (t + 1)) (by rw [e]; rfl) j i 0 ⟨0, g.laws.planes⟩).2 this
            simp only [Committee.link, decide_eq_true_eq, ne_eq, z, not_false_eq_true, true_and, Bool.not_eq_true', List.isEmpty_eq_false_iff]
            exact List.ne_nil_of_mem m)
          rw [show F.corrupt j = false from Full.H_honest hj] at this
          exact (this : F.reach sent (t + 1) j).2.2.1
      have nf : F.forces t i = false := forces_of_not_opening (by rw [e']; rfl) i
      rw [g.values_parts e' e rfl (fun k => (s k).1) first ok y, shown_unforced nf, (s l).2]
      have st := state_spread e'
      have : F.memory (t + 1) a.length (unchecked a) = F.memory t a.length (unchecked a) := by
        funext c
        refine congrArg F.worth (funext fun j => funext fun k => ?_)
        simp only [cells, me, st j]; rfl
      rw [this, st i]
  · replace ok := accepts_of_passes ok
    simp only [Me.accepts, e, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [e]; exact ok.2

end
end Faest.Shamir.Val
