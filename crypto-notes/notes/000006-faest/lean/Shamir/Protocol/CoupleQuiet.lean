import Shamir.Protocol.CoupleBasic
import Shamir.Protocol.CoupleShape
import Shamir.Protocol.CoupleSum
import Shamir.Protocol.Basic
import Shamir.Protocol.Paths
import Rep3.Protocol.Check
import Rep3.Protocol.ValueListing
/-! With the offsets theta, the honest messages in products, reshares and tosses are the same in both runs. -/
namespace Faest.Shamir.Cpl.Qt
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat} (inputs : Party → Nat)

theorem at_name {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (h : p ∈ ps) : ps[(ps.map (·.name)).idxOf p.name]? = some p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases e : q.name = p.name
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact absurd (e ▸ List.mem_map_of_mem h) nd.1
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl e
      · simp [List.idxOf_cons, beq_false_of_ne e, ih nd.2 h]

variable {G : Committee n} {F E : Full G} {θ : Offsets n} {r : Nat} {i : Fin n}

theorem get_lift (tw : TwinAt F E θ r i) {h : Item → K} {a} (hh : ∀ w, Defined inputs a w → θ.hid E.path r (.wire w) = h (.wire w))
    {l : Lin} (av : l.Available inputs a) : (lift E h r i).get l = (F.me r i).get l := by
  funext k
  simp only [Me.get, lift, Full.me, Full.source, tw.pub]
  congr 1
  exact av.2 _ _ (fun w d => by simp only [tw.share, hh w d]) fun _ _ => rfl

end Qt
open Qt Rep3 Rep3.Three

theorem quietStep : QuietStep := by
  intro n G F E C P D hw x c g _ hid sh r
  induction r using Nat.strongRecOn with | _ r ih => ?_
  have tw := twinStep n G F E _ C P D g sh r ih
  have wf := g.wellFormed
  have sp := shapeStep n G E C P D g
  unfold Quiet
  generalize ec : (E.op r).core = op
  have same (h : ∀ o, E.op r ≠ .spread o) : E.op r = op := by
    rw [← ec]; revert h; cases E.op r <;> simp [Op.core]
  cases op with
  | layer ps king via u =>
    intro i hi p hp
    by_cases hs : ∃ o, E.op r = .spread o
    · obtain ⟨o, e⟩ := hs
      have := (Tw.after_spread g e).1
      rw [e] at ec; cases ec; cases this
    have eo := same fun o e => hs ⟨o, e⟩
    have hp' : p ∈ (E.op r).products := by rw [eo]; exact hp
    obtain ⟨a, ps', b, br, rfl, -, e'⟩ := g.layer_place hp'
    obtain rfl : ps' = ps := by rw [eo] at e'; cases e'; rfl
    generalize hr : Paths.pos C.settings P.inputs a = r at *
    have wires := fun w => hid.wire a _ r w br (Nat.le_of_eq hr)
    have t := tw i hi
    have al := wf.allowed a _ b br p hp
    have nd : (ps'.map (·.name)).Nodup := g.layer_nodup' br
    have co : core (lift E (ofWires hw) r i) p = core (F.me r i) p := by
      have e (l) (m : l ∈ p.operands) := get_lift P.inputs t (h := ofWires hw) wires (al.1 l m)
      simp only [Product.operands, List.forall_mem_cons] at e
      unfold core Me.operand
      rw [e.1, e.2.1, e.2.2.1]
    have wF : ∀ (R : Full G), (R.me r i).word (E.op r) p = core (R.me r i) p +
        if p.masked then sum ((R.state r i).share (.wire (.mask p.name))) + (R.source r i).zero p.field ((ps'.map (·.name)).idxOf p.name)
        else (R.me r i).additiveShare (E.op r) p.field (((ordinary ps').map (·.name)).idxOf p.name) := fun _ => by rw [eo]; rfl
    rw [wF, wF]
    cases m : p.masked with
    | true =>
      have z := sh.zero r i _ p hi (by rw [eo]; exact at_name nd hp) m
      have e : (F.state r i).share (.wire (.mask p.name)) = fun k => (E.state r i).share (.wire (.mask p.name)) k +
          (G.scheme.one E.H).scale (hw (.mask p.name)) i k := funext fun k => by rw [t.share, wires (.mask p.name) ⟨_, al.2 m⟩]
      simp only [theta, eo, Op.products, at_name nd hp, Option.elim, m, ite_true, diff, co, spread] at z
      simp only [ite_true, z, e, sum_add]
      grind
    | false =>
      have nd' : ((ordinary ps').map (·.name)).Nodup := (List.filter_sublist.map _).nodup nd
      have hp' : p ∈ ordinary ps' := List.mem_filter.2 ⟨hp, by simp [m]⟩
      have z := sh.additive r i (((ordinary ps').map (·.name)).idxOf p.name) (.wire (.result p.name), p.field) hi
        (by rw [eo]; simp only [Op.draws, results, List.getElem?_map, at_name nd' hp', Option.map_some])
      rw [z]
      simp only [theta, eo, at_name nd' hp', Option.elim, diff, co]
      grind
  | gamma q s =>
    by_cases hs : ∃ o, E.op r = .spread o
    · obtain ⟨o, e⟩ := hs
      have := (Tw.after_spread g e).1
      rw [e] at ec; cases ec; cases this
    obtain ⟨b, l, u, lt, e, m⟩ := sp.gamma r q s (same fun o e => hs ⟨o, e⟩)
    exact fun j hj => hid.drawn b l u _ _ e (m j hj) lt
  | toss q p s b =>
    intro k hk
    obtain ⟨t, l, id, lt, e, m⟩ := sp.toss r q p s b ec k hk
    exact hid.taken t l _ id r e m lt
  | reshare q p ps s =>
    by_cases hs : ∃ o, E.op r = .spread o
    · obtain ⟨o, e⟩ := hs
      have := (Tw.after_spread g e).1
      rw [e] at ec; cases ec; cases this
    have eo := same fun o e => hs ⟨o, e⟩
    obtain ⟨hs, ⟨a, ⟨b, br⟩, le, pv, rfl⟩, tk, tp⟩ := sp.reshare r q p ps s eo
    intro i hi slot hm
    have t := tw i hi
    have wires := fun w => hid.wire a _ r w br le
    obtain ⟨t₀, l, id, lt, e, m⟩ := tk slot hm
    have pl := hid.plus t₀ l q s slot id r i e m lt
    have co : inn (lift E (withParts E hw) r i) q p (unchecked a) s slot = inn (F.me r i) q p (unchecked a) s slot := by
      refine sum_congr fun k => ?_
      rw [show (F.me r i).tosses = (lift E (withParts E hw) r i).tosses from t.tosses]
      refine inner_sum_congr pv _ hs hm (fun u => ?_) fun ef l hl => ?_
      · simp only [Me.memory, Memory.load]
        cases e : (unchecked a)[u]? with
        | none => simp only [Option.elim, and_self]
        | some p =>
          have f := (Val.fine (after := .check :: b) (by rw [← br]; exact wf) (Val.unchecked_sub (List.mem_of_getElem? e))).1
          have e (l) (m : l ∈ p.operands) := get_lift P.inputs t (h := withParts E hw) wires (f l m)
          simp only [Product.operands, List.forall_mem_cons] at e
          simp only [Option.elim, e.1, e.2.1, and_self]
      · obtain ⟨t₁, l₁, id₁, lt₁, e₁, m₁⟩ := tp ef l hl
        show _ = (F.state _ i).share _ k
        rw [t.share, hid.taken t₁ l₁ _ id₁ r e₁ m₁ lt₁]; rfl
    have wF : ∀ (R : Full G), (R.me r i).reshareWord q p (unchecked a) s slot =
        inn (R.me r i) q p (unchecked a) s slot + (R.state r i).plus (.reshared q s slot) := fun _ => rfl
    rw [wF, wF, t.plus, pl]
    simp only [rediff, someStep_eq (Q := IsReshare E.path q s) ⟨_, _, eo⟩ (sp.reshareUnique q s), Option.elim, rediffAt, eo, hm, ite_true, co]
    grind
  | _ => trivial

end Faest.Shamir.Cpl
