import MoulinMajority.Sealed.Adaptive.Witness.Kept
import MoulinMajority.Sealed.Adaptive.Same.Proof.Maps
import MoulinMajority.Sealed.Witness.Late
/-! # The network follows a run of the static layer -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev Old (G : Setup) : MoulinMajority.Setup := G.static ∅
/-- The table on the static side. -/
def down (o : Tables G) : MoulinMajority.Sealed.Seen.Tables (Old G) := fun z => downOracle z (o (upOracle z))
variable {F : MoulinMajority.Sealed.Form (Old G) V} {o : Tables G} {z : Both D} {c c' : Config (MoulinMajority.Sealed.layered F)} {i : Party G} {run : ℕ}
  {t : Task G} {E : Finset (Party G)} {r : Request (types G V)} {w₀ : Config (layered D)}
/-- Stores, approvals and the processes 0 are those of the static run. -/
def Rel (z : Both D) (c : Config (MoulinMajority.Sealed.layered F)) : Prop := ∀ i, (z.held i).1 = upStore (c.state i).1 ∧
  (z.held i).2.armed = (c.state i).2.armed.map upRequest ∧ (z.held i).2.procs 0 = ((c.state i).2.procs 0).map (·.up)
/-- An approval, or an order for process 0. -/
def Zero : Command (types G V) ⊕ Order G V → Prop | .inl x => ∃ r, x = .sign r | .inr (.start p ..) | .inr (.give p _) => p = 0 | _ => False
theorem step_local {s s' : Store G × Desk G V} {x} (hx : Zero x) (h₁ : s.1 = s'.1) (h₂ : s.2.armed = s'.2.armed) (h₃ : s.2.procs 0 = s'.2.procs 0) :
    (stepAt D o s i x).1 = (stepAt D o s' i x).1 ∧ (stepAt D o s i x).2.armed = (stepAt D o s' i x).2.armed ∧
      (stepAt D o s i x).2.procs 0 = (stepAt D o s' i x).2.procs 0 ∧ ∀ p ≠ 0, (stepAt D o s i x).2.procs p = s.2.procs p := by
  rcases x with x | ⟨p, t, u⟩ | _ | ⟨p, x⟩
  · obtain ⟨r, rfl⟩ := hx
    exact ⟨rfl, congrArg (r :: ·) h₂, h₃, fun _ _ => rfl⟩
  · obtain rfl : p = 0 := hx
    simp only [stepAt, eval_via, Desk.step, h₁, h₃]; split_ifs
    · simp only [eval_map, update_self]; exact ⟨trivial, h₂, trivial, fun _ v => update_of_ne v ..⟩
    · exact ⟨rfl, h₂, h₃, fun _ _ => rfl⟩
  · exact hx.elim
  · obtain rfl : p = 0 := hx
    simp only [stepAt, eval_via, Desk.step, h₁, h₂, h₃]
    cases e : s'.2.procs 0 with
    | none => exact ⟨rfl, h₂, h₃, fun _ _ => rfl⟩
    | some a =>
      simp only [eval_bind]
      cases eval _ (a.take i D s'.1.1 s'.2.armed x) with
      | none => exact ⟨rfl, h₂, h₃, fun _ _ => rfl⟩
      | some y => simp only [eval_pure, update_self]; exact ⟨trivial, trivial, trivial, fun _ v => update_of_ne v ..⟩
theorem step_rel (hm : Matches F D) (h : Rel z c) {x} (hx : Zero (upGiven x)) : let y := MoulinMajority.Sealed.Seen.stepAt (down o) c i x
    (stepAt D o (z.held i) i (upGiven x)).1 = upWord y.1 ∧ (stepAt D o (z.held i) i (upGiven x)).2.armed = y.2.armed.map upRequest ∧
      (stepAt D o (z.held i) i (upGiven x)).2.procs 0 = (y.2.procs 0).map (·.up) ∧ ∀ p ≠ 0, (stepAt D o (z.held i) i (upGiven x)).2.procs p = (z.held i).2.procs p := by
  intro y
  have e : stepAt D o (upStore (c.state i).1, (c.state i).2.up) i (upGiven x) = upStepped y :=
    (eval_played hm o i _ _ _ _ x).trans (congrArg upStepped (eval_via ..))
  have := step_local (D := D) (o := o) (i := i) (s' := (upStore (c.state i).1, (c.state i).2.up)) hx (h i).1 (h i).2.1 (h i).2.2
  rwa [e] at this
/-- One turn: no machine falls, the other processes rest, and a process 0 that moves on has left its number in the log. -/
structure Moved (z z' : Both D) : Prop where
  later : Later z z'
  taken : ∀ i, (z'.d i).isSome = (z.d i).isSome
  others : ∀ i, ∀ p ≠ 0, (z'.held i).2.procs p = (z.held i).2.procs p
  stays : ∀ i, ∀ a ∈ (z.held i).2.procs 0, ∃ a' ∈ (z'.held i).2.procs 0, Stays a a' ∧ (a'.depth ≠ a.depth → a'.depth ≠ 0 → ¬ (z.d i).isSome →
    ∃ run x y, .step i run (.inr (.give 0 x)) (y, some (a'.t, a'.rid, a.age)) [] ∈ z'.w.log.events)
theorem tells_sim (hm : Matches F D) (k : Kept t E r w₀ z) (h : Rel z c) (clean : ∀ i, ¬ c.log.Corrupt i) (x : Party G → _) (hz : ∀ i, Zero (upGiven (x i)))
    (hf : ∀ i, Fair t E r i (upGiven (x i))) (h' : ∀ i, (x i).isLeft → (c.state i).2.armed = [] ∧ ∀ t, ¬ c.log.Started i run t) {w}
    (e : MoulinMajority.Sealed.Seen.ran (down o) (each G.n fun i => MoulinMajority.Sealed.tell F i run (x i)) c = (w, c')) :
    ∃ z', runs o (each G.n fun i => tell D i run (upGiven (x i))) z = (fun i => (w i).up, z') ∧ Kept t E r w₀ z' ∧ Rel z' c' ∧ Moved z z' ∧
      ∀ i, ¬ (z.d i).isSome → ∃ y, .step i run (upGiven (x i)) y [] ∈ z'.w.log.events := by
  obtain ⟨c₁, e₁, -, -, st, -⟩ := MoulinMajority.Sealed.Seen.ran_tells (down o) id injective_id run x id c clean fun j u => (h' j u).2
  simp only [id, id_map] at e₁ st
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e₁.symm.trans e)
  obtain ⟨z', r', k', lt, tk, st', -⟩ := runs_tells (o := o) id injective_id run (fun i => upGiven (x i)) (I := Kept t E r w₀)
    (fun z j k => ⟨(k.fell j).1, k.after (hf j)⟩) z k fun j u t m => (k.asked j run t m).2 (by
      refine (h j).2.1.trans ?_; rw [(h' j (by cases e : x j <;> simp_all [upGiven])).1]; rfl)
  simp only [id] at r' st'
  have rel (i) := step_rel (o := o) (i := i) hm h (hz i)
  refine ⟨z', r'.trans (congrArg (·, z') (funext fun i => congrArg Prod.fst (rel i).1)), k', fun i => ?_, ⟨lt, tk, fun i p u => ?_, fun i a m => ?_⟩, fun i u => ⟨_, (st' i).2 u⟩⟩
  · rw [(st' i).1, st]; exact ⟨(h i).1, (rel i).2.1, (rel i).2.2.1⟩
  · rw [(st' i).1]; exact (rel i).2.2.2 p u
  · have ev := (st' i).2
    have hx := hz i
    rw [(st' i).1]
    generalize upGiven (x i) = y at ev hx ⊢
    rcases y with y | ⟨p, t, u⟩ | _ | ⟨p, y⟩
    · obtain ⟨r, rfl⟩ := hx
      exact ⟨a, m, .refl a, fun u => absurd rfl u⟩
    · obtain rfl : p = 0 := hx
      rcases start_cases (D := D) (o := o) (s := z.held i) (i := i) (p := 0) (t := t) u with e | ⟨n, -⟩
      · rw [e]; exact ⟨a, m, .refl a, fun u => absurd rfl u⟩
      · rw [n] at m; cases m
    · exact hx.elim
    · obtain rfl : p = 0 := hx
      rcases give_cases (D := D) (o := o) (s := z.held i) (i := i) (p := 0) y with e | ⟨a', w, b, ha, s, -, e⟩ <;> rw [e] at ev ⊢
      · exact ⟨a, m, .refl a, fun u => absurd rfl u⟩
      cases ha.symm.trans m
      refine ⟨{ b with age := if b.depth = 0 then 0 else a.age + 1 }, by simp, ⟨s.t, s.source, s.deep⟩, fun _ u v => ⟨run, y, w, ?_⟩⟩
      have := ev v
      rwa [if_neg (show b.depth ≠ 0 from u)] at this
theorem toAll_sim (hm : Matches F D) (k : Kept t E r w₀ z) (h : Rel z c) (clean : ∀ i, ¬ c.log.Corrupt i) (x : Party G → _) {w}
    (e : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.toAll F 0 x) c = (w, c')) :
    ∃ z', runs o (toAll D fun i => (x i).up) z = (fun i => (w i).up, z') ∧ Kept t E r w₀ z' ∧ Rel z' c' ∧ Moved z z' :=
  let ⟨z', a, b, c, d, _⟩ := tells_sim hm k h clean (fun i => .inr (.give 0 (x i))) (fun _ => rfl) (fun _ => trivial) nofun e; ⟨z', a, b, c, d⟩
variable {t₀ : MoulinMajority.Task (Old G)} {w : Party G → MoulinMajority.Sealed.Word (Old G)} {dec : Bytes → MoulinMajority.Sealed.Inner (Old G)}
/-- An inner message, up. -/
abbrev upInner (y : MoulinMajority.Sealed.Inner (Old G)) : Inner G := (y.1.up, y.2)
theorem sumFor_up (i : Party G) : sumFor (fun j => (w j).up) i = MoulinMajority.Sealed.sumFor (G := Old G) w i :=
  congrArg total (List.map_congr_left fun j _ => by dsimp only; cases w j <;> rfl)
theorem opened_up (th i) : runs o (opened D (fun b => upInner (dec b)) th (fun j => (w j).up) i) z =
    (upInner (MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.opened F dec th w i) c).1, z) := by
  unfold opened MoulinMajority.Sealed.opened
  rw [sumFor_up]; dsimp only
  cases w i with
  | sealed y =>
    dsimp only [MoulinMajority.Sealed.Word.up]
    rw [runs_map, runs_point, MoulinMajority.Sealed.Seen.ran_map, MoulinMajority.Sealed.Seen.ran_point]
    refine congrArg (·, z) ?_
    dsimp only; split_ifs with u v v
    exacts [rfl, absurd u v, absurd v u, rfl]
  | _ => rfl
theorem common_up (sp) (b : Party G → MoulinMajority.Message (Old G)) (r) : common t₀.up sp (fun j => (b j).up) r.up = (MoulinMajority.Sealed.common t₀ sp b r).up := by
  cases t₀ <;> rfl
theorem handed_up (sp) (b : Party G → MoulinMajority.Message (Old G)) (j) : handedTo t₀.up sp (fun j => (b j).up) j = MoulinMajority.Sealed.handedTo t₀ sp b j := by
  cases t₀ <;> rfl
theorem relay_sim (hm : Matches F D) (k : Kept t E r w₀ z) (h : Rel z c) (clean : ∀ i, ¬ c.log.Corrupt i) {th sp r₀ x'} {m : Party G → _}
    (op : ∀ j, MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.opened F dec th w j) c = (m j, c))
    (e : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.relay F dec t₀ sp r₀ (th, w)) c = (x', c')) :
    ∃ z', runs o (relay D t₀.up sp r₀.up th (fun j => (w j).up) fun j => upInner (m j)) z = ((x'.1, fun j => (x'.2 j).up), z') ∧
      Kept t E r w₀ z' ∧ Rel z' c' ∧ Moved z z' := by
  let sum (i : Party G) : Option Mark := if MoulinMajority.Sealed.sumFor.match_1 (fun _ => Bool) (w i) (fun _ => true) fun _ => false then some (MoulinMajority.Sealed.sumFor (G := Old G) w i) else none
  let list (i : Party G) : Dig := down o (.inr (.hash (.part (MoulinMajority.Sealed.handedTo t₀ sp (m · |>.1) i) (fun j => (m j).2.2 i) (sum i))))
  let th' : Dig := down o (.inr (.hash (.view th (MoulinMajority.Sealed.common t₀ sp (m · |>.1) r₀) list)))
  let x (i : Party G) : MoulinMajority.Sealed.Input (Old G) V :=
    .reply (MoulinMajority.Sealed.common t₀ sp (m · |>.1) r₀) (MoulinMajority.Sealed.handedTo t₀ sp (m · |>.1) i) (fun j => (m j).2.2 i) (sum i) list
  generalize hy : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.toAll F 0 x) c = y
  have e' : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.relay F dec t₀ sp r₀ (th, w)) c = ((th', y.1), y.2) := by
    unfold MoulinMajority.Sealed.relay
    rw [MoulinMajority.Sealed.Seen.ran_then _ (MoulinMajority.Sealed.Seen.ran_each _ op),
      MoulinMajority.Sealed.Seen.ran_then _ (MoulinMajority.Sealed.Seen.ran_each _ (v := list) fun i => MoulinMajority.Sealed.Seen.ran_point ..),
      MoulinMajority.Sealed.Seen.ran_then _ (MoulinMajority.Sealed.Seen.ran_point ..)]
    exact (MoulinMajority.Sealed.Seen.ran_then _ hy).trans rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e'.symm.trans e)
  obtain ⟨z', r', rest⟩ := toAll_sim (o := o) (w := y.1) hm k h clean x hy
  refine ⟨z', ?_, rest⟩
  have sm (i) : (if sumFor.match_1 (fun _ => Bool) (w i).up (fun _ => true) fun _ => false then some (sumFor (fun j => (w j).up) i) else none) = sum i := by
    rw [sumFor_up]; dsimp only [sum]; cases w i <;> rfl
  unfold relay
  have hd : (handedTo t₀.up sp fun j => (upInner (m j)).1) = MoulinMajority.Sealed.handedTo t₀ sp (m · |>.1) := funext (handed_up sp fun j => (m j).1)
  have cm : common t₀.up sp (fun j => (upInner (m j)).1) r₀.up = _ := common_up sp (fun j => (m j).1) r₀
  rw [hd, cm, funext sm]
  exact (runs_then o (runs_each o (v := list) fun i => runs_point ..)).trans ((runs_then o (runs_point ..)).trans ((runs_then o r').trans rfl))
theorem body_up (y : MoulinMajority.Sealed.Word (Old G)) : body y.up = y.body.up := by cases y <;> rfl
theorem pass_sim (hm : Matches F D) (k : Kept t E r w₀ z) (h : Rel z c) (clean : ∀ i, ¬ c.log.Corrupt i) {sp w'}
    (e : MoulinMajority.Sealed.Seen.ran (down o) (MoulinMajority.Sealed.pass F t₀ sp w) c = (w', c')) :
    ∃ z', runs o (pass D t₀.up sp fun j => (w j).up) z = (fun j => (w' j).up, z') ∧ Kept t E r w₀ z' ∧ Rel z' c' ∧ Moved z z' := by
  obtain ⟨z', r', rest⟩ := toAll_sim (o := o) hm k h clean _ e
  refine ⟨z', Eq.trans ?_ r', rest⟩
  have tg (y : MoulinMajority.Sealed.Word (Old G)) : tagsOf y.up = y.tags := by cases y <;> rfl
  simp only [pass, body_up, tg, up_f]; rfl
end MoulinMajority.Adaptive.Sealed.Witness
