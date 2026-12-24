import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Math.Final.Core
/-! Parties that read their coins from seeded tapes, and the step to fresh tapes. -/
open ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding
open Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Λ : Type}

variable (C N) in
abbrev KeyTapes := Fin P.keyTries → (C.seeding N).KT
variable (C N) in
abbrev BlindTapes := Fin P.blindTries → (C.seeding N).BT

/-- The program asks for no seed and no tape. -/
abbrev Unseeded {α : Type} (c : (C.seeding N).M α) : Prop := c.Cost (C.seeding N).wSeed 0

/-- Parses the tag and the inputs. -/
noncomputable def parsed₂ (W : (C.suite N).Codec) {α : Type} (info : Bytes) (inputs : List Bytes)
    (no : α) (k : C.hashes.Tag → (C.suite N).Inputs → (C.seeding N).M α) : (C.seeding N).M α :=
  match partialInv W.tag info, partialInv W.inputs inputs with
  | some t, some xs => k t xs
  | _, _ => pure no

/-- KeyGen and Blind expand their seeds into tapes; nothing else, apart from `upkeep`, asks for a
seed or a tape. -/
structure Parties.OnTapes (W : (C.suite N).Codec) (Y : Parties C N Λ) where
  onKey : KeyTapes C N →
    (C.seeding N).M (Λ × Option (Fin P.keyTries × (C.suite N).ServerKey))
  onBlind : (C.suite N).ClientKey → C.hashes.Tag → (C.suite N).Inputs → BlindTapes C N →
    (C.seeding N).M (Λ × Option (Bytes × (C.suite N).ClientState))
  no : Λ
  keyGen_eq : ∀ s, Y.keyGen s = (C.seeding N).keyTapes s >>= onKey
  blind_eq : ∀ ck info inputs rnd, Y.blind ck info inputs rnd = parsed₂ W info inputs (no, none)
    fun t xs => (C.seeding N).blindTapes rnd ck.kid t xs >>= onBlind ck t xs
  key0 : ∀ ts, Unseeded (onKey ts)
  blind0 : ∀ ck t xs ts, Unseeded (onBlind ck t xs ts)
  validate0 : ∀ b, Unseeded (Y.validate b)
  load0 : ∀ b, Unseeded (Y.load b)
  blindEval0 : ∀ k t r, Unseeded (Y.blindEval k t r)
  finalize0 : ∀ st r, Unseeded (Y.finalize st r)
  evaluate0 : ∀ k t x, Unseeded (Y.evaluate k t x)
  verify0 : ∀ k t x y, Unseeded (Y.verify k t x y)

namespace Parties.OnTapes
variable {W : (C.suite N).Codec} {Y : Parties C N Λ} (T : Y.OnTapes W)

/-- Blind on fresh uniform tapes. -/
noncomputable def freshBlind : Parties C N Λ :=
  { Y with
    blind := fun ck info inputs _ => parsed₂ W info inputs (T.no, none) fun t xs =>
      coin (PMF.uniformOfFintype (BlindTapes C N)) >>= T.onBlind ck t xs }

variable (Good : P.PkWit → Prop) (M : Model (TQ C N) (TR C N))

/-- Clients with seeded and with fresh tapes, for `qH` hash queries and `qS` starts. -/
def BlindHop (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : Scheme.Env M Λ α) (lim : ℕ∞) qH qL qS qF, Scheme.EnvBound A qH qL qS qF →
    Close (ε qH qS) ((typed W Y Good).withClients lim A) ((typed W T.freshBlind Good).withClients lim A)

end Parties.OnTapes

section instances
variable (W : (C.suite N).Codec)

theorem unseeded_map {α β : Type} {c : (C.seeding N).M α} (h : Unseeded c) (f : α → β) :
    Unseeded (f <$> c) := Cost.map h f

theorem unseeded_wValidate (b) : Unseeded ((C.seeding N).wValidate W b) := by
  unfold wValidate; split
  exacts [cost_lift_seed _, .pure _ _]

theorem unseeded_loadShort (b) : Unseeded (loadShort C N b) := by
  unfold loadShort; split
  · exact .pure _ _
  refine (cost_lift_seed _).bind (m := 0) fun r => ?_
  split
  · refine Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
    exact (Cost.ask (w := (C.seeding N).wSeed) (.inr (.kid1 _))).bind (m := 0) fun _ =>
      Cost.ask (w := (C.seeding N).wSeed) (.inr (.kid0 _ _))
  · exact .pure _ _

theorem unseeded_wEvaluate (k t r) : Unseeded ((C.seeding N).wEvaluate W k t r) := by
  unfold wEvaluate; split
  exacts [(cost_lift_seed _).map _, .pure _ _]

theorem unseeded_wFinalize (st r) : Unseeded ((C.seeding N).wFinalize W st r) := by
  unfold wFinalize; split
  exacts [cost_lift_seed _, .pure _ _]

theorem unseeded_wPrf (kid k t x) : Unseeded ((C.seeding N).wPrf W kid k t x) := by
  unfold wPrf; split
  exacts [cost_lift_seed _, .pure _ _]

variable (L : N.Shows)

/-- The part of `Leak.keyGenLoad` after KeyGen. -/
noncomputable def thenLoad (g : Leak.Shown × Option (Fin P.keyTries × (C.suite N).ServerKey)) :
    (C.seeding N).M (Leak.Shown × Option (Fin P.keyTries × (C.suite N).ServerKey)) := do
  let some k := g.2 | pure g
  (fun l => ((g.1.1, g.1.2 ++ l), g.2)) <$> (C.seeding N).lift (Leak.loadSk k.2)

noncomputable def partiesTaped : (Leak.parties L W).OnTapes W where
  onKey ts := Leak.keyGenOn L ts >>= thenLoad
  onBlind ck t xs ts := Prod.map id (Option.map (Prod.map W.req id)) <$>
    (C.seeding N).lift (Leak.blindOn L ck t xs (List.ofFn ts))
  no := (0, [])
  keyGen_eq s := bind_assoc ..
  blind_eq ck info inputs rnd := by
    show Leak.blind L W ck info inputs rnd = _
    unfold Leak.blind parsed₂
    cases partialInv W.tag info <;> cases partialInv W.inputs inputs <;> rfl
  key0 ts := (Leak.keyGenOn_seed ts).bind (m := 0) fun g => by
    unfold thenLoad; split
    exacts [(cost_lift_seed _).map _, .pure _ _]
  blind0 _ _ _ _ := (cost_lift_seed _).map _
  validate0 _ := unseeded_map (unseeded_wValidate W _) _
  load0 _ := unseeded_map (unseeded_loadShort _) _
  blindEval0 _ _ _ := unseeded_map (unseeded_wEvaluate W ..) _
  finalize0 _ _ := unseeded_map (unseeded_wFinalize W ..) _
  evaluate0 k t x := by
    show Unseeded (Leak.evaluate W k t x)
    unfold Leak.evaluate; split
    exacts [cost_lift_seed _, .pure _ _]
  verify0 k t x y := by
    show Unseeded (Leak.verify W k t x y)
    unfold Leak.verify
    repeat' first
      | exact .pure _ _
      | exact (unseeded_wPrf W ..).bind (m := 0) fun _ => .pure _ _
      | refine (cost_lift_seed _).bind (m := 0) fun _ => ?_
      | split

end instances
end Sylvanite.Final
