import RobustTools.Proof.BatchAcrossDefs
/-! One call of the helper on a state with marked names. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {O : G.Dg → Prop}

def markB (b : Prop) (B : G.Record) : G.Record := { B with spoiled := B.spoiled ∨ b }
def markF (O : G.Dg → Prop) (F : G.Func) : G.Func := { F with records := fun rid => (F.records rid).map (markB (O rid)) }

/-- The opened streams, with the hidden ones at marked names. -/
def markO (O : G.Dg → Prop) (o : G.Dg → Option G.Stream) (hid : G.Dg → G.Stream) : G.Dg → Option G.Stream :=
  fun rid => if O rid then (o rid).or (some (hid rid)) else o rid
theorem mark_eq (V : Vault G) : mark O V = { V with F := markF O V.F, opened := markO O V.opened V.F.hid } := rfl
theorem map_leaves {Q α β : Type} {R : Q → Type} {I : α → Prop} {p : Prog Q R α} (hp : Common.Leaves I p) {f g : α → β}
    (e : ∀ a, I a → f a = g a) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a hp)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask c k ih => exact congrArg (Prog.ask c) (funext fun b => ih b (hp b))
theorem markF_records (F : G.Func) (rid : G.Dg) : (markF O F).records rid = (F.records rid).map (markB (O rid)) := rfl
theorem markB_false {b : Prop} (h : ¬ b) (B : G.Record) : markB b B = B := by simp [markB, h]
theorem markF_free {F : G.Func} {rid : G.Dg} (h : ¬ O rid) : (markF O F).records rid = F.records rid := by
  rw [markF_records]; cases F.records rid <;> simp [markB_false h]
theorem mark_update (R : G.Dg → Option G.Record) (rid : G.Dg) (B : G.Record) :
    (fun n => (update R rid (some B) n).map (markB (O n))) = update (fun n => (R n).map (markB (O n))) rid (some (markB (O rid) B)) := by
  funext n
  by_cases e : n = rid
  · subst e; simp
  · simp [update_of_ne e]
theorem markF_note (F : G.Func) (rid : G.Dg) (B : G.Record) : markF O (F.note rid B) = (markF O F).note rid (markB (O rid) B) := by
  simp only [markF, Func.note, mark_update]

theorem user_mark {F : G.Func} (hO : ∀ rid, O rid → (F.records rid).isSome) (c : G.User) :
    user X c (markF O F) = (fun r => (r.1, markF O r.2)) <$> user X c F := by
  cases c with
  | store k l v y => rfl
  | draw i =>
    simp only [user]
    show (if i ∉ G.corrupt ∧ F.known.isSome then _ else _) = _
    split
    · rw [Functor.map_map]; rfl
    · rfl
  | start i x priv =>
    simp only [user]
    split
    · rfl
    · rename_i y _
      show (if y.Fits i (F.salt i) priv (fun g k o => if F.holds i g then ((F.made g).bind (· k o)).bind (·.1) else none) (F.stood i)
        then _ else _) = _
      split
      · rw [map_bind]
        refine congrArg _ (funext fun rid => ?_)
        rw [map_pure, markF_records]
        refine congrArg _ ?_
        cases e : F.records rid with
        | none =>
          have h : ¬ O rid := fun h => by simpa [e] using hO rid h
          simp only [Option.map_none, Option.getD_none, true_and, if_true]
          simp only [markF, Func.note, mark_update, markB_false h]
        | some B =>
          simp only [Option.map_some, Option.getD_some]
          show (if B.x = x ∧ B.priv i = none then _ else _) = _
          split
          · simp only [markF, Func.note, mark_update]; rfl
          · rfl
      · rfl
  | give i n y => rfl
  | result i n => rfl
  | peek i n late =>
    simp only [user, map_pure]
    refine congrArg _ (Prod.ext ?_ rfl)
    refine congrArg (Option.bind _) (funext fun y => ?_)
    have : (∃ B, (markF O F).records y.2 = some B ∧ B.first.isSome) ↔ ∃ B, F.records y.2 = some B ∧ B.first.isSome := by
      rw [markF_records]; cases F.records y.2 <;> simp [markB]
    simp only [this]; rfl

/-- The call is a pass for a run on a marked name. -/
def Judges (O : G.Dg → Prop) (F : G.Func) : G.Adv → Prop
  | .judge i n (some _) => ∃ rid r, F.stand i n = .going rid r ∧ O rid
  | _ => False

theorem adversary_mark {F : G.Func} (c : G.Adv) (hc : ¬ Judges O F c) :
    adversary M c (markF O F) = (fun r => (r.1, markF O r.2)) <$> adversary M c F := by
  cases c with
  | hash z => simp only [adversary, Functor.map_map]
  | fix k => rfl
  | points => rfl
  | go i n =>
    simp only [adversary, map_pure]
    refine congrArg _ (Prod.ext rfl ?_)
    show (match F.stand i n with | .joined rid => _ | _ => _) = _
    cases F.stand i n <;> try rfl
    rename_i rid
    simp only [markF_records]
    cases F.records rid with
    | none => rfl
    | some B =>
      simp only [Option.map_some]
      show (if B.Joined then _ else _) = _
      split <;> rfl
  | name rid e =>
    simp only [adversary, map_pure, markF_records]
    refine congrArg _ (Prod.ext rfl ?_)
    cases F.records rid with
    | none => rfl
    | some B =>
      simp only [Option.map_some]
      show (if B.Joined ∧ B.stage < B.req.prog.span then _ else _) = _
      split
      · rw [markF_note]; rfl
      · rfl
  | «show» rid S =>
    simp only [adversary, map_pure, markF_records]
    refine congrArg _ (Prod.ext ?_ rfl)
    cases F.records rid <;> rfl
  | enter i n e o =>
    simp only [adversary]
    show (match F.stand i n, F.entry i n with | .going rid r, some y => _ | _, _ => _) = _
    rcases F.stand i n with _ | _ | ⟨rid, r⟩ | _ | _ <;> try rfl
    rcases F.entry i n with _ | y
    · rfl
    simp only [markF_records]
    rcases F.records rid with _ | B
    · rfl
    simp only [Option.map_some]
    show (match B.priv i with | some x => _ | none => _) = _
    rcases B.priv i with _ | x
    · rfl
    show (if i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 then _ else _) = _
    split
    · rw [Functor.map_map]
      refine congrArg (· <$> _) (funext fun u => Prod.ext rfl ?_)
      simp only [markF, Func.note, mark_update]; rfl
    · rfl
  | spoil rid =>
    simp only [adversary, map_pure, markF_records]
    refine congrArg _ ?_
    cases F.records rid with
    | none => rfl
    | some B =>
      simp only [Option.map_some]
      show (if ¬ B.req.prog.Sealed ∧ B.Joined ∧ B.first = none then _ else _) = _
      split
      · refine Prod.ext rfl ?_
        show _ = markF O (F.note rid _)
        rw [markF_note]; simp only [markB, true_or]
      · rfl
  | judge i n o =>
    simp only [adversary, map_pure]
    refine congrArg _ (Prod.ext rfl ?_)
    show (match F.stand i n, o with | .going rid _, some (g, e, got, y) => _ | .going .., none | .joined _, _ => _ | _, _ => _) = _
    rcases hs : F.stand i n with _ | _ | ⟨rid, r⟩ | _ | _ <;> rcases o with _ | ⟨g, e, got, y⟩ <;> try rfl
    have h : ¬ O rid := fun h => hc ⟨rid, r, hs, h⟩
    simp only [markF_free h]
    rcases F.records rid with _ | B
    · rfl
    simp only
    rcases B.priv i with _ | x
    · rfl
    simp only
    show (if B.Allows (F.streams B.req.prog rid) x e ∧ (B.first.elim (F.made g = none) fun a => a.1 = g) then _ else _) = _
    split
    · simp only [markF, Func.note, mark_update, markB_false h]; rfl
    · rfl

end RobustTools.Proof.Batch
