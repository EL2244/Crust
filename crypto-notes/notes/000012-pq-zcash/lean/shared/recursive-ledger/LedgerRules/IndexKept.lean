import LedgerRules.HonestPackLift
/-! Active runs with objects of the coalition: Idx and One hold at the start, Idx is kept along the delivery simulation, and the form of each step. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
variable (w) in
def Kind : Ev → Prop | .prove _ _ _ _ a ep _ _ => ∃ na, w.nodes[a]? = some na ∧ ep = tagEpoch (cD lt P two Kc) na | .agg .. => False | _ => True
theorem step_pk (i : Inv EE w G) {m} (h : step EE w m = some v) : (∃ a t op l, m = .agg a t op l) ∨ (∃ e, v.ev = e :: w.ev ∧ Kind w e) ∧ w.taint ⊆ v.taint ∧
    (v.packs = w.packs ∨ ∃ z, v.packs = w.packs ++ [z] ∧ ∀ k, z = some k → k.plan.isSome = true ∨ w.packs.length ∈ v.taint) := by
  have blk : ∀ {tip b tab held vs hon}, addBlock EE w tip b tab held vs hon = v → (∃ e, v.ev = e :: w.ev ∧ Kind w e) ∧ w.taint ⊆ v.taint ∧ v.packs = w.packs := fun e => by
    rcases PostAnswers.block_ok i e with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, q, _, _, _, t, p, _⟩
    · exact ⟨⟨_, rfl, trivial⟩, fun _ => id, rfl⟩
    · exact ⟨⟨_, q, trivial⟩, t ▸ fun _ => id, p⟩
  cases m with
  | agg => exact .inl ⟨_, _, _, _, rfl⟩
  | plan | join =>
    steps h <;> cases h <;> refine .inr ?_ <;> try exact ⟨⟨_, rfl, trivial⟩, fun _ => id, .inl rfl⟩
    all_goals
      generalize hw : List.foldl _ _ _ = w1
      obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
      exact ⟨⟨_, rfl, trivial⟩, fun _ => id, .inl rfl⟩
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact .inr ⟨⟨_, rfl, _, ta, rfl⟩, fun _ => id, .inr ⟨_, rfl, nofun⟩⟩
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h
      exact .inr ⟨⟨_, rfl, _, ta, rfl⟩, fun _ => id, .inr ⟨_, rfl, fun _ e => by cases e; exact .inl rfl⟩⟩
  | serve =>
    replace h := bind_some h; obtain ⟨⟨_, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact .inr ⟨⟨_, rfl, trivial⟩, fun _ => id, .inr ⟨_, rfl, fun _ e => by cases q <;> cases e⟩⟩
  | offer => steps h; cases h; exact .inr ⟨⟨_, rfl, trivial⟩, List.subset_cons_self .., .inr ⟨_, rfl, fun _ _ => .inr (.head _)⟩⟩
  | mine =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h
    · cases h; exact .inr ⟨⟨_, rfl, trivial⟩, fun _ => id, .inl rfl⟩
    · exact .inr ((blk (Option.some.inj h)).imp_right (.imp_right .inl))
  | forge => steps h; exact .inr ((blk (Option.some.inj h)).imp_right (.imp_right .inl))
  | deliver _ x => steps h; cases h; obtain ⟨_, q⟩ := chg_names w [sv x]; rw [q]; exact .inr ⟨⟨_, rfl, trivial⟩, fun _ => id, .inl rfl⟩
  | _ => steps h <;> cases h <;> exact .inr ⟨⟨_, rfl, trivial⟩, fun _ => id, .inl rfl⟩
theorem idx_start : Idx g {} ∧ One (World.start (cD lt P two Kc)) := ⟨fun u _ z => (by cases u <;> cases z), fun u k e => by cases u <;> cases e⟩
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem idx_keep (ix : Idx g s) (x : DeliverySim.Ext w s τ v s' τ') (pf : s.t.nodes <+: s'.t.nodes) (p : s'.t.packs = s.t.packs ∧ s'.anc = s.anc) : Idx g s' := fun u => by
  simp only [CoreLeakView.ents, Tab.pack, p.1, p.2]
  intro o z y m
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 fun e => c.sim.k.no u e z
  obtain ⟨_, _, _, _, _, _, _, _, _, a⟩ := (c.pm ⟨e, o⟩).l y m
  obtain ⟨n, t, _⟩ := Option.bind_eq_some_iff.1 a
  rw [DeliverySim.Ix, (x.node _ n t).2, CoreLeakView.cls, node_keep c.sim.k pf (List.getElem?_eq_some_iff.1 t).1]; exact ix u o z y m
end Cw
end LedgerRules.Criterion.CoalitionObjects
#print axioms LedgerRules.Criterion.CoalitionObjects.Cw.box_step
