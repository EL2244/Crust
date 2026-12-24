import Rime.Proof.Shake.Down
import Rime.Proof.Shake.ForgeBase
open Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
abbrev Gm (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := setting ρ (marked W₀ lab σ)
abbrev Tm (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := Model.signer ρ (marked W₀ lab σ)
def Marking (c : Sg (Gm W₀ lab σ)) (r : Option (Mark σ)) : Prop := r = some (c.2, none)
def carried : Message (Gm W₀ lab σ) → Option (Mark σ) | .two e => some e.2 | .certification _ _ s => some s.2 | _ => none
def bringing : Call (Tm W₀ lab σ) → Fin ρ.n → Option (Mark σ)
  | .step _ (.two e), j => some (e j).2 | .recover _ r, j => some (r.certifications j).2 | .away _ (.reopen _ _ _ _ _ x), _ => some x
  | _, _ => none
def partiesOf (s : Now (Tm W₀ lab σ)) : List (Fin ρ.n) := s.1.runs.map (·.1)
def Fresh (b : Fin ρ.n → Option (Mark σ)) (s : Now (Tm W₀ lab σ)) (f : Forged (Gm W₀ lab σ)) : Prop :=
  b f.1.1 = some f.2.2 ∧ f.2.1.1 ≠ [] ∧ f.2.2.1.1 = f.2.1 ∧ (f.1.1, f.2.1) ∉ s.2.signed
structure Kept (b : Fin ρ.n → Option (Mark σ)) (s s' : Now (Tm W₀ lab σ)) : Prop where
  grow : s.2.signed ⊆ s'.2.signed
  stay : s'.2.forged = none → s.2.forged = none
  found : ∀ f ∈ s'.2.forged, s.2.forged = some f ∨ s.2.forged = none ∧ Fresh b s f
def Spec (s : Now (Tm W₀ lab σ)) : (x : Call (Tm W₀ lab σ)) → x.Reply → Now (Tm W₀ lab σ) → Prop
  | .start i, r, s' => (partiesOf s' = if r.isSome then partiesOf s ++ [i] else partiesOf s) ∧ ∀ m ∈ r, ∃ e, m = .one e
  | .step m _, r, s' => partiesOf s' = partiesOf s ∧
      ∀ y ∈ r, ∀ mr ∈ carried y, s'.2.forged = none ∧ ∃ j ∈ (partiesOf s)[m]?, (j, mr.1.1) ∈ s'.2.signed
  | .away j (.ack ..), r, s' => partiesOf s' = partiesOf s ∧ ∀ mr ∈ r, s'.2.forged = none ∧ (j, Prod.fst (Prod.fst mr)) ∈ s'.2.signed
  | _, _, s' => partiesOf s' = partiesOf s
abbrev OkFull : (c : Sg (Gm W₀ lab σ) ⊕ Ora (Tm W₀ lab σ) ⊕ Cell (Gm W₀ lab σ)) →
  Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (Keygen.Below (Tm W₀ lab σ)) c → Prop := onLeft Marking

theorem context_ne (c : String) : context c ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [context, ascii] at this
theorem spec_refused {s s' : Now (Tm W₀ lab σ)} (h : partiesOf s' = partiesOf s) (x : Call (Tm W₀ lab σ)) :
    Ends OkFull (refused x) fun r => Spec s x r s' := by
  cases x with
  | ora z => exact ends_all fun _ => h
  | away i x => cases x <;> first | exact h | exact ⟨h, nofun⟩
  | start i => exact ⟨h, nofun⟩
  | step m r => exact ⟨h, nofun⟩
  | _ => exact h
theorem certs_bring (p : Description (Gm W₀ lab σ)) (r) : Gives Any (seals (T := Tm W₀ lab σ) p r)
    fun l => ∀ f ∈ l, (r.certifications f.1.1).2 = f.2.2 ∧ f.2.1.1 ≠ [] :=
  gives_then fun _ => gives_then fun _ => gives_then fun _ =>
    gives_mapM (fun _ => gives_then fun _ => gives_pure ⟨rfl, context_ne _⟩) _
theorem brought_bring (s : Rime.State (Tm W₀ lab σ)) (x) : Gives Any (brought s x)
    fun l => ∀ f ∈ l, bringing x f.1.1 = some f.2.2 ∧ f.2.1.1 ≠ [] := by
  unfold brought
  split
  · split
    · exact gives_mapM (fun _ => gives_then fun _ => gives_then fun _ => gives_pure ⟨rfl, context_ne _⟩) _
    · exact gives_pure nofun
  · cases s.description with
    | none => exact gives_pure nofun
    | some p => exact (certs_bring p _).mono fun o h l e f m => ⟨congrArg some (h l e f m).1, (h l e f m).2⟩
  · split
    · exact gives_then fun _ => gives_then fun _ => gives_then fun _ => gives_pure fun f m => by
        rw [List.mem_singleton.1 m]; exact ⟨rfl, context_ne _⟩
    · exact gives_pure nofun
  · exact gives_pure nofun
theorem spot_fresh {b} {s : Now (Tm W₀ lab σ)} {o : Option (List (Forged (Gm W₀ lab σ)))} {f}
    (h : ∀ l ∈ o, ∀ f ∈ l, b f.1.1 = some f.2.2 ∧ f.2.1.1 ≠ []) (e : Shell.spot s o = some f) : Fresh b s f := by
  have m := List.mem_of_find?_eq_some e
  have t := List.find?_some e
  cases o with
  | none => exact nomatch m
  | some l =>
    simp only [decide_eq_true_eq] at t
    obtain ⟨⟨_, _, u⟩, n⟩ := t
    exact ⟨(h l rfl f m).1, (h l rfl f m).2, u, n⟩
theorem kept_same {b} {s s' : Now (Tm W₀ lab σ)} (h : s.2.signed ⊆ s'.2.signed) (e : s'.2.forged = s.2.forged) : Kept b s s' :=
  ⟨h, fun n => e ▸ n, fun _ m => .inl (e ▸ m)⟩
def Lists {β : Type} (get : β → Option (Mark σ)) : Job (marks lab σ) β → Prop
  | .done b => get b = none | .sign _ _ _ k => ∀ s, get (k s) = some s
theorem job_lists {β : Type} {get : β → Option (Mark σ)} (vk) (i : Party (Gm W₀ lab σ)) {j : Option (Job (marks lab σ) β)}
    (h : ∀ a ∈ j, Lists get a) : Ends OkFull (Job.run (T := Tm W₀ lab σ) vk i j)
      fun o => ∀ b ∈ o.1, ∀ mr ∈ get b, (i, mr.1.1) ∈ o.2 := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · exact nofun
  · intro b' e mr u; cases e; rw [show get b = none from h _ rfl] at u; cases u
  · rw [Job.run]
    split_ifs
    · intro v e b u mr g
      cases e
      obtain ⟨s, a, rfl⟩ := Option.map_eq_some_iff.1 u
      obtain rfl := Option.some.inj (Option.filter_eq_some_iff.1 a).1
      rw [show get (k _) = some _ from h _ rfl _] at g; cases g
      exact List.mem_singleton.2 rfl
    · exact fun _ e => nomatch e
theorem step_bare (p seed) (i : Party (Gm W₀ lab σ)) (a r) (h : ¬ (a matches .one ..)) (h' : ¬ (a matches .four ..)) :
    Gives Any (Run.step (T := Tm W₀ lab σ) p seed i a r) fun y => carried y.1 = none := by
  cases a <;> first | exact (h rfl).elim | exact (h' rfl).elim | skip
  all_goals cases r <;> first | exact gives_fail | skip
  all_goals unfold Run.step; repeat first | exact gives_pure rfl | refine gives_then fun _ => ?_ | split
theorem plan_lists (p) (i : Party (Gm W₀ lab σ)) (a r) :
    Gives Any (plan (T := Tm W₀ lab σ) p i a r) fun y => Lists (fun x => carried x.1) y.1 := by
  cases a <;> cases r
  case one.one => unfold plan; repeat first | exact gives_pure fun _ => rfl | refine gives_then fun _ => ?_
  case four.four => unfold plan; repeat first | exact gives_pure fun _ => rfl | refine gives_then fun _ => ?_ | split
  all_goals first
    | exact gives_fail
    | exact (step_bare p 0 i _ _ (by simp) (by simp)).bind fun _ e => gives_pure e
theorem spill_bare (i : Party (Gm W₀ lab σ)) (a r) : Gives Any (Run.spill (T := Tm W₀ lab σ) i a r) fun y => carried y = none := by
  unfold Run.spill; split <;> repeat first | exact gives_pure rfl | refine gives_then fun _ => ?_
theorem start_sure (p seed) (i : Party (Gm W₀ lab σ)) :
    Ends Any (Rime.start (T := Tm W₀ lab σ) p seed i).run fun o => o.isSome ∧ ∀ y ∈ o, ∃ e, y.1 = .one e := by
  refine Ends.and (show Sure _ from ?_) (show Gives _ _ _ from ?_)
  · unfold Rime.start dealSeeds H
    repeat first | exact sure_pure _ | exact sure_lift _ | refine sure_mapM (fun _ => ?_) _ | refine Sure.bind ?_ fun _ => ?_
  · unfold Rime.start; repeat first | exact gives_pure ⟨_, rfl⟩ | refine gives_then fun _ => ?_
end Rime.Shake.Forge
