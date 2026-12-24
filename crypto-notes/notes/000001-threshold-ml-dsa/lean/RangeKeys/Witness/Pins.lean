import RangeKeys.Witness.Steps
import ShortLived.Witness.Refuted
/-! # The game of range keys gives the adversary what it says

In the honest runs of the other witnesses the corrupt parties are silent, so a game that showed them nothing, or counted none of their dealings, would
meet all bounds and runs. These claims fail for such a game, and for a win that reads more than the requests on the message. -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function

/-- In each state: a dealing shows the true points of the corrupt parties; a held deal shows each spare lot of an honest dealer whole; a party takes any digests
from a corrupt dealer and echoes a deal that counts it; corrupt parties fill quorums; and an identity key signs each string that has not the form of a vouch. -/
def CorruptPlay : Prop := ∀ (G : Setting) (g : Oracles G) (a : Rho × Mat) (s : State G) κ l,
  (¬ s.dealt κ l → ∃ r s', Gives g ((act s κ l a .deal).via (real a.2)) (some r, s') ∧
    ∀ b, ∀ j ∈ G.C, r.2 b j = (g (.coins (κ, l, b)) : Coins G).share j) ∧
  (∀ d, s.HoldsDeal κ l d → ∃ r, Gives g ((act s κ l a .spares).via (real a.2)) (some r, s) ∧
    ∀ i ∉ G.C, ∀ b, d.Spare i b → let c : Coins G := g (.coins (κ, i, b)); r i b = (c.share l, c.x, c.op)) ∧
  (∀ i ∈ G.C, ∀ cm, (s.proc κ l).got i = none → ∃ s', act s κ l a (.give i cm) = pure (some (), s') ∧ (s'.proc κ l).got i = some cm) ∧
  (∀ d : Deal G, (s.proc κ l).deal = none → d.Ok → (∀ i ∈ d.counted, (s.proc κ l).got i = some (d.cm i)) →
    ∃ s', act s κ l a (.echoDeal d) = pure (some (), s') ∧ (s'.proc κ l).deal = some d) ∧
  (∀ p : Party G → Prop, G.N - G.f - #G.C ≤ #{j | j ∉ G.C ∧ p j} → Quorum p) ∧
  ∀ m, l ∉ G.C → (∀ pk terms, m ≠ G.str pk terms) → host a (.sign l m) s = (·, s) <$> call (Sum.inr (l, m))
/-- Signatures that pass are a forgery if they outnumber the sessions and indexes at which some party took a request on their message. A party takes a request
only by the move that names its message. -/
def CountsRequests : Prop := ∀ (G : Setting),
  (∀ e : Ending G, e.ok → #{x ∈ univ ×ˢ range G.L | ∃ l r, (e.s.proc x.1 l).req x.2 = some r ∧ r.msg = e.f.msg} < e.f.sigs.length → e.Forged) ∧
  ∀ (a : Rho × Mat) (s : State G) (x : Move G), Leaves (fun y => ∀ κ l v r, (y.2.proc κ l).req v = some r →
    (s.proc κ l).req v = some r ∨ x = .ask κ l (.request v r.msg r.sum)) (host a x s)

theorem corruptPlay : CorruptPlay := fun G g a s κ l => by
  refine ⟨fun h => ?_, fun d h => ?_, fun i hi cm h => ⟨_, by simp only [act]; rw [if_pos ⟨hi, h⟩], by simp [State.put]⟩,
    fun d h1 h2 h3 => ⟨_, by simp only [act]; rw [if_pos ⟨h1, h2, h3⟩], by simp [State.put]⟩, fun p h => by unfold Quorum; omega,
    fun m h1 h2 => by simp only [host]; rw [if_pos ⟨h1, .inr h2⟩]⟩
  · refine ⟨_, _, (fixed_via g (fixed_real g a.2) _).trans (by
      simp only [act]; rw [if_neg h]
      exact (fixed_then (fixed_each fun _ => rfl) _).trans (fixed_then (fixed_each fun _ => rfl) _)), fun b j hj => if_pos hj⟩
  · refine ⟨fun i b => if i ∉ G.C ∧ d.Spare i b then ans g a.2 (.spare (κ, i, b) l) else 0, (fixed_via g (fixed_real g a.2) _).trans (by
      simp only [act, h.1]; rw [if_pos h]
      exact fixed_then (fixed_each fun i => fixed_each fun b => by split_ifs <;> rfl) _), fun i hi b hb => if_pos ⟨hi, hb⟩⟩
/-- Each request in `s'` was in `s`, or meets `X`. -/
def Old {G : Setting} (X : Fin G.U → Party G → ℕ → Request G → Prop) (s s' : State G) : Prop :=
  ∀ κ l v r, (s'.proc κ l).req v = some r → (s.proc κ l).req v = some r ∨ X κ l v r
theorem Old.same {G : Setting} {X} (s : State G) : Old X s s := fun _ _ _ _ => Or.inl
theorem Old.put {G : Setting} {X} {s : State G} {κ l} {p : Process G} (e : p.req = (s.proc κ l).req) : Old X s (s.put κ l p) :=
  fun κ' l' v r h => by
    rw [put_proc] at h
    split_ifs at h with c
    · obtain ⟨rfl, rfl⟩ := c; exact .inl (e ▸ h)
    · exact .inl h
theorem Old.respond {G : Setting} {X} {s t : State G} (h : Old X s t) (κ l π v c) : Leaves (fun y => Old X s y.2) (respond t κ l π v c) := by
  unfold RangeKeys.respond; split_ifs
  · exact fun _ => h
  · exact h
open ShortLived.Witness in
theorem act_req {G : Setting} (a) (s : State G) (κ l) (x : Ask G) :
    Leaves (fun y => Old (fun κ' l' v r => Move.ask κ l x = .ask κ' l' (.request v r.msg r.sum)) s y.2) (act s κ l a x) := by
  cases x with
  | request v msg sum =>
    simp only [act]
    split
    · split_ifs
      · refine afterAny fun mu κ' l' v' r h => ?_
        dsimp only at h
        rw [put_proc] at h
        split_ifs at h with c
        · obtain ⟨rfl, rfl⟩ := c
          by_cases e : v' = v
          · subst e; simp only [update_self] at h; cases h; exact .inr rfl
          · simp only [update_of_ne e] at h; exact .inl h
        · exact .inl h
      · exact Old.same s
    · exact Old.same s
  | answer v ops =>
    simp only [act]
    split
    · split_ifs
      · cases (s.proc κ l).known v with
        | some c => exact (Old.same s).respond ..
        | none =>
          refine afterAny fun pad => ?_
          cases pad with
          | none => exact Old.same s
          | some pad =>
            refine afterAny fun c => ?_
            split_ifs
            · exact Old.respond (Old.put (by rfl)) ..
            · exact Old.same s
      · exact Old.same s
    · exact Old.same s
  | vouch ops terms =>
    simp only [act]
    split
    next π _ =>
      split_ifs
      · refine afterAny fun pad => ?_
        cases pad with
        | none => exact Old.same s
        | some pad => exact Old.put (p := { s.proc κ l with t := some (π.sum - pad.1) }) rfl
      · exact Old.same s
    · exact Old.same s
  | _ =>
    simp only [act]
    repeat' split
    all_goals first
      | exact Old.same s | exact Old.put (by rfl) | exact afterAny fun _ => Old.same s | exact afterAny fun _ => Old.put (by rfl)
      | exact afterAny fun _ => afterAny fun _ => Old.same s
theorem countsRequests : CountsRequests := fun G => by
  refine ⟨fun e ok h => ⟨ok, (card_le_card fun x hx => ?_).trans_lt h⟩, fun a s x => ?_⟩
  · obtain ⟨m, l, π, r, t, h1, h2, -⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨m, l, r, h1.2.1, h2⟩
  · cases x with
    | ask κ l x =>
      simp only [host]
      split_ifs
      · exact fun _ _ _ _ => Or.inl
      · exact ShortLived.Witness.passed (act_req a s κ l x) _
    | sign i m =>
      simp only [host]
      split_ifs
      · exact fun _ _ _ _ _ => Or.inl
      · exact fun _ _ _ _ => Or.inl
    | _ => exact fun _ _ _ _ _ => Or.inl
end RangeKeys.Witness
