import Sylvanite.Proof.Math.Passwords.Crowd.Raid
import Sylvanite.Proof.Math.Passwords.RaidLin
/-! Hardening with several victims: the count of hash queries changes nothing in the game. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Harden
open Sylvanite.Comp hiding pure
variable [Channel] {n : ℕ} {K S St SK α γ : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-! ### The count of hash queries -/

theorem untimed (b) (win : ∀ {K St SK}, α → Site K St SK → Prop)
    (hw : ∀ {K St SK} a (s : Site K St SK) c, c.map Prod.fst = s.corrupt.map Prod.fst →
      (win a { s with corrupt := c } ↔ win a s)) : (raid shape rates b win).Untimed := fun K St SK => by
  refine ⟨fun s t => ∃ c, c.map Prod.fst = s.corrupt.map Prod.fst ∧ t = { s with corrupt := c },
    fun s => ⟨_, rfl, rfl⟩, ?_, ?_, ?_⟩
  rotate_left
  · rintro m s _ ⟨c, e, rfl⟩
    exact ⟨c, by simp [raid, e, Function.comp_def], rfl⟩
  · rintro a s _ ⟨c, e, rfl⟩
    classical
    exact decide_eq_decide.2 (hw a s c e).symm
  rintro q s _ ⟨c, e, rfl⟩
  have ap {δ} {s : Site K St SK} (e : c.map Prod.fst = s.corrupt.map Prod.fst) {o o' : δ × Site K St SK}
      (z : Site.Apart { s with corrupt := c } s o o') :
      o.1 = o'.1 ∧ c.map Prod.fst = o.2.corrupt.map Prod.fst ∧ o'.2 = { o.2 with corrupt := c } :=
    ⟨z.1, by rw [← z.2.2]; exact e, by rw [z.2.1, ← z.2.2]; rfl⟩
  have sd t m net : Bis (fun o o' => o.1 = o'.1 ∧ c.map Prod.fst = o.2.corrupt.map Prod.fst ∧
      o'.2 = { o.2 with corrupt := c }) (Site.send shape rates s t m net)
      (Site.send shape rates { s with corrupt := c } t m net) := by
    refine (Bis.refl _).bind ?_
    rintro ⟨_ | _, _⟩ _ rfl <;> exact .pure ⟨rfl, e, rfl⟩
  change Bis _ (Site.step shape rates b q s) (Site.step shape rates b q { s with corrupt := c })
  by_cases hq : q.client
  · exact (Site.client_share shape { s with corrupt := c } s rfl _ _ b q hq).mono fun _ _ z =>
      ⟨z.1, c, (ap e z).2⟩
  cases q <;> try exact (hq trivial).elim
  case key =>
    refine .query _ ?_
    rintro (_ | ⟨_, _, _⟩)
    exacts [.pure ⟨rfl, c, e, rfl⟩, .query _ fun _ => .pure ⟨rfl, c, e, rfl⟩]
  case load => exact .query _ fun _ => .pure ⟨rfl, c, e, rfl⟩
  case corrupt i =>
    simp only [Site.step]
    rcases s.secrets[i]? with _ | x
    exacts [.pure ⟨rfl, c, e, rfl⟩, .query _ fun _ => .pure ⟨rfl, (x.1, 0) :: c, congrArg (x.1 :: ·) e, rfl⟩]
  case send => exact (sd ..).mono fun _ _ z => ⟨z.1, c, z.2⟩
  case deliver i net =>
    simp only [Site.step]
    rcases s.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, c, e, rfl⟩
    refine (sd ..).bind ?_
    rintro ⟨_ | r, s'⟩ ⟨_, _⟩ ⟨x, y, z⟩ <;> dsimp only at x y z <;> subst x z
    · exact .pure ⟨rfl, c, y, rfl⟩
    · exact (Site.finish_share { s'.close i with corrupt := c } (s'.close i) ..).map fun _ _ z =>
        ⟨congrArg (fun x => Except.ok (r, x)) z.1, c, (ap y z).2⟩
  case reply i resp =>
    have h : Site.holds { s with corrupt := c } = s.holds := by funext x; simp only [Site.holds, e]
    simp only [Site.step, Site.bends, h]
    rcases s.jobs[i]?.join with _ | job
    · exact .pure ⟨rfl, c, e, rfl⟩
    simp only [Option.elim_some]
    split
    · exact (Site.finish_share { s.close i with corrupt := c } (s.close i) ..).map fun _ _ z =>
        ⟨z.1, c, (ap e z).2.1, congrArg (fun x : Site K St SK => { x with failed := s.failed }) (ap e z).2.2⟩
    · exact .pure ⟨rfl, c, e, rfl⟩

omit [Channel] in
theorem Site.fair_untimed (s : Site K St SK) (c) (e : c.map Prod.fst = s.corrupt.map Prod.fst) (g g' p) :
    Site.Fair { s with corrupt := c } false g g' p ↔ s.Fair false g g' p := by
  have x (l : List (Bytes × ℕ)) : ((l.filter fun c => ∃ e ∈ s.exposed, e.1 = c.1).map fun _ => (⊤ : ℕ∞)) =
      ((l.map Prod.fst).filter fun c => ∃ e ∈ s.exposed, e.1 = c).map fun _ => ⊤ := by
    rw [List.filter_map, List.map_map]; rfl
  simp only [Site.Fair, Site.guesses, Bool.false_eq_true, if_false, x, e]
  rfl

end Sylvanite.Pw.Raid
