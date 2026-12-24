import Common.OracleGames.Proof.CountLaw
import Common.Tools.Law
import Block.Engine.Statement.Reductions
import Block.Joined.Proof.Toss.Defs
/-! # The simulator's code under a random host -/
open Common Shared.Circuit
noncomputable section
namespace MoulinBlock.Engine.Toss
open Classical Finset
variable {G : Setup} {F : Face G} {α β γ τ τ' : Type} (h : (x : F.Q) → τ → PMF (F.R x × τ))

def top : (y : Top F) → τ → PMF (y.Reply F × τ)
  | .base x, t => h x t | .draw e l, t => (l.pmf e).map (·, t) | .enter .., t => .pure (none, t)
def law (p : Mid F β) (t : τ) : PMF (β × τ) := lawWith (top h) (ofCoins p) t
def side : (y : F.Q ⊕ Empty) → τ → PMF (Two F.R Nothing y × τ) | .inl x, t => h x t | .inr e, _ => e.elim
theorem law_pure (b : β) (t : τ) : law h (pure b : Mid F β) t = .pure (b, t) := rfl
theorem law_bind (p : Mid F β) (f : β → Mid F γ) (t : τ) : law h (p >>= f) t = (law h p t).bind fun r => law h (f r.1) r.2 := by
  exact (congrArg (lawWith (top h) · t) (ofCoins_bind p f)).trans (lawWith_bind _ _ _)
theorem law_map (f : β → γ) (p : Mid F β) (t : τ) : law h (f <$> p) t = (law h p t).map fun r => (f r.1, r.2) := by
  rw [law, ofCoins_map]; exact lawWith_map _ _ _
theorem law_inIdeal (p : Mid F β) (t : τ) : lawWith (side h) (inIdeal p) t = law h p t := by
  rw [inIdeal, lawWith_via, law]
  congr 1
  funext y t
  cases y with
  | base x => exact lawWith_call _ _ _
  | draw e l => rfl
  | enter v e => rfl
theorem lawWith_aside (ν) (p : Prog (F.Q ⊕ Empty) (Two F.R Nothing) β) (t : τ) :
    lawWith h (aside ν p) t = lawWith (side h) p t := by
  have (T : Tab Nothing) : lawWith h (p.serve (keeps ν) T) t = (lawWith (side h) p t).map fun r => ((r.1, T), r.2) := by
    induction p generalizing t with
    | ret a => exact (PMF.pure_map (fun r : β × τ => ((r.1, T), r.2)) (a, t)).symm
    | draw q k ih => exact (congrArg q.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
    | ask y k ih =>
      rcases y with x | e
      · exact (congrArg (h x t).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
      · exact e.elim
  rw [aside, lawWith_map, this, PMF.map_comp]
  exact PMF.map_id _
theorem leaf_of_law {p : Mid F β} {t : τ} {r : β × τ} (hr : r ∈ (law h p t).support) : Leaf p r.1 := by
  induction p generalizing t with
  | ret b => exact (PMF.mem_support_pure_iff _ _).1 hr ▸ Leaf.ret _
  | coin n k ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact Base.leaf_coin.2 ⟨i, ih i hi⟩
  | ask x k ih => obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact Base.leaf_ask.2 ⟨y.1, ih y.1 hy⟩

/-- Where a party's steps come to a halt. -/
def halts (e : Bool) : PartyProg G α → PMF (Halt G α)
  | .ret a => .pure (.inl a)
  | .coin n k => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => halts e (k i)
  | .ask (.draw l) k => (l.pmf e).bind fun z => halts e (k z)
  | .ask (.send m) k => .pure (.inr (m, k))
theorem law_advance (e : Bool) (p : PartyProg G α) (t : τ) : law h (advance e p) t = (halts e p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) (.inl a : Halt G α)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l =>
      refine (PMF.bind_map (l.pmf e) (·, t) fun r : ℤ × τ => law h (advance e (k r.1)) r.2).trans ?_
      exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
    | send m => exact (PMF.pure_map (·, t) (.inr (m, k) : Halt G α)).symm
theorem halts_quiet (e : Bool) {q : PartyProg G β} (hq : Quiet q) (f : β → PartyProg G α) :
    halts e (q >>= f) = (lawD e q).bind fun b => halts e (f b) := by
  rw [lawD_eq]
  induction q with
  | ret b => exact (PMF.pure_bind b fun b => halts e (f b)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i (hq i))).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext fun i => ih i (hq.2 i))).trans (PMF.bind_bind ..).symm
    | send m => exact absurd hq.1 (by simp)
theorem law_advance_quiet (e : Bool) {q : PartyProg G β} (hq : Quiet q) (t : τ) :
    law h (advance e q) t = (lawD e q).map fun b => (.inl b, t) := by
  have := halts_quiet e hq pure
  rw [bind_pure] at this
  rw [law_advance, this, PMF.map_bind]
  exact congrArg _ (funext fun b => PMF.pure_map _ _)

variable {h} {ρ : Rules G} {s : Crs G} {μ : Mode F}
theorem fourth_of {w : World G} {d t r} (hr : r ∈ (law h (w.four μ d) t).support) : w.Fourth d r.1.1 r.1.2 := by
  have hl := leaf_of_law h hr
  unfold World.four at hl
  split at hl
  · next g hg => rw [leaf_pure.1 hl]; exact .inl ⟨hg, rfl⟩
  · next hg => obtain ⟨g, -, e⟩ := leaf_map.1 hl; rw [e]; exact .inr ⟨hg, rfl⟩
theorem next_of {w : World G} {c a p t r} (hr : r ∈ (law h (w.settle μ c a p) t).support) :
    ∃ y, Next p.run y ∧ r.1 = w.after μ c a y := by
  have hl := leaf_of_law h hr
  rw [settle_eq] at hl
  obtain ⟨y, hy, e⟩ := leaf_map.1 hl
  exact ⟨y, next_of_leaf hy, e⟩
theorem moves_of {x : Move F} {w t r} (hr : r ∈ (law h (answer ρ s μ x w) t).support) : Moves ρ s μ x w r.1.2 := by
  have stay (e : r.1.2 = w) : Moves ρ s μ x w r.1.2 := e ▸ .stay _ _
  have hl : Leaf (answer ρ s μ x w) r.1 := leaf_of_law h hr
  cases x with
  | base x =>
    simp only [answer] at hl
    split_ifs at hl
    · obtain ⟨_, -, e⟩ := leaf_map.1 hl; exact stay (by rw [e])
    · exact stay (by rw [leaf_pure.1 hl])
  | look => exact stay (by rw [leaf_pure.1 hl])
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s μ hs, law_bind, law_advance_quiet h _ (Quiet.drawn j), PMF.bind_map] at hr
      obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨y, hy, e⟩ := next_of hr
      rw [e]; exact .start hs hx hy
    · rw [answer_start_not ρ s μ hs] at hl; exact stay (by rw [leaf_pure.1 hl])
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ s μ m held off hi] at hl; exact stay (by rw [leaf_pure.1 hl])
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ s μ m held off ha hw] at hr hl
    split_ifs at hr hl with hA
    · rw [law_bind] at hr
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨y, hy, e'⟩ := next_of hr
      rw [e']
      refine .reply ha hw hA ?_ hy
      unfold World.fourFor at hz
      split_ifs at hz ⊢
      · exact fourth_of hz
      · rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact ⟨rfl, rfl⟩
    · rw [leaf_pure.1 hl]; exact .refuse ha (by rw [hw]; rfl)
  | audit c =>
    rw [leaf_pure.1 hl]
    cases ha : w.runs[c]? with
    | none => exact .stay _ _
    | some a =>
      cases hk : a.kept with
      | none => rw [Option.filter_some, if_pos (by rw [hk]; rfl)]; exact .audit ha hk
      | some k => simp only [Option.filter, hk, Option.isNone_some]; exact .stay _ _
  | coin e d =>
    simp only [answer] at hr hl
    split_ifs at hr hl with h1 h2
    · subst h2
      rw [law_map] at hr
      obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [← e]; exact .four h1.1 h1.2.1 (h1.2.2 rfl) (fourth_of hz)
    · exact stay (by rw [leaf_pure.1 hl])
    · exact stay (by rw [leaf_pure.1 hl])
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answer, ha] at hl; exact stay (by rw [leaf_pure.1 hl])
    | some a =>
      simp only [answer, ha] at hl
      split_ifs at hl with h1
      · obtain ⟨z, -, e⟩ := leaf_map.1 hl
        rw [e]; dsimp only; split_ifs
        · exact .pass ha h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        · exact .stay _ _
      · exact stay (by rw [leaf_pure.1 hl])
end MoulinBlock.Engine.Toss
