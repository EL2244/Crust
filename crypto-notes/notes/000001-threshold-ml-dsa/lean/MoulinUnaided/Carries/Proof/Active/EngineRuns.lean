import MoulinUnaided.Carries.Proof.EngineWire.Shape
import MoulinUnaided.Proof.Active.EngineRuns
/-! # What a start and a step do to the runs -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G} {ρ : Rules G} {s : Crs G}

theorem leaves_settleC (l : List (Run G)) (c : ℕ) (a : Run G) {n k} {p : Steps G (Kept G)} (hp : Shape n k p.run) :
    Leaves (fun r => ∃ b, r.2.runs = l.set c b ∧ b.party = a.party ∧ b.dg = a.dg ∧ Waits n b ∧ (r.1 = none → b.wait = none ∧ b.kept = a.kept))
      (ofCoins (World.settle (F := F) (realC ρ s) ⟨l, [], [], []⟩ c a p)) := by
  rw [World.settle, ofCoins_seq]
  refine leaves_bind (hp.leaves _) ?_
  rintro ((_ | kept) | ⟨m, f⟩) h
  · exact ⟨_, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩
  · show ∃ b, _
    rw [if_neg (show ¬ (realC (F := F) ρ s).stops a kept from id)]
    exact ⟨_, rfl, rfl, rfl, nofun, nofun⟩
  · refine ⟨_, rfl, rfl, rfl, ?_, nofun⟩
    rintro _ _ ⟨⟩
    refine ⟨h.1, fun e => ?_, _, h.2.2⟩
    rcases e' : m.echo with _ | x
    exacts [rfl, absurd e (h.2.1 x e').2.2]
theorem sends_firstC (D : Scene G) (j : Party G) : (∀ x, ∃ m f, (D.partyC j x).run = .ask (.send m) f) ∧
    ∀ c, ∃ m f, (newcomer (G := G) j c).run = .ask (.send m) f := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩
theorem leaves_startC (hρ : ρ.Ok) (j t W) (h : Parties G) : Leaves (fun r => r.1 = none ∧ r.2.runs = h.runs ∨
    r.1.isSome ∧ ∃ a, r.2.runs = h.runs ++ [a] ∧ a.party = j ∧ a.dg = (t, []) ∧ a.kept = none ∧ Waits 0 a)
      (ofCoins (partiesC (F := F) ρ s (.start j t W) h)) := by
  rw [partiesC, Parties.run, ofCoins_fmap, answerC]
  refine leaves_map (iteInduction (motive := fun p => Leaves _ (ofCoins p)) (fun c => ?_) fun _ => Or.inl ⟨rfl, rfl⟩)
  rw [ofCoins_seq]
  refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_
  rintro (x | _) -
  swap; · exact Or.inl ⟨rfl, rfl⟩
  have key (p : Steps G (Kept G)) (hp : Shape 0 0 p.run) (e : ∃ m f, p.run = .ask (.send m) f) (a : Run G) (ha : a.kept = none) :
      Leaves (fun r => r.1.isSome ∧ ∃ b, r.2.runs = h.runs ++ [b] ∧ b.party = a.party ∧ b.dg = a.dg ∧ b.kept = none ∧ Waits 0 b)
        (ofCoins (World.settle (F := F) (realC ρ s) ⟨h.runs ++ [a], [], [], []⟩ h.runs.length a p)) := by
    have := leaves_settleC (F := F) (ρ := ρ) (s := s) (h.runs ++ [a]) h.runs.length a hp
    obtain ⟨m, f, e⟩ := e
    rw [World.settle, e] at this ⊢
    obtain ⟨b, h1, h2, h3, h4, -⟩ := this
    refine ⟨rfl, b, by simpa using h1, h2, h3, ?_, h4⟩
    have := congrArg (·[h.runs.length]?) h1
    simp only [List.getElem?_set_self (show h.runs.length < (h.runs ++ [a]).length by simp), Option.some.injEq] at this
    rw [← this]; exact ha
  refine leaves_mono (key _ ?_ ?_ ⟨j, (t, []), x, 0, none, 0, none, none⟩ rfl) fun r q => .inr ⟨by simpa using q.1, q.2⟩
  · split_ifs
    exacts [(shapesC G ρ _ t j hρ c.1).1 x, (shapesC G ρ _ t j hρ c.1).1 x, (shapesC G ρ s t j hρ c.1).2 _]
  · split_ifs
    exacts [(sends_firstC _ j).1 x, (sends_firstC _ j).1 x, (sends_firstC (scene ρ s t) j).2 _]
theorem leaves_stepC {c r held v y} {h : Parties G} {a e f} (ha : h.runs[c]? = some a) (hw : a.wait = some (e, f)) {n} (hn : Waits n a) :
    Leaves (fun u => ∃ b, u.2.runs = h.runs.set c b ∧ b.party = a.party ∧ b.dg = (a.dg.1, r :: a.dg.2) ∧ Waits (n + 1) b ∧
      (u.1 = none → b.wait = none ∧ b.kept = a.kept)) (ofCoins (partiesC (F := F) ρ s (.step c r held v y) h)) := by
  obtain ⟨-, -, k, hk⟩ := hn e f hw
  simp only [partiesC, ha, hw, Parties.run]
  rw [ofCoins_fmap]
  exact leaves_map (leaves_mono (leaves_settleC h.runs c _ (hk _)) fun u ⟨b, h1, h2, h3, h4, h5⟩ =>
    ⟨b, h1, h2, h3, h4, fun q => h5 (by simpa using q)⟩)
theorem step_idleC {c r held v y} {h : Parties G} (hw : ∀ a ∈ h.runs[c]?, a.wait = none) :
    partiesC (F := F) ρ s (.step c r held v y) h = pure (none, h) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [partiesC, ha]
  · simp only [partiesC, ha, hw a ha]
theorem pass_idleC {c v} {h : Parties G} (hw : ∀ a ∈ h.runs[c]?, a.kept = none) : partiesC (F := F) ρ s (.pass c v) h = pure (none, h) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [partiesC, ha]
  · simp only [partiesC, ha, hw a ha, Option.isSome_none, Bool.false_eq_true, false_and, and_false, if_false]
theorem leaves_passC (c v) (h : Parties G) : Leaves (·.2.runs = h.runs) (ofCoins (partiesC (F := F) ρ s (.pass c v) h)) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [partiesC, ha]; exact rfl
  simp only [partiesC, ha]
  split_ifs
  · rw [ofCoins_fmap]; exact leaves_map (leaves_all _ fun r => by dsimp only; split_ifs <;> rfl)
  · exact rfl
theorem leaves_baseC (x) (h : Parties G) : Leaves (·.2.runs = h.runs) (ofCoins (partiesC (F := F) ρ s (.base x) h)) := by
  rw [partiesC, ofCoins_fmap]; exact leaves_map (leaves_all _ fun _ => rfl)
end MoulinUnaided.EngineWire.Apart
