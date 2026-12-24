import Common.Laws
import RangeKeys.Statement.Hashed
/-! # What the game with digests as names takes, shows and counts -/
noncomputable section
namespace RangeKeys.Witness.Moves
open Common ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G} (a : Rho × Mat) (s : Hashed.State B)

/-- A list with up to `f` corrupt places and distinct identities is sound. -/
theorem sound (L : Members B) (h : #L.bad ≤ G.f) (d : ∀ i j x, L.1 i = some x → L.1 j = some x → i = j) : L.Sound := ⟨h, d⟩
/-- Corrupt parties count toward each quorum. -/
theorem quorum (p : Party G → Prop) (h : G.N - G.f ≤ #{j | j ∉ G.C ∧ p j} + #G.C) : Quorum p := h
/-- A session on a sound list opens under a new name while fewer than the cap are open. -/
theorem opens (u : Front B) (κ x) (new : u.opened κ = none) (h : x.1.Sound) (room : #{k | u.opened k ≠ none} < B.most) : (u.begin κ x).opened κ = some x := by
  rw [Front.begin, if_pos ⟨new, h, room⟩]
  exact update_self ..
/-- Identity keys sign each string that is no vouch, and vouch for each list that is not sound. A step of an open session shows its reply. -/
theorem answers (j m x pk terms κ S t) :
    (Free B m → Hashed.host (X := X) a (.sign j m) s = (·, s) <$> call (R := Hashed.Below B X) (Sum.inr (j, m))) ∧
    (Foreign x → Prod.fst <$> Hashed.host (X := X) a (.other j x pk terms) s =
      named (.list x) >>= fun d => call (R := Hashed.Below B X) (Sum.inr (j, B.str d pk terms))) ∧
    ((s.opened κ).map (·.1.bad) = some S → Prod.fst <$> Hashed.host (X := X) a (.turn κ S t) s =
      (fun y => some y.1) <$> lots ((Full.host a (fun _ => ()) (t.move κ) (s.steps (B.inner κ S))).via (common (B.inner κ S)))) := by
  refine ⟨fun h => if_pos h, fun h => by simp [Hashed.host, h, signs], fun h => ?_⟩
  simp only [Hashed.host, if_pos h, Functor.map_map]
/-- A request counts against a forgery only if an honest party that holds it was asked to open or to answer on it. -/
theorem held_passed (f) : ∀ y ∈ s.held a f, y ∈ s.passed := fun _ h => (mem_filter.1 h).2.1
/-- **The last test.** Signatures that pass win if they outnumber the requests that count, and a clash of names wins. -/
theorem last_test : ∃ wins : Rho × Mat → Prop → Hashed.Forgery B → Hashed.State B → Prop,
    (∀ 𝒜 : Hashed.Adversary B X, Hashed.game 𝒜 = do
      let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
      let y ← ((𝒜 (a, fun j => (k j).1)).serve (Hashed.host a) .empty).via (Hashed.below fun j => (k j).2)
      let d : Dig ← call (R := Hashed.Point.Ans) (Sum.inr (Name.list (.inl y.1.L)))
      let ok ← onH (Hashed.passes a (fun j => (k j).1) y.1 d)
      pure (wins a ok y.1 y.2)) ∧
    ∀ a (ok : Prop) f s, ok ∧ #(s.held a f) < f.sigs.length ∨ s.clash → wins a ok f s := by
  refine ⟨fun a ok f s => ok ∧ #(s.held a f) < f.sigs.length ∨ s.clash, fun _ => ?_, fun _ _ _ _ => id⟩
  unfold Hashed.game
  congr! 14
end RangeKeys.Witness.Moves
