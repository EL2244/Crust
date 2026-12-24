import Graupel.Keygen.Joins.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.Own.Opens
/-! # Both games with tests as calls, and the number of tests -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open Links.Own (via_mapM rows)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

theorem own_forget (s x u) : (ownP (RX := RX) J loads F Q L n s x u).via (forgetO _) = host J loads F Q L n s x u := by
  obtain ⟨⟨w, k⟩, p⟩ := u
  have net (x) : ((fun r => (r.1, r.2, p)) <$> netP (RX := RX) J loads F Q L n s x (w, k)).via (forgetO _) =
      (fun r => (r.1, r.2, p)) <$> Named.host J.wider (Program.rules T N C R n) L s (Later J loads F Q) x (w, k) := by
    rw [via_map, host_forget]
  rcases x with ((y | _ | _ | _ | ⟨c, v, tags⟩ | _ | _) | _) | _
  case inl.inl.base =>
    rcases y with (y | y | ⟨s, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩ | y) | y
    case inl.name => rfl
    case inl.within.inr.inr.inr.begin =>
      rw [ownP, host]
      cases p (s, i)
      exacts [rfl, net _]
    all_goals exact net _
  case inl.inl.pass =>
    rw [ownP, host]
    rcases w.2.2.1.runs[c]? with _ | a
    · rfl
    dsimp only [Option.elim_some]
    rcases e : a.kept with _ | y
    · rw [if_neg (by simp)]; rfl
    rcases e' : y.out with _ | o
    · rw [if_neg (by simp [e'])]; simp only [Option.bind_some, e']; rfl
    simp only [Option.bind_some, e', Option.map_some, Option.isSome_some, true_and, Probed.Bare, and_assoc, rows, e, Option.elim_some]
    split_ifs
    swap; · rfl
    rw [via_map, via_via, via_mapM, bind_pure_comp]
    congr 2; funext j
    unfold test expected; dsimp only; split_ifs <;> rfl
  all_goals exact net _
theorem tests_own (h : N ≤ 128) (s x u) : (ownP (RX := RX) J loads F Q L n s x u).Calls (isTestO _) (256 * (message x).toNat) := by
  unfold ownP; split
  · rename_i c _ _ w k p
    cases w.2.2.1.runs[c]? with
    | none => trivial
    | some a =>
      refine .ite (Prog.Calls.map ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_mapM (fun _ => tests_test ..) _)).mono ?_)) trivial
      have : #(univ.erase a.party) ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
      show 1 * (_ * 1) ≤ 256 * 1
      rw [length_sort]
      omega
  · trivial
  · split
    exacts [(tests_host ..).map, trivial]
  · exact (tests_host ..).map
attribute [local irreducible] constants in
theorem opens : Opens := fun T N C R J loads α F Q L n X υ RX H A => by
  refine ⟨?_, opened_forget .., fun m h hA => ?_⟩
  · rw [opened, ownOpened, via_bind, constants_via]
    refine congrArg _ (funext fun s => ?_)
    rw [via_bind, via_serve, funext₂ (own_forget L n s)]
    exact congrArg _ (funext fun r => ((via_map ..).trans (congrArg _ (left_forget (Later J loads F Q) _))).symm)
  have hA (y) : (A y).Calls message m := (hA y).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id
  exact ⟨(Apart.constants_free _).bind_le (b := 256 * m) (fun s => Prog.Calls.bind_le (a := 256 * m) (b := 0)
    (Prog.Calls.serve (tests_own L n h s) (hA _) _) (fun _ => (tests_left _ _).map) le_rfl) (by simp), tests_opened _ _ _ _ hA⟩
end Graupel.Keygen.Links.Joins.Own
