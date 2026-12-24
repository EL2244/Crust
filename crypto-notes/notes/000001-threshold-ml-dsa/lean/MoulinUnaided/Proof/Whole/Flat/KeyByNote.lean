import MoulinUnaided.Proof.Whole.Flat.KeyByTwo
import MoulinUnaided.Proof.Whole.Flat.KeyLanes
open Common.Hop MoulinUnaided.Whole.Lines.KeyPairs
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads)
open MoulinUnaided.Whole.CrsLayer (Watched watch shut)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern)
open MoulinUnaided.Whole.Lines.KeyPairs (Takes spare)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine (Digest Echo)
variable {G : Setup} {β γ : Type} {l : Places} {g : Table G} {nb : ℕ} {x z : Fin 128} {idle : Party G × Moulin.Engine.Task (eng G)}

theorem couples_yields {p : PMF β} {y : Ask G} {P : Reply y × Marks G → Prop} {X} {w : Marks G × (Bool → St G)} {R}
    (h : Couples p (both l X g nb idle y w) R) (k : Kinds.Yields P (route l idle X y w.1)) :
    Couples p (both l X g nb idle y w) fun a b => R a b ∧ P (b.1, b.2.1) := fun F F' le => by
  refine (h F (fun b => if P (b.1, b.2.1) then F' b else ⊤) fun a b r => ?_).trans ?_
  · split_ifs with e
    exacts [le a b ⟨r, e⟩, le_top]
  rw [both, avg_map', avg_map']
  exact k.val (sides l g nb) (F := fun b t => if P (b.1, b.2) then F' (b.1, b.2, t) else ⊤) (F' := fun b t => F' (b.1, b.2, t))
    (fun b t e => (if_pos e).le) w.2

def Plain (y : Ask G) : Prop := (∀ c r held off, y ≠ .move (.reply c r held off)) ∧ ∀ c v, y ≠ .move (.pass c v)
theorem noted_plain {y : Ask G} (h : Plain y) (o s s' τ) : noted z y o s s' τ = τ := by
  rcases y with (_ | _ | _ | _ | _ | _ | _) | _
  case move.pass => exact absurd rfl (h.2 _ _)
  case move.reply => exact absurd rfl (h.1 _ _ _ _)
  all_goals rfl
theorem val_plain {p : Both G β} (h : Only (fun q => Plain q.2) p) (F) (t τ) :
    Hop.val (watched l g nb z) F p (t, τ) = Hop.val (sides l g nb) (fun a t => F a (t, τ)) p t := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b (h b) t)
  | ask q k ih =>
    rw [val_ask, val_ask, watched, sides, avg_map', avg_map']
    refine congrArg _ (funext fun r => ?_)
    simp only [noted_plain h.1, ite_self]
    exact ih _ (h.2 _) _
theorem plain_send {s} {y : Ask G} (h : Plain y) : Only (fun q => Plain q.2) (send s y) := ⟨h, fun _ => trivial⟩
theorem plain_view (s) : Only (fun q => Plain q.2) (view (G := G) s) := (plain_send (by exact ⟨nofun, nofun⟩)).map _
theorem plain_after (m : Marks G) (s r relay y h) : Only (fun q => Plain q.2) (after m s r relay (up y h)) :=
  (plain_send (by exact ⟨nofun, nofun⟩)).bind fun _ => (plain_view s).bind fun _ => trivial
theorem plain_route {X} {y : Ask G} (h : Plain y) (m : Marks G) : Only (fun q => Plain q.2) (route l idle X y m) := by
  rcases y with ((((⟨y, hy⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact hy.elim | exact (plain_send h).map _ | exact plain_after m _ _ _ _ _ | skip
    · rw [route_wave]; split_ifs; exacts [trivial, (plain_after m _ _ _ _ _).map _]
    · exact (plain_view _).bind fun _ => (plain_view _).bind fun _ => trivial
  case move.start =>
    simp only [route]
    split_ifs
    · refine (plain_send (by exact ⟨nofun, nofun⟩)).bind fun o => ?_
      split_ifs
      exacts [(plain_send (by exact ⟨nofun, nofun⟩)).map _, trivial]
    · trivial
  case move.pass => exact absurd rfl (h.2 _ _)
  case move.reply => exact absurd rfl (h.1 _ _ _ _)
  case move.look => exact (plain_send h).bind fun _ => (plain_send h).bind fun _ => trivial
  all_goals exact (plain_send h).map _
theorem yields_after (m : Marks G) (s r relay y) : Kinds.Yields (·.2.gates = m.gates) (after m s r relay y) :=
  Kinds.Yields.bind _ fun _ => Kinds.Yields.bind _ fun _ => rfl
theorem yields_plain {X} {y : Ask G} (h : Plain y) (m : Marks G) : Kinds.Yields (·.2.gates = m.gates) (route l idle X y m) := by
  rcases y with ((((⟨y, hy⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact hy.elim | exact Kinds.Yields.any _ fun _ => rfl | exact yields_after m _ _ _ _ | skip
    · rw [route_wave]
      split_ifs
      · rfl
      · refine (yields_after m _ _ _ _).map fun a e => ?_
        dsimp only
        split_ifs
        · cases Gates.tries .. <;> exact e
        · exact e
    · exact Kinds.Yields.bind _ fun _ => Kinds.Yields.bind _ fun _ => rfl
  case move.start =>
    simp only [route]
    split_ifs
    · refine Kinds.Yields.bind _ fun o => ?_
      split_ifs
      exacts [Kinds.Yields.any _ fun _ => rfl, rfl]
    · rfl
  case move.pass => exact absurd rfl (h.2 _ _)
  case move.look => exact Kinds.Yields.bind _ fun _ => Kinds.Yields.bind _ fun _ => rfl
  all_goals exact Kinds.Yields.any _ fun _ => rfl
theorem yields_reply {X} (c r held off) (m : Marks G) : Kinds.Yields (·.2 = m) (route l idle X (.move (.reply c r held off)) m) :=
  Kinds.Yields.any _ fun _ => rfl
theorem yields_gate {X} (c v) (m : Marks G) :
    Kinds.Yields (fun b => (b.1.1.isSome → ∃ y ∈ m.runs[c]?, b.2 = m.pass y.1 y.2.2) ∧ (¬ b.1.1.isSome → b.2 = m))
      (route l idle X (.move (.pass c v)) m) := by
  simp only [route]
  cases m.runs[c]? with
  | none => exact ⟨nofun, fun _ => rfl⟩
  | some y =>
    simp only [Option.elim]
    split_ifs
    · exact ⟨nofun, fun _ => rfl⟩
    · exact Kinds.Yields.any _ fun a => ⟨fun e => ⟨y, rfl, if_pos e⟩, fun e => if_neg e⟩

theorem route_eq (y : Ask G) (m : Marks G) : Lines.KeyPairs.route l idle x z y m = route l idle (Lines.KeyPairs.Takes G x z) y m := by
  rcases y with ((((⟨y, hy⟩ | _ | _) | _) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up => cases y <;> rfl
  all_goals rfl
def sideOf (m : Marks G) : Ask G → Bool
  | .move (.reply c ..) | .move (.pass c _) => m.runs[c]?.elim false (·.1)
  | _ => false
theorem avg_sent (s : Bool) (q : Ask G) (f : Reply q → Marks G) (t τ) (F : Reply q × Marks G × (Bool → St G) × Watched (eng G) → ℝ≥0∞) :
    avg (lawWith (watched l g nb z) ((fun o => (o, f o)) <$> send s q) (t, τ)) (fun r => F (r.1.1, r.1.2, r.2)) =
      avg (lawWith (sides l g nb) ((fun o => (o, f o)) <$> send s q) t)
        fun r => F (r.1.1, r.1.2, r.2, if s then noted z q r.1.1 (t true) (r.2 true) τ else τ) := by
  rw [law_map, law_map, law_send, avg_map', avg_map', avg_map', show lawWith (watched l g nb z) (send s q) (t, τ) = _ from law_call _ _,
    watched, avg_map']
  cases s <;> rfl
theorem avg_paired (y : Ask G) (m t τ) (F) : avg (paired l g nb x z idle y (m, t, τ)) F = avg (both l (Lines.KeyPairs.Takes G x z) g nb idle y (m, t))
    fun r => F (r.1, r.2.1, r.2.2, if sideOf m y then noted z y r.1 (t true) (r.2.2 true) τ else τ) := by
  rw [paired, both, avg_map', avg_map', route_eq]
  by_cases h : Plain y
  · simp only [noted_plain h, ite_self]
    exact val_plain (plain_route h m) (fun a v => F (a.1, a.2, v)) t τ
  rcases y with (_ | _ | _ | _ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | _
  case move.reply => exact avg_sent _ _ (fun _ => m) t τ F
  case move.pass =>
    rcases e : m.runs[c]? with _ | y <;> simp only [route, sideOf, e, Option.elim]
    · rw [law_pure, law_pure, avg_pure, avg_pure]; rfl
    by_cases full : m.Full y.2.2
    · rw [if_pos full, law_pure, law_pure, avg_pure, avg_pure]
      simp [noted]
    · rw [if_neg full]; exact avg_sent _ _ _ t τ F
  all_goals exact absurd ⟨nofun, nofun⟩ h
end MoulinUnaided.Whole.Marking.Spot.Pairs
