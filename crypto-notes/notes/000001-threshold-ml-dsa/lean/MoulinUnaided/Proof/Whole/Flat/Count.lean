import Moulin.Proof.Majority.String.RowAfter
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Whole.Channels.LateNetCount
import MoulinUnaided.Proof.Whole.Committees.LinesCount
import MoulinUnaided.Proof.Whole.Flat.CountBase
import MoulinUnaided.Whole.Lines
open Common.Hop Moulin.Engine.Toss MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts.Shapes MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Whole.CrsLayer (upper marks)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
open Common (Nothing onBelow)
open MoulinUnaided.Whole.Marking (Marks)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ : Type} (l : Places)

abbrev ora (G : Setup) : Ask G → Bool := marks (F := ProtocolLayer.face G) Join.Ask.isOra
def Few (p : Both G β) (n : ℕ) : Prop := Law.Calls (fun y => ora G y.2) p 0 ∧ Law.Calls (fun y => !ora G y.2) p n
theorem Few.pure (b : β) (n : ℕ) : Few (G := G) (Pure.pure b) n := ⟨trivial, trivial⟩
theorem Few.map {p : Both G β} {n} (f : β → γ) (h : Few p n) : Few (f <$> p) n := ⟨Moulin.Engine.Toss.calls_map _ h.1, Moulin.Engine.Toss.calls_map _ h.2⟩
theorem Few.bind {p : Both G β} {f : β → Both G γ} (h : Few p 1) (h' : ∀ b, Few (f b) 1) : Few (p >>= f) 2 :=
  ⟨Moulin.Engine.Toss.calls_bind h.1 fun b => (h' b).1, Moulin.Engine.Toss.calls_bind h.2 fun b => (h' b).2⟩
theorem Few.ite {c : Prop} {_ : Decidable c} {p q : Both G β} {n} (a : Few p n) (b : Few q n) : Few (if c then p else q) n := by
  split <;> assumption
theorem Few.two {p : Both G β} (h : Few p 1) : Few p 2 := ⟨h.1, Moulin.Engine.Toss.calls_mono h.2 one_le_two⟩
theorem few_send (s : Bool) {y : Ask G} (h : ora G y = false) : Few (send s y) 1 :=
  ⟨⟨(congrArg Bool.toNat h).le, fun _ => trivial⟩, Bool.toNat_le _, fun _ => trivial⟩
theorem few_view (s : Bool) : Few (view (G := G) s) 1 := (few_send s rfl).map _
theorem few_after (m : Marks G) (s r relay) {y : Ask G} (h : ora G y = false) : Few (after m s r relay y) 2 :=
  (few_send s h).bind fun o => (few_view s).map fun v => (o, m.logged s r relay v.2.2)
theorem few_route (idle : Party G × Moulin.Engine.Task (eng G)) (x : Fin 128) {y : Ask G} (h : ora G y = false) (m : Marks G) :
    Few (route l idle x y m) 2 := by
  have both {δ ε : Type} {p q : Both G δ} {f : δ → δ → ε} (a : Few p 1) (b : Few q 1) : Few (p >>= fun u => q >>= fun v => pure (f u v)) 2 :=
    a.bind fun u => b.map (f u)
  rcases y with ((⟨⟨y, hy⟩ | _ | _⟩ | b) | ⟨j, t⟩ | _ | _ | ⟨c, v⟩ | _ | _) | p
  · cases y
    case net => exact .ite (.pure ..) ((few_after _ _ _ _ rfl).map _)
    case relay => exact few_after _ _ _ _ rfl
    case turn => exact few_after _ _ _ _ rfl
    case look => exact both (few_view _) (few_view _)
    all_goals exact ((few_send _ h).map _).two
  case move.start => exact .ite ((few_send _ rfl).bind fun o => .ite ((few_send _ rfl).map _) (.pure ..)) (.pure ..)
  case move.pass =>
    show Few (Option.elim _ _ _) _
    cases m.runs[c]?
    exacts [.pure .., .ite (.pure ..) ((few_send _ rfl).map _).two]
  case move.look => exact both (few_send _ rfl) (few_send _ rfl)
  all_goals exact ((few_send _ h).map _).two
variable (nb : ℕ) (last : α → State G → X Bool)
theorem ask_calls (z) : Law.Calls (ora G) (ask l nb last z) 1 ∧ Law.Calls (!ora G ·) (ask l nb last z) 0 := by
  rcases z with z | p | b
  · exact ⟨⟨le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩,
      le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · exact ⟨⟨le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩,
      le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩
theorem flat_calls (strict q s) (hq : ¬ ora G q) : Law.Calls (fun _ => true) ((flat l nb last strict).host q s) 2048 := by
  have S := CheckKeys.small (G := G) (last := fun (_ : α) _ => pure false) (fun _ _ => trivial) true
  refine Law.calls_mono (ProtocolView.Flat.host_calls (V := bound true last) (w := 1024) (o := Join.Ask.isOra) (fun y t => ?_)
    (fun u y v => cnt_on (fun _ _ => rfl) (fun v x => ?_) _ _ (gate_text (fun _ _ => le_rfl) _) y
      (fun _ _ => le_rfl) v) hq s) (by decide)
  · cases y
    exacts [S.calls (.base _) t, S.calls (.draw ..) t, S.calls (.enter ..) t]
  · rcases x with _ | _
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem passing : Passing := fun G α l nb last idle x name => by
  have steps (d : Ask G ⊕ Empty → Bool) (k j : ℕ) (up : ∀ q, ¬ ora G q → (d (.inl q)).toNat ≤ k) (le : j * 2048 ≤ k)
      (hj : ∀ z, Law.Calls (fun y => d (.inl y)) (ask l nb last z) j) :
      (apart l nb last idle x name).Steps (ora G) d (fun _ => True) (2 * k) := by
    refine ⟨fun _ => trivial, fun y s hy _ => Law.calls_iff.1 (Moulin.Engine.Toss.calls_map _ ?_), fun _ _ _ => trivial⟩
    have h := few_route l idle x (Bool.eq_false_iff.2 hy) s.1
    refine Lines.serve_calls (o := fun y : Bool × Ask G => ora G y.2) (fun q t hq => ?_) h.1 h.2
    obtain ⟨_ | _, q⟩ := q
    · refine Law.calls_mono (calls_via (k := j) (flat_calls l nb last false q t hq) fun y => ?_) le
      rcases y with e | z
      exacts [e.elim, Law.calls_mono (up_calls (hj z)) (Nat.mul_one j).ge]
    · exact Moulin.Engine.Toss.calls_map _ (calls_call _ (up q hq))
  refine ⟨⟨fun _ y => call (Sum.inl y), fun s y hy => ?_, fun t y k hy => ⟨hy, le_rfl, fun _ => trivial⟩⟩,
    steps _ 2048 1 (fun q hq => show (ora G q).toNat ≤ 2048 by simp [hq]) le_rfl fun z => (ask_calls l nb last z).1,
    steps _ 1 0 (fun q _ => Bool.toNat_le _) (by simp) fun z => (ask_calls l nb last z).2⟩
  rcases y with ((⟨⟨y, j⟩ | _ | _⟩ | b) | _ | _ | _ | _ | _ | _) | p <;> try cases hy
  · cases y <;> try cases hy
    rfl
  all_goals rfl
end MoulinUnaided.Whole.Lines
