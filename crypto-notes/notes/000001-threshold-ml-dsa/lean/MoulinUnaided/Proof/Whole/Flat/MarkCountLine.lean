import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Shared.MarkCountTop
import MoulinUnaided.Proof.Shared.MarkTop
import MoulinUnaided.Proof.Whole.Committees.MarkCountMove
import MoulinUnaided.Proof.Whole.Committees.MarkCountTop
import MoulinUnaided.Proof.Whole.Flat.CountBase
import MoulinUnaided.Whole.OwnCoins
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Any
variable {G : Setup} {F : Face G} {ι X : Type}
theorem layer_once {strict name gate whole early nb μ} (x : Act (upper F)) (u : Book G ι) :
    Law.Calls (Tell.heavy (X := X)) (layer strict name gate whole early nb μ x u) x.heavy.toNat := by
  have one (hx : ¬ marks (fun _ => true) x) :
      Law.Calls (Tell.heavy (X := X)) (layer strict name gate whole early nb μ x u) 1 :=
    layer_costs (a := false) (l := false) (b := true) (g := false) (z := false) (fun _ => rfl) rfl
      (fun y h l => by cases y <;> first | rfl | exact absurd rfl l | cases h) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx u
  rcases x with ((_ | _) | _ | _ | _ | _ | _ | _) | _
  any_goals exact one nofun
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end MoulinUnaided.Whole.CrsLayer.Any

namespace MoulinUnaided.Whole.Real.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World advance)
open MoulinUnaided.Whole.CrsLayer (Cell2 Supply Written)
open Moulin.Engine.Pace
open Moulin.Proof.Mark (plain coined enter keyedCall coined_spends tosses draws_tosses spends_le spends_then spends_via spends_serve serve_still)
open MoulinUnaided.Whole.Parts.Mark (Face inner_still)
open MoulinUnaided.Whole.Committees.Mark (members cap cap_le load_le around_calls draws_keyed apart_least members_eq)
open _root_.Common (onBelow onSide)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α : Type} {m : ℕ}
attribute [local irreducible] cap

variable (k : Kit G) (last : α → State G → X Bool)
theorem move_spends {D : ℕ} (hD : 192 * 16384 + 1 ≤ D) (u y w) (h : Pace.Waits D w.1.runs) :
    Law.Spends keyedCall (move k last u y w) (load D 128 y) fun r _ => Pace.Waits D r.1.2.runs :=
  coined_spends (P := fun z : _ × World (eng G) => Pace.Waits D z.2.runs) _ (around_calls last _ _)
    (Engine.Shared.cost_answer (F := Mark.Face G) hD (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ u y h) _

theorem unbounded (u d z) (hn : 0 < G.n) (hb : 0 < k.nb) : ∃ y w, ¬ Law.Calls keyedCall (move k last u y (w, z)) d := by
  let r : Common (eng G) := ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
  refine ⟨.reply 0 r 0 0, ⟨[⟨⟨0, hn⟩, (⟨.make 0⟩, [r]), ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, none, 0,
    some (none, fun _ => tosses _ (d + 1)), none⟩], [], [], []⟩, ?_⟩
  rw [move, show ∀ w, Engine.Shared.answer (F := Mark.Face G) (rules G k.nb) (fun _ => u) _ (.reply 0 r 0 0) w =
      Moulin.Engine.answer (rules G k.nb) noStr _ (.reply 0 r 0 0) w from fun _ => rfl,
    Moulin.Engine.answer, show own k (.reply 0 r 0 0) _ = some (⟨0, hb⟩, false) from dif_pos hb]
  simp only [List.getElem?_cons_zero]
  rw [if_pos ⟨nofun, nofun⟩, if_neg nofun]
  exact draws_keyed last _ _ _ (draws_tosses _ _) _ _ d.lt_succ_self
attribute [local irreducible] Pace.Draws Moulin.Engine.drawn advance in
theorem start_draws (u j t w) (ok : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (lt : w.1.runs.length < k.nb)
    (no : t.to.isSome → w.1.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.coins) (l : m < 3044422) :
    ¬ Law.Calls keyedCall (move k last u (.start j t) w) m := by
  rw [move, show Engine.Shared.answer (F := Mark.Face G) (rules G k.nb) (fun _ => u) _ (.start j t) w.1 =
      Moulin.Engine.answer (rules G k.nb) u _ (.start j t) w.1 from rfl,
    Moulin.Engine.answer, if_pos ⟨ok, hj, lt, fun h => no h.2⟩,
    show own k (.start j t) w.1 = some (⟨_, lt⟩, false) from dif_pos lt]
  exact draws_keyed last _ _ _ (Draws.drawn j) _ _ l
omit k last in
theorem needed : Needed := fun G α k last u => by
  refine ⟨fun d z => unbounded k last u d z, fun j t w ok hj lt no => start_draws k last u j t w ok hj lt no (by norm_num),
    fun c v e z b t h d l => ?_⟩
  unfold Moulin.Proof.Mark.enter
  split
  · rw [if_pos t]
    obtain ⟨π, hπ⟩ := (unif (Streams G (Auth Moulin.Fp) × Streams G (Vec 5 Common.Fq))).support_nonempty
    exact fun v => apart_least _ _ _ _ d (members_eq _ h ▸ l) (v.2 0 π hπ)
  · rename_i n; split at b; exacts [(n _ _ _ _ ‹_›).elim, nomatch b]

variable (l : Places)
theorem over_spends (x t) (h : Pace.Waits cap t.2.1.runs) : Law.Spends (onSide keyedCall) ((overK l k last).host x t)
    (x.heavy.toNat * cap) fun r _ => Pace.Waits cap r.2.2.1.runs := by
  have read (u) (o : Option CrsLayer.Block) : Law.Spends (onSide keyedCall) (o.elim (call
      (R := Two (Cell2 (eng G)) (Two (fun _ : Draw (Name k) Unit => ℕ) Ora.Ans)) (Sum.inl (Sum.inr u))) pure) 0 fun _ _ => True := by
    cases o
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  have step (u y) (w : World (eng G) × (ProtocolLayer.bound true last).σ) (hw : Pace.Waits cap w.1.runs) : Law.Spends (onSide keyedCall)
      ((move k last u y w).via fun z => call (R := Two (Cell2 (eng G)) (Two (fun _ : Draw (Name k) Unit => ℕ) Ora.Ans)) (Sum.inr z))
      (y.heavy.toNat * cap) fun r _ => Pace.Waits cap r.1.2.runs :=
    spends_via (c := keyedCall) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
      (spends_le (move_spends k last cap_le u y w hw) (load_le y))
  refine Law.spends_map.2 (spends_serve
    (I := fun w : World (eng G) × (ProtocolLayer.bound true last).σ × Option (Supply ∅ (eng G)) × Written => Pace.Waits cap w.1.runs)
    (fun y w hw => ?_) (CrsLayer.Any.layer_once ..) h)
  cases y with
  | move y => exact Law.spends_map.2 (step _ y (w.1, w.2.1) hw)
  | start j t u =>
    refine spends_then (read ..) (fun c _ => ?_) (zero_add _).le
    cases u
    exacts [Law.spends_map.2 (step _ _ (w.1, w.2.1) hw),
      spends_then (read ..) (fun b _ => Law.spends_map.2 (step _ _ (w.1, w.2.1) hw)) (zero_add _).le]
  | ask p => exact ⟨Nat.zero_le _, fun _ => hw⟩
  | fix e d v => exact hw
  | last => exact hw
  | block u => exact spends_then (m := 0) (read ..) (fun _ _ => hw) (Nat.zero_le _)
  | ring u => cases u <;> exact spends_then (m := 0) (read ..) (fun _ _ => hw) (Nat.zero_le _)
  | lead m => exact hw
def Paced (n : Fin 1) (z : (family l k last).Λ.σ n) : Prop := Pace.Waits cap z.1.2.1.runs
theorem line_spends (n x z) (h : Paced k last l n z) : Law.Spends (onSide (onBelow keyedCall))
    (lineK l k last n x z) (x.heavy.toNat * cap) fun r _ => Paced k last l n r.2 := by
  refine Law.spends_map.2 ?_
  rw [inner_still, Moulin.Proof.Mark.serve_still]
  exact Law.spends_map.2 (spends_via (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (over_spends k last l x z.1 h))
end MoulinUnaided.Whole.Real.Mark
