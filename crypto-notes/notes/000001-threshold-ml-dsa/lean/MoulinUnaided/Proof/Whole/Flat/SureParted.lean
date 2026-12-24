import Moulin.Proof.Majority.Sure.LastParted
import Moulin.Proof.Signer.U.GClash
import MoulinUnaided.Proof.Whole.Flat.BookStart
import MoulinUnaided.Proof.Whole.Flat.PadEnter
import MoulinUnaided.Proof.Whole.Flat.SimBase
import MoulinUnaided.Proof.Whole.Flat.SimGate
import MoulinUnaided.Proof.Whole.Flat.SimTop
import MoulinUnaided.Proof.Whole.Flat.SureList
import MoulinUnaided.Proof.Whole.Flat.SureTwo
import MoulinUnaided.Proof.Whole.Flat.UpEnter
import MoulinUnaided.Proof.Whole.Flat.UpTurn
import MoulinUnaided.Proof.Whole.Flat.WorldReply
open Common.Hop Moulin.Proof MoulinUnaided.Whole.StrongWin.Flat
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Listed
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Engine.Shared.Sides (wider starts replies audits gates)
open MoulinUnaided.Whole.StrongWin.Flat (Match Lists law_leaves couples_right onPlea)
open Moulin.Proof.FirmUp (Book Entry Plea pointOf fixed_given)
open Moulin.Proof.Real.Firm (adds)
open Shared.Gauss.Tool
variable {G : Setup} {α : Type} {k : Places} {x : Fin 128} {l l' : Book}

theorem lists_step {z : St G} {w} (h : Rel k x z w) (L : StrongWin.Flat.Lists w.1 l l') (y : Ask G) : StrongWin.Flat.Lists w.1 (noted y z l) (lined y w l') := by
  rcases y with ((((⟨y, o⟩ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _)
  case move.base.inl.up =>
    cases y
    case turn c y =>
      simp only [noted, lined]
      split_ifs with s
      · rcases e : w.1.waves[c]? with _ | ⟨b, r⟩ <;> rw [List.getD_eq_getElem?_getD, e] at s
        · cases s
        · cases s; exact lists_turn L h.later.1 h.later.2.1 e y
      · exact L.left _ _
    all_goals exact L
  all_goals exact L
def Ends (last : α → State G → Book → X Bool) (name : (ℕ → ℕ) → α → α) : Prop := ∀ O a (z : State G), ∃ of, ∀ (m : Marks G) x t l l',
  Seven m.gates x z t → (of < m.gates.countP (·.makes) → lineOf z of = x) → m.Sees z → StrongWin.Flat.Lists m l l' → fixed O (last a z l) true ≤ fixed O (last (name (rank m.recs) a) (t true) l') true
theorem costs {nb} {last : α → State G → Book → X Bool} {idle : Fin 128 → Party G × Moulin.Engine.Task (eng G)} {name} (ok : G.Ok)
    (hi : ∀ x ∈ lines k, Idle x (idle x)) (ends : Ends last name) (B) :
    (flat k nb last true).chance B ≤ ∑ x ∈ lines k, (line nb last x).chance ((apart k nb (idle x) x name).run B) := by
  have base := simBase (nets upNet) (relays upRelay) (turns upTurn) looks
  have keeps (x) (hx : x ∈ lines k) (g) : ∀ y, Stays k x g nb (idle x) y
    | .move (.base y) => (base G k x g nb _ (hi x hx)).1 y
    | .move (.start j t) => simStart starts G k x g nb _ (hi x hx) j t
    | .move (.audit c) => (simAudit aims_hold audits G k x g nb _ (hi x hx)).1 c
    | .move (.coin e d) => (base G k x g nb _ (hi x hx)).2.1 e d
    | .move (.pass c v) => simGate (enters upEnter) aims_hold wider gates G k x g nb _ (hi x hx) c v
    | .move (.reply c r held off) => simReply wider replies audits G k x g nb _ (hi x hx) c r held off
    | .move .look => (simAudit aims_hold audits G k x g nb _ (hi x hx)).2
    | .oracle p => (base G k x g nb _ (hi x hx)).2.2 p
  have : ∀ z, Countable ((flat k nb last true).V z) := fun
    | .inl z => (by cases z <;> infer_instance : Countable (Ora.Ans z))
    | .inr (.inl _) => (inferInstance : Countable (Moulin.Engine.Val (eng G)))
    | .inr (.inr _) => (inferInstance : Countable CrsLayer.Block)
  rw [← sum_coe_sort]
  simp only [chance_eq]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (lazy_le_sum _ _ _ fun g => ?_)
  choose key hp using ends (Table.ora g)
  let pick (a : α) (z : State G) : lines k := if h : lineOf z (key a z) ∈ lines k then ⟨_, h⟩ else ⟨_, k.any_mem⟩
  refine (two_flat k g nb last B).trans_le ((val_le_sum _ (f' := fun x a z => if pick a (seven z.1.2.2) = x then win g last a z else 0)
    (fun a z => by simp) ..).trans (sum_le_sum fun x _ => le_trans ?_ (two_line k g nb last x.1 ok _ (hi x x.2) name B)))
  refine val_le_rel (fun z w => Rel k x.1 z.1 w.1 ∧ StrongWin.Flat.Lists w.1.1 z.2 w.2) (fun a z w h => ?_) (fun y z w F F' h le => ?_) _ _ _
    ⟨rel_init x, nofun⟩
  · split_ifs with e
    · exact hp a _ _ _ _ _ _ h.1.later.1 (fun lt => by rw [← e]; simp only [pick, dif_pos (h.1.later.1.1.low h.1.early lt)])
        h.1.later.2.1 h.2
    · exact zero_le
  · unfold step' both'
    rw [avg_map', avg_map']
    refine couples_right (keeps x x.2 g y z.1 w.1 h.1) _ _ fun a b ⟨⟨e, r⟩, hb⟩ => ?_
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    have k := law_leaves (route_grows (x := x.1) k (idle x) y w.1.1) _ o ho
    obtain ⟨_, _⟩ := a
    cases e
    exact le _ _ _ ⟨r, fun e' he => let ⟨e, hm, q⟩ := lists_step h.1 h.2 y e' he; ⟨e, hm, q.grow k⟩⟩
theorem ends_firm (b) : Ends (FirmUp.verdict (G := G) b) onPlea := fun O a z => by
  have key (no : ℕ) (L : Party G × StoredShare → X Bool) : z.stored[no]? = none → fixed O (z.stored[no]?.elim (pure false) L) true = 0 := fun e => by
    simp [e, show ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b from fun _ => rfl]
  rcases a with ⟨no, f⟩ | ⟨no, k⟩ <;> cases e : z.stored[no]? with
  | none => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => (key no _ e).trans_le zero_le⟩
  | some y =>
    refine ⟨y.2.of, fun m x t l l' ⟨M, H⟩ hx sees L => ?_⟩
    have w := M.on (M.recs y (List.mem_of_getElem? e)) (hx (M.key_lt (M.recs y (List.mem_of_getElem? e))))
    simp only [FirmUp.verdict, onPlea, sees.2.1, e, (H true).place M e w, Option.elim]
    first
    | exact le_of_eq rfl
    | refine bind_le O _ fun A => bind_le O _ fun s => ?_
      simp only [Box.fixed_bind, fixed_given, PMF.pure_bind]
      refine pure_le O fun ⟨p, hp, n⟩ => ⟨p, hp, n.imp_left fun n q => n ?_⟩
      obtain ⟨e', he, pe⟩ := List.mem_filterMap.1 q
      obtain ⟨he, c⟩ := List.mem_filter.1 he
      obtain ⟨c1, c2, c3⟩ := of_decide_eq_true c
      obtain ⟨d, hd, k⟩ := L e' he
      obtain ⟨-, k1, k2, k3, k4, k5⟩ := k.same
      refine List.mem_filterMap.2 ⟨d, List.mem_filter.2 ⟨hd, decide_eq_true ⟨k.mark c1, ?_, k4 ▸ c3⟩⟩, ?_⟩
      · obtain ⟨r, g, h1, h2, h3, h4⟩ := k.wave
        obtain ⟨⟨g', e1, e2⟩, sd⟩ := w
        rw [sees.1, List.getElem?_map] at h1
        obtain ⟨a, -, h1⟩ := Option.map_eq_some_iff.1 h1
        obtain ⟨s1, rfl⟩ := Prod.mk.inj h1
        exact h3.trans (((M.keys g (List.mem_of_getElem? h2) g' (List.mem_of_getElem? e1)).2
          ⟨(Gates.side_of h2).symm.trans (s1.trans (sd.symm.trans (Gates.side_of e1))), h4.symm.trans (c2.trans (Gates.record_of e1 e2))⟩).trans e2)
      · simpa only [pointOf, k1, k2, k3, k5] using pe
theorem ends_sure (b) : Ends (StrongWin.verdict (G := G) b) onPlea := fun O a z =>
  let ⟨x, h⟩ := ends_firm b O a z; ⟨x, fun m y t _ _ s hy sees L => h m y t _ _ s hy sees (lists_marked L s sees)⟩
theorem splits : Splits := fun _ _ _ _ ok hi b => costs ok hi (ends_sure b)
end MoulinUnaided.Whole.Marking.Spot.Listed
