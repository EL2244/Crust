import Rime.Estimates.Proof.ExpandA.Shape
import Rime.Estimates.Repair.Proof.Bound.Bound
import Rime.Estimates.Repair.Proof.ExpandA.ShapeBase
import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Bound Rime.Estimates.Repair.Bound
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
section
variable {p : Route} {r : ℕ}
  {ans : p.Data G → (x : Call T) → Prog (Dealt.Call T ⊕ (p.S.toDealt T C' ld r).Z) (Two Dealt.Call.Reply (p.S.toDealt T C' ld r).V) x.Reply}
variable (ans) in
def plantedAns (d : p.Data G × Key × Patch) : (x : Ask (Plain (T := T))) →
    Prog (Dealt.Call T ⊕ Spot ⊕ (p.S.toDealt T C' ld r).Z) (Two Dealt.Call.Reply (Side (p.S.toDealt T C' ld r).V)) (x.Reply Call.Reply)
  | .x a => if a.1 = d.2.1 then .ret (d.2.2 a.2.1 a.2.2) else .ask (.inr (.inl a)) fun u => .ret u.1
  | .send c _ => (ans d.1 c).via (streamed (p.homes T C' ld r) d.2.1)
variable (two : 2 ≤ p.width G)
  (off : ∀ d z, Plain (.ora z) → Off (fun y => ∃ z, y = .inr z ∧ (p.homes T C' ld r z).isSome) (ans d (.ora z)))
include off
theorem planted_send (d) (z : Ora T) (h) :
    plantedAns ans d (.send (.ora z) h) = right (V₀ := fun _ : Spot => Full) (ans d.1 (.ora z)) := via_off (off d.1 z h)
include two
theorem planted_reads (h : (p.S.toDealt T C' ld r).Reads Call.isOra Dealt.Call.isOra (fun s => p.data T C' ld s.2.2) ans (max · (p.width G))) :
    (planted p T C' ld r).Reads mark Dealt.Call.isOra (stored p) (plantedAns ans) (max · (p.width G)) := by
  refine ⟨fun s x e => ?_, fun t x k e => ?_⟩
  · cases x with
    | x a =>
      show (if a.1 = s.2.1 then _ else _) = _ <$> (if a.1 = s.2.1 then _ else _)
      split_ifs <;> rfl
    | send c _ =>
      refine (congrArg (fun q => _ <$> Prog.via _ q) (h.host s.1 c e)).trans ?_
      exact (congrArg (_ <$> ·) (Hop.via_map ..)).trans (Functor.map_map ..)
  · cases x with
    | x a =>
      unfold plantedAns; dsimp only; split_ifs
      exacts [trivial, ⟨le_max_of_le_right ((by omega : 1 ≤ 2).trans two), fun _ => trivial⟩]
    | send c u =>
      cases c
      case ora z => rw [planted_send off]; exact Still.Keygen.Shape.weigh_right (h.weigh t.1 _ k e)
      all_goals cases e
theorem planted_coded (h : CodedIf p.codes (fun x => x.isOra && decide (Plain x)) Dealt.Call.isOra ans (p.width G)) :
    CodedIf p.codes mark Dealt.Call.isOra (plantedAns ans) (p.width G) := fun Γ _ code ok => by
  obtain ⟨side, i, s⟩ := h Γ code ok
  refine ⟨codes (fun _ => code Full) side, fun u => fun
    | .inl _, v => v
    | .inr z, v => i (fun x e => u (.send x (of_decide_eq_true (Bool.and_eq_true_iff.1 e).2)) (Bool.and_eq_true_iff.1 e).1) z v,
    fun t x e => ?_⟩
  cases x with
  | x a =>
    refine .inr ?_
    unfold plantedAns; dsimp only; split_ifs
    exacts [trivial, ⟨rfl, (if_neg (by omega)).mpr ⟨by omega, fun _ => trivial⟩⟩]
  | send c u =>
    cases c
    case ora z =>
      rw [planted_send off]
      rcases s t.1 (.ora z) (Bool.and_eq_true_iff.2 ⟨rfl, decide_eq_true u⟩) with ⟨y, m, a, b, c⟩ | b
      · exact .inl ⟨y, m, a, by rw [b]; rfl, c⟩
      · exact .inr (Still.Keygen.Shape.right_map _ _ ▸ Last.ends_right (a := fun _ => false) b)
    all_goals cases e
end
theorem leads_planted {p : Route} (hp : p.Holds) (h : Keygen.Fit T C' ld w) (r : ℕ) :
    Leads (planted p T C' ld r) mark Dealt.Call.isOra (stored p) (p.fits ld ·.1) (max · (p.width G))
      (30 * (p.own G w + 1)) 1 (p.width G) True p.codes := by
  obtain ⟨-, -, Inv, -, b, c, -, d, -⟩ := hp.top.shape G T C' ld w r h
  obtain ⟨ans, a, off, co⟩ := hp.reads G T C' ld w r h
  have c' := planted_steps 1 (fun _ => le_rfl) (streamed_all _) c
  rw [show 1 * 30 + 30 * p.own G w = 30 * (p.own G w + 1) by ring] at c'
  refine ⟨_, (Inv ·.1), planted_reads (hp.top.two G) off a, c', planted_steps 0 (fun _ => le_rfl) (streamed_below _) d, fun s => b s.1,
    fun _ => ⟨planted_coded (hp.top.two G) off co, fun y hy => ?_⟩⟩
  cases y with
  | s x => exact ⟨.send (.ora (.s x)) nofun, rfl, rfl⟩
  | f y => exact ⟨.send (.ora (.f y)) nofun, rfl, rfl⟩
  | _ => cases hy
section
export Rime.Estimates.Wide (narrowAns narrow_reads narrow_steps forwards)
end
variable (C : Whole.Coding T)
def wideAns (_ : Unit) (x : Ask (Bare C)) := Prod.fst <$> (toWide C).host x ()
theorem wide_reads : (toWide C).Reads (Ask.isOra Whole.Ask.isOra) (Ask.isOra Call.isOra) (fun _ => ()) (wideAns C) id := by
  refine ⟨fun _ x _ => ?_, fun _ x k e => ?_⟩
  · rcases x with p | ⟨(y | rho) | x, h⟩
    exacts [rfl, rfl, (h rho rfl).elim, rfl]
  · rcases x with p | ⟨(y | rho) | x, h⟩
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, le_rfl, fun _ => trivial⟩, (h rho rfl).elim, nomatch e]
theorem passing (tl : Tools) {p : Route} (hp : p.Holds) : Passing p := by
  refine ⟨fun I Q α R o ok ask rd A v N h b n => forwards tl ⟨()⟩ (narrow_reads h) (narrow_steps _ _ fun x e => by show (o x).toNat ≤ 0; simp [e])
      (fun _ => trivial) (fun | .x _, _, u => (u rfl).elim | .send y _, _, u => ⟨Bool.toNat_le _, fun _ => trivial⟩) (fun _ _ => trivial) b n,
    fun G T => ⟨fun C A v N b n => ?_, fun C' ld w r A v N f b n => ?_⟩⟩
  · refine forwards tl ⟨()⟩ (wide_reads C) ⟨fun _ => trivial, fun x s u _ => ?_, fun _ _ _ => trivial⟩ (fun _ => trivial)
      (fun x s u => ?_) (fun _ _ => trivial) b n
    · rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
      · exact (u rfl).elim
      · exact (u rfl).elim
      · exact (u rfl).elim
      · cases x <;> first | exact f.elim | exact ⟨le_rfl, fun _ => trivial⟩
    · rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
      exacts [(u rfl).elim, (u rfl).elim, (u rfl).elim, ⟨Bool.toNat_le _, fun _ => trivial⟩]
  · obtain ⟨⟨s₀⟩, -, Inv, -, -, -, s, s', -⟩ := hp.top.shape G T C' ld w r f
    obtain ⟨ans, a, off, -⟩ := hp.reads G T C' ld w r f
    have := Bound.pass tl (L := planted p T C' ld r) ⟨(s₀, 0, 0)⟩ (planted_reads (hp.top.two G) off a)
      (planted_steps 0 (fun _ => le_rfl) (streamed_below _) s) (planted_steps 0 (fun _ => le_rfl) (streamed_below _) s') b n
    simpa only [one_mul, zero_mul, zero_add] using this
theorem host : Host := fun G T l s => by
  refine ⟨fun _ => rfl, fun z h => ?_, fun C => ⟨fun _ => rfl, fun _ _ => rfl, _, wide_reads C⟩⟩
  cases z
  case a rho => exact (h rho rfl).elim
  all_goals rfl
end Rime.Estimates.Repair.Wide
