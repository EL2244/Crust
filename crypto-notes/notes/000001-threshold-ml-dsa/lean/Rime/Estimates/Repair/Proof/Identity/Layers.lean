import Rime.Estimates.Repair.Model.Hedged
import Rime.Estimates.Repair.Proof.MoveCount
import Rime.Estimates.Repair.Statement.Identity
import Rime.Proof.Identity.Carry
open Common.Hop Rime.Estimates.Repair.Still.Identity
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
open Rime.Identity (carry beside alike_again)
variable {G : Setting} {T : Signer G}
theorem alike_quiet {Q α : Type} {R : Q → Type} {c : Q → Bool} {τ : (x : Q) → Prog Q R (R x)} (e : ∀ y, c y = false → τ y = call y)
    {p : Prog Q R α} (h : Law.Calls c p 0) : Alike p (p.via τ) := by
  induction p with
  | ret a => exact .refl _
  | draw q k ih => exact Alike.draw q fun b hb => ih b (h b hb)
  | ask x k ih =>
    have o : c x = false := by simpa using h.1
    show Alike _ ((τ x).bind _)
    rw [e x o]; exact Alike.ask _ fun r => ih r (by simpa using h.2 r)
def hedgePlain : (x : Wide.Ask (Wide.Plain (T := T))) →
    Prog (Wide.Ask (Wide.Plain (T := T))) (Wide.Ask.Reply (Call.Reply (T := T))) (x.Reply Call.Reply)
  | .send (.away i (.ack gid _)) _ => .draw (unif Key) fun r => call (Wide.Ask.send (Call.away i (.ack gid r)) nofun)
  | .send (.away i (.round V k j e _)) _ => .draw (unif Key) fun r => call (Wide.Ask.send (Call.away i (.round V k j e r)) nofun)
  | .send (.away i (.certify z V pub j secret tail _)) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Call.away i (.certify z V pub j secret tail r)) nofun)
  | .send (.away _ (.run ..)) _ => pure none
  | x => call x
theorem wide_hedged (C : Whole.Coding T) {B} (h : HedgedBoth (C := C) B) (i) :
    Alike ((Wide.toWide C).run B i) (((Wide.toWide C).run B i).via hedgePlain) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨(y | rho) | ⟨x, ok⟩, u⟩
  · exact .refl _
  · exact .refl _
  · exact (u rho rfl).elim
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem mat_hedged {B} (h : ∀ i, Alike (B i) ((B i).via hedgePlain)) : Hedged ((Wide.toMat T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨x, u⟩
  · exact .refl _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem faced {C : Whole.Coding T} {A} (h : HedgedBoth (C := C) A) : Hedged ((Wide.toMat T).run ((Wide.toWide C).run A)) :=
  mat_hedged (wide_hedged C h)
theorem rec_hedged {B : Attacker T} (h : Hedged B) : Hedged ((Whole.toRec T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  cases x
  case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
  all_goals exact .refl _

def aways : Still.Call T ⊕ Spot G → Bool := onBelow (· matches .away ..)
theorem marks_away [Caps] : Marks (T := T) aways 0 0 1 0 0 0 :=
  marks_none (fun _ => rfl) (fun _ => rfl) (fun _ _ => Bool.toNat_le _) (fun x h => by cases x <;> first | exact le_rfl | cases h)
    (fun _ _ _ => le_rfl) fun _ _ _ => le_rfl
variable [M : Caps] (lv : ℕ)
theorem act_quiet (x : Call T) (hx : ∀ i y, x ≠ .away i y) (s : Over G) : Law.Calls aways (act lv x s) 0 := by
  have m := marks_away (T := T)
  have one (y : Still.Call T) (h : aways (.inl y) = false) : Law.Calls aways (Moves.below y) 0 := calls_call _ (by rw [h]; exact le_rfl)
  cases x
  case away i y => exact (hx i y rfl).elim
  case ora z => exact Law.calls_map.2 (one _ rfl)
  case start i => exact Law.calls_map.2 (one _ rfl)
  case step k r => exact Law.calls_map.2 (one _ rfl)
  case request n k y => exact Law.calls_map.2 (calls_elim' (calls_pure _) fun _ => one _ rfl)
  all_goals dsimp only [act]
  case name p => exact calls_ite (Law.calls_map.2 (one _ rfl)) (calls_pure _)
  case recover i r =>
    exact calls_ite (Law.calls_mono (calls_checked m lv s r _ _ fun _ _ => Law.calls_map.2 (one _ rfl)) (by omega)) (calls_pure _)
  case publish k r q =>
    exact calls_ite (Law.calls_mono (calls_checked m lv s r _ _ (K := 0) fun _ _ => calls_elim' (calls_pure _) fun _ =>
      Law.calls_map.2 (calls_pairOf m ..)) (by omega)) (calls_pure _)
  case give n q ek =>
    split
    · split
      · split
        · exact Law.calls_mono (calls_give m lv _ ..) (by omega)
        · exact calls_pure _
      · exact Law.calls_mono (calls_give m lv _ ..) (by omega)
    · exact calls_pure _
  case take k r q l =>
    refine calls_ite (Law.calls_mono (calls_checked m lv s r _ _ (K := 0) fun gid s' => ?_) (by omega)) (calls_pure _)
    split
    · exact calls_add (n := 0) (m := 0) (calls_pairOf m ..) fun _ => calls_add (n := 0) (m := 0) (Law.calls_mono
        (calls_mapM' fun b _ => calls_offers m lv _ ..) (by simp)) fun _ => calls_add (n := 0) (m := 0) (one _ rfl)
          fun _ => calls_ite (Law.calls_map.2 (calls_cover m lv ..)) (calls_pure _)
    · exact calls_pure _
  case reload k r q b =>
    refine calls_ite (Law.calls_mono (calls_checked m lv s r _ _ (K := 0) fun gid s' => ?_) (by omega)) (calls_pure _)
    exact calls_ite (calls_pure _) (calls_ite (calls_elim' (calls_pure _) fun _ => Law.calls_map.2 (one _ rfl))
      (calls_add (n := 0) (m := 0) (calls_unshut m lv ..) fun _ => calls_elim' (calls_pure _) fun _ => Law.calls_map.2 (one _ rfl)))
  case other hm w wk =>
    exact calls_ite (Law.calls_mono (calls_add (m.gid hm w) fun _ => calls_ite (calls_pure _) (calls_labour m lv _ hm _ wk)) (by omega))
      (calls_pure _)
  case bare k y => exact Law.calls_map.2 (Law.calls_mono (calls_ite (m.bare _ 0 y) (calls_pure _)) (by omega))
theorem moves_hedged {A : Attacker T} (h : Hedged A) : Still.Identity.Hedged ((moves lv T).run A) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x (s : Over G) => ?_) (fun _ _ => .refl _) h i
  have plain (x : Call T) (hx : ∀ i y, x ≠ .away i y) : Alike ((call x).serve (moves lv T).host s)
      (((call x).serve (moves lv T).host s).via (Identity.beside Still.Identity.hedge)) := by
    rw [show (call x).serve (moves lv T).host s = (moves lv T).host x s from bind_pure ((moves lv T).host x s)]
    refine alike_quiet (c := aways) (fun y e => ?_) (calls_ite (Law.calls_map.2 ?_) (act_quiet lv x hx s))
    · rcases y with y | y
      · cases y <;> first | rfl | cases e
      · rfl
    · cases x <;> first | exact calls_pure _ | exact calls_call _ le_rfl
  cases x
  case away j x =>
    obtain ⟨vk, pa, aw, co, si, pr, sh, gi, ta, se, li, ma, ne, fa, _ | _⟩ := s
    all_goals cases x <;> first | exact .refl _ | exact alike_again _ _ | (rename_i V _ _ _ _; cases V <;> exact alike_again _ _)
  all_goals exact plain _ nofun
end Rime.Estimates.Repair.Identity
