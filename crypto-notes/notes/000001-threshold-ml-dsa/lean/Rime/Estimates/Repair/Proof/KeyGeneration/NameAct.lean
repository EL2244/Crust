import Rime.Estimates.Repair.Proof.KeyGeneration.NameEqv
import Rime.Estimates.Repair.Proof.KeyGeneration.NameFrame
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} {r r' : Route T V} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ}
  {s : Box' T}
theorem eqv_settled (s : Box' T) : Eqv r r' (settled s) (settled s) := eqv_must _
theorem eqv_leadOf (s : Box' T) (C : PieceSet G) : Eqv r r' (leadOf s C) (leadOf s C) := eqv_bind (eqv_got _) fun _ => eqv_starOf ..
def plainOp : Op T → Prop | .pub _ | .coinDig | .toss .. | .send .. => False | _ => True
theorem Twin.act (h : Twin ld s r r' lv lv') (x : Op T) (hx : plainOp x) : Eqv r r' (Keygen.act C' ld lv s x) (Keygen.act C' ld lv' s x) := by
  have lo := h.lo; have hi := h.hi; have lo' := h.lo'; have hi' := h.hi'; have same := h.same
  have noisy {β : Type} (p : Prog (Ask G T.P) (Ask.Reply T.A) β) (i k) :
      Eqv r r' (up (p.via (Keygen.serves C' lv s i k))) (up (p.via (Keygen.serves C' lv' s i k))) := by
    refine eqv_up ?_
    simp only [via_via]; congr 1; funext y; exact h.serves ..
  have e1 : 1 ≤ lv := by omega
  have e1' : 1 ≤ lv' := by omega
  have e8 : ¬ 8 ≤ lv := by omega
  have e8' : ¬ 8 ≤ lv' := by omega
  have e9 : ¬ 9 ≤ lv := by omega
  have e9' : ¬ 9 ≤ lv' := by omega
  have e10 : ¬ 10 ≤ lv := by omega
  have e10' : ¬ 10 ≤ lv' := by omega
  have e13 : lv < 13 := by omega
  have e13' : lv' < 13 := by omega
  cases x with
  | pub _ | coinDig | toss | send => exact hx.elim
  | take j i V ct =>
    simp only [Keygen.act]
    refine eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_kemOf lo lo' same ..) fun _ => ?_
    unfold must; split
    · simp only [pure_bind]; refine eqv_map _ ?_; split
      · rename_i a e; exact h.pair _ _ _ _ _ (by have := List.find?_some e; simp at this; exact this.1) ‹_›
      · exact eqv_base same trivial
    · rfl
  | seen c =>
    simp only [Keygen.act]
    refine eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_discard (eqv_got _)) fun _ =>
      eqv_bind (eqv_up ?_) fun _ => eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_up (h.rho ..)) fun _ =>
      eqv_bind (eqv_up (h.expand _)) fun _ => rfl
    simp only [via_each]; congr 1; funext j; split
    · rfl
    · exact (via_call ..).trans ((same _ ‹_›).trans (via_call ..).symm)
  | opened x =>
    simp only [Keygen.act]
    refine eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_must _) fun _ =>
      eqv_bind (eqv_up ?_) fun _ => eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_must _) fun _ => rfl
    simp only [via_each, Hop.via_map]; congr 1; funext j; congr 1; split
    · rfl
    · exact h.image ..
  | _ =>
    simp only [Keygen.act, e1, e1', e8, e8', e9, e9', e10, e10', e13, e13', if_true, if_false, and_true, true_and]
    repeat' with_reducible (first
      | refine eqv_bind ?_ fun _ => ?_ | apply eqv_discard | apply eqv_map | (apply eqv_mapM; intro _)
      | exact eqv_pure _ | exact eqv_fail | exact eqv_got _ | exact eqv_must _ | exact eqv_sample _ | exact eqv_starOf ..
      | exact eqv_cell same (by with_unfolding_all exact True.intro) | exact eqv_base same (by with_unfolding_all exact True.intro)
      | exact eqv_triesOf same .. | exact eqv_drawOf lo lo' same ..
      | exact eqv_dealOf lo lo' same .. | exact eqv_kemOf lo lo' same .. | exact eqv_siOf lo lo' same .. | exact h.key _ _
      | exact eqv_hidAt lo lo' same _ hi hi' .. | exact eqv_settled _ | exact eqv_leadOf ..
      | exact h.bothF .. | exact noisy _ _ _ | split)
theorem answer_via {x : Op T} (o : x.isOra = false) (h : Eqv r r' (act C' ld lv s x) (act C' ld lv' s x)) :
    (answer C' ld lv x s).via r = (answer C' ld lv' x s).via r' := by
  rw [answer_refuse _ _ _ _ _ o, answer_refuse _ _ _ _ _ o, Hop.via_map, Hop.via_map]; congr 1
  unfold refuse; split
  · rfl
  · rw [Hop.via_map, Hop.via_map]; exact congrArg _ h
def ending (T : Signer G) (c : Win) (o : Option Dealt.Output) (s : Box' T) : Low T Bool :=
  if s.won then pure true else if s.lost then pure false else
    match o, s.group with
    | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    | _, _ => pure false
def initial (T : Signer G) (x : Key × Dig × Mat) : Box' T :=
  ⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
    none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩
theorem boxed_eq (c : Win) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (begin (unif _) (initial T)) (answer C' ld lv) (ending T c) := rfl
theorem verdict_via {Q : Type} {R : Q → Type} (c : Win) (hash : Bytes → Prog Q R Out) (e : (z : Q) → Prog Z V (R z)) (k l x m a b) :
    (verdict T c hash k l x m a b).via e = verdict T c (fun y => (hash y).via e) k l x m a b := by
  have p (y : Bytes) (m : Bytes) : (pointOf hash k m y).via e = pointOf (fun y => (hash y).via e) k m y := by
    unfold pointOf; cases Strong.sigDecode y with
    | none => rfl
    | some s => simp only [Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure]
  simp only [verdict, Hop.via_bind, p, Hop.via_pure]
theorem ending_via (h : ∀ y, r (.inl (.f y)) = r' (.inl (.f y))) (c : Win) (o : Option Dealt.Output) :
    (ending T c o s).via r = (ending T c o s).via r' := by
  unfold ending; split; · rfl
  split; · rfl
  split
  · rw [verdict_via, verdict_via]; congr 1; funext y; exact (via_call ..).trans ((h y).trans (via_call ..).symm)
  · rfl
end Rime.Estimates.Repair.Still.Keygen.NP
