import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.Agreement.OldSessOnceRel
import Rime.BoundSessions.Proof.KeyGeneration.OpenFactor
import Rime.Proof.OpenSessions.Plan
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Fit alone atop begin box_atop calls serve_fst via_call via_via width work)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law Low Op Op.Reply Op.isOra answer answer_calls ask ask_plain base hash route serve step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.Keygen.Opening (Both Img Pads calls_none init stem unif_fst weigh_via)
end Rime.BoundSessions.Agreement.Keygen.Opening
namespace Rime.BoundSessions.Agreement.Keygen.Opening
export Rime.BoundSessions.Keygen.Opening (Low' cases_low core_low core_world cut into into_plain keeps lift route rt_answer spot spot_inj)
end Rime.BoundSessions.Agreement.Keygen.Opening
namespace Rime.BoundSessions.Agreement.Sess
export Rime.Sess (Fit Low M answer ask base isOra own reads split step via_call work)
end Rime.BoundSessions.Agreement.Sess
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Opening
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
def ending (c : Event) (o : Option Dealt.Output) (s : Box' T) : Low T Bool :=
  if s.won then pure true else if s.lost then pure false else
    match o, s.group with
    | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    | _, _ => pure false
variable (C' : PieceSet G) (ld : Party G) (c : Event)
theorem boxed_eq (lv : ℕ) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (begin (unif _) init) (answer C' ld lv) (ending c) := rfl
theorem ending_via {Z : Type} {V : Z → Type} (o s) : ∃ p : P Bool, ∀ r : (z : Low' T) → Prog Z V (Below T z),
    (ending c o s).via r = p.via fun y => r (.inl (.f y)) := by
  unfold ending; split_ifs
  · exact ⟨pure true, fun _ => rfl⟩
  · exact ⟨pure false, fun _ => rfl⟩
  split
  · exact ⟨_, fun r => by rw [Sess.verdict_via, via_via]; exact congrArg (Prog.via · _) (funext fun y => via_call ..)⟩
  · exact ⟨pure false, fun _ => rfl⟩
theorem ending_route (lv o s) : (ending (T := T) c o s).via (route lv) = ending c o s := by
  obtain ⟨p, h⟩ := ending_via c o s
  refine (h _).trans ((h fun z => call z).symm.trans ?_)
  generalize ending c o s = q
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
def toFactor : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (Both (G := G)) Bool :=
  atop (laws Ora.law Cell.law) (unif _) init (fun x s => (answer C' ld 11 x s).via into) fun o s => (ending c o s).via into
variable (B : Caller T)
def run11 : Low T Bool := play (begin (unif _) init) (answer C' ld 11) (ending c) B
theorem boxed_route {lv : ℕ} (e : lv = 11 ∨ lv = 12) : (boxed C' ld lv T c).chance B =
    (lazy (laws Ora.law Cell.law) ((run11 C' ld c B).via (route lv)) (fun _ => none) true).toReal := by
  rw [boxed_eq, chance_on, run11, via_play]
  simp only [rt_answer (keeps lv) C' ld _ e, ending_route]; rfl
theorem world {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (e : (x : Img G) → Prog Z' V' (Both x)) :
    (Hop.box ν' () (fun x u => (·, u) <$> e x) fun _ => True).chance ((toFactor C' ld c).run B) =
    (lazy (laws (laws Ora.law Cell.law) ν') ((run11 C' ld c B).via fun z => (into z).via (lift e)) (fun _ => none) true).toReal := by
  have s {β : Type} (p : Prog (Img G ⊕ Low' T) (Two Both (Below T)) β) :
      Prod.fst <$> p.serve (Hop.under (Below T) fun x u => (·, u) <$> e x) () = p.via (lift e) :=
    serve_fst (fun | .inl x, _ => by simp [Hop.under, second, lift] | .inr z, _ => rfl) p ()
  rw [toFactor, box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x _ _ _ => ⟨s _, leaves_true _⟩)
    (fun _ _ _ _ => ⟨s _, leaves_true _⟩), chance_on, run11, via_play]
  simp only [via_via]; rfl
theorem world_false (tl : Tools) : (factoring Dig Pads stem false).chance ((toFactor C' ld c).run B) = (boxed C' ld 11 T c).chance B := by
  rw [boxed_route C' ld c B (.inl rfl), core_low tl (fun x : Img G => unif (Both x)) call _ 11 (fun x => .inl (.h (.image x.1 x.2.1 x.2.2)))
    (fun _ => id) (fun x y h => by cases x; cases y; simp_all [Prod.ext_iff]) (fun _ => rfl) (fun _ => PMF.map_id _) fun _ => rfl,
    ← core_world tl]
  exact world C' ld c B _ _
theorem world_true (tl : Tools) : (factoring Dig Pads stem true).chance ((toFactor C' ld c).run B) = (boxed C' ld 12 T c).chance B := by
  refine (world C' ld c B _ _).trans ?_
  rw [core_world tl, boxed_route C' ld c B (.inr rfl)]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (core_low tl _ _ _ 12 spot cut spot_inj ?_ ?_ fun _ => rfl).symm
  · rintro (_ | _) <;> rfl
  · rintro (x | _)
    · exact unif_fst Dig (Pads (stem x))
    · exact PMF.map_id _
theorem factor_hop (tl : Tools) {w M : ℕ} {v : Gains} (fit : Fit T C' ld w) (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M) :
    (boxed C' ld 11 T c).chance B ≤ (boxed C' ld 12 T c).chance B + v.factor (width G) (calls G w M) (2 ^ 512) := by
  have pro : (toFactor (T := T) C' ld c).Profile Op.isOra (fun _ => true) fun k => width G * max k 1 := by
    rintro x s h; cases x <;> try cases h
    refine ⟨_, Hop.via_map .., fun k => weigh_via (ask_plain ..) fun z => ?_⟩
    induction z using cases_low with
    | a => exact weigh_below rfl (le_max_left ..)
    | b => trivial
    | c z h => rw [into_plain h]; exact weigh_side _ (le_max_right ..)
  have one (z : Low' T) : Law.Calls (onBelow fun _ => true) (into z) (1 * true.toNat) := by
    induction z using cases_low with
    | a => exact calls_one _
    | b => trivial
    | c z h => rw [into_plain h]; exact calls_one _
  have st : (toFactor (T := T) C' ld c).Steps Op.isOra (onBelow fun _ => true) (fun _ => True) (work G w) := by
    refine ⟨fun _ _ _ => trivial, fun x s _ _ => spends_of ?_ (leaves_true _), fun o s _ => ?_⟩
    · exact Law.calls_mono (calls_via (answer_calls fit 11 x s) one) (one_mul _).le
    · obtain ⟨p, h⟩ := ending_via c o s
      show Law.Calls _ ((ending c o s).via into) _
      rw [h]; exact Law.calls_mono (calls_via (k := 0) (calls_none p) fun y => calls_call _ le_rfl) (by simp)
  have own := (tl.owns _ _ _ _ _ _ _ _ _ _ _ B M hM).1 _ _ st
  have := tl.factors _ _ Dig Pads stem _ _ (2 ^ 512) false (by positivity)
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul])
    ((tl.passes _ _ _ _ _ _ _ _ _ _ _ _ pro).1 ⟨init 0⟩ B v _ own hv)
  rw [Bool.not_false, world_false C' ld c B tl, world_true C' ld c B tl] at this
  simpa [Gains.under, calls] using this
end Rime.BoundSessions.Agreement.Keygen.Opening
