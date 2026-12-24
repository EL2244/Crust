import Rime.Proof.Sessions.Factor
import Rime.Proof.Sessions.FlatTop
import Rime.Proof.Sessions.HideNone
import Rime.Proof.Sessions.HideRun
import Rime.Turns.Proof.Plan
/-! # The last step of the third win, in the games with stored values -/
open Common.Hop
noncomputable section
namespace Rime.Turns.Whole
open Classical Function Shared.Games Common Rime.Share
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
/-- A signature on a message with no complete session. -/
def forged {Q : Type} {R : Q → Type} (f : Bytes → Prog Q R Out) (g : Group (Gs ρ W)) (l : List (Fin ρ.n × Note (Gs ρ W)))
    (o : Dealt.Output) : Prog Q R Bool :=
  (fun a => decide (o.1.length < 256 ∧ a.isSome ∧ ¬ Complete l (format o.1 o.2.1))) <$> pointOf f g.pk (format o.1 o.2.1) o.2.2.1
/-- The digest of a state that has committed and not revealed. -/
def waits (l : Share.Link ρ W) : Option Dig := match l.other with | some (a, none) => some a.2.cm | _ => none
variable (m : Sim ρ W R)
def probe (g : Group (Gs ρ W)) (d : Option Dig) (p : Place ρ × Seed) : KS ρ W R Bool :=
  d.elim (pure false) fun d => look m (.commit g.gid p.1.1 p.2) >>= fun y => pure (decide (y.1 = d))
def closing (o : Dealt.Output) (b : Dealt.State (Sg ρ W)) (l : Place ρ → Option Dig) : KS ρ W R Bool :=
  if b.lost then pure false else b.group.elim (pure false) fun g =>
    (earlyRead o.2.2.2).elim (onF m (forged call g b.log o)) fun p => probe m g (l p.1) p
def final (sharp : Bool) (o : Dealt.Output) (s : Share.State ρ W) : Prog Q R Bool :=
  (fun r => r.1 && (!sharp || decide r.2.Apart)) <$> closing m o s.base (fun x => waits (s.links x)) s.kept
def stored (C' : PieceSet (Gs ρ W)) (even : Bool) (m : Sim ρ W (Low.Ans (ρ := ρ) (W := W))) (sharp : Bool) : Play ρ W :=
  .on (Low.law even) begin (Share.answer C' m) (final m sharp)
variable {m}
theorem calls_forged {c : Q → Bool} {f : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (f y) 1) (g : Group (Gs ρ W)) (l o) :
    Law.Calls c (forged f g l o) 7 := Law.calls_map.2 (calls_pointOf h ..)
theorem noDraw_forged {Z : Type} {V : Z → Type} {f : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (f y)) (g : Group (Gs ρ W)) (l o) :
    NoDraw (forged f g l o) := noDraw_map _ (noDraw_pointOf h ..)
theorem kc_closing {c : Q → Bool} (hm : m.Few c) (o b l) : KC c (closing m o b l) (work ρ) := by
  have w := work_ge ρ
  refine kc_ite (kc_pure _) (kc_elim (kc_pure _) fun g => kc_elim ((kc_onF hm (calls_forged (fun y => calls_one y) ..)).mono (by omega))
    fun p => kc_elim (kc_pure _) fun d => kc_then (kc_look hm _) (by omega) fun _ => kc_pure _)
theorem calls_final {c : Q → Bool} (hm : m.Few c) (sharp o s) : Law.Calls c (final m sharp o s) (work ρ) :=
  Law.calls_map.2 ((kc_closing hm ..).run _)
theorem k0_closing {c : Q → Bool} (hm : m.None c) (o b l) : KC c (closing m o b l) 0 :=
  kc_ite (kc_pure _) (kc_elim (kc_pure _) fun _ => kc_elim (k0_onF hm _) fun _ => kc_elim (kc_pure _) fun _ =>
    k0_bind (k0_look hm _) fun _ => kc_pure _)
theorem none_final {c : Q → Bool} (hm : m.None c) (sharp o s) : Law.Calls c (final m sharp o s) 0 :=
  Law.calls_map.2 ((k0_closing hm ..).run _)
theorem none_play {c : Q → Bool} (hm : m.None c) (C' : PieceSet (Gs ρ W)) (sharp) (B : Share.Player ρ W) :
    Law.Calls c (play begin (Share.answer C' m) (final m sharp) B) 0 :=
  none_bind calls_begin fun _ => none_bind (none_serve _ (none_answer hm C') _) fun _ => none_final hm ..
theorem cov_closing (o b l) : Cov (closing (redrawn (ρ := ρ) (W := W) false) o b l) :=
  cov_ite (cov_pure _) (cov_elim (cov_pure _) fun _ => cov_elim (cov_onF _) fun _ => cov_elim (cov_pure _) fun _ =>
    cov_bind (cov_look _) fun _ => cov_pure _)
theorem closing_via (r : (x : Q) → Prog Q' R' (R x)) (o b l) : Fac.Via r (closing m o b l) (closing (m.via r) o b l) :=
  Fac.via_ite (Fac.via_pure' _) (Fac.via_elim (Fac.via_pure' _) fun _ =>
    Fac.via_elim (Fac.via_onF m _) fun _ => Fac.via_elim (Fac.via_pure' _) fun _ => Fac.via_then (Fac.via_look m _) fun _ =>
      Fac.via_pure' _)
theorem final_via (r : (x : Q) → Prog Q' R' (R x)) (sharp o s) : (final m sharp o s).via r = final (m.via r) sharp o s :=
  (Hop.via_map r _ _).trans (congrArg _ ((closing_via r ..).run _))
theorem calm_closing (μ : Masking ρ W) (o b l) : Mk.Calm (closing (Share.masked μ) o b l) := by
  refine .ite (.pure _) ?_
  rcases b.group with _ | g
  · exact .pure _
  simp only [Option.elim_some]
  rcases earlyRead (ρ := ρ) o.2.2.2 with _ | p
  · exact .onF _
  simp only [Option.elim_some, probe]
  rcases l p.1 with _ | d
  · exact .pure _
  · exact (Mk.Calm.look _).bind fun _ => .pure _

section Two
variable {σ σ' : Type} {h : Host R σ} {h' : Host R' σ'} {m' : Sim ρ W R'} {I : Tie ρ σ σ'}
theorem waits_rel {l l' : Share.Link ρ W} (e : l.Rel l') : waits l' = waits l := by
  rcases e.2 with e | ⟨u, a, a', e, e', c⟩
  · simp only [waits, e]
  · simp only [waits, e, e', c]
theorem both_final (F : Fits h h' m m' I) {s s' : Share.State ρ W} {t t'} (b : Share.Both I s t s' t') (sharp o) :
    Le h h' (final m sharp o s) t (final m' sharp o s') t' fun r _ r' _ => r' = r := by
  simp only [final, b.base, b.kept, fun x => waits_rel (b.link x)]
  have c : Calm h h' I (commits s.base.log) (unshown s s') (closing m o s.base fun x => waits (s.links x))
      (closing m' o s.base fun x => waits (s.links x)) :=
    .ite (.pure _) (.elim _ (.pure _) fun _ => .elim _ (F.onF _) fun _ => .elim _ (.pure _) fun _ => (F.look _).bind fun _ => .pure _)
  exact (c _ _ _ b.tie).map fun _ _ _ _ j => by rw [j.1]
theorem fits_play (C' : PieceSet (Gs ρ W)) (F : Fits h h' m m' I) {t t'} (i : I (fun _ => none) 0 ∅ t t') (sharp) (B : Share.Player ρ W) :
    Le h h' (Hop.play begin (Share.answer C' m) (final m sharp) B) t (Hop.play begin (Share.answer C' m') (final m' sharp) B) t'
      fun r _ r' _ => r' = r := by
  refine Le.bind (J := fun y u y' u' => y'.1 = y.1 ∧ Share.Both I y.2 u y'.2 u') ?_ fun y u y' u' j => ?_
  · refine Le.map (J := fun y u y' u' => y' = y ∧ y.2.group = none ∧ y.2.log = [] ∧ u = t ∧ u' = t')
      (Le.draw _ fun _ => Le.draw _ fun _ => Le.draw _ fun _ => Le.pure ⟨rfl, rfl, rfl, rfl, rfl⟩) fun y u y' u' ⟨e, g, l, e1, e2⟩ => ?_
    subst e e1 e2
    refine ⟨rfl, rfl, rfl, fun _ => ⟨rfl, .inl rfl⟩, fun _ _ => rfl, fun _ _ _ e => (by cases e), ?_⟩
    exact F.mono _ _ _ _ _ _ _ i (Nat.zero_le _) fun w ⟨_, _, _, _, _, e, _⟩ => by cases e
  · rw [j.1]
    exact Le.bind (Both.run C' F _ _ _ _ _ j.2) fun r v r' v' j => by rw [j.1]; exact both_final F j.2 sharp _
end Two
end Rime.Turns.Whole
