import Rime.BoundSessions.Proof.KeyGeneration.EndOpened
import Rime.Proof.KeyGeneration.EndTop
open Common.Hop Common.Reprogram
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Data Data.box Ending.close Last begin fixed_via)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Ending
export Rime.Keygen.Ending (close lazy_left merge on_le_lost)
end Rime.BoundSessions.Keygen.Ending
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g : (z : _) → Both T z}
  {b : Box' T}
abbrev wholeLaw (T : Signer G) := laws (V₀ := Both T) (V := fun _ : Unit => Party G → Key × Key) (bothLaw T) fun _ => unif _
def inner {α : Type} (p : Prog _ (Both T) α) : Prog _ (Whole T) α := p.via fun z => call (Sum.inl z)
theorem inner_fixed {α : Type} (g : (z : _) → Whole T z) (p : Prog _ (Both T) α) :
    fixed g (inner p) = fixed (fun z => g (.inl z)) p := by
  refine fixed_via g ?_ p; exact fun _ _ => trivial
def begin (rho : Key) (A : Mat) (ks : Party G → Key) : Prog _ (Both T) (Unit × Last T × Dealt.State T) :=
  .draw (unif Dig) fun sid => .ret ((), ((⟨rho, sid, A, none, none, [], none, none⟩ : Data G).box T, fun i => (G.W.identity.gen (ks i)).1),
    ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
abbrev host (C' : PieceSet G) (ld : Party G) := Law.nest (finish (T := T) C' ld) (Hop.under (Below T) (Dealt.answer C'))
def last (c : Win) (o : Option Dealt.Output) (s : Last T × Dealt.State T) : Prog _ (Both T) Bool :=
  second (close c (o.getD ([], [], [], [])) s.2)
theorem dealt_eq (c : Win) (B : Caller T) : (dealtGame T c C').chance ((bottom T C' ld).run B) = (Game.on (wholeLaw T) (V := Whole T)
    (.draw (unif Key) fun rho => .draw (unif Mat) fun A => .ask (.inr ()) fun k => inner (begin rho A fun a => (k a).2))
    (fun x s => inner (host C' ld x s)) fun o s => inner (last c o s)).chance B := by
  have e : dealtGame T c C' = Game.on Dealt.Ora.law (V := Dealt.Ora.Ans) (.draw (unif Key) fun rho => .draw (unif Mat) fun A =>
      .draw (unif (Party G → Key)) fun ks => .ret ((rho, A, fun i => (G.W.identity.gen (ks i)).1),
        (⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩ : Dealt.State T))) (Dealt.answer C') (close c) := rfl
  rw [e, comp_on, chance_on, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  have m : (unif (Party G → Key × Key)).map (fun k a => (k a).2) = unif (Party G → Key) := by
    refine (unif_equiv (Equiv.arrowProdEquivProdArrow (Party G) (fun _ => Key) fun _ => Key) fun y => PMF.pure y.2).trans ?_
    rw [unif_prod]; simp
  refine congrArg (PMF.bind (unif Key)) (funext fun rho => congrArg (PMF.bind (unif Mat)) (funext fun A => ?_))
  refine Eq.trans (b := (unif (Party G → Key)).bind fun ks => lazy (bothLaw T) (play (begin rho A ks) (host C' ld) (last c) B) fun _ => none) rfl ?_
  refine Eq.trans ?_ (show lazy (wholeLaw T) (.ask (.inr ()) fun k => play (inner (begin rho A fun a => (k a).2))
    (fun x s => inner (host C' ld x s)) (fun o s => inner (last c o s)) B) (fun _ => none) = _ from rfl)
  rw [← m, PMF.bind_map]; refine congrArg (PMF.bind _) (funext fun k => ?_)
  unfold inner; beta_reduce; rw [← via_play, lazy_left]
  simp
theorem lost_stays (g : (z : _) → Below T z) (x : Op T) (s : Box' T) (h : s.lost) : ∀ r ∈ (fixed g (answer C' ld 13 x s)).support, r.2 = s := by
  have k (x : Op T) : ∀ r ∈ (fixed g (refuse C' ld 13 s x)).support, r.2 = s := by
    simp [refuse, h, fixed_pure]
  cases x with
  | pub z => intro r hr; rw [answer, fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  | _ => exact k _
end Rime.BoundSessions.Keygen.Ending
namespace Rime.BoundSessions.Keygen
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Ending
theorem ends (tl : Tools) : Ends bottom := fun G T c C' ld w B v M fit _ _ => by
  have := fit.count
  have : ∀ z, Countable (Ending.Whole T z) := by
    rintro (((z | z) | z) | z) <;> cases z <;> first | infer_instance | (rename_i x; cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance) | (rename_i x _ _; cases x <;> infer_instance))
  show (boxed C' ld 13 T c).chance B ≤ (dealtGame T c C').chance ((bottom T C' ld).run B)
  rw [dealt_eq]; unfold boxed; rw [← on_via moved (moved_keeps tl)]
  refine on_le_lost _ (fun s => s.lost ∧ ¬ s.won) (fun g x s b r hr => ?_) (fun g a s b => ?_)
    (fun g s t => s = merge C' ld t.1.1 t.2 ∧ Ending.Inv C' ld (fun z => Hop.eval g (moved z)) (fun z => g (.inl z)) t.1.1 t.1.2 t.2)
    (fun g F F' le => ?_) (fun g x s t F F' r z le => ?_) (fun g a s t r => ?_) B
  · rw [fixed_via g moved_noDraw] at hr; rwa [lost_stays _ x s b.1 r hr]
  · simp [b.1, b.2, Hop.via_pure, fixed_pure]
  · rw [fixed_via g moved_noDraw]
    simp only [sample, bind, Prog.bind, fixed, inner_fixed, begin, unif_prod, avg_bind, pure, avg_pure]
    refine avg_le_avg fun rho _ => ?_
    refine (Key.avg_comm (unif Dig) (unif Mat) _).le.trans (avg_le_avg fun A _ => ?_)
    refine le_trans (avg_le_avg fun sid _ => ?_) (avg_bind ..).ge
    refine le_trans ?_ (Eq.ge (avg_pure ..))
    exact le _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, by simp [Data.box], by simp [Data.box], fun _ => rfl,
      by simp [Data.box], by simp [Data.box], by simp⟩
  · obtain ⟨⟨b, vs⟩, d⟩ := t; obtain ⟨rfl, I⟩ := r
    rw [fixed_via g moved_noDraw, inner_fixed]
    refine (step_sim fit (link g) I x F (fun r => F' (r.1.1, r.1.2, r.2)) z fun _ _ _ i => le _ _ _ ⟨rfl, i⟩).trans (le_of_eq ?_)
    unfold host Law.nest; rw [fixed_map, avg_map]; rfl
  · obtain ⟨⟨b, vs⟩, d⟩ := t; obtain ⟨rfl, I⟩ := r
    rw [fixed_via g moved_noDraw, inner_fixed, last, second, fixed_via _ (by exact fun _ _ => trivial)]
    rw [if_neg (by simpa [merge] using I.won), if_neg (by simpa [merge] using I.lost), Ending.close, if_neg (by simpa using I.ok)]
    simp only [merge]
    rcases a with _ | a <;> rcases d.group with _ | y <;> try simp [fixed_pure]
    rw [Sess.verdict_via, Sess.verdict_via (f := fun y => call (R := Dealt.Ora.Ans (T := T)) (Dealt.Ora.f y)), fixed_via _ (by exact fun _ _ => trivial),
      fixed_via _ (by exact fun _ _ => trivial)]
    rfl
end Rime.BoundSessions.Keygen
