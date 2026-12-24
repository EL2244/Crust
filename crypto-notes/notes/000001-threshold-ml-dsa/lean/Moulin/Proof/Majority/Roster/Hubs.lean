import Moulin.Proof.Engine.Bridge
import MoulinUnaided.Whole.Commit.Relaxed
open _root_.Common Common.Coin Moulin.Engine Moulin.Engine.Maj MoulinUnaided.Whole.Relaxed
noncomputable section
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace Maj
namespace Hub
open Classical Finset
open _root_.Common (Two Tab lazy lazyT lazyT_map keeps)
open _root_.Common (Nothing)
open Moulin.Engine.Bridge (served served_bind serve_aside lawM_ofLaw)
open MoulinUnaided.Whole.SeedLayer (relabel)
variable {G : Setup} {F : Face G} {α β : Type} (K : After F α)

def _root_.Moulin.Engine.Maj.Hub.beside (c : Option Coin) (r : β × K.σ × Tab K.V) : β × (K.σ × Option Coin) × Tab K.V := (r.1, (r.2.1, c), r.2.2)
theorem _root_.Moulin.Engine.Maj.Hub.step_beside (p : Common.Prog K.Z K.V (β × K.σ)) (c : Option Coin) (T : Tab K.V) :
    (coordinated K).step ((fun r => (r.1, r.2, c)) <$> p) T = ofLaw ((distM 0 (K.step p T)).map (Hub.beside K c)) := by
  refine congrArg ofLaw (Eq.trans ?_ (congrArg (PMF.map (Hub.beside K c)) (lawM_ofLaw 0 _)).symm)
  exact ((congrArg (PMF.map _) (lazyT_map _ p T)).trans (PMF.map_comp _ _ _)).trans
    (PMF.map_comp (fun r : (β × K.σ) × Tab K.V => (r.1.1, r.1.2, r.2)) (lazyT K.ν p T) (Hub.beside K c)).symm
theorem _root_.Moulin.Engine.Maj.Hub.law_step (p : Common.Prog K.Z K.V (β × K.σ)) (c : Option Coin) (T : Tab K.V) :
    distM 0 ((coordinated K).step ((fun r => (r.1, r.2, c)) <$> p) T) = (distM 0 (K.step p T)).map (Hub.beside K c) :=
  (congrArg _ (Hub.step_beside K p c T)).trans (lawM_ofLaw _ _)
theorem _root_.Moulin.Engine.Maj.Hub.law_pure (b : β) (z : K.σ × Option Coin) (T : Tab K.V) :
    distM 0 ((coordinated K).step (pure (b, z)) T) = .pure (b, z, T) :=
  (lawM_ofLaw _ _).trans (PMF.pure_map _ _)
theorem _root_.Moulin.Engine.Maj.Hub.law_inl {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (φ : σ → τ) (h : (x : Q) → σ → M (R x × σ))
    (h' : (y : Q ⊕ Q') → τ → M (Two R R' y × τ))
    (e : ∀ x w, distM 0 (h' (.inl x) (φ w)) = (distM 0 (h x w)).map fun r => (r.1, φ r.2)) (p : Coin.Prog Q R β) (w : σ) :
    distM 0 ((relabel (R' := Two R R') (fun y => Coin.call (Sum.inl y)) p).serve h' (φ w)) =
      (distM 0 (p.serve h w)).map fun r => (r.1, φ r.2) := by
  induction p generalizing w with
  | ret b => exact (PMF.pure_map (fun r : β × σ => (r.1, φ r.2)) (b, w)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i w)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    refine (lawM_bind 0 (h' (.inl x) (φ w)) _).trans (Eq.trans ?_ (congrArg (PMF.map _) (lawM_bind 0 (h x w) _)).symm)
    rw [e, PMF.map_bind]
    exact (PMF.bind_map _ _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem _root_.Moulin.Engine.Maj.Hub.law_relabel (p : Coin.Prog F.Q F.R β) (s : K.σ) (c : Option Coin) (T : Tab K.V) :
    distM 0 ((relabel (R' := (coordinator F).R) (fun y => Coin.call (Sum.inl y)) p).serve (coordinated K).upper.answer ((s, c), T)) =
      (distM 0 (p.serve K.upper.answer (s, T))).map (Hub.beside K c) :=
  Hub.law_inl (fun w : K.σ × Tab K.V => ((w.1, c), w.2)) K.upper.answer (coordinated K).upper.answer
    (fun x w => Hub.law_step K (K.answer x w.1) c w.2) p (s, T)
theorem _root_.Moulin.Engine.Maj.Hub.cleaned_beside (clean : K.σ → K.σ) {c : Option Coin} {p : M (β × K.σ × Tab K.V)} {q : M (β × (K.σ × Option Coin) × Tab K.V)}
    (h : distM 0 q = (distM 0 p).map (Hub.beside K c)) :
    cleaned 0 (fun w => ((clean w.1.1, w.1.2), w.2)) q = (cleaned 0 (fun w => (clean w.1, w.2)) p).map (Hub.beside K c) := by
  rw [cleaned, cleaned, h, PMF.map_comp, PMF.map_comp]; rfl

theorem _root_.Moulin.Engine.Maj.Hub.relaxed (lay : Moulin.Engine.Task G → Layout G) (h : Relaxed K lay False) : Relaxed (coordinated K) lay True := by
  obtain ⟨clean, takes, U, hl, -⟩ := h
  have twice (s : K.σ) : clean (clean s) = clean s := congrArg Prod.fst (U.same (s, fun _ => none)).1
  have ent (v e s c T) := Hub.cleaned_beside K clean (Hub.law_step K (K.enter v e s) c T)
  have gat (v a u out s c T) := Hub.cleaned_beside K clean (Hub.law_relabel K (F.box v (.final a u out)) s c T)
  refine ⟨fun z => (clean z.1, z.2), fun t z => takes t z.1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a z => hl a z.1, ?_⟩
  · rintro ⟨⟨s, c⟩, T⟩
    exact ⟨congrArg (fun x => ((x, c), T)) (twice s), (U.same (s, T)).2⟩
  · rintro (x | _ | g) ⟨⟨s, c⟩, T⟩ hx
    · exact (Hub.cleaned_beside K clean (Hub.law_step K (K.answer x s) c T)).trans
        ((congrArg _ (U.outer x (s, T) hx)).trans (Hub.cleaned_beside K clean (Hub.law_step K (K.answer x (clean s)) c T)).symm)
    · cases hx
    · refine (congrArg (PMF.map _) (Hub.law_pure K none (s, some g) T)).trans
        (Eq.trans ?_ (congrArg (PMF.map _) (Hub.law_pure K none (clean s, some g) T)).symm)
      refine (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans ?_))
      exact congrArg (fun x => PMF.pure (none, (x, some g), T)) (twice s)
  · rintro v e ⟨⟨s, c⟩, T⟩
    exact (ent v e s c T).trans ((congrArg _ (U.enter v e (s, T))).trans (ent v e (clean s) c T).symm)
  · rintro v e ⟨⟨s, c⟩, T⟩
    refine ⟨fun ht => (Hub.law_step K (K.enter v e s) c T).trans
      ((congrArg _ ((U.fits v e (s, T)).1 ht)).trans (PMF.pure_map _ _)), fun ht r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((Hub.law_step K (K.enter v e s) c T) ▸ hr)
    exact (U.fits v e (s, T)).2 ht r' hr'
  · rintro v a u out ⟨⟨s, c⟩, T⟩ h1 h2 h3 h4 h5
    refine (gat _ a u out s c T).trans ((congrArg _ (U.gate v a u out (s, T) h1 h2 h3 h4 h5)).trans ?_)
    exact (PMF.map_bind _ _ _).trans (congrArg _ (funext fun u' => (ent v _ s c T).symm))
  · rintro v a u out ⟨⟨s, c⟩, T⟩ ht
    exact (gat _ a u out s c T).trans ((congrArg _ (U.refuse v a u out (s, T) ht)).trans (PMF.pure_map _ _))
  · rintro v ⟨⟨s, c⟩, T⟩ e e' h1 h2 h3 h4
    exact (Hub.step_beside K (K.enter v e s) c T).trans ((congrArg (fun p => ofLaw ((distM 0 p).map (Hub.beside K c)))
      (U.honest v (s, T) e e' h1 h2 h3 h4)).trans (Hub.step_beside K (K.enter v e' s) c T).symm)
  · rintro - ρ v v' ⟨⟨s, c⟩, T⟩
    have read (s : K.σ) : distM 0 ((Coin.call (R := (coordinator F).R) (Sum.inr none)).serve (coordinated K).upper.answer ((s, c), T)) =
        .pure (c, (s, c), T) := (congrArg _ (bind_pure _)).trans (Hub.law_pure K c (s, c) T)
    refine (congrArg (PMF.map _) (read s)).trans (Eq.trans ?_ (congrArg (PMF.map _) (read (clean s))).symm)
    refine (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans ?_))
    exact congrArg (fun x => PMF.pure (c, (x, c), T)) (twice s)

theorem _root_.Moulin.Engine.Maj.Hub.served_serve (B : Common.Prog (coordinator F).Q (coordinator F).R α) (c : Option Coin) (w : K.σ) :
    (Bridge.served K (B.serve (keeping F α).host c) w >>= fun r => K.last r.1.1 r.2) =
      B.serve (coordinated K).answer (w, c) >>= fun r => K.last r.1 r.2.1 := by
  induction B generalizing c w with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b c w)
  | ask x k ih =>
    rcases x with x | _ | g
    · refine (LawfulMonad.bind_assoc (K.answer x w) _ _).trans (Eq.trans ?_ (LawfulMonad.bind_assoc ((fun r => (r.1, r.2, c)) <$> K.answer x w) _ _).symm)
      rw [bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _)
    · exact ih c c w
    · exact ih none (some g) w
theorem _root_.Moulin.Engine.Maj.Hub.boxed (B : F.I → Common.Prog (coordinator F).Q (coordinator F).R α) :
    (coordinated K).ideal.chance B = K.ideal.chance ((keeping F α).run B) := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((Bridge.law_on _ _ _ _ B).trans
    (Eq.trans ?_ (Bridge.law_on K.ν K.init K.answer K.last _).symm))
  refine congrArg (lazy K.ν · fun _ => none) ((bind_map_left _ K.init _).trans (congrArg (K.init >>= ·) (funext fun y => ?_)))
  have e := (serve_aside (K := K) ((B y.1).serve (keeping F α).host none >>= fun r => pure r.1) y.2 fun _ => none).trans
    (served_bind _ _ _)
  exact ((congrArg (· >>= fun r => K.last r.1 r.2) e).trans ((LawfulMonad.bind_assoc _ _ _).trans (Hub.served_serve K _ _ _))).symm
end Hub

theorem _root_.Moulin.Engine.Maj.hubs : Hubs := by
  intro G F α K o
  refine ⟨Hub.relaxed K, fun h v s e e' h1 h2 h3 h4 => congrArg (_ <$> ·) (h v s.1 e e' h1 h2 h3 h4), Hub.boxed K,
    ⟨fun _ => fun | .inl x => Common.call (Sum.inl x) | .inr _ => pure none, fun s x hx => ?_, fun t x k hx => ?_⟩,
    ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩, ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩⟩
  · rcases x with x | z
    exacts [rfl, by cases hx]
  · rcases x with x | z
    exacts [⟨hx, le_rfl, fun _ => trivial⟩, trivial]
  · rcases x with x | _ | g
    exacts [⟨(congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le, fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | _ | g
    exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, trivial, trivial]
end Maj
end Four
end Moulin
end Stock
end Shared.Circuit
