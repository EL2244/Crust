import Refine.GyreHelpedBatch.Proof.Play.Hashed.Built
/-! # Fresh values in place of spots that are used once -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α β : Type}

/-- On each path, a spot that is taken fresh after a use, or read after it was taken, leads to `φ`. -/
def Tracks (φ : α → Prop) : List (Spot c) → List (Spot c) → Reads c α → Prop
  | _, _, .ret _ => True
  | rd, fr, .draw _ k => ∀ b, Tracks φ rd fr (k b)
  | rd, fr, .ask (s, false) k => (∀ v, Leaves φ (k v)) ∨ s ∉ fr ∧ ∀ v, Tracks φ (s :: rd) fr (k v)
  | rd, fr, .ask (s, true) k => (∀ v, Leaves φ (k v)) ∨ s ∉ fr ∧ s ∉ rd ∧ ∀ v, Tracks φ rd (s :: fr) (k v)
/-- The trace tells the truth on what follows. -/
def Honest (φ : β → Prop) (t : Trace c) (p : Reads c β) : Prop := (t.twice → Leaves φ p) ∧ Tracks φ t.read t.fresh p
theorem reads_assoc {γ : Type} (p : Reads c α) (f : α → Reads c β) (g : β → Reads c γ) : p >>= f >>= g = p >>= fun a => f a >>= g :=
  LawfulMonad.bind_assoc p f g
theorem Built.honest {m : Traced c α} (h : Built m) {β : Type} (φ : β → Prop) (t : Trace c) (k : α × Trace c → Reads c β)
    (hk : ∀ y, Honest φ y.2 (k y)) : Honest φ t (m t >>= k) := by
  induction h generalizing β t with
  | pure a => exact hk (a, t)
  | @bind _ _ m f _ _ ih ih' =>
    show Honest φ t ((m t >>= fun y => f y.1 y.2) >>= k)
    rw [reads_assoc]
    exact ih φ t _ fun y => ih' y.1 φ y.2 k hk
  | use s =>
    refine ⟨fun tw v => (hk _).1 (.inl tw), ?_⟩
    by_cases e : s ∈ t.fresh
    · exact .inl fun v => (hk _).1 (.inr (.inl e))
    · refine .inr ⟨e, fun v => ?_⟩
      show Tracks φ _ _ (k (_, _))
      exact (hk (_, ⟨_, _, _, _, _⟩)).2
  | fresh s =>
    refine ⟨fun tw v => (hk _).1 (.inl tw), ?_⟩
    by_cases e : s ∈ t.fresh
    · exact .inl fun v => (hk _).1 (.inr (.inl e))
    by_cases e' : s ∈ t.read
    · exact .inl fun v => (hk _).1 (.inr (.inr (.inl e')))
    · exact .inr ⟨e, e', fun v => (hk (v, { t with fresh := s :: t.fresh, twice := _ })).2⟩
  | draw l => exact ⟨fun tw b => (hk (b, t)).1 tw, fun b => (hk (b, t)).2⟩
  | flag P => exact hk ((), { t with bad := t.bad ∨ P t })
  | note l => exact hk ((), { t with named := t.named ++ l })
  | again => exact ⟨fun _ => (hk _).1 trivial, (hk ((), { t with twice := True })).2⟩
  | look _ ih => exact ih t φ t k hk

abbrev byTable (x : Use c) (T : Common.Tab (Spot.V (c := c))) : Pg (x.V × Common.Tab (Spot.V (c := c))) := peek Spot.law x.1 T
abbrev byDraw (x : Use c) (T : Common.Tab (Spot.V (c := c))) : Pg (x.V × Common.Tab (Spot.V (c := c))) :=
  if x.2 then (·, T) <$> sample x.1.law else peek Spot.law x.1 T
theorem leaves_of_support {Q σ : Type} {R : Q → Type} {φ : α → Prop} {p : Prog Q R α} (hp : Leaves φ p) (h : (x : Q) → σ → Pg (R x × σ)) (s : σ) :
    ∀ r ∈ (lawOf (p.serve h s)).support, φ r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [show lawOf (Prog.serve h (.ret a) s) = PMF.pure (a, s) from Env.law_pure _ _, PMF.mem_support_pure_iff] at hr; subst hr; exact hp
  | draw l k ih =>
    intro r hr
    rw [show lawOf (Prog.serve h (.draw l k) s) = l.bind fun b => lawOf ((k b).serve h s) from Env.law_sample_seq _ _ _, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    exact ih b (hp b) s r hr
  | ask x k ih =>
    intro r hr
    rw [show lawOf (Prog.serve h (.ask x k) s) = (lawOf (h x s)).bind fun y => lawOf ((k y.1).serve h y.2) from law_seq _ _, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, -, hr⟩ := hr
    exact ih y.1 (hp _) y.2 r hr
theorem Tracks.sim {φ : α → Prop} {p : Reads c α} {rd fr} (h : Tracks φ rd fr p) {T T' : Common.Tab (Spot.V (c := c))}
    (same : ∀ s ∉ fr, T s = T' s) (empty : ∀ s ∉ fr, s ∉ rd → T s = none) :
    Sim (fun a b => a.1 = b.1 ∨ φ b.1) (p.serve byTable T) (p.serve byDraw T') := by
  have lost {p : Reads c α} (l : Leaves φ p) {T T'} : Sim (fun a b => a.1 = b.1 ∨ φ b.1) (p.serve byTable T) (p.serve byDraw T') :=
    Coupled.of_forall _ fun r hr _ => .inr (leaves_of_support l byDraw T' r hr)
  induction p generalizing rd fr T T' with
  | ret a => exact Sim.pure (.inl rfl)
  | draw l k ih => exact Sim.same (sample l) fun b => ih b (h b) same empty
  | ask x k ih =>
    obtain ⟨s, _ | _⟩ := x
    · rcases h with l | ⟨e, h⟩
      · exact lost (p := .ask (s, false) k) l
      show Sim _ (peek Spot.law s T >>= _) (peek Spot.law s T' >>= _)
      rcases hT : T s with _ | v
      · rw [peek_none _ hT, peek_none _ ((same s e).symm.trans hT), LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
        refine Sim.same _ fun v => ?_
        rw [pure_bind, pure_bind]
        refine ih v (h v) (fun z hz => ?_) fun z hz hr => ?_ <;> dsimp only
        · by_cases q : z = s
          · subst q; simp
          · rw [update_of_ne q, update_of_ne q, same z hz]
        · rw [List.mem_cons, not_or] at hr
          rw [update_of_ne hr.1, empty z hz hr.2]
      · rw [peek_some _ hT, peek_some _ ((same s e).symm.trans hT), pure_bind, pure_bind]
        exact ih v (h v) same fun z hz hr => empty z hz fun m => hr (List.mem_cons_of_mem _ m)
    · rcases h with l | ⟨e, e', h⟩
      · exact lost (p := .ask (s, true) k) l
      show Sim _ (peek Spot.law s T >>= _) (((·, T') <$> sample s.law) >>= _)
      rw [peek_none _ (empty s e e'), LawfulMonad.bind_assoc, bind_map_left]
      refine Sim.same _ fun v => ?_
      rw [pure_bind]
      refine ih v (h v) (fun z hz => ?_) fun z hz hr => ?_ <;> rw [List.mem_cons, not_or] at hz <;> dsimp only <;> rw [update_of_ne hz.1]
      · exact same z hz.2
      · exact empty z hz.2 hr
theorem mid_tracks (named : Keys c) (count n : ℕ) (B : Forger c) : Tracks (·.2.twice) [] [] (mid named count n B) := fun ω =>
  ((Built.serveT (built_step ω _) B _).honest (fun y : Prop × Trace c => y.2.twice) .empty
    (fun y => pure (Wins ω count n y.1.1 y.1.2.2.s, y.2)) fun _ => ⟨id, trivial⟩).2

theorem relabels : Relabels := by
  intro c named count n B
  have := (mid_tracks named count n B).sim (T := fun _ => none) (T' := fun _ => none) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun r => ind (Flagged r.1)) (fun r => ind (Flagged r.1)) (fun _ => ind_le_one _) fun a b h =>
      ind_mono fun f => h.elim (fun e => e ▸ f) fun t => .inr (.inr t)
  rw [one_mul, add_zero] at this
  simp only [odds, lazyOne, lazyTwo, lawOf, Env.law_map, mean_map]
  exact this
end Refine.GyreHelpedBatch.Play.Hashed
