import Graupel.Adaptive.Whole.Proof.MirrorPlan
import Graupel.Proof.Top.OutMu
import Graupel.Proof.Top.OutReal
/-! # Graupel under adaptive corruption: the real game as a run on the random oracles, with lists that no step reads -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Game avg via_self)
open Graupel.Proof.Text (serve_kept map_twice map_then then_map then_assoc lazy_of_fixed)
open Graupel.Out (law_random play_le)
open Graupel.Release (Entry)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) {Z α β : Type} {V : Z → Type}

instance : ∀ z : Query, Countable z.Ans := by rintro (_ | _) <;> infer_instance
theorem pr_eq (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (Env.random ν).Pr p = (lazy ν ((fun b => decide b) <$> p) (fun _ => none) true).toReal := by
  rw [Env.Pr, law_random, lazy_map, map_true]
  refine congrArg _ (Eq.trans (by simp [indB]) (tsum_eq_single True fun b hb => ?_).symm)
  simp [indB, show ¬ b from fun h => hb (eq_true h)]
theorem pure_le {a b : Prop} {i : Decidable a} {j : Decidable b} (h : a → b) :
    PMF.pure (@decide a i) true ≤ PMF.pure (@decide b j) true := by
  by_cases u : a
  · rw [decide_eq_true u, decide_eq_true (h u)]
  · rw [decide_eq_false u]; simp
abbrev Conf := Config (Adaptive.scheme F T N)
/-- The first step, with the first state made by s. -/
def first {σ : Type} (s : Conf F T N → σ) : Prog Query Query.Ans (Given E × σ) :=
  (fun d => ((d.1, fun _ => none), s ⟨⟨d.1, []⟩, d.2.1, d.2.2⟩)) <$> (Adaptive.scheme F T N).setup
theorem forge_eq (mo : Moment) (A : Adaptive.Adversary F T N) : Adaptive.forge F T N mo A =
    (lazy Query.law (play (first F T N id) (Adaptive.model F T N).answer (fun f g => (fun b => decide b) <$>
      (Adaptive.model F T N).forged 4 (Adaptive.Unsigned F T N mo) f g) A) (fun _ => none) true).toReal := by
  rw [Adaptive.forge, Model.adv, pr_eq]
  simp only [Model.game, Model.play, play, first, then_map, map_then, then_assoc, Finset.toList_empty, List.map_nil,
    Finset.notMem_empty, if_false, id]
  rfl
theorem unreleased_eq (A : Adaptive.Adversary F T N) : forgeUnreleased F T N A =
    (lazy Query.law (play (first F T N (·, [])) (Adaptive.answer F T N) (fun f g => (fun b => decide b) <$>
      (Adaptive.model F T N).forged 4 (fun w f => ∀ y z, (Adaptive.model F T N).New w (Adaptive.Released F T N g.2 w y z) true 4 f)
        f g.1) A) (fun _ => none) true).toReal := by
  rw [forgeUnreleased, pr_eq]
  simp only [play, first, then_map, map_then]
  rfl
theorem first_le {σ τ : Type} (s : Conf F T N → σ) (t : Conf F T N → τ) (g) (Rel : σ → τ → Prop) (h : ∀ c, Rel (s c) (t c)) (G G')
    (le : ∀ i s t, Rel s t → G (i, s) ≤ G' (i, t)) : avg (fixed g (first F T N s)) G ≤ avg (fixed g (first F T N t)) G' := by
  rw [first, first, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ (h _)
/-- A verdict that asks for less is met more often. -/
theorem forged_le (g) (f : Forgery types) (c : Conf F T N) {P P' : Log (Adaptive.scheme F T N) → Forgery types → Prop}
    (h : P c.log f → P' c.log f) : fixed g ((fun b => decide b) <$> (Adaptive.model F T N).forged 4 P f c) true ≤
      fixed g ((fun b => decide b) <$> (Adaptive.model F T N).forged 4 P' f c) true := by
  simp only [Model.forged, then_map, fixed_bind, bind_true]
  exact avg_le_avg fun b _ => pure_le (And.imp_right h)

/-- The list of hashed inputs changes no answer. -/
theorem listing_fst (keys : Party → Key) (p : Code E α) (l : List (HashInput E)) :
    Prod.fst <$> p.serve (listing F keys) l = p.via (answers F keys) := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b l)
  | ask x k ih =>
    show _ <$> (listing F keys x l >>= _) = answers F keys x >>= _
    rw [listing, map_then, then_map]
    exact congrArg _ (funext fun y => ih y _)
theorem hosting_fst (g) (x : Move (Adaptive.scheme F T N)) (s : Conf F T N) (l) :
    (fixed g (hosting F T N x (s, l))).map (fun r => (r.1, r.2.1)) = fixed g ((Adaptive.model F T N).answer x s) := by
  rw [← fixed_map]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [hosting, Model.answer]
    by_cases h : Steps F T N s.log i n x
    swap; · erw [if_neg h, if_neg h]; rfl
    erw [if_pos h, if_pos h]
    have link {β : Type} (p : Prog Query Query.Ans β) (bad) :
        (onOracles p).serve ((Adaptive.scheme F T N).link bad i) s.shared = (·, s.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    refine Eq.trans ?_ (PMF.pure_bind () _).symm
    refine congrArg (fixed g) ?_
    show _ = ((onOracles _).serve _ _ >>= _)
    erw [link, map_then, map_twice]
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    cases input (s.state i : State E × List (State E)).1.secrets x
    · rfl
    · simp only [Option.elim]
      erw [← listing_fst F _ _ l, map_twice, map_twice, map_then]
      rfl
  · exact congrArg _ (map_twice ..) |>.trans (congrArg _ (id_map _))
  · exact x.elim
theorem host_avg (g) (x : Move (Adaptive.scheme F T N)) (s : Real F T N) (G : x.Reply × Conf F T N → ℝ≥0∞) (G')
    (le : ∀ r (t : Real F T N), t.entries = Adaptive.entries F T N s.g x r ++ s.entries → G (r, t.g) ≤ G' (r, t)) :
    avg (fixed g ((Adaptive.model F T N).answer x s.g)) G ≤ avg (fixed g (host F T N x s)) G' := by
  rw [← hosting_fst F T N g x s.g s.hashed, host, fixed_map, avg_map, avg_map]
  exact avg_le_avg fun r _ => le r.1 ⟨_, _, _, _⟩ rfl

/-- The first state, and what the last step reads: the validity of the signature, μ and the values μ of other messages. -/
def begin (c : Conf F T N) : Real F T N := ⟨c, [], [], []⟩
def mu (w : Log (Adaptive.scheme F T N)) (m : Bytes) : Prog Query Query.Ans Bytes :=
  digest (fun x => call (R := Query.Ans) (.inl (Oracle.H x))) w.pub.pk m
abbrev Read := (Forgery types × Real F T N) × Prop × Bytes × List Bytes
def closing (f : Forgery types) (s : Real F T N) : Prog Query Query.Ans (Read F T N) :=
  (Adaptive.model F T N).valid s.g.log 4 f >>= fun ok => mu F T N s.g.log f.msg >>= fun own =>
    (others F T N s.g.log f.msg).mapM (mu F T N s.g.log) >>= fun os => pure ((f, s), ok, own, os)
/-- The game whose verdict is the event P. -/
def event (P : Read F T N → Prop) : Game (Given E) (Moves F T N) (Forgery types) :=
  .on Query.law (first F T N (begin F T N)) (host F T N) fun f s => (fun r => decide (P r)) <$> closing F T N f s
theorem closing_ge (g) (f : Forgery types) (s : Real F T N) (P : Log (Adaptive.scheme F T N) → Forgery types → Prop)
    (h : P s.g.log f → New F T N rel s f) : fixed g ((fun b => decide b) <$> (Adaptive.model F T N).forged 4 P f s.g) true ≤
      fixed g ((fun r => @decide (r.2.1 ∧ New F T N rel r.1.2 r.1.1) (propDecidable _)) <$> closing F T N f s) true := by
  simp only [Model.forged, closing, then_map, fixed_bind, bind_true]
  exact avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans
    (avg_le_avg fun _ _ => pure_le (And.imp_right h)))
theorem forging_le (A : Adaptive.Adversary F T N) :
    forging F T N rel A ≤ (event F T N fun r => r.2.1 ∧ New F T N rel r.1.2 r.1.1).chance A := by
  erw [event, chance_on]
  cases rel
  · refine (forge_eq F T N .opened A).trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_))
    refine play_le g (fun (s : Conf F T N) (t : Real F T N) => s = t.g) (first_le F T N id (begin F T N) g _ fun _ => rfl)
      (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
    · cases e; exact host_avg F T N g x t _ _ fun r u _ => le _ _ _ rfl
    · cases e; exact closing_ge F T N false g a t (Adaptive.Unsigned F T N .opened) fun h => h
  · refine (unreleased_eq F T N A).trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_))
    refine play_le g (fun (s : Conf F T N × List Entry) (t : Real F T N) => s = (t.g, t.entries))
      (first_le F T N (·, []) (begin F T N) g _ fun _ => rfl) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
    · cases e
      rw [Adaptive.answer, fixed_map, avg_map]
      exact host_avg F T N g x t _ _ fun r u e => le _ _ _ (by rw [e])
    · cases e; exact closing_ge F T N true g a t (fun w f => ∀ y z, (Adaptive.model F T N).New w
        (Adaptive.Released F T N t.entries w y z) true 4 f) fun h => h

/-- An excuse at a release is an excuse at the last message. -/
theorem new_mono {S : Scheme types Query Query.Ans} (M : Model S) (w : Log S) {did did' : Party → Request types → Prop}
    (h : ∀ c r, did' c r → did c r) (f : Forgery types) (n : M.New w did true 4 f) : M.New w did' true 4 f := by
  rintro k l ⟨r, a, b, c, d⟩
  refine n k l ⟨r, a, b.trans (card_le_card fun j m => ?_), fun j m u => h _ _ (c j m u), d⟩
  simp only [mem_filter] at m ⊢
  exact ⟨m.1, m.2.imp_left (h _ _)⟩
theorem _root_.Graupel.Falls.later : Later := fun E F T N A => by
  rw [forge_eq, unreleased_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s : Conf F T N) (t : Conf F T N × List Entry) => s = t.1) (first_le F T N id (·, []) g _ fun _ => rfl)
    (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · cases e; rw [Adaptive.answer, fixed_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ rfl
  · cases e; exact forged_le F T N g a _ fun n y z => new_mono _ _ (fun _ _ u => u.1) a (n y)
end Graupel.Falls.Mirror
