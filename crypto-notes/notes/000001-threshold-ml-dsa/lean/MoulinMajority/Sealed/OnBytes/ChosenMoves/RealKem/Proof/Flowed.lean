import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Flowing
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
/-! # Run keys of key runs and seeds of wide integers are hidden, for other laws of ciphertexts -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow.Wider
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600
set_option linter.unusedSectionVars false
variable [RealKem.Data]

section
variable {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {ν : (z : Z) → PMF (W z)} {ν' : (z : Z') → PMF (W' z)}
  {g : (a : Read G) → Prog Z W a.Ans} {g' : (a : Read G) → Prog Z' W' a.Ans} {I : Book G → Tab W → Tab W' → Prop}
/-- The game of the skeleton under the reads g. -/
def skeletal (ν : (z : Z) → PMF (W z)) (g : (a : Read G) → Prog Z W a.Ans) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on ν (.draw (unif (Keys G)) fun K => .ret ((), ({ keys := K, learnt := RealKem.known G } : Mid G))) (fun x s => (skeleton x s).via g) fun b s => pure (b && decide s.Apart)
theorem simulated (cells : ∀ b z, ¬ Special z → Takes ν ν' g g' I b (.cell z) b) (moves : ∀ b b' T T', Drifts b b' → I b T T' → I b' T T')
    (fires : ∀ b a b', Fires b a b' → Takes ν ν' g g' I b a b') (start : I ⟨[], [], [], [], []⟩ (fun _ => none) fun _ => none) (B) :
    (skeletal ν g).chance B ≤ (skeletal ν' g').chance B := by
  have plain {β} (b) (P : β → Prop) (p : Low G β) (K K') (d : ℝ≥0∞) (t : Tidy (¬ Special ·) P p)
      (h : ∀ r T T', P r → I b T T' → lazy ν (K r) T true ≤ lazy ν' (K' r) T' true + d) :
      ∀ T T', I b T T' → lazy ν ((plainly p).via g >>= K) T true ≤ lazy ν' ((plainly p).via g' >>= K') T' true + d := by
    induction p with
    | ret a => exact fun T T' => h a T T' t
    | draw q k ih =>
      intro T T' i
      refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
      rw [← avg_plus]; exact avg_le_avg fun c _ => ih c (t c) T T' i
    | ask z k ih =>
      intro T T' i
      show lazy ν ((g (.cell z) >>= _) >>= K) T true ≤ lazy ν' ((g' (.cell z) >>= _) >>= K') T' true + d
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      exact cells b z t.1 T T' _ _ d i fun v T T' i => ih v (t.2 v) T T' i
  have := counted_chance (ν := ν) (ν' := ν') (o := fun _ => false) (Rel := fun s T t T' => t = s ∧ I (book s) T T') (ε := 0) le_rfl
    (h := fun x s => (skeleton x s).via g) (h' := fun x s => (skeleton x s).via g') (l := fun b s => b && decide s.Apart) (l' := fun b s => b && decide s.Apart)
    ?_ (fun _ _ _ _ _ u => by rw [u.1]) (unif (Keys G)) (fun _ => ()) (fun K => { keys := K, learnt := RealKem.known G }) (fun K => { keys := K, learnt := RealKem.known G }) (fun _ => ⟨rfl, start⟩) B 0
    fun _ => Sessions.calls_none _
  · rw [Nat.cast_zero, zero_mul, add_zero] at this; exact this
  rintro x s T t T' K K' d ⟨rfl, i⟩ h
  refine le_trans ?_ (add_le_add le_rfl (le_self_add (a := d)))
  have sh := shape t x
  beta_reduce
  generalize skeleton x t = p at sh
  cases sh with
  | plain p b' u _ m => exact plain b' _ p K K' d u (fun r T T' e i => h r.1 r.2 T r.2 T' ⟨rfl, e ▸ i⟩) T T' (moves _ _ _ _ m i)
  | fire a f b' u e _ =>
    rw [Hop.via_map, Hop.via_map, via_get, via_get, bind_map_left, bind_map_left]
    exact fires _ a b' u T T' _ _ d i fun v T T' i => h _ _ T _ T' ⟨rfl, (e v).symm ▸ i⟩
end
abbrev boxedLaw (G : Setup) : (z : BoxAt G) → PMF (Boxed G z) := Many.lowLaw (restLaw G) (RealKem.belowLaw G)
def firstLinks (G : Setup) : Links (G := G) (RealKem.belowLaw G) (boxedLaw G) where
  ι := First G
  e | .side z => z | .streams rk n => .inl (.inl (.base (.streams rk n))) | .wide y => .inl (.inr (.base (.source y)))
    | .run h rid p n => .inl (.inr (.run h rid p n)) | .seed i u th => .inl (.inl (.seeds i u th))
  e' | .side z => .inr z | .streams rk n => .inl (.base rk (.inl n)) | .wide y => .inl (.base y (.inr ()))
     | .run h rid p n => .inl (.name (.inl (h, rid, p, n))) | .seed i u th => .inl (.name (.inr (i, u, th)))
  c | .side _ | .streams .. | .wide _ | .run .. => fun y => y | .seed .. => (· 0)
  law | .side _ | .streams .. | .wide _ | .run .. => PMF.map_id _ | .seed .. => head_law
  S b | .side z => boxed z = false ∧ ∀ x ∈ tagOf z, (x, true) ∉ b.kinds | .streams .. | .wide _ => True
      | .run _ x .. | .seed _ _ x => (x, true) ∈ b.kinds
  U b z := ∃ x ∈ tagOf z, (x, true) ∉ b.kinds ∧ (x, false) ∉ b.kinds
  U' b | .inl (.name (.inl (_, x, _))) | .inl (.name (.inr (_, _, x))) => (x, true) ∉ b.kinds | _ => False
  inj b i j u w e := by
    rcases e with e | e
    · cases i <;> cases j <;> cases e <;> first | rfl | exact (Bool.false_ne_true (Eq.symm u.1)).elim | exact (Bool.false_ne_true (Eq.symm w.1)).elim | exact absurd w (u.2 _ rfl) | exact absurd u (w.2 _ rfl)
    · cases i <;> cases j <;> cases e <;> rfl
theorem first_false (b : Book G) (x : Dig) (names) : (firstLinks G).Grows b { b.note x false with names := names } := by
  have e (y : Dig) : (y, true) ∈ (x, false) :: b.kinds ↔ (y, true) ∈ b.kinds := by simp
  refine ⟨fun i m => .inl ?_, fun z ⟨y, m, u, w⟩ => ⟨y, m, mt (e y).2 u, fun c => w (.tail _ c)⟩, fun z m => ?_⟩
  · cases i
    exacts [⟨m.1, fun y u => mt (e y).2 (m.2 y u)⟩, trivial, trivial, (e _).1 m, (e _).1 m]
  · rcases z with (_ | _ | (⟨_, y, _⟩ | ⟨_, _, y⟩)) | _
    exacts [m, m, mt (e y).2 m, mt (e y).2 m, m]
theorem first_true (b : Book G) {x : Dig} (h : (x, false) ∉ b.kinds) (truth offs roles) :
    (firstLinks G).Grows b { b.note x true with truth := truth, offs := offs, roles := roles } := by
  have new (y : Dig) (m : (y, true) ∈ (x, true) :: b.kinds) : (y, true) ∈ b.kinds ∨ ((y, true) ∉ b.kinds ∧ (y, false) ∉ b.kinds) ∧ (y, true) ∉ b.kinds := by
    by_cases c : (y, true) ∈ b.kinds
    · exact .inl c
    · cases (List.mem_cons.1 m).resolve_right c; exact .inr ⟨⟨c, h⟩, c⟩
  refine ⟨fun i m => ?_, fun z ⟨y, m, u, w⟩ => ⟨y, m, fun c => u (.tail _ c), fun c => w (.tail _ c)⟩, fun z m => ?_⟩
  · cases i
    exacts [.inl ⟨m.1, fun y u c => m.2 y u (.tail _ c)⟩, .inl trivial, .inl trivial, (new _ m).imp_right fun w => ⟨⟨_, rfl, w.1⟩, w.2⟩,
      (new _ m).imp_right fun w => ⟨⟨_, rfl, w.1⟩, w.2⟩]
  · rcases z with (_ | _ | (⟨_, y, _⟩ | ⟨_, _, y⟩)) | _
    exacts [m, m, fun c => m (.tail _ c), fun c => m (.tail _ c), m]
theorem before_le (B) : (skeletal (RealKem.belowLaw G) before).chance B ≤ (skeletal (boxedLaw G) (mixed false)).chance B := by
  refine simulated (I := (firstLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun b b' T T' m i => ?_) (fun b a b' f T T' K K' d i h => ?_) (Links.start _) B
  · rcases cell_cases z with ⟨rk, a, rfl⟩ | ⟨y, rfl⟩ | ⟨u, e⟩
    · exact i.read (.streams rk a) trivial nofun id h
    · exact i.read (.wide y) trivial nofun id h
    · rw [e]; exact i.read (.side z) ⟨u, by rw [tag_none n]; nofun⟩ (fun ⟨_, m, _⟩ => nomatch (tag_none n).symm.trans m) id h
  · cases m with
    | same => exact i
    | name rid p h => exact i.grow (first_false ..)
    | note rid R c => exact i.grow (first_true b c.1 _ _ _)
  have still {x} (c : (x, true) ∉ b.kinds) : (x, true) ∉ (x, false) :: b.kinds := by simpa using c
  cases f with
  | seeds j u th c =>
    exact (i.grow (first_false b th _)).read (.side (.inl (.inl (.seeds j u th)))) ⟨rfl, fun _ e => by cases e; exact still c⟩
      (fun ⟨_, e, _, w⟩ => by cases e; exact w (.head _)) id h
  | run h' rid p c =>
    exact (i.grow (first_false b rid _)).read (.side (.inl (.inr (.run h' rid p _)))) ⟨rfl, fun _ e => by cases e; exact still c⟩
      (fun ⟨_, e, _, w⟩ => by cases e; exact w (.head _)) id h
  | sure h' rid x y R c | off h' rid x y R c =>
    exact (i.grow (first_true b c.1 _ _ _)).read (.run h' rid (pairOf x y) _) (.head _) (fun ⟨_, e, w, _⟩ => by cases e; exact w (.head _)) (fun w => w (.head _))
      fun v T T' i => i.read (.streams v _) trivial nofun id fun f T T' i =>
        i.read (.side (.inl (.inr (.pad h' rid x y _)))) ⟨rfl, nofun⟩ nofun id fun p => h (update (show PairStreams from f) .online p)
  | wide j u th c =>
    exact (i.grow (first_true b c _ _ _)).read (.seed j u th) (.head _) (fun ⟨_, e, w, _⟩ => by cases e; exact w (.head _)) (fun w => w (.head _))
      fun v T T' i => i.read (.wide (v 0)) trivial nofun id fun y T T' i => i.read (.side (.inl (.inr (.base (.wide y))))) ⟨rfl, nofun⟩ nofun id h
def secondLinks (G : Setup) : Links (G := G) (boxedLaw G) (RealKem.belowLaw G) where
  ι := Second G
  e | .side z => .inr z | .streams rk n => .inl (.base rk (.inl n)) | .wide y => .inl (.base y (.inr ()))
    | .first h rid p => .inr (.inl (.inr (.run h rid p (rising h ∅ p))))
    | .sure h rid a b R | .off h rid a b R => .inl (.own (.inl (h, rid, pairOf a b, rising h R (pairOf a b))) (.inl (nums h R a b)))
    | .own i u th => .inl (.own (.inr (i, u, th)) (.inr ()))
  e' | .side z => z | .streams rk n => .inl (.inl (.base (.streams rk n))) | .wide y => .inl (.inr (.base (.source y)))
     | .first _ rid p => .inl (.inl (.key rid p)) | .sure _ rid a b _ => .inl (.inr (.flow rid a b)) | .off h rid a b _ => .inl (.inr (.off h rid a b))
     | .own i u th => .inl (.inr (.source i u th))
  c | .side _ | .streams .. | .wide _ | .first .. | .sure .. | .off .. | .own .. => fun y => y
  law | .side _ | .streams .. | .wide _ | .first .. | .sure .. | .off .. | .own .. => PMF.map_id _
  S b | .side z => Sided b z | .first h rid p => b.names.lookup (rid, p) = some h 
      | .sure h rid x y R => b.roles.lookup rid = some R ∧ b.truth.lookup (rid, pairOf x y) = some h
      | .off h rid x y R => b.roles.lookup rid = some R ∧ b.truth.lookup (rid, pairOf x y) ≠ some h | _ => True
  U b | .inr (.inl (.inr (.run _ rid p _))) => b.names.lookup (rid, p) = none
      | .inl (.own (.inl (h, rid, p, _)) _) => b.roles.lookup rid = none ∨ b.truth.lookup (rid, p) ≠ some h ∧ (rid, p, h) ∉ b.offs | _ => False
  U' b | .inl (.inl (.key rid p)) => b.names.lookup (rid, p) = none | .inl (.inr (.off _ rid ..)) => b.roles.lookup rid = none
       | .inl (.inr (.flow rid x y)) => b.roles.lookup rid = none ∨ b.truth.lookup (rid, pairOf x y) = none | _ => False
  inj b i j u w e := by
    rcases e with e | e
    · cases i <;> cases j <;> (first
        | cases e
        | (injection e with e; injection e with e₁ e₂; injection e₂ with e₂; injection e₁ with e₁
           obtain rfl := congrArg Prod.fst e₁; obtain rfl := congrArg (·.2.1) e₁; cases Option.some.inj (u.1.symm.trans w.1)
           obtain ⟨rfl, rfl⟩ := ends_eq (congrArg (·.2.2.1) e₁) e₂)) <;>
        first | rfl | exact absurd w (u rfl) | exact absurd u (w rfl) | exact absurd w.2 u.2 | exact absurd u.2 w.2
    · cases i <;> cases j <;> cases e <;> first | rfl | exact u.elim | exact w.elim | exact (Bool.false_ne_true (Eq.symm u)).elim | exact (Bool.false_ne_true (Eq.symm w)).elim |
        (cases Option.some.inj (u.symm.trans w); rfl) | (cases Option.some.inj (u.1.symm.trans w.1); first | rfl | (cases Option.some.inj (u.2.symm.trans w.2); rfl))
theorem second_note (b : Book G) (x k) : (secondLinks G).Grows b (b.note x k) :=
  ⟨fun i m => .inl (by cases i <;> first | exact m | (rename_i z; rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)),
    fun z m => by rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _; (any_goals cases c); all_goals exact m,
    fun z m => by rcases z with (c | c) | _; (any_goals cases c); all_goals exact m⟩
theorem second_name (b : Book G) (rid p h) : (secondLinks G).Grows b (b.name rid p h) := by
  have w (c) := lookup_cases b.names (rid, p) c h
  have n (c) (m : (b.names ++ [((rid, p), h)]).lookup c = none) : b.names.lookup c = none := (w c).elim (fun e => e.symm.trans m) (·.1)
  refine ⟨fun i m => ?_, fun z m => ?_, fun z m => ?_⟩
  · cases i with
    | side z =>
      refine .inl ?_
      rcases z with (c | c) | z
      · cases c <;> exact m
      · cases c with
        | run h' rid' p' n' => exact fun q => (w (rid', p')).elim (fun e c => m q (e.trans c)) fun e c => nomatch e.1.symm.trans c
        | _ => exact m
      · exact m
    | first h' rid' p' => exact (w (rid', p')).elim (fun e => .inl (e.symm.trans m)) fun e => .inr ⟨e.1, e.1⟩
    | _ => exact .inl m
  · rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
    any_goals cases c
    all_goals first | exact m | exact n _ m
  · rcases z with (c | c) | _
    any_goals cases c
    all_goals first | exact m | exact n _ m
theorem role_cases {b : Book G} {rid R} (f : b.Fits rid R) (x : Dig) :
    ((rid, R) :: b.roles).lookup x = b.roles.lookup x ∨ b.roles.lookup x = none ∧ x = rid := by
  by_cases c : x = rid
  swap; · exact .inl (by simp [List.lookup_cons, beq_false_of_ne c])
  subst c
  rcases e : b.roles.lookup x with _ | y
  · exact .inr ⟨rfl, rfl⟩
  · obtain ⟨l, l', u, -⟩ := List.lookup_eq_some_iff.1 e
    exact .inl (by rw [f.2 (x, y) (by rw [u]; simp) rfl |>.symm]; simp [List.lookup_cons])
theorem role_self (l : List (Dig × Finset (Party G))) (rid R) : ((rid, R) :: l).lookup rid = some R := by simp [List.lookup_cons]
theorem second_cast (b : Book G) {rid R} (f : b.Fits rid R) : (secondLinks G).Grows b (b.cast rid R) := by
  have n (x) (m : ((rid, R) :: b.roles).lookup x = none) : b.roles.lookup x = none := (role_cases f x).elim (fun e => e.symm.trans m) (·.1)
  refine ⟨fun i m => ?_, fun z m => ?_, fun z m => ?_⟩
  · cases i with
    | side z => exact .inl (by rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)
    | sure h' rid' x y R' => exact (role_cases f rid').imp (fun e => ⟨e.symm.trans m.1, m.2⟩) fun e => ⟨.inl e.1, .inl e.1⟩
    | off h' rid' x y R' => exact (role_cases f rid').imp (fun e => ⟨e.symm.trans m.1, m.2⟩) fun e => ⟨.inl e.1, e.1⟩
    | _ => exact .inl m
  · rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
    any_goals cases c
    all_goals first | exact m | exact m.imp_left (n _)
  · rcases z with (c | c) | _
    any_goals cases c
    all_goals first | exact m | exact n _ m | exact m.imp_left (n _)
theorem second_sure (b : Book G) (rid p h) (u : b.truth.lookup (rid, p) = some h ∨ b.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ b.offs) :
    (secondLinks G).Grows b { b with truth := b.truth ++ [((rid, p), h)] } := by
  have w (c) := lookup_cases b.truth (rid, p) c h
  have n (c h') (m : (b.truth ++ [((rid, p), h)]).lookup c ≠ some h') : b.truth.lookup c ≠ some h' :=
    (w c).elim (fun e c => m (e.trans c)) fun e c => nomatch e.1.symm.trans c
  refine ⟨fun i m => ?_, fun z m => ?_, fun z m => ?_⟩
  · cases i with
    | side z => exact .inl (by rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)
    | sure h' rid' x y R' =>
      refine (w (rid', pairOf x y)).elim (fun e => .inl ⟨m.1, e.symm.trans m.2⟩) fun e => .inr ⟨.inr ⟨fun c => (nomatch e.1.symm.trans c), ?_⟩, .inr e.1⟩
      cases Option.some.inj (e.2.2.symm.trans m.2)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e.2.1
      rw [e₁, e₂]
      exact (u.resolve_left fun c => by rw [← e.2.1, e.1] at c; cases c).2
    | off h' rid' x y R' => exact .inl ⟨m.1, n _ _ m.2⟩
    | _ => exact .inl m
  · rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
    any_goals cases c
    all_goals first | exact m | exact m.imp_right fun m => ⟨n _ _ m.1, m.2⟩
  · rcases z with (c | c) | _
    any_goals cases c
    all_goals first | exact m | exact m.imp_right fun m => (w _).elim (fun e => e.symm.trans m) (·.1)
theorem second_off (b : Book G) (rid p h) : (secondLinks G).Grows b { b with offs := (rid, p, h) :: b.offs } :=
  ⟨fun i m => .inl (by cases i <;> first | exact m | (rename_i z; rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)),
    fun z m => by
      rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
      any_goals cases c
      all_goals first | exact m | exact m.imp_right fun m => ⟨m.1, fun c => m.2 (.tail _ c)⟩,
    fun z m => by rcases z with (c | c) | _; (any_goals cases c); all_goals exact m⟩
theorem plain_side (b : Book G) {z : At G} (n : ¬ Special z) (u : boxed z = false) :
    Sided b z ∧ ¬ (secondLinks G).U b (.inr z) ∧ ¬ (secondLinks G).U' b z := by
  rcases z with (c | c) | z
  · cases c <;> first | exact absurd trivial n | exact ⟨u, id, id⟩
  · cases c <;> first | exact absurd trivial n | exact ⟨u, id, id⟩
  · exact ⟨u, id, id⟩
theorem mixed_le (B) : (skeletal (boxedLaw G) merged).chance B ≤ (skeletal (RealKem.belowLaw G) halfway).chance B := by
  refine simulated (I := (secondLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun b b' T T' m i => ?_) (fun b a b' f T T' K K' d i h => ?_) (Links.start _) B
  · rcases cell_cases z with ⟨rk, a, rfl⟩ | ⟨y, rfl⟩ | ⟨u, e⟩
    · exact i.read (.streams rk a) trivial id id h
    · exact i.read (.wide y) trivial id id h
    · rw [show merged (.cell z) = _ from e true]; exact i.read (.side z) (plain_side b n u).1 (plain_side b n u).2.1 (plain_side b n u).2.2 h
  · cases m with
    | same => exact i
    | name rid p h => exact i.grow (second_name ..)
    | note rid R c => exact i.grow (second_cast b c)
  cases f with
  | seeds j u th c => exact (i.grow (second_note b th false)).read (.side (.inl (.inl (.seeds j u th)))) rfl id id h
  | run h' rid p c =>
    by_cases e : (b.name rid p h').names.lookup (rid, p) = some h'
    · simp only [halfway, after', e, decide_true, if_true]
      exact (i.grow (second_name b rid p h')).read (.first h' rid p) e (lookup_some _ _ _) (lookup_some _ _ _) h
    · simp only [halfway, after', e, decide_false, Bool.false_eq_true, if_false]
      exact (i.grow (second_name b rid p h')).read (.side (.inl (.inr (.run h' rid p _)))) (fun _ => e) (lookup_some _ _ _) id h
  | sure h' rid x y R c u =>
    have r := role_self b.roles rid R
    have e : (b.truth ++ [((rid, pairOf x y), h')]).lookup (rid, pairOf x y) = some h' := by
      rw [lookup_more]; rcases u with u | u; exacts [by rw [u]; rfl, by rw [u.1, if_pos rfl]; rfl]
    exact ((i.grow (second_cast b c)).grow (second_sure _ rid _ h' u)).read (.sure h' rid x y R) ⟨r, e⟩ (fun w => w.elim (fun w => nomatch r.symm.trans w) fun w => w.1 e)
      (fun w => w.elim (fun w => nomatch r.symm.trans w) (lookup_some _ _ _)) h
  | off h' rid x y R c u =>
    have r := role_self b.roles rid R
    exact ((i.grow (second_cast b c)).grow (second_off _ rid _ h')).read (.off h' rid x y R) ⟨r, u⟩ (fun w => w.elim (fun w => nomatch r.symm.trans w) fun w => w.2 (.head _))
      (fun w => nomatch r.symm.trans w) h
  | wide j u th c =>
    exact (i.grow (second_note b th true)).read (.own j u th) trivial id id fun y T T' i =>
      i.read (.side (.inl (.inr (.base (.wide y))))) rfl id id h

/-! ## The late pad joins the private stream -/
abbrev ownAt (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) : BoxAt G :=
  .inl (.own (.inl (h, rid, pairOf a b, rising h R (pairOf a b))) (.inl (nums h R a b)))
abbrev padAt (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) : BoxAt G := .inr (.inl (.inr (.pad h rid a b (marks h R a b))))
theorem own_iff {h h' rid rid'} {a b a' b' : Party G} {R R'} : ownAt h rid a b R = ownAt h' rid' a' b' R' ↔ padAt h rid a b R = padAt h' rid' a' b' R' := by
  simp only [Sum.inl.injEq, Sum.inr.injEq, Hop.Keyed.Cell.own.injEq, Extra.pad.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl, p, r⟩, n⟩
    obtain ⟨rfl, rfl⟩ := ends_eq p n
    exact ⟨rfl, rfl, rfl, rfl, marks_iff.2 ⟨r, n⟩⟩
  · rintro ⟨rfl, rfl, rfl, rfl, m⟩
    exact ⟨⟨rfl, rfl, rfl, (marks_iff.1 m).1⟩, (marks_iff.1 m).2⟩
def Padded (T T' : Tab (Boxed G)) : Prop := (∀ z, (∀ h rid a b R, z ≠ ownAt h rid a b R ∧ z ≠ padAt h rid a b R) → T z = T' z) ∧
  ∀ h rid a b R, T (ownAt h rid a b R) = none ∧ T (padAt h rid a b R) = none ∧ T' (ownAt h rid a b R) = none ∨
    ∃ (f : PairStreams) (p : Pad), T (ownAt h rid a b R) = some f ∧ T (padAt h rid a b R) = some p ∧ T' (ownAt h rid a b R) = some (update f .online p)
theorem Padded.read {T T' : Tab (Boxed G)} (h : Padded T T') (z : BoxAt G) (n : ∀ h rid a b R, z ≠ ownAt h rid a b R ∧ z ≠ padAt h rid a b R)
    {k k' : Boxed G z → Prog (BoxAt G) (Boxed G) Bool} {d : ℝ≥0∞}
    (next : ∀ v T T', Padded T T' → lazy (boxedLaw G) (k v) T true ≤ lazy (boxedLaw G) (k' v) T' true + d) :
    lazy (boxedLaw G) (.ask z k) T true ≤ lazy (boxedLaw G) (.ask z k') T' true + d := by
  refine both_ask id (PMF.map_id _) (by rw [Option.map_id]; exact h.1 z n) fun v => next v _ _ ⟨fun y m => ?_, fun h' rid a b R => ?_⟩
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.1 y m
  · rw [put_ne _ _ (n _ _ _ _ _).1.symm, put_ne _ _ (n _ _ _ _ _).2.symm, put_ne _ _ (n _ _ _ _ _).1.symm]; exact h.2 h' rid a b R
theorem padded_le (B) : (skeletal (boxedLaw G) (mixed true)).chance B ≤ (skeletal (boxedLaw G) merged).chance B := by
  refine simulated (I := fun _ => Padded) (fun b z n T T' K K' d i h => ?_) (fun _ _ _ _ _ i => i) (fun b a b' f T T' K K' d i h => ?_)
    ⟨fun _ _ => rfl, fun _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩⟩ B
  · rcases cell_cases z with ⟨rk, a, rfl⟩ | ⟨y, rfl⟩ | ⟨u, e⟩
    · exact i.read (.inl (.base rk (.inl a))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) h
    · exact i.read (.inl (.base y (.inr ()))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) h
    · rw [show merged (.cell z) = _ from e true, e]; exact i.read (.inr z) (fun _ _ _ _ _ => ⟨nofun, fun c => n (by cases c; trivial)⟩) h
  have flow (h' rid x y R) (K K' : PairStreams → Prog (BoxAt G) (Boxed G) Bool)
      (h : ∀ v T T', Padded T T' → lazy (boxedLaw G) (K v) T true ≤ lazy (boxedLaw G) (K' v) T' true + d) :
      lazy (boxedLaw G) (.ask (ownAt h' rid x y R) fun f : PairStreams => .ask (padAt h' rid x y R) fun p : Pad => K (update f .online p)) T true ≤
        lazy (boxedLaw G) (.ask (ownAt h' rid x y R) K') T' true + d := by
    rcases i.2 h' rid x y R with ⟨u, u', w⟩ | ⟨f, p, e₁, e₂, e₃⟩
    swap; · rw [lazy_ask_some _ e₁, lazy_ask_some _ e₂, lazy_ask_some _ e₃]; exact h _ _ _ i
    rw [lazy_new _ u, lazy_new _ w, ← avg_plus]
    refine le_of_le_of_eq (avg_le_avg fun f _ => ?_) (avg_unif_set (X := PairStreams) (Y := Pad) (· .online) (fun f p => update f .online p)
      (fun _ _ => update_self ..) (fun _ _ => by simp) fun f => lazy (boxedLaw G) (K' f) (put T' (ownAt h' rid x y R) f) true + d).symm
    rw [lazy_new _ ((put_ne _ _ (by nofun)).trans u')]
    refine avg_le_avg fun p _ => h _ _ _ ⟨fun c m => ?_, fun h₂ rid₂ a b R₂ => ?_⟩
    · rw [put_ne _ _ (m _ _ _ _ _).2, put_ne _ _ (m _ _ _ _ _).1, put_ne _ _ (m _ _ _ _ _).1]; exact i.1 c m
    by_cases c : padAt h₂ rid₂ a b R₂ = padAt h' rid x y R
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Extra.pad.injEq] at c
      obtain ⟨rfl, rfl, rfl, rfl, m⟩ := c
      unfold ownAt padAt
      rw [m, (marks_iff.1 m).1, (marks_iff.1 m).2]
      exact .inr ⟨f, p, (put_ne _ _ (by nofun)).trans (put_self ..), put_self .., put_self ..⟩
    · have c' : ownAt h₂ rid₂ a b R₂ ≠ ownAt h' rid x y R := fun e => c (own_iff.1 e)
      rw [put_ne _ _ (by nofun), put_ne _ _ c', put_ne _ _ c, put_ne _ _ (by nofun), put_ne _ _ c']; exact i.2 ..
  cases f with
  | seeds j u th => exact i.read (.inr (.inl (.inl (.seeds j u th)))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) h
  | run h' rid p => exact i.read (.inr (.inl (.inr (.run h' rid p _)))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) h
  | sure h' rid x y R | off h' rid x y R => exact flow h' rid x y R K K' h
  | wide j u th =>
    exact i.read (.inl (.own (.inr (j, u, th)) (.inr ()))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) fun y T T' i =>
      i.read (.inr (.inl (.inr (.base (.wide y))))) (fun _ _ _ _ _ => ⟨nofun, nofun⟩) h

/-! ## The key of the wide integers -/
abbrev wideLaw : (x : Unit) → PMF (Wides x) := fun _ => unif _
abbrev widedLaw (G : Setup) : (z : WideAt G) → PMF (Wided G z) := Many.lowLaw wideLaw (RealKem.belowLaw G)
/-- The cell of a maker is its key before the search (false), and its streams after it. -/
def made : Bool → Maker G → At G | false, x => .inl (.inr (.source x.1 x.2.1 x.2.2)) | true, x => .inl (.inr (.wide x.1 x.2.1 x.2.2))
def thirdLinks (G : Setup) : Links (G := G) (RealKem.belowLaw G) (widedLaw G) where
  ι := At G ⊕ Dig ⊕ Maker G
  e | .inl z => z | .inr (.inl y) => .inl (.inr (.base (.wide y))) | .inr (.inr x) => .inl (.inr (.source x.1 x.2.1 x.2.2))
  e' | .inl z => .inr z | .inr (.inl y) => .inl (.base y ()) | .inr (.inr x) => .inl (.name x)
  c | .inl _ | .inr (.inl _) | .inr (.inr _) => fun y => y
  law | .inl _ | .inr (.inl _) | .inr (.inr _) => PMF.map_id _
  S _ | .inl z => widened z = false ∧ ∀ x, z ≠ made false x | _ => True
  U _ _ := False
  U' _ _ := False
  inj b i j u w e := by
    rcases e with e | e <;> rcases i with i | i | ⟨_, _, _⟩ <;> rcases j with j | j | ⟨_, _, _⟩ <;> cases e <;>
      first | rfl | exact (Bool.false_ne_true (Eq.symm u.1)).elim | exact (Bool.false_ne_true (Eq.symm w.1)).elim | exact (u.2 (_, _, _) rfl).elim | exact (w.2 (_, _, _) rfl).elim
def fourthLinks (G : Setup) : Links (G := G) (widedLaw G) (RealKem.belowLaw G) where
  ι := At G ⊕ Dig ⊕ Maker G
  e | .inl z => .inr z | .inr (.inl y) => .inl (.base y ()) | .inr (.inr x) => .inl (.own x ())
  e' | .inl z => z | .inr (.inl y) => .inl (.inr (.base (.wide y))) | .inr (.inr x) => .inl (.inr (.wide x.1 x.2.1 x.2.2))
  c | .inl _ | .inr (.inl _) | .inr (.inr _) => fun y => y
  law | .inl _ | .inr (.inl _) | .inr (.inr _) => PMF.map_id _
  S _ | .inl z => widened z = false ∧ ∀ x, z ≠ made true x | _ => True
  U _ _ := False
  U' _ _ := False
  inj b i j u w e := by
    rcases e with e | e <;> rcases i with i | i | ⟨_, _, _⟩ <;> rcases j with j | j | ⟨_, _, _⟩ <;> cases e <;>
      first | rfl | exact (Bool.false_ne_true (Eq.symm u.1)).elim | exact (Bool.false_ne_true (Eq.symm w.1)).elim | exact (u.2 (_, _, _) rfl).elim | exact (w.2 (_, _, _) rfl).elim
theorem halfway_le (B) : (skeletal (RealKem.belowLaw G) halfway).chance B ≤ (skeletal (widedLaw G) (mixed' false)).chance B := by
  refine simulated (I := (thirdLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun _ _ _ _ _ i => i) (fun b a b' f T T' K K' d i h => ?_) (Links.start _) B
  · obtain ⟨y, rfl⟩ | ⟨u, e⟩ := cell_cases' z
    · exact i.read (.inr (.inl y)) trivial id id h
    · rw [mixed', e]; exact i.read (.inl z) ⟨u, fun x c => n (c ▸ trivial)⟩ id id h
  replace i : (thirdLinks G).Holds b' T T' := i
  cases f with
  | seeds j u th => exact i.read (.inl (.inl (.inl (.seeds j u th)))) ⟨rfl, nofun⟩ id id h
  | run h' rid p =>
    simp only [halfway, mixed', toStep', after']; split_ifs
    exacts [i.read (.inl (.inl (.inl (.key rid p)))) ⟨rfl, nofun⟩ id id h, i.read (.inl (.inl (.inr (.run h' rid p _)))) ⟨rfl, nofun⟩ id id h]
  | sure h' rid x y => exact i.read (.inl (.inl (.inr (.flow rid x y)))) ⟨rfl, nofun⟩ id id h
  | off h' rid x y => exact i.read (.inl (.inl (.inr (.off h' rid x y)))) ⟨rfl, nofun⟩ id id h
  | wide j u th => exact i.read (.inr (.inr (j, u, th))) trivial id id fun y T T' i => i.read (.inr (.inl y)) trivial id id h
theorem wided_le (B) : (skeletal (widedLaw G) (mixed' true)).chance B ≤ (skeletal (RealKem.belowLaw G) (after' false)).chance B := by
  refine simulated (I := (fourthLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun _ _ _ _ _ i => i) (fun b a b' f T T' K K' d i h => ?_) (Links.start _) B
  · obtain ⟨y, rfl⟩ | ⟨u, e⟩ := cell_cases' z
    · exact i.read (.inr (.inl y)) trivial id id h
    · rw [mixed', e]; exact i.read (.inl z) ⟨u, fun x c => n (c ▸ trivial)⟩ id id h
  replace i : (fourthLinks G).Holds b' T T' := i
  cases f with
  | seeds j u th => exact i.read (.inl (.inl (.inl (.seeds j u th)))) ⟨rfl, nofun⟩ id id h
  | run h' rid p =>
    simp only [mixed', toStep', after']; split_ifs
    exacts [i.read (.inl (.inl (.inl (.key rid p)))) ⟨rfl, nofun⟩ id id h, i.read (.inl (.inl (.inr (.run h' rid p _)))) ⟨rfl, nofun⟩ id id h]
  | sure h' rid x y => exact i.read (.inl (.inl (.inr (.flow rid x y)))) ⟨rfl, nofun⟩ id id h
  | off h' rid x y => exact i.read (.inl (.inl (.inr (.off h' rid x y)))) ⟨rfl, nofun⟩ id id h
  | wide j u th => exact i.read (.inr (.inr (j, u, th))) trivial id id h

/-! ## The difference -/
def Shifted (T T' : Tab (Below G)) : Prop := (∀ z, (∀ h rid a b, z ≠ .inl (.inr (.off h rid a b))) → T z = T' z) ∧
  ∀ h rid a b, T (.inl (.inr (.off h rid a b))) = none ∧ T' (.inl (.inr (.off h rid a b))) = none ∨
    ∃ f u : PairStreams, T' (.inl (.inr (.flow rid a b))) = some f ∧ T' (.inl (.inr (.off h rid a b))) = some u ∧ T (.inl (.inr (.off h rid a b))) = some (f + u)
theorem Shifted.read {T T' : Tab (Below G)} (h : Shifted T T') (z : At G) (n : ∀ h rid a b, z ≠ .inl (.inr (.off h rid a b)))
    {k k' : Below G z → Low G Bool} {d : ℝ≥0∞} (next : ∀ v T T', Shifted T T' → T' z = some v → lazy (RealKem.belowLaw G) (k v) T true ≤ lazy (RealKem.belowLaw G) (k' v) T' true + d) :
    lazy (RealKem.belowLaw G) (.ask z k) T true ≤ lazy (RealKem.belowLaw G) (.ask z k') T' true + d := by
  have e := h.1 z n
  rcases u : T' z with _ | v
  swap; · rw [lazy_ask_some k (e.trans u), lazy_ask_some k' u]; exact next v T T' h u
  rw [lazy_new k (e.trans u), lazy_new k' u, ← avg_plus]
  refine avg_le_avg fun v _ => next v _ _ ⟨fun y m => ?_, fun h' rid a b => ?_⟩ (put_self ..)
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.1 y m
  · rw [put_ne _ _ (n _ _ _ _).symm, put_ne _ _ (n _ _ _ _).symm]
    exact (h.2 h' rid a b).imp_right fun ⟨f, w, e₁, e₂⟩ => ⟨f, w, (put_ne _ _ fun c => by subst c; rw [u] at e₁; cases e₁).trans e₁, e₂⟩
theorem idle_read (z : At G) (p : Low G Bool) (T : Tab (Below G)) : lazy (RealKem.belowLaw G) p T true = lazy (RealKem.belowLaw G) (.ask z fun _ => p) T true := by
  rcases u : T z with _ | v
  exacts [by rw [lazy_new _ u, fill_true p u], by rw [lazy_ask_some _ u]]
theorem summed_le (B) : (skeletal (RealKem.belowLaw G) (after' false)).chance B ≤ (skeletal (RealKem.belowLaw G) (after' true)).chance B := by
  refine simulated (I := fun _ => Shifted) (fun b z n T T' K K' d i h => ?_) (fun _ _ _ _ _ i => i) (fun b a b' f T T' K K' d i h => ?_)
    ⟨fun _ _ => rfl, fun _ _ _ _ => .inl ⟨rfl, rfl⟩⟩ B
  · exact i.read z (fun _ _ _ _ e => n (e ▸ trivial)) fun v T T' i _ => h v T T' i
  cases f with
  | seeds j u th => exact i.read (.inl (.inl (.seeds j u th))) nofun fun v T T' i _ => h v T T' i
  | wide j u th => exact i.read (.inl (.inr (.wide j u th))) nofun fun v T T' i _ => h v T T' i
  | sure h' rid x y => exact i.read (.inl (.inr (.flow rid x y))) nofun fun v T T' i _ => h v T T' i
  | run h' rid p =>
    simp only [after']; split_ifs
    exacts [i.read (.inl (.inl (.key rid p))) nofun fun v T T' i _ => h v T T' i, i.read (.inl (.inr (.run h' rid p _))) nofun fun v T T' i _ => h v T T' i]
  | off h' rid x y =>
    rw [idle_read (.inl (.inr (.flow rid x y)))]
    refine i.read (.inl (.inr (.flow rid x y))) nofun fun f T T' i e => ?_
    let z : At G := .inl (.inr (.off h' rid x y))
    show lazy _ (.ask z K) T true ≤ lazy _ (.ask z fun u : PairStreams => K' (f + u)) T' true + d
    rcases i.2 h' rid x y with ⟨u, u'⟩ | ⟨f', w, e₁, e₂, e₃⟩
    swap; · cases e.symm.trans e₁; rw [lazy_ask_some _ e₃, lazy_ask_some _ e₂]; exact h _ _ _ i
    rw [lazy_new _ u, lazy_new _ u', ← avg_plus]
    refine le_of_eq_of_le (congrArg (avg · _) (shift_law (A := PairStreams) f).symm) ((avg_map ..).trans_le (avg_le_avg fun o _ => ?_))
    refine h (f + o) _ _ ⟨fun c m => by rw [put_ne _ _ (m _ _ _ _), put_ne _ _ (m _ _ _ _)]; exact i.1 c m, fun h₂ rid₂ a b => ?_⟩
    by_cases c : (.inl (.inr (.off h₂ rid₂ a b)) : At G) = .inl (.inr (.off h' rid x y))
    · cases c; exact .inr ⟨f, o, by rw [put_ne _ _ (by nofun)]; exact e, put_self .., put_self ..⟩
    · rw [put_ne _ _ c, put_ne _ _ c, put_ne _ _ (by nofun)]; exact i.2 ..
def opened (G : Setup) : Prog (Step G) (Step.Ans G) (Unit × Mid G) := .draw (unif (Keys G)) fun K => .ret ((), { keys := K, learnt := RealKem.known G })
/-- The skeleton as a layer over the box. -/
def thinned (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Step.Ans G) Bool where
  σ := Mid G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opened G)
  host x s := alone (stepping' x s)
  last b s := alone (pure (b && decide s.Apart))
theorem thinned_run (B) : (thinned G).run B () = Hop.play (opened G) stepping' (fun b s => pure (b && decide s.Apart)) B := by
  rw [← aside_alone (thinned G).ν (Hop.play ..), alone, via_play]; rfl
theorem skeletal_eq (late : Bool) (B) : (skeletal (boxedLaw G) (mixed late)).chance B =
    (lazy (boxedLaw G) ((((thinned G).run B ()).via toBox).via (Many.low late)) (fun _ => none) true).toReal := by
  rw [skeletal, chance_on, thinned_run, via_play, via_play]
  refine congrArg (fun h => (lazy (boxedLaw G) (Hop.play _ h _ B) (fun _ => none) true).toReal) (funext fun x => funext fun s => ?_)
  rw [stepping', via_twice, via_twice]
  exact congrArg (skeleton x s).via (funext fun a => ((via_twice ..).symm.trans (step_mixed _ late a)).symm)
theorem thinned_profile (o : Step G → Bool) (h : ∀ q : Step G, q.marked → o q) : (thinned G).Profile Svc.marked o id := fun x s u => by
  have one (z : At G) (f : Below G z → x.Ans) (e : skeleton x s = plainly (.ask z fun y => .ret (f y, s))) :
      ∃ g : Prog _ (Two (Step.Ans G) Nothing) x.Ans, (thinned G).host x s = (·, s) <$> g ∧ ∀ k, Weigh o k g (id k) := by
    obtain ⟨q, f', e', m, -⟩ := step_cases z
    refine ⟨.ask (.inl (q true)) fun y => .ret (f (f' true y)), ?_, fun k => And.intro (h _ m) ⟨le_rfl, fun _ => trivial⟩⟩
    show alone ((skeleton x s).via (toStep x.marked)) = _
    rw [e, u]
    show alone (toStep true (.cell z) >>= _) = _
    rw [e']; rfl
  cases x with
  | ora z => exact one (.inr z) id rfl
  | ask x => exact one (.inl (.inl (.base x))) id (congrArg (fun p => plainly ((·, s) <$> p)) (ask_base s x))
  | more x => obtain ⟨c, f, e, -⟩ := more_one s x; exact one (.inl (.inr c)) f (congrArg (fun p => plainly ((·, s) <$> p)) e)
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem thinned_own (c : Step G → Bool) (side : ∀ z, c (.inr (false, z)) = false) (cell : ∀ z, Upto c (toStep false (.cell z)) (under' z).toNat) (t : Tame B M) :
    (thinned G).Own Svc.marked (onBelow c) B ((6 * G.n + 2 ^ 10) * M + 0 * 0 + 0 * 0) :=
  own_of_cost (thinned G) Svc.marked _ (fun x => if x.marked then 0 else cost x) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
    (fun x s o _ => upto_alone (by
      rw [if_neg o]; show Upto c ((skeleton x s).via (toStep x.marked)) _
      rw [eq_false_of_ne_true o]; exact upto_step c side false _ cell (shape s x))) (fun _ _ => .ret _) B _
    (fun _ => weighs_of (bad := fun _ => false) (c₂ := fun _ => false) (c₃ := fun _ => false) (fun x _ => by
      rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
      any_goals cases x
      all_goals first | exact Nat.zero_le _ | exact le_rfl) _ _ _ _ t.wishes (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
    fun _ => Sessions.calls_none _
def opened' (G : Setup) : Prog (Step' G) (Step'.Ans G) (Unit × Mid G) := .draw (unif (Keys G)) fun K => .ret ((), { keys := K, learnt := RealKem.known G })
/-- The skeleton as a layer over the box. -/
def thinned' (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Step'.Ans G) Bool where
  σ := Mid G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opened' G)
  host x s := alone (stepping'' x s)
  last b s := alone (pure (b && decide s.Apart))
theorem thinned_run' (B) : (thinned' G).run B () = Hop.play (opened' G) stepping'' (fun b s => pure (b && decide s.Apart)) B := by
  rw [← aside_alone (thinned' G).ν (Hop.play ..), alone, via_play]; rfl
theorem skeletal_eq' (late : Bool) (B) : (skeletal (widedLaw G) (mixed' late)).chance B =
    (lazy (widedLaw G) ((((thinned' G).run B ()).via toBox').via (Many.low late)) (fun _ => none) true).toReal := by
  rw [skeletal, chance_on, thinned_run', via_play, via_play]
  refine congrArg (fun h => (lazy (widedLaw G) (Hop.play _ h _ B) (fun _ => none) true).toReal) (funext fun x => funext fun s => ?_)
  rw [stepping'', via_twice, via_twice]
  exact congrArg (skeleton x s).via (funext fun a => ((via_twice ..).symm.trans (step_mixed' _ late a)).symm)
theorem thinned_profile' (o : Step' G → Bool) (h : ∀ q : Step' G, q.marked → o q) : (thinned' G).Profile Svc.marked o id := fun x s u => by
  have one (z : At G) (f : Below G z → x.Ans) (e : skeleton x s = plainly (.ask z fun y => .ret (f y, s))) :
      ∃ g : Prog _ (Two (Step'.Ans G) Nothing) x.Ans, (thinned' G).host x s = (·, s) <$> g ∧ ∀ k, Weigh o k g (id k) := by
    obtain ⟨q, f', e', m, -⟩ := step_cases' z
    refine ⟨.ask (.inl (q true)) fun y => .ret (f (f' true y)), ?_, fun k => And.intro (h _ m) ⟨le_rfl, fun _ => trivial⟩⟩
    show alone ((skeleton x s).via (toStep' x.marked)) = _
    rw [e, u]
    show alone (toStep' true (.cell z) >>= _) = _
    rw [e']; rfl
  cases x with
  | ora z => exact one (.inr z) id rfl
  | ask x => exact one (.inl (.inl (.base x))) id (congrArg (fun p => plainly ((·, s) <$> p)) (ask_base s x))
  | more x => obtain ⟨c, f, e, -⟩ := more_one s x; exact one (.inl (.inr c)) f (congrArg (fun p => plainly ((·, s) <$> p)) e)
  | _ => cases u
theorem thinned_own' (c : Step' G → Bool) (cell : ∀ z, Upto c (toStep' false (.cell z)) (under' z).toNat) (t : Tame B M) :
    (thinned' G).Own Svc.marked (onBelow c) B ((6 * G.n + 2 ^ 10) * M + 0 * 0 + 0 * 0) :=
  own_of_cost (thinned' G) Svc.marked _ (fun x => if x.marked then 0 else cost x) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
    (fun x s o _ => upto_alone (by
      rw [if_neg o]; show Upto c ((skeleton x s).via (toStep' x.marked)) _
      rw [eq_false_of_ne_true o]; exact upto_step' c false _ cell (shape s x))) (fun _ _ => .ret _) B _
    (fun _ => weighs_of (bad := fun _ => false) (c₂ := fun _ => false) (c₃ := fun _ => false) (fun x _ => by
      rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
      any_goals cases x
      all_goals first | exact Nat.zero_le _ | exact le_rfl) _ _ _ _ t.wishes (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
    fun _ => Sessions.calls_none _
theorem guarded_le (B) : (RealKem.guarded G).chance B = (skeletal (RealKem.belowLaw G) before).chance B := by
  have (p : Served G Bool) (s : Mid G) : p.serve (mid true false false) (forget s) = Prod.map id forget <$> p.serve (fun x s => (skeleton x s).via before) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      show mid true false false x (forget s) >>= _ = _ <$> ((skeleton x s).via before >>= _)
      rw [← guarded_eq, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  rw [RealKem.guarded, RealKem.staged, skeletal, chance_on, chance_on]
  refine congrArg (fun p => (lazy (RealKem.belowLaw G) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun K => ?_))
  show (B ()).serve (mid true false false) (forget { keys := K, learnt := RealKem.known G }) >>= _ = (B ()).serve (fun x s => (skeleton x s).via before) { keys := K, learnt := RealKem.known G } >>= _
  rw [this, bind_map_left]
  exact congrArg _ (funext fun r => by simp only [true_implies]; rfl)
theorem flowing_ge (B) : (skeletal (RealKem.belowLaw G) (after' true)).chance B = (RealKem.flowing G).chance B := by
  rw [RealKem.flowing, RealKem.staged, skeletal, funext fun x => funext (flowing_eq x)]
  simp only [true_implies]; rfl
theorem near_then {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (le : 0 ≤ e) (lx : 0 ≤ x') (lc : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  unfold Near at *
  have u : √(b + e) ≤ √(c + (e + e')) + x' := by
    have s1 := Real.sq_sqrt lc; have s0 := Real.sqrt_nonneg (c + e')
    have s2 := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith); have s3 := Real.sqrt_nonneg (c + (e + e'))
    have m : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
    have := (Real.sqrt_le_left (by positivity)).1 h'
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  linarith
theorem toFlowing : RealKem.ToFlowing := fun G B v M mono hv t _ => by
  let n := (6 * G.n + 2 ^ 10) * M + 0 * 0 + 0 * 0; let s := secrets G M
  have hn : n ≤ own G M := by simp only [n, own]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have hs : n ≤ s := by simp only [n, s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have gains := (tools.passes _ _ _ _ _ _ _ _ (thinned G) _ _ id (thinned_profile _ fun _ u => u)).1 ⟨{ keys := (0, 0) }⟩ B v _
    (thinned_own Step.marked (fun _ => rfl) (fun z => by obtain ⟨q, f, e, -, m, -⟩ := step_cases z; rw [e]; exact .ask _ _ (by rw [m]; exact boxed_le z)) t) hv
  have e : (fun q : Step G => !!q.eval) = Step.eval := funext fun _ => Bool.not_not _
  have few := (tools.passes _ _ _ _ _ _ _ _ (thinned G) _ (!Step.eval ·) id (thinned_profile _ fun q u => by
    rcases q with (_ | _) | _; exacts [rfl, absurd u Bool.false_ne_true, rfl])).2.1 B n
    (by rw [e]; exact thinned_own Step.eval (fun _ => rfl) (fun z => by obtain ⟨q, f, e, -, -, m, -⟩ := step_cases z; rw [e]; exact .ask _ _ (by rw [m]; exact Nat.zero_le _)) t) ()
  rw [e] at few
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by cases x <;> infer_instance
  have k := Many.hidden s (restLaw G) (RealKem.belowLaw G) toBox Step.marked
    (fun q u => by
      rcases q with (⟨a, x⟩ | _) | z
      exacts [⟨.inl (.ask a x), id, rfl, Bool.false_ne_true⟩, absurd u Bool.false_ne_true, ⟨.inr z.2, id, rfl, Bool.false_ne_true⟩])
    (fun q u => by
      rcases q with (_ | _) | z
      exacts [absurd rfl u, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]) ((thinned G).run B) _ gains
    (Upto.via (c := Step.eval) ⟨Law.calls_mono few hs⟩ evals).1
  have gains' := (tools.passes _ _ _ _ _ _ _ _ (thinned' G) _ _ id (thinned_profile' _ fun _ u => u)).1 ⟨{ keys := (0, 0) }⟩ B v _
    (thinned_own' Step'.marked (fun z => by obtain ⟨q, f, e, -, m, -⟩ := step_cases' z; rw [e]; exact .ask _ _ m) t) hv
  have e' : (fun q : Step' G => !!q.eval) = Step'.eval := funext fun _ => Bool.not_not _
  have few' := (tools.passes _ _ _ _ _ _ _ _ (thinned' G) _ (!Step'.eval ·) id (thinned_profile' _ fun q u => by
    rcases q with (_ | _) | _; exacts [rfl, absurd u Bool.false_ne_true, rfl])).2.1 B n
    (by rw [e']; exact thinned_own' Step'.eval (fun z => by obtain ⟨q, f, e, -, -, m⟩ := step_cases' z; rw [e]; exact .ask _ _ (by rw [m]; exact Nat.zero_le _)) t) ()
  rw [e'] at few'
  have k' := Many.hidden s wideLaw (RealKem.belowLaw G) toBox' Step'.marked
    (fun q u => by
      rcases q with (⟨a, x⟩ | _) | z
      exacts [⟨.inl (.ask a x), id, rfl, Bool.false_ne_true⟩, absurd u Bool.false_ne_true, ⟨.inr z.2, id, rfl, Bool.false_ne_true⟩])
    (fun q u => by
      rcases q with (_ | _) | z
      exacts [absurd rfl u, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]) ((thinned' G).run B) _ gains'
    (Upto.via (c := Step'.eval) ⟨Law.calls_mono few' hs⟩ evals').1
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, ← skeletal_eq, ← skeletal_eq] at k
  rw [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, ← skeletal_eq', ← skeletal_eq'] at k'
  simp only [Gains.under, id, one_mul, zero_add] at k k'
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide n (own G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (div_nonneg (Nat.cast_nonneg _) (by positivity)) le_rfl
  simp only [n, s] at m₁ m₂ p₁ p₂ k k'
  have q : (0 : ℝ) ≤ (secrets G M : ℝ) ^ 2 / 2 ^ 513 := div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)
  have l₁ := (padded_le B).trans ((mixed_le B).trans (halfway_le B))
  have l₂ := (wided_le B).trans ((summed_le B).trans_eq (flowing_ge B))
  have z : 0 ≤ (skeletal (widedLaw G) (mixed' true)).chance B := ENNReal.toReal_nonneg
  refine near_widen (near_then (near_widen k ((guarded_le B).trans_le (before_le B)) (add_le_add l₁ le_rfl) le_rfl) k' (by linarith) p₁ (by linarith)) le_rfl ?_ (by linarith)
  rw [mul_div_assoc 3]
  linarith
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Flow.Wider
