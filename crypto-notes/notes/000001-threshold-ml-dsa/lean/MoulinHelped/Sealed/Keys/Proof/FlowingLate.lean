import MoulinHelped.Sealed.Keys.Proof.FlowingEarly
/-! # The private cells get their last names, and changed streams are the true table plus a difference -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

inductive Second (G : Setup)
  | side (z : At G) | streams (rk : Dig) (a b : Party G) | wide (y : Dig) | first (h : Option (Handle G)) (rid : Dig) (p : Pr G)
  | sure (h : Option (Handle G)) (rid : Dig) (a b : Party G) | off (h : Option (Handle G)) (rid : Dig) (a b : Party G) | own (i : Party G) (u : Source) (th : Dig)
  | lane (h : Option (Handle G)) (v : Dig) (p : Pr G) | slip (h : Option (Handle G)) (v : Dig) (p : Pr G)
def Sided (b : Book G) : At G → Prop
  | .inl (.inr (.run h rid p)) => b.names.lookup (rid, p) ≠ some h
  | .inl (.inl (.key ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.wide ..))
  | .inl (.inl (.pad ..)) | .inl (.inr (.pad ..)) | .inl (.inr (.slip ..)) => False
  | z => under' z = false
def secondLinks (G : Setup) : Links (G := G) (boxedLaw G) (belowLaw G) where
  ι := Second G
  e | .side z => .inr z | .streams rk a b => .inl (.base rk (.inl (a, b))) | .wide y => .inl (.base y (.inr ()))
    | .first h rid p => .inr (.inl (.inr (.run h rid p)))
    | .sure h rid a b | .off h rid a b => .inl (.own (.inl (h, rid, pairOf a b)) (.inl (a, b))) | .own i u th => .inl (.own (.inr (i, u, th)) (.inr ()))
    | .lane h v p | .slip h v p => .inr (.inl (.inr (.pad h v p)))
  e' | .side z => z | .streams rk a b => .inl (.inl (.base (.streams rk a b))) | .wide y => .inl (.inr (.base (.wide y)))
     | .first _ rid p => .inl (.inl (.key rid p)) | .sure _ rid a b => .inl (.inr (.flow rid a b)) | .off h rid a b => .inl (.inr (.off h rid a b))
     | .own i u th => .inl (.inr (.wide i u th)) | .lane _ v p => .inl (.inl (.pad v p)) | .slip h v p => .inl (.inr (.slip h v p))
  c | .side _ | .streams .. | .wide _ | .first .. | .sure .. | .off .. | .own .. | .lane .. | .slip .. => fun y => y
  law | .side _ | .streams .. | .wide _ | .first .. | .sure .. | .off .. | .own .. | .lane .. | .slip .. => PMF.map_id _
  S b | .side z => Sided b z | .first h rid p => b.names.lookup (rid, p) = some h | .sure h rid x y => b.truth.lookup (rid, pairOf x y) = some h
      | .off h rid x y => b.truth.lookup (rid, pairOf x y) ≠ some h
      | .lane h v p => b.lanes.lookup (v, p) = some h | .slip h v p => b.lanes.lookup (v, p) ≠ some h | _ => True
  U b | .inr (.inl (.inr (.run _ rid p))) => b.names.lookup (rid, p) = none | .inr (.inl (.inr (.pad _ v p))) => b.lanes.lookup (v, p) = none
      | .inl (.own (.inl (h, rid, p)) _) => b.truth.lookup (rid, p) ≠ some h ∧ (rid, p, h) ∉ b.offs | _ => False
  U' b | .inl (.inl (.key rid p)) => b.names.lookup (rid, p) = none | .inl (.inr (.flow rid x y)) => b.truth.lookup (rid, pairOf x y) = none
       | .inl (.inl (.pad v p)) => b.lanes.lookup (v, p) = none | _ => False
  inj b i j u w e := by
    rcases e with e | e
    · cases i <;> cases j <;> (first
        | cases e
        | (injection e with e; injection e with e₁ e₂; cases e₂; injection e₁ with e₁
           obtain rfl := congrArg Prod.fst e₁; obtain rfl := congrArg (·.2.1) e₁)) <;> first | rfl | exact absurd w u | exact absurd u w | exact False.elim u | exact False.elim w
    · cases i <;> cases j <;> cases e <;> first | rfl | exact u.elim | exact w.elim | exact (Bool.false_ne_true (Eq.symm u)).elim | exact (Bool.false_ne_true (Eq.symm w)).elim |
        (cases Option.some.inj (u.symm.trans w); rfl)
theorem lookup_more {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a a' : A) (y : B) : (l ++ [(a, y)]).lookup a' = (l.lookup a').or (if a' = a then some y else none) := by
  rw [List.lookup_append]; congr 1; by_cases c : a' = a
  exacts [by simp [List.lookup_cons, c], by simp [List.lookup_cons, c, beq_false_of_ne c]]
theorem lookup_cases {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a a' : A) (y : B) :
    (l ++ [(a, y)]).lookup a' = l.lookup a' ∨ l.lookup a' = none ∧ a' = a ∧ (l ++ [(a, y)]).lookup a' = some y := by
  rw [lookup_more]; cases l.lookup a' <;> by_cases c : a' = a <;> simp [c]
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
        | run h' rid' p' => exact (w (rid', p')).elim (fun e c => m (e.trans c)) fun e c => nomatch e.1.symm.trans c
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
theorem second_sure (b : Book G) (rid p h) (u : b.truth.lookup (rid, p) = some h ∨ b.truth.lookup (rid, p) = none ∧ (rid, p, h) ∉ b.offs) :
    (secondLinks G).Grows b { b.note rid true with truth := b.truth ++ [((rid, p), h)] } := by
  have w (c) := lookup_cases b.truth (rid, p) c h
  have n (c h') (m : (b.truth ++ [((rid, p), h)]).lookup c ≠ some h') : b.truth.lookup c ≠ some h' :=
    (w c).elim (fun e c => m (e.trans c)) fun e c => nomatch e.1.symm.trans c
  refine ⟨fun i m => ?_, fun z m => ?_, fun z m => ?_⟩
  · cases i with
    | side z => exact .inl (by rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)
    | sure h' rid' x y =>
      refine (w (rid', pairOf x y)).elim (fun e => .inl (e.symm.trans m)) fun e => .inr ⟨⟨fun c => (nomatch e.1.symm.trans c), ?_⟩, e.1⟩
      cases Option.some.inj (e.2.2.symm.trans m)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e.2.1
      rw [e₁, e₂]
      exact (u.resolve_left fun c => by rw [← e.2.1, e.1] at c; cases c).2
    | off h' rid' x y => exact .inl (n _ _ m)
    | _ => exact .inl m
  · rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
    any_goals cases c
    all_goals first | exact m | exact ⟨n _ _ m.1, m.2⟩
  · rcases z with (c | c) | _
    any_goals cases c
    all_goals first | exact m | exact (w _).elim (fun e => e.symm.trans m) (·.1)
theorem second_off (b : Book G) (rid p h) : (secondLinks G).Grows b { b.note rid true with offs := (rid, p, h) :: b.offs } :=
  ⟨fun i m => .inl (by cases i <;> first | exact m | (rename_i z; rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)),
    fun z m => by
      rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
      any_goals cases c
      all_goals first | exact m | exact ⟨m.1, fun c => m.2 (.tail _ c)⟩,
    fun z m => by rcases z with (c | c) | _; (any_goals cases c); all_goals exact m⟩
theorem second_lay (b : Book G) (l) : (secondLinks G).Grows b { b with lanes := b.lanes ++ l } := by
  have n (c) (m : (b.lanes ++ l).lookup c = none) : b.lanes.lookup c = none := by
    rw [List.lookup_append] at m; exact (Option.or_eq_none_iff.1 m).1
  have k (c h) (e : b.lanes.lookup c = some h) : (b.lanes ++ l).lookup c = some h := by rw [List.lookup_append, e]; rfl
  refine ⟨fun i m => ?_, fun z m => ?_, fun z m => ?_⟩
  · cases i with
    | side z => exact .inl (by rcases z with (c | c) | z; (any_goals cases c); all_goals exact m)
    | lane h v p =>
      rcases e : b.lanes.lookup (v, p) with _ | h'
      exacts [.inr ⟨e, e⟩, .inl (e.trans ((k _ _ e).symm.trans m))]
    | slip h v p => exact .inl fun e => m (k _ _ e)
    | _ => exact .inl m
  · rcases z with (_ | ⟨_ | _, _⟩ | _) | (_ | c) | _
    any_goals cases c
    all_goals first | exact m | exact n _ m
  · rcases z with (c | c) | _
    any_goals cases c
    all_goals first | exact m | exact n _ m
theorem lookup_some {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a : A) (y : B) : (l ++ [(a, y)]).lookup a ≠ none := by
  rw [lookup_more]; cases l.lookup a <;> simp
theorem plain_side (b : Book G) {z : At G} (n : ¬ Special z) (u : under' z = false) :
    Sided b z ∧ ¬ (secondLinks G).U b (.inr z) ∧ ¬ (secondLinks G).U' b z := by
  rcases z with (c | c) | z
  · cases c <;> first | exact absurd trivial n | exact ⟨u, id, id⟩
  · cases c <;> first | exact absurd trivial n | exact ⟨u, id, id⟩
  · exact ⟨u, id, id⟩
theorem mixed_le (B) : (skeletal (boxedLaw G) (mixed true)).chance B ≤ (skeletal (belowLaw G) (after' false)).chance B := by
  refine simulated (I := (secondLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun b b' T T' m i => ?_) (fun b a b' f T T' K K' d i h => ?_)
    (fun b h' v p u T T' K K' d i h => ?_) (Links.start _) B
  rotate_right
  · by_cases e : b.lanes.lookup (v, p) = some h'
    · simp only [after', e, decide_true, if_true]; exact i.read (.lane h' v p) e u u h
    · simp only [after', e, decide_false, Bool.false_eq_true, if_false]; exact i.read (.slip h' v p) e u id h
  · rcases cell_cases z with ⟨rk, a, b', rfl⟩ | ⟨y, rfl⟩ | ⟨u, e⟩
    · exact i.read (.streams rk a b') trivial id id h
    · exact i.read (.wide y) trivial id id h
    · rw [e]; exact i.read (.side z) (plain_side b n u).1 (plain_side b n u).2.1 (plain_side b n u).2.2 h
  · cases m with
    | same => exact i
    | name rid p h => exact i.grow (second_name ..)
    | note rid c => exact i.grow (second_note ..)
    | lay l => exact i.grow (second_lay ..)
  cases f with
  | seeds j u th c => exact (i.grow (second_note b th false)).read (.side (.inl (.inl (.seeds j u th)))) rfl id id h
  | run h' rid p c =>
    by_cases e : (b.name rid p h').names.lookup (rid, p) = some h'
    · simp only [after', e, decide_true, if_true]
      exact (i.grow (second_name b rid p h')).read (.first h' rid p) e (lookup_some _ _ _) (lookup_some _ _ _) h
    · simp only [after', e, decide_false, Bool.false_eq_true, if_false]
      exact (i.grow (second_name b rid p h')).read (.side (.inl (.inr (.run h' rid p)))) e (lookup_some _ _ _) id h
  | sure h' rid x y c u =>
    have e : (b.truth ++ [((rid, pairOf x y), h')]).lookup (rid, pairOf x y) = some h' := by
      rw [lookup_more]; rcases u with u | u; exacts [by rw [u]; rfl, by rw [u.1, if_pos rfl]; rfl]
    exact (i.grow (second_sure b rid _ h' u)).read (.sure h' rid x y) e (fun w => w.1 e) (lookup_some _ _ _) h
  | off h' rid x y c u => exact (i.grow (second_off b rid _ h')).read (.off h' rid x y) u (fun w => w.2 (.head _)) id h
  | wide j u th c => exact (i.grow (second_note b th true)).read (.own j u th) trivial id id h

/-! ## The difference -/
def Free (z : At G) : Prop := (∀ h rid a b, z ≠ .inl (.inr (.off h rid a b))) ∧ ∀ h v p, z ≠ .inl (.inr (.slip h v p))
def Shifted (T T' : Tab (Below G)) : Prop := (∀ z, Free z → T z = T' z) ∧
  (∀ h rid a b, T (.inl (.inr (.off h rid a b))) = none ∧ T' (.inl (.inr (.off h rid a b))) = none ∨
    ∃ f u : PairStreams, T' (.inl (.inr (.flow rid a b))) = some f ∧ T' (.inl (.inr (.off h rid a b))) = some u ∧ T (.inl (.inr (.off h rid a b))) = some (f + u)) ∧
  ∀ h v p, T (.inl (.inr (.slip h v p))) = none ∧ T' (.inl (.inr (.slip h v p))) = none ∨
    ∃ f u : Lane, T' (.inl (.inl (.pad v p))) = some f ∧ T' (.inl (.inr (.slip h v p))) = some u ∧ T (.inl (.inr (.slip h v p))) = some (f + u)
theorem Shifted.read {T T' : Tab (Below G)} (h : Shifted T T') (z : At G) (n : Free z)
    {k k' : Below G z → Low G Bool} {d : ℝ≥0∞} (next : ∀ v T T', Shifted T T' → T' z = some v → lazy (belowLaw G) (k v) T true ≤ lazy (belowLaw G) (k' v) T' true + d) :
    lazy (belowLaw G) (.ask z k) T true ≤ lazy (belowLaw G) (.ask z k') T' true + d := by
  have e := h.1 z n
  rcases u : T' z with _ | v
  swap; · rw [lazy_ask_some k (e.trans u), lazy_ask_some k' u]; exact next v T T' h u
  rw [lazy_new k (e.trans u), lazy_new k' u, ← avg_plus]
  refine avg_le_avg fun v _ => next v _ _ ⟨fun y m => ?_, fun h' rid a b => ?_, fun h' v p => ?_⟩ (put_self ..)
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.1 y m
  · rw [put_ne _ _ (n.1 _ _ _ _).symm, put_ne _ _ (n.1 _ _ _ _).symm]
    exact (h.2.1 h' rid a b).imp_right fun ⟨f, w, e₁, e₂⟩ => ⟨f, w, (put_ne _ _ fun c => by subst c; rw [u] at e₁; cases e₁).trans e₁, e₂⟩
  · rw [put_ne _ _ (n.2 _ _ _).symm, put_ne _ _ (n.2 _ _ _).symm]
    exact (h.2.2 h' v p).imp_right fun ⟨f, w, e₁, e₂⟩ => ⟨f, w, (put_ne _ _ fun c => by subst c; rw [u] at e₁; cases e₁).trans e₁, e₂⟩
theorem idle_read (z : At G) (p : Low G Bool) (T : Tab (Below G)) : lazy (belowLaw G) p T true = lazy (belowLaw G) (.ask z fun _ => p) T true := by
  rcases u : T z with _ | v
  exacts [by rw [lazy_new _ u, fill_true p u], by rw [lazy_ask_some _ u]]
theorem shift_law {A : Type} [AddCommGroup A] [Fintype A] (f : A) : (unif A).map (f + ·) = unif A := by
  ext y
  refine (PMF.map_apply ..).trans ((tsum_eq_single (y - f) fun x u => if_neg fun e => u ?_).trans ((if_pos (add_sub_cancel f y).symm).trans ?_))
  · rw [e, add_sub_cancel_left]
  · simp only [unif, PMF.uniformOfFintype_apply]
theorem summed_le (B) : (skeletal (belowLaw G) (after' false)).chance B ≤ (skeletal (belowLaw G) (after' true)).chance B := by
  refine simulated (I := fun _ => Shifted) (fun b z n T T' K K' d i h => ?_) (fun _ _ _ _ _ i => i) (fun b a b' f T T' K K' d i h => ?_)
    (fun b h' v p _ T T' K K' d i h => ?_) ⟨fun _ _ => rfl, fun _ _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩ B
  · exact i.read z ⟨fun _ _ _ _ e => n (e ▸ trivial), fun _ _ _ e => n (e ▸ trivial)⟩ fun v T T' i _ => h v T T' i
  rotate_left
  · by_cases c : b.lanes.lookup (v, p) = some h'
    · simp only [after', c, decide_true, if_true]; exact i.read (.inl (.inl (.pad v p))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i
    simp only [after', c, decide_false, Bool.false_eq_true, if_false, if_true]
    rw [idle_read (.inl (.inl (.pad v p)))]
    refine i.read (.inl (.inl (.pad v p))) ⟨nofun, nofun⟩ fun f T T' i e => ?_
    let z : At G := .inl (.inr (.slip h' v p))
    show lazy _ (.ask z K) T true ≤ lazy _ (.ask z fun u : Lane => K' (f + u)) T' true + d
    rcases i.2.2 h' v p with ⟨u, u'⟩ | ⟨f', w, e₁, e₂, e₃⟩
    swap; · cases e.symm.trans e₁; rw [lazy_ask_some _ e₃, lazy_ask_some _ e₂]; exact h _ _ _ i
    rw [lazy_new _ u, lazy_new _ u', ← avg_plus]
    refine le_of_eq_of_le (congrArg (avg · _) (shift_law (A := Lane) f).symm) ((avg_map ..).trans_le (avg_le_avg fun o _ => ?_))
    refine h (f + o) _ _ ⟨fun c m => by rw [put_ne _ _ (m.2 _ _ _), put_ne _ _ (m.2 _ _ _)]; exact i.1 c m, fun h₂ rid a b => ?_, fun h₂ v₂ p₂ => ?_⟩
    · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact i.2.1 ..
    by_cases c : (.inl (.inr (.slip h₂ v₂ p₂)) : At G) = .inl (.inr (.slip h' v p))
    · cases c; exact .inr ⟨f, o, by rw [put_ne _ _ (by nofun)]; exact e, put_self .., put_self ..⟩
    · rw [put_ne _ _ c, put_ne _ _ c, put_ne _ _ (by nofun)]; exact i.2.2 ..
  cases f with
  | seeds j u th => exact i.read (.inl (.inl (.seeds j u th))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i
  | wide j u th => exact i.read (.inl (.inr (.wide j u th))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i
  | sure h' rid x y => exact i.read (.inl (.inr (.flow rid x y))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i
  | run h' rid p =>
    simp only [after']; split_ifs
    exacts [i.read (.inl (.inl (.key rid p))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i, i.read (.inl (.inr (.run h' rid p))) ⟨nofun, nofun⟩ fun v T T' i _ => h v T T' i]
  | off h' rid x y =>
    rw [idle_read (.inl (.inr (.flow rid x y)))]
    refine i.read (.inl (.inr (.flow rid x y))) ⟨nofun, nofun⟩ fun f T T' i e => ?_
    let z : At G := .inl (.inr (.off h' rid x y))
    show lazy _ (.ask z K) T true ≤ lazy _ (.ask z fun u : PairStreams => K' (f + u)) T' true + d
    rcases i.2.1 h' rid x y with ⟨u, u'⟩ | ⟨f', w, e₁, e₂, e₃⟩
    swap; · cases e.symm.trans e₁; rw [lazy_ask_some _ e₃, lazy_ask_some _ e₂]; exact h _ _ _ i
    rw [lazy_new _ u, lazy_new _ u', ← avg_plus]
    refine le_of_eq_of_le (congrArg (avg · _) (shift_law (A := PairStreams) f).symm) ((avg_map ..).trans_le (avg_le_avg fun o _ => ?_))
    refine h (f + o) _ _ ⟨fun c m => by rw [put_ne _ _ (m.1 _ _ _ _), put_ne _ _ (m.1 _ _ _ _)]; exact i.1 c m, fun h₂ rid₂ a b => ?_, fun h₂ v p => ?_⟩
    swap; · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact i.2.2 ..
    by_cases c : (.inl (.inr (.off h₂ rid₂ a b)) : At G) = .inl (.inr (.off h' rid x y))
    · cases c; exact .inr ⟨f, o, by rw [put_ne _ _ (by nofun)]; exact e, put_self .., put_self ..⟩
    · rw [put_ne _ _ c, put_ne _ _ c, put_ne _ _ (by nofun)]; exact i.2.1 ..
end MoulinHelped.Sealed.Keys.Flow
