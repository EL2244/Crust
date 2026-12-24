import Graupel.KeySeed.Refused.Seeds.Statement
import Graupel.KeySeed.Refused.Proof
import Graupel.KeySeed.Quantum
import Graupel.Release.Strong.Main
import Graupel.Tamper.Strong.Refused.Points
/-! # Seeded games behind the swap -/
noncomputable section
namespace Graupel.KeySeed.Refused.Seeds.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Release.Marks
open Graupel.Tamper.Refused.Deaf (deaf point_le leaves_swapBy leaves_inside)
section
variable {O Q I α : Type} {RO : O → Type} {R : Q → Type} (G : Keyed RO R I α)
theorem leaves_low {Q' β : Type} {R' : Q' → Type} {P : β → Prop} {p : Prog O RO β} (hp : Leaves P p) (h : (x : O) → Prog Q' R' (RO x)) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih r (hp r)
  | draw q k ih => exact fun b => ih b (hp b)
def beside {σ : Type} (ans : (x : Q) → σ → Prog O RO (R x × σ)) :
    (x : Q ⊕ Expand) → σ → Prog (O ⊕ Expand) (Two RO Expand.Ans) (Two R Expand.Ans x × σ)
  | .inl x, s => (ans x s).via fun z => call (Sum.inl z)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
/-- The game after the search for a seed. -/
def rest (w : α → G.σ → Prog O RO Prop) (A : Searcher R I α) (first : Prog O RO (I × G.σ)) : Prog (O ⊕ Expand) (Two RO Expand.Ans) Prop :=
  (first.via fun z => call (Sum.inl z)) >>= fun y => (A y.1).serve (beside G.answer) y.2 >>= fun r =>
    (w r.1 r.2).via fun z => call (Sum.inl z)
theorem seeded_def (w : α → G.σ → Prog O RO Prop) (D A) : Keyed.seeded { G with win := w } D A = (Env.random G.ν).Pr (aside Expand.dist
    (((firstSome expand D).via fun z => call (Sum.inr z)) >>= fun k => k.elim (pure True) fun k =>
      rest G w A ((keyFrom k.1 k.2).via G.up >>= G.start))) := by
  unfold Keyed.seeded rest
  dsimp only
  congr 3
  funext k
  congr 1
  funext k
  congr 1
  funext y
  congr 2
  funext x s
  cases x <;> rfl
theorem seeded_same {w w' : α → G.σ → Prog O RO Prop} {A A' : Searcher R I α}
    (e : ∀ κ : Prog O RO Keys, (rest G w A (κ >>= G.start)).Same (rest G w' A' (κ >>= G.start))) (D) :
    Keyed.seeded { G with win := w } D A = Keyed.seeded { G with win := w' } D A' := by
  rw [seeded_def, seeded_def]
  refine Prog.Same.pr (Prog.Same.left (Prog.Same.serve (Prog.Same.right _ fun k => ?_) _ _) _) _
  cases k
  exacts [.refl _, e _]
theorem seeded_eq (pass : (x : Q) → Prog Q R (R x)) (φ : G.σ → G.σ)
    (f : Follows pass G.answer φ) (v : ∀ κ, Leaves (fun y => φ y.2 = y.2) (G.start κ)) (D A) :
    Keyed.seeded { G with win := fun a s => G.win a (φ s) } D A = G.seeded D ((swapBy (swapBeside pass)).run A) := by
  have fo : Follows (swapBeside pass) (beside G.answer) φ := by
    rintro (x | z) s
    · show Prog.serve _ ((pass x).via _) _ = _
      rw [serve_via]
      refine Eq.trans ?_ ((congrArg (Prog.via _) (f x s)).trans (via_map ..))
      rw [via_serve]
      exact congrArg (Prog.serve · _ _) (funext₂ fun y t => serve_call ..)
    · rfl
  exact seeded_same G (w' := G.win) (fun κ => Threshold.Refused.Proof.same_leaves (P := fun y => φ y.2 = y.2)
    (leaves_low (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun κ _ => v κ) _) fun y e =>
    .of_eq (fo.same A y.1 e fun r => (G.win r.1 r.2).via fun z => call (Sum.inl z))) D
theorem le_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p q : Prog (O ⊕ Z) (Two RO V) Prop} (h : p.Le q) :
    (aside ν p).Le (aside ν q) := le_serve _ h _
theorem rest_le {w w' : α → G.σ → Prog O RO Prop} (u : ∀ a s, (w a s).Le (w' a s)) (A first) : (rest G w A first).Le (rest G w' A first) :=
  Prog.Le.bind fun _ => Prog.Le.bind fun r => le_via _ (u r.1 r.2)
theorem seeded_le (w : α → G.σ → Prog O RO Prop) (u : ∀ a s, (G.win a s).Le (w a s)) (D A) :
    G.seeded D A ≤ Keyed.seeded { G with win := w } D A := by
  rw [show G.seeded D A = _ from seeded_def G G.win D A, seeded_def]
  refine Prog.Le.pr _ (le_aside _ (Prog.Le.bind fun k => ?_))
  cases k
  exacts [Prog.Le.refl _, rest_le G u _ _]
theorem seeded_alike {A A' : Searcher R I α} (e : ∀ y, Alike (A y) (A' y)) (D) : G.seeded D A = G.seeded D A' :=
  seeded_same G (w := G.win) (w' := G.win) (fun _ => .right _ fun _ => .left (.serve (.of_alike (e _)) _ _) _) D
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
theorem follows (new : Config (scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry)
    (u : ∀ g i r x y, new (void g) (.step i r (voided x)) y = new g (.step i r x) y) (u' : ∀ g x y, x.isOracle ∨ (∃ i, x = .corrupt i) → new (void g) x y = new g x y) :
    Follows voidMove (answer F T N new) fun s => (void s.1, s.2) := fun x s => by
  have v := follows_model (deaf F T N) x s.1
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  case ideal => exact x.elim
  all_goals
    refine (serve_call ..).trans ?_
    unfold answer
    dsimp only
    rw [(serve_call ..).symm.trans v, ← comp_map, ← comp_map]
    refine congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1, void r.2, marked F T N s.1 l ++ s.2)) ?_)
  exacts [u' _ _ _ (.inl rfl), u .., u' _ _ _ (.inr ⟨_, rfl⟩)]
theorem marks {c : Move (scheme F T N) ⊕ Expand → Bool} (h : ∀ i r x, c (.inl (.step i r (voided x))) = c (.inl (.step i r x))) (x) :
    Law.Calls (R := Two (Moves F T N) Expand.Ans) c (swapBeside voidMove x) (c x).toNat := by
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  case inl.step => exact ⟨(congrArg Bool.toNat (h ..)).le, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem passes {o : Move (scheme F T N) ⊕ Expand → Bool} (k : ∀ i r x, o (.inl (.step i r x)) = false) (x) (h : o x) :
    swapBeside (R' := Expand.Ans) voidMove x = call x := by
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  case inl.step => rw [k] at h; cases h
  all_goals rfl
theorem carries : Carries := fun E F T N C D => by
  refine ⟨fun A => ⟨seeded_eq (atRelease F T N C) _ _ (Deaf.follows F T N) (fun κ => (Deaf.start_void F T N C κ).mono
      fun y e => congrArg (·, y.2.2) e) D A,
    seeded_eq (inClear F T N C) _ _ (Deaf.followsClear F T N C) (fun κ => Leaves.map _ ((Deaf.start_void F T N C κ).mono
      fun y e => congrArg (fun g => (κ, g, y.2.2)) e)) D A⟩,
    fun α win A => ⟨seeded_eq (Release.Marks.keyed F T N C win) _ (fun s => (void s.1, s.2)) (follows F T N _ ?_ ?_)
      (fun κ => Leaves.map _ ((Deaf.start_void F T N C κ).mono fun y e => congrArg (·, []) e)) D A,
      seeded_eq (keyedClear F T N C win) _ (fun s => (s.1, void s.2.1, s.2.2)) (fun x s => ?_)
      (fun κ => Leaves.map _ ((Deaf.start_void F T N C κ).mono fun y e => congrArg (fun g => (κ, g, [])) e)) D A⟩,
    fun α A qH qS M => ⟨fun u i => ⟨calls_swapBy (marks F T N fun _ _ _ => rfl) (u i).1, calls_swapBy (marks F T N fun _ _ _ => rfl) (u i).2⟩,
      fun u i => calls_swapBy (marks F T N fun _ _ _ => rfl) (u i)⟩, fun α A q d h M u => ?_⟩
  · intro g i r x y; rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  · rintro g x y (h | ⟨i, rfl⟩)
    · cases x <;> first | rfl | cases h
    · rfl
  · have v := follows F T N (Release.clearEntries F T N s.1) (fun g i r x y => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl)
      (by rintro g x y (h | ⟨i, rfl⟩)
          · cases x <;> first | rfl | cases h
          · rfl) x s.2
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    all_goals
      refine (serve_call ..).trans ?_
      unfold keyedClear
      dsimp only
      rw [(serve_call ..).symm.trans v, ← comp_map, ← comp_map]
      rfl
  · have l := lifts_swapBy (marks F T N fun _ _ _ => rfl) (passes F T N fun _ _ _ => rfl) u.1
    exact ⟨⟨l.1, fun i => ((l.2 i).calls_iff M).1 (calls_swapBy (marks F T N fun _ _ _ => rfl) (u.2 i))⟩, l.2⟩
theorem within {win : List Mark → Goal (scheme F T N) α} {A A' : Seeker F T N α} {D ε up limit}
    (e : ∀ y, Alike ((swap F T N _).run A y) (A' y)) (h : Release.Marks.Within F T N C win A' D ε up limit) : Within F T N C win A D ε up limit :=
  have c := (carries E F T N C D).2.1 _ win A
  ⟨(c.1.trans (seeded_alike _ e D)).trans_le h.2.2.1, (c.2.trans (seeded_alike _ e D)).trans_le h.2.2.2⟩
theorem quantum : QuantumUnforgeable := fun E F T N C ε B q d h M D a₁ a₂ a₃ a₄ a₅ u m => by
  have l := lifts_swapBy (marks F T N fun _ _ _ => rfl) (passes F T N fun _ _ _ => rfl) u
  have k := quantumUnforgeable E F T N C ε (B.inside (swap F T N _)) q d h M D a₁ a₂ a₃ a₄ a₅ l.1
    fun i => ((l.2 i).calls_iff M).1 (calls_swapBy (marks F T N fun _ _ _ => rfl) (m i))
  have c := (carries E F T N C D).1 B.shadow
  have e₁ := c.1.trans (seeded_alike _ l.2 D)
  have e₂ := c.2.trans (seeded_alike _ l.2 D)
  exact ⟨⟨e₁.trans_le k.1.2.2.1, e₂.trans_le k.1.2.2.2⟩, fun x hx y hy => ⟨e₁.trans_le (k.2 x hx y hy).2.2.1, e₂.trans_le (k.2 x hx y hy).2.2.2⟩⟩
theorem byPoints : ByPoints := fun x hx y hy E F T N C ε A qH qS M n D a₁ a₂ a₃ a₄ a₅ u m s =>
  have c := (carries E F T N C D).2.2.1 _ A qH qS M
  within F T N C (fun _ => .refl _) (seeded_by_points x hx y hy E F T N C ε _ qH qS M n D a₁ a₂ a₃ a₄ a₅ (c.1 u) (c.2 m)
    fun i => leaves_swapBy (s i))
theorem quantumByPoints : QuantumByPoints := fun x hx y hy E F T N C ε A q d h M n D a₁ a₂ a₃ a₄ a₅ u s =>
  have c := (carries E F T N C D).2.2.2 _ A q d h M u
  within F T N C c.2 (quantum_seeded_by_points x hx y hy E F T N C ε _ q d h M n D a₁ a₂ a₃ a₄ a₅ c.1 fun i => leaves_inside (s i))
theorem forms : Forms := fun x hx y hy E F T N C ε qH qS M D a₁ a₂ a₃ a₄ a₅ =>
  have k := strong_forms_seeded x hx y hy E F T N C ε qH qS M D a₁ a₂ a₃ a₄ a₅
  ⟨fun A n u m s =>
    have c := (carries E F T N C D).2.2.1 _ A qH qS M
    have k := k.1 _ n (c.1 u) (c.2 m) fun i => leaves_swapBy (s i)
    ⟨within F T N C (fun _ => .refl _) k.1, within F T N C (fun _ => .refl _) k.2⟩,
  fun A u m =>
    have c := (carries E F T N C D).2.2.1 _ A qH qS M
    within F T N C (fun _ => .refl _) (k.2 _ (c.1 u) (c.2 m))⟩
theorem quantumForms : QuantumForms := fun x hx y hy E F T N C ε q d h M D a₁ a₂ a₃ a₄ a₅ =>
  have k := quantum_strong_forms_seeded x hx y hy E F T N C ε q d h M D a₁ a₂ a₃ a₄ a₅
  ⟨fun A n u s =>
    have c := (carries E F T N C D).2.2.2 _ A q d h M u
    have k := k.1 _ n c.1 fun i => leaves_inside (s i)
    ⟨within F T N C c.2 k.1, within F T N C c.2 k.2⟩,
  fun A u =>
    have c := (carries E F T N C D).2.2.2 _ A q d h M u
    within F T N C c.2 (k.2 _ c.1)⟩
open Threshold.Refused.Proof
theorem releases_eq (l) (w : Log (scheme F T N)) : releases F T N l w.voided = releases F T N l w := by
  funext h m
  unfold releases
  rw [enough_voided, honest_voided, Tamper.Refused.Deaf.released_voided]
  exact Set.ext fun _ => exists₄_congr fun _ _ _ _ => and_congr_right' <| and_congr_right' <| and_congr_right' <|
    and_congr_right' <| and_congr_right' <| and_congr_right' <| exists₂_congr fun _ _ => and_congr_left' sign_voided
variable (g : Config (scheme F T N))
theorem valid_le' (f) {k k' : Prop → Prog Oracle Oracle.Ans Prop} (u : ∀ a b : Prop, (a → b) → (k a).Le (k' b)) :
    ((model F T N).valid g.log 4 f >>= k).Le ((model F T N).valid g.log.voided 4 f >>= k') := by
  simp only [Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun _ => u _ _ fun ⟨a, b⟩ => ⟨a, protects_voided b⟩
theorem more_le (l f) : (moreGoal F T N l f g).Le ((moreGoal F T N l).voided f g) :=
  Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b, c, d⟩ => ⟨a, b, protects_voided c, by
    unfold released at d ⊢
    rw [releases_eq]; exact d⟩
theorem list_le (l f) : (listGoal F T N l f g).Le ((listGoal F T N l).voided f g) :=
  Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b, c, d⟩ => ⟨a, b, protects_voided c, by
    unfold Excused released at d ⊢
    rw [releases_eq]; exact d⟩
theorem strong_le (l f) : (strongGoal F T N l f g).Le ((strongGoal F T N l).voided f g) := by
  obtain ⟨f, s⟩ := f
  simp only [Goal.voided, strongGoal, Release.Marks.unmarked, Model.forged, twice, LawfulMonad.bind_assoc, pure_bind]
  refine valid_le' F T N g f fun _ _ i => valid_le' F T N g f fun _ _ j => Prog.Le.bind fun _ => Prog.Le.ret (Or.imp (fun ⟨a, b⟩ => ⟨i a, ?_⟩)
    fun ⟨a, b⟩ => ⟨j a, b⟩)
  unfold Excused at b ⊢
  rw [releases_eq]; exact b
theorem up {win : List Mark → Goal (scheme F T N) α} (u : ∀ l f g, (win l f g).Le ((win l).voided f g)) (D A) :
    (Release.Marks.keyed F T N C win).seeded D A ≤ (Release.Marks.keyed F T N C fun l => (win l).voided).seeded D A ∧
    (keyedClear F T N C win).seeded D A ≤ (keyedClear F T N C fun l => (win l).voided).seeded D A :=
  ⟨seeded_le (Release.Marks.keyed F T N C win) _ (fun a s => u s.2 a s.1) D A, seeded_le (keyedClear F T N C win) _ (fun a s => u s.2.2 a s.2.1) D A⟩
theorem stricter : Stricter := fun E F T N C D =>
  ⟨fun A => ⟨seeded_le (atRelease F T N C) _ (fun a s => Deaf.release_le F T N s.2 a s.1) D A,
      seeded_le (inClear F T N C) _ (fun a s => Deaf.release_le F T N s.2.2 a s.2.1) D A⟩,
    up F T N C (point_le F T N) D, up F T N C (fun l f g => more_le F T N g l f) D, up F T N C (fun l f g => list_le F T N g l f) D,
    up F T N C (fun l f g => strong_le F T N g l f) D⟩
end Graupel.KeySeed.Refused.Seeds.Proof
