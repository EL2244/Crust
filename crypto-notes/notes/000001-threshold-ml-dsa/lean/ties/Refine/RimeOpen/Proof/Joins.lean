import Refine.RimeOpen.Proof.KeygenForms
/-! # The rounds of the code's key generation are the model's -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Common Rime Rime.Encoding
attribute [local irreducible] keyCheck load piece unbox
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) (p : Description (G φ κ)) (s : Key) (i : Party (G φ κ))

theorem sign_same (h : ∀ k c m rnd s, φ.sign k c m rnd = some s → φ.verify (φ.pub k) c m s) (c m rnd) :
    run (α := no_index (B 4627)) O () (identitySign (T := T φ κ) s c m rnd) = run O () (signAs (T := T φ κ) s c m rnd) := by
  rw [run_identitySign]
  show run O () (H (.identity s) >>= fun x => need (φ.sign x (context c) m.bytes rnd) >>= fun y =>
    test (φ.verify (φ.pub x) (context c) m.bytes y) >>= fun _ => pure y) = _
  simp only [run_bind, run_H, Option.bind_some, run_need, run_test, run_pure]
  cases e : φ.sign (hk O (.identity s)) (context c) m.bytes rnd with
  | none => rfl
  | some y => rw [Option.bind_some, if_pos (h _ _ _ _ _ e)]; rfl
theorem ite_iff {α : Type} {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {a b : Option α} (h : P ↔ Q) (e : a = b) :
    (if P then a else none) = if Q then b else none := by by_cases c : P <;> simp [c, h.symm.trans (iff_of_eq rfl), ← h, e]
theorem bind_same {α β : Type} {x y : Y (T φ κ) α} {f g : α → Y (T φ κ) β} (h : run O () x = run O () y)
    (k : ∀ a, run O () (f a) = run O () (g a)) : run O () (x >>= f) = run O () (y >>= g) := by simp only [run_bind, h, k]
/-- A list of steps, each of which tests and then gives a value. -/
theorem run_tests {ι α : Type} (l : List ι) (f : ι → Y (T φ κ) α) (P : ι → Prop) (w : ι → α)
    (h : ∀ j, run O () (f j) = if P j then some (w j) else none) :
    run O () (l.mapM f) = if ∀ j ∈ l, P j then some (l.map w) else none := by
  split
  · exact run_mapM_some O () l f w fun j hj => by rw [h, if_pos (by simp_all)]
  · rename_i n
    obtain ⟨j, hj⟩ := not_forall.1 n
    exact run_mapM_none O () l f ⟨j, (Classical.not_imp.1 hj).1, by rw [h, if_neg (Classical.not_imp.1 hj).2]⟩

theorem same (h : ∀ k c m rnd s, φ.sign k c m rnd = some s → φ.verify (φ.pub k) c m s) (a y) (own : Signed O p i a) :
    run O () (roundZ (T := T φ κ) p s i true a y) = run O () (Run.step (T := T φ κ) p s i a y) := by
  cases a <;> cases y <;> try (simp only [roundZ, Run.step]; done)
  · simp only [roundZ, Run.step, run_bind, sign_same O s h]
  · rename_i draw rs vw₁ e₁ mine e
    simp only [roundZ, Run.step, run_bind, run_H, Option.bind_some, run_test, run_all, ite_bind, run_view, ite_some_iff, run_expandA,
      pairIds, Bool.false_eq_true, if_false, run_pure, forall_const]
    by_cases c : e i = mine; swap; · rw [if_neg c, if_neg c]
    rw [if_pos c, if_pos c]
    refine ite_iff ⟨fun a j _ => a j (List.mem_finRange j), fun a j _ => ?_⟩ (ite_iff Iff.rfl (ite_iff Iff.rfl ?_))
    · by_cases q : j = i
      · subst q; rw [c]; exact own
      · exact a j (by simp [others, q])
    · exact Option.bind_comm _ _
  · rename_i draw rs vw₁ vw₂ e₁ rho sid upper mine e x
    let ps (j : Party (G φ κ)) : Dig := hk O (.pair (φ.dec (hk O (.draw draw vw₁ .kem)) (x j).1) vw₂ (number j) (number i) (x j).1)
    let w (j : Party (G φ κ)) : List Key × Dig := (hide (x j).2 (hk O (.pad (ps j))), hk O (.give (ps j)))
    let A (j : Party (G φ κ)) : Prop := (e j).tags[(above j).idxOf i]? = some (hk O (.tag (ps j) (x j).2))
    let D (j : Party (G φ κ)) : Prop := (e₁ j).deal j i = some (hk O (.dealDigest (hk O (.description p)) j i (w j).1))
    simp only [roundZ, Run.step, run_bind, run_H, Option.bind_some, run_test, ite_bind]
    rw [run_tests O _ _ (fun j => A j ∧ D j) w fun j => by
        simp only [run_bind, run_H, Option.bind_some, run_test, ite_bind, run_pure, ← ite_and]; exact ite_iff Iff.rfl rfl,
      run_tests O _ _ A w fun j => by simp only [run_bind, run_H, Option.bind_some, run_test, ite_bind, run_pure]; exact ite_iff Iff.rfl rfl]
    have z : ∀ o : List (Party (G φ κ)), run O () (all (T := T φ κ) (o.zip (o.map w)) fun (j, v) => do
        test ((e₁ j).deal j i = some (← H (.dealDigest (hk O (.description p)) j i v.1)))) = if ∀ j ∈ o, D j then some () else none := fun o => by
      rw [run_all, zip_map]
      refine ite_iff ?_ rfl
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, run_bind, run_H, Option.bind_some, run_test,
        ite_some_iff]; rfl
    by_cases cA : ∀ j ∈ below i, A j; swap
    · rw [if_neg cA, if_neg fun a : ∀ j ∈ below i, A j ∧ D j => cA fun j hj => (a j hj).1]; simp only [Option.bind_none, ite_self]
    rw [if_pos cA, Option.bind_some]
    erw [z]
    by_cases cD : ∀ j ∈ below i, D j; swap
    · rw [if_neg cD, if_neg fun a : ∀ j ∈ below i, A j ∧ D j => cD fun j hj => (a j hj).2]; simp only [Option.bind_none, ite_self]
    rw [if_pos cD, if_pos fun j hj => ⟨cA j hj, cD j hj⟩, Option.bind_some, Option.bind_some, ← ite_and]
    exact ite_iff ⟨fun ⟨a, b, c⟩ => ⟨⟨fun j => (c j).1, b, a⟩, fun j => (c j).2⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨c, b, fun j => ⟨a j, d j⟩⟩⟩ rfl
  · simp only [roundZ, Run.step, pairKeys, Bool.false_eq_true, if_false, forall_const]
    repeat' with_reducible first | rfl | exact (sign_same O s h ..).symm | refine bind_same O ?_ fun _ => ?_
    exact congrArg (fun f => run O () ((held i).mapM f)) (funext fun C => by cases dealer C <;> rfl)
/-- y gives all that x gives. -/
def Below {α : Type} (x y : Y (T φ κ) α) : Prop := ∀ z, run O () x = some z → run O () y = some z
theorem Below.bind {α β : Type} {x y : Y (T φ κ) α} {f g : α → Y (T φ κ) β} (h : Below O x y) (k : ∀ a, Below O (f a) (g a)) :
    Below O (x >>= f) (y >>= g) := fun z e => by
  rw [run_bind] at e ⊢
  obtain ⟨a, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  rw [h a e1]; exact k a z e2
theorem Below.refl {α : Type} (x : Y (T φ κ) α) : Below O x x := fun _ e => e
theorem Below.test (P : Prop) : Below O (test (True → P)) (test (false = true → P)) := fun z _ => by
  rw [run_test, if_pos nofun]
theorem Below.mapM {ι α : Type} {f g : ι → Y (T φ κ) α} (h : ∀ j, Below O (f j) (g j)) : ∀ l : List ι, Below O (l.mapM f) (l.mapM g)
  | [] => .refl O _
  | j :: l => by rw [List.mapM_cons, List.mapM_cons]; exact (h j).bind O fun _ => (Below.mapM h l).bind O fun _ => .refl O _
theorem Below.ite {α : Type} (c : Prop) [Decidable c] {a b a' b' : Y (T φ κ) α} (h : Below O a a') (k : Below O b b') :
    Below O (if c then a else b) (if c then a' else b') := by split <;> assumption
theorem more (a y) : Below O (roundZ (T := T φ κ) p s i true a y) (roundZ (T := T φ κ) p s i false a y) := by
  cases a <;> cases y <;> simp only [roundZ]
  all_goals repeat' with_reducible first
    | exact .refl O _ | exact .test O _ | refine .bind O ?_ fun _ => ?_ | refine .mapM O (fun _ => ?_) _ | refine .ite O _ ?_ ?_ | split
theorem ends {α β : Type} {P : β → Prop} {y : Y (T φ κ) α} {k : α → Y (T φ κ) β} (h : ∀ a, ∀ x ∈ run O () (k a), P x) :
    ∀ x ∈ run O () (y >>= k), P x := fun x hx => by
  rw [run_bind] at hx; obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hx; exact h a x ha
theorem signed (h : ∀ k c m rnd s, φ.sign k c m rnd = some s → φ.verify (φ.pub k) c m s) (hi : Lists O p i s) (a y) :
    ∀ z ∈ run O () (roundZ (T := T φ κ) p s i false a y), ∀ a' ∈ z.2, Signed O p i a' := by
  cases a <;> cases y <;> simp only [roundZ]
  case one.one =>
    intro z e a' ha
    simp only [Option.mem_def, run_bind, run_H, Option.bind_some, run_view, run_identitySign, run_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_, -, _, -, x, e, rfl⟩ := e
    cases ha
    show φ.verify (p.keys i) _ _ _ = true
    rw [hi.2]; exact h _ _ _ _ _ e
  all_goals repeat' with_reducible first | apply ends | (intro _; apply ends) | (intro _; split) | split
  all_goals first | (intro _ hx; cases hx; done) | (intro _ hx _ hb; cases hx; cases hb <;> trivial) | (intro _ _ hx _ hb; cases hx; cases hb <;> trivial)
theorem both {α β : Type} {x y : Option α} {f g : α → Option β} (h : x = y) (k : ∀ a ∈ y, f a = g a) : x.bind f = y.bind g := by
  subst h; cases x; exacts [rfl, k _ rfl]
theorem mapM_same {ι α : Type} {f g : ι → Y (T φ κ) α} : ∀ l : List ι, (∀ j ∈ l, run O () (f j) = run O () (g j)) →
    run O () (l.mapM f) = run O () (l.mapM g)
  | [], _ => rfl
  | j :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    exact bind_same O (h j (.head _)) fun _ => bind_same O (mapM_same l fun k hk => h k (.tail _ hk)) fun _ => rfl
theorem zero_two (draw rs vw₁ e₁ mine m z) (e : run O () (roundZ (T := T φ κ) p s i false (.two draw rs vw₁ e₁ mine) (.two m)) = some z)
    (n : ¬ Zero O s i (.two draw rs vw₁ e₁ mine) z) : run O () (roundZ (T := T φ κ) p s i true (.two draw rs vw₁ e₁ mine) (.two m)) = some z := by
  refine Eq.trans ?_ e
  rw [run_two] at e
  split at e; swap; · cases e
  obtain ⟨E, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp only [Zero, not_or, zip_map] at n
  simp only [roundZ, run_bind, run_H, Option.bind_some, run_view, run_expandA]
  refine both rfl fun _ _ => both rfl fun _ _ => both rfl fun _ _ => both rfl fun _ _ => both rfl fun _ _ =>
    both (mapM_same O _ fun j hj => ?_) fun _ _ => both rfl fun _ _ => ?_
  · simp only [run_bind, run_H, Option.bind_some, run_dealSeeds, run_test]
    rw [if_pos fun _ => or_iff_not_imp_left.2 fun u v => n.1 ⟨_, List.mem_map_of_mem hj, fun w => u (v.symm.trans w),
      by rw [run_dealSeeds]; exact congrArg some v.symm⟩, if_pos nofun]
  · by_cases d : dealtBy i = []
    · rw [if_pos d, if_pos d]
    · rw [if_neg d, if_neg d]
      simp only [run_bind, run_H, Option.bind_some, run_test]
      rw [if_pos fun _ => ⟨fun u => n.2 ⟨d, .inl u⟩, fun k u => n.2 ⟨d, .inr ⟨k, u⟩⟩⟩, if_pos (c := false = true → _) nofun]
theorem zero_four (draw rs vw₂ vw₃ rho sid e₃ ps got mine m z)
    (e : run O () (roundZ (T := T φ κ) p s i false (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four m)) = some z)
    (n : ¬ Zero O s i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) z) :
    run O () (roundZ (T := T φ κ) p s i true (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four m)) = some z := by
  revert e
  simp only [roundZ, run_bind, run_H, Option.bind_some, run_view]
  iterate 7 refine fun e => (Option.bind_eq_some_iff.1 e).elim fun _ ⟨u, e⟩ => Option.bind_eq_some_iff.2 ⟨_, u, ?_⟩; revert e
  intro e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨sg, u, v⟩ := Option.bind_eq_some_iff.1 e
  rw [run_test, if_pos fun _ c => n ?_]
  · exact e
  · rw [run_pure] at v; cases v
    simp only [Zero]
    rw [c, c]
theorem zero (a y) : ∀ z ∈ run O () (roundZ (T := T φ κ) p s i false a y),
    run O () (roundZ (T := T φ κ) p s i true a y) = some z ∨ Zero O s i a z := fun z e => or_iff_not_imp_right.2 fun n => by
  cases a <;> cases y <;> first
    | exact zero_two O p s i _ _ _ _ _ _ z e n | exact zero_four O p s i _ _ _ _ _ _ _ _ _ _ _ z e n
    | (simp only [roundZ] at e ⊢; exact e)
theorem joins : Joins O p := fun h s i a y => ⟨same O p s i h a y, more O p s i a y, fun hi => signed O p s i h hi a y, zero O p s i a y,
  fun c m rnd => (sign_same O s h c m rnd).symm⟩
end Rime.Tie.OpenTie
