import RimeCapped.Keygen.Proof.CountText
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α β Q : Type} {R : Q → Type} {n m : ℕ}
theorem plain_mono {p : Prog Q R α} (h : Law.Plain (fun _ => true) p n) (l : n ≤ m) : Law.Plain (fun _ => true) p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p f ih => exact h
  | ask x f ih => exact ⟨rfl, h.2.1.trans_le l, fun r => ih r (h.2.2 r) (by omega)⟩
theorem plain_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Plain (fun _ => true) p n)
    (h' : ∀ a, Law.Plain (fun _ => true) (f a) m) : Law.Plain (fun _ => true) (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact plain_mono (h' a) (Nat.le_add_left _ _)
  | draw p f ih => exact h
  | ask x g ih => exact ⟨rfl, by have := h.2.1; omega, fun r => plain_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem plain_call (x : Q) (l : 1 ≤ n) : Law.Plain (fun _ => true) (call x : Prog Q R (R x)) n := ⟨rfl, l, fun _ => trivial⟩
theorem plain_each {k : ℕ} {f : Fin k → Prog Q R α} {c : Fin k → ℕ} (h : ∀ i, Law.Plain (fun _ => true) (f i) (c i)) :
    Law.Plain (fun _ => true) (each k f) (∑ i, c i) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact plain_bind (h 0) fun _ => plain_bind (m := 0) (ih fun i => h i.succ) fun _ => trivial
theorem plain_cost {p : Prog Q R α} (h : Law.Plain (fun _ => true) p n) : Cost p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact h.elim
  | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem plain_corrupt {f : Party G → Prog Q R α} {a : α} (h : ∀ j, Law.Plain (fun _ => true) (f j) 1) :
    Law.Plain (fun _ => true) (each G.n fun j => if Honest j then pure a else f j) #G.W.C := by
  refine plain_mono (plain_each (c := fun j => if j ∈ G.W.C then 1 else 0) fun j => ?_) (by simp)
  by_cases c : j ∈ G.W.C
  · simpa [Honest, c] using h j
  · simp only [Honest, c]; trivial
theorem two_le : 2 ≤ width G := le_max_left _ _
theorem width_le : width G ≤ G.width + 2 := by
  have : #G.W.C ≤ G.n := by simpa using card_le_univ G.W.C
  have := n_le (G := G); unfold width; omega
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
theorem readImage_plain (V : Dig) (j : Party G) (x : Seed) : Law.Plain (fun _ => true) (readImage (T := T) lv V j x) 2 := by
  unfold readImage; split_ifs
  · exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
  · exact plain_call _ one_le_two
theorem image_plain (V : Dig) (j : Party G) (x : Seed) : Law.Plain (fun _ => true) (read C' ld lv s (.image V j x)) 2 := by
  rw [read]; split
  · split_ifs
    exacts [trivial, plain_call _ one_le_two, readImage_plain ..]
  · exact readImage_plain ..
theorem plain_read (x : Point G) : Law.Plain (fun _ => true) (read C' ld lv s x) (width G) := by
  have one : 1 ≤ width G := one_le_two.trans two_le
  cases x
  case image => exact plain_mono (image_plain ..) two_le
  case rho V c =>
    rw [read]; split
    · split_ifs
      · refine plain_mono (plain_bind (m := 1) (plain_corrupt fun _ => plain_call _ le_rfl) fun _ => ?_) (le_max_right _ _)
        split_ifs
        exacts [trivial, plain_call _ le_rfl]
      all_goals exact plain_call _ one
    · exact plain_call _ one
  case coin => rw [read]; split_ifs <;> exact plain_call _ one
  all_goals exact plain_call _ one
theorem plain_ask (z : Ora T) : Law.Plain (fun _ => true) (ask C' ld lv s z) (width G) := by
  have one : 1 ≤ width G := one_le_two.trans two_le
  cases z
  · exact plain_read C' ..
  · rw [ask]; split_ifs
    exacts [trivial, plain_call _ one]
  all_goals exact plain_call _ one
theorem cost_read (x : Point G) : Cost (read C' ld lv s x) (G.width + 2) := (plain_cost (plain_read ..)).le width_le
theorem cost_ask (z : Ora T) : Cost (ask C' ld lv s z) (G.width + 2) := (plain_cost (plain_ask ..)).le width_le
theorem cost_hash (x : Point G) : CostO (hash C' ld lv s x) (G.width + 2) := costO_lift (cost_read ..)
theorem cost_base (z : Ora T) : Cost (base z) 1 := cost_call _
theorem cost_cell (c : Cell G) : Cost (cell (T := T) c) 1 := cost_call _
theorem cost_must (p : Prop) : CostO (must (T := T) p) 0 := by unfold must; split_ifs <;> trivial
theorem cost_got (o : Option α) : CostO (got (T := T) o) 0 := trivial
theorem cost_up {p : Low T α} (h : Cost p n) : CostO (up p) n := costO_lift h
theorem cost_drawOf (m : ℕ) (V : Dig) (x : DrawName G) : CostO (drawOf lv s m V x) 2 := by
  unfold drawOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_dealOf (m : ℕ) (x : Deal G) : CostO (dealOf lv s m x) 3 := by
  unfold dealOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _
      | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim
      | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite
      | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM
      | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
      | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_starOf (a : Party G) : CostO (starOf s a) 0 := by
  unfold starOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_kemOf (m : ℕ) : CostO (kemOf lv s m) 2 := by
  unfold kemOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_coinOf  : CostO (coinOf lv s) 3 := by
  unfold coinOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_rootOf (a : Party G) : CostO (rootOf lv s a) 3 := by
  unfold rootOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_keyOf (a : Party G) : CostO (keyOf lv s a) 4 := by
  unfold keyOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_siOf (V : Dig) : CostO (siOf ld lv s V) 3 := by
  unfold siOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_seedOf (m : ℕ) : CostO (seedOf C' lv s m) 3 := by
  unfold seedOf; split_ifs
  exacts [(cost_up (cost_cell _)).le (by omega), cost_dealOf ..]
theorem cost_pairOf (a j : Party G) (V : Dig) (i : ℕ) : CostO (pairOf lv s a j V i) 2 := by
  unfold pairOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_pairKeyOf (a j : Party G) : CostO (pairKeyOf lv s a j) 4 := by
  unfold pairKeyOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_ownF (a : Party G) (u : Use) : CostO (ownF lv s a u) 4 := by
  unfold ownF; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_bothF (a j : Party G) (u : Use) : CostO (bothF lv s a j u) 4 := by
  unfold bothF; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_kidOf (a : Party G) : CostO (kidOf lv s a) 5 := by
  unfold kidOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_triesOf (key : Key) (sid : Dig) (l : List (Fin 64)) (u : List Dig) (seen : List G.Samples) :
    CostO (triesOf (T := T) C' key sid l u seen) (2 * l.length) := by
  induction l generalizing u seen with
  | nil => exact costO_pure _
  | cons r l ih =>
    refine CostO.le (costO_bind (cost_up (cost_base (.h (.piece sid C' r)))) fun lab =>
      costO_bind (m := 1 + 2 * l.length) (cost_must (lab ∉ u)) fun _ => ?_) (by simp; omega)
    generalize G.draw _ = o
    cases o
    · exact (costO_pure _).le (Nat.zero_le _)
    · exact (costO_bind (cost_up (cost_base (.h (.check sid C' r)))) fun lab' => costO_bind (cost_must (lab' ∉ lab :: u)) fun _ =>
        costO_ite (costO_pure _) (ih _ _)).le (by omega)
theorem cost_serves (i : Party G) (k : Party G → Key) (x : Ask G T.P) : Cost (serves lv s i k x) 4 := by
  cases x
  · exact (cost_base _).le (by omega)
  · exact (cost_base _).le (by omega)
  · exact cost_map _ (cost_ownF ..)
  · exact (cost_ite (cost_map _ (cost_bothF ..)) (cost_pure _)).le (by omega)
end RimeCapped.Keygen.Hops
