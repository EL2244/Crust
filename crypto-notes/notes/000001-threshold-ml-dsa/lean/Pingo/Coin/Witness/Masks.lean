import Pingo.Coin.Proof.Late
import Pingo.Coin.Proof.Lack

/-! # The masks of scores: the game can be played, and controls

Three signers are active, and two of them are honest. The value `d` and the first shown score are uniform, and the second
completes the sum from a coin that is drawn then. With no honest member `d` shows the coin. Equal masks at two members tie `d`
to a score, a mask that serves twice shows the difference of two scores, and a kept bit in a set that holds the owner does
not reach the mask. -/
noncomputable section
namespace Pingo.Coin.Witness
open Common Finset Function Classical Pingo.Coin.Proof

/-- One attempt with three active signers, the honest members `H` and the mask `c` at each cheater. -/
def three (H : Finset (Fin 3)) (c : Score) : Layout Unit (Fin 3) := ⟨fun _ => univ, fun _ => H, fun _ _ => c⟩

lemma three_sound (c : Score) : (three {0, 1} c).Sound := fun _ => ⟨subset_univ _, ⟨0, mem_insert_self ..⟩⟩

/-- Asks for `d`, then for the scores `n` of member `i` and `n'` of member `j`. -/
def play (i j : Fin 3) (n n' : ℤ) :
    Prog (Request Unit (Fin 3)) (fun _ => Option Score) (Option Score × Option Score × Option Score) :=
  .ask (.coin ()) fun d => .ask (.score () i n) fun o => .ask (.score () j n') fun o' => .ret (d, o, o')

lemma simulated_play (p : PMF ℤ) (n n' : ℤ) (c : Score) : ((three {0, 1} c).simulated fun _ => p).law (play 0 1 n n') =
    (unif Score).bind fun d => (unif Score).bind fun o => p.map fun E =>
      (some d, some o, some ((E + (n + n') : ℤ) - d - o + c)) := by
  refine (PMF.pure_bind _ _).trans ?_
  have a0 : (three {0, 1} c).Allowed (fun _ _ => none) () 0 := ⟨mem_insert_self .., rfl⟩
  have l0 : ¬ (three {0, 1} c).Last (fun _ _ => none) () 0 := fun h => h 1 (by simp [three]) (by decide) rfl
  have a1 : ∀ o, (three {0, 1} c).Allowed (Book.noted (fun _ _ => none) () 0 o) () 1 := fun o =>
    ⟨by simp [three], by simp [Book.noted]⟩
  have l1 : ∀ o, (three {0, 1} c).Last (Book.noted (fun _ _ => none) () 0 o) () 1 := fun o j hj h1 => by
    obtain rfl : j = 0 := by simpa [three, h1] using hj
    simp [Book.noted]
  have c1 : ∀ d o v, (three {0, 1} c).closing d (Book.noted (fun _ _ => none) () 0 o) () 1 v = v - d - o + c :=
    fun d o v => by
      have e : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
      have e' : (univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
      simp [Layout.closing, three, e, e', Book.noted]
  simp only [comp_def, play, lawWith, Layout.simulated, PMF.pure_bind, if_pos a0, if_neg l0, PMF.bind_map,
    if_pos (a1 _), if_pos (l1 _), c1, PMF.pure_map, PMF.map_bind, update_self, Pi.zero_apply, zero_add]
  rfl

/-- **The game can be played.** The values `d` and `o₀` are uniform, and `o₁ = E + n₀ + n₁ - d - o₀ + c` for a coin `E` that is
independent of them. -/
theorem masks_played (p : PMF ℤ) (n n' : ℤ) (c : Score) :
    ((three {0, 1} c).real (fun _ => unif _) fun _ => p).law (play 0 1 n n') =
      (unif Score).bind fun d => (unif Score).bind fun o => p.map fun E =>
        (some d, some o, some ((E + (n + n') : ℤ) - d - o + c)) :=
  (reordered Unit (Fin 3) _ _ _ (three_sound c) _).trans (simulated_play p n n' c)

/-- **The view reads `Υ`.** One honest member draws its score from `p` after `d` is shown. Then `d` is uniform, and the shown score
completes an independent draw from `Υ`. -/
theorem view_upsilon (r : Row) (p : PMF ℤ) (c : Score) :
    ((three {0} c).real (fun _ => unif _) fun _ => r.coinLaw).law
        (.ask (.coin ()) fun d => .draw p fun n => .ask (.score () 0 n) fun o => .ret (d, o)) =
      (unif Score).bind fun d => (r.upsilon p).map fun v => (some d, some (v - d + 2 * c)) := by
  rw [reordered Unit (Fin 3) _ (three {0} c) _ fun _ => ⟨subset_univ _, ⟨0, mem_singleton_self _⟩⟩]
  refine (PMF.pure_bind _ _).trans ?_
  have a0 : (three {0} c).Allowed (fun _ _ => none) () 0 := ⟨mem_singleton_self _, rfl⟩
  have l0 : (three {0} c).Last (fun _ _ => none) () 0 := fun j hj h => absurd (mem_singleton.1 hj) h
  have c0 : ∀ d v, (three {0} c).closing d (fun _ _ => none) () 0 v = v - d + 2 * c := fun d v => by
    have e : (univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
    simp [Layout.closing, three, e, two_mul]
  simp only [comp_def, lawWith, Layout.simulated, if_pos a0, if_pos l0, c0, PMF.bind_map, PMF.pure_map, PMF.map_bind,
    update_self, Pi.zero_apply, zero_add]
  refine congrArg (PMF.bind _) (funext fun d => ext_mean fun g => ?_)
  simp only [Row.upsilon, conv, mean_bind, mean_map, mean_pure, mean_bind', mean_pure']
  exact mean_comm ..

instance : Nontrivial Score := ⟨0, 1, by decide +kernel⟩

lemma pure_ne_unif {α : Type} [Fintype α] [Nontrivial α] (a : α) : PMF.pure a ≠ unif α := fun h => by
  obtain ⟨b, hb⟩ := exists_ne a
  have := congrArg PMF.support h
  rw [PMF.support_pure, PMF.support_uniformOfFintype] at this
  exact hb (this.ge (Set.mem_univ b))

/-- **Control.** With no honest member, `d` is the coin plus known masks, and the simulator fails. -/
theorem honest_member_needed (E : ℤ) (c : Score) :
    ((three ∅ c).real (fun _ => unif _) fun _ => .pure E).law (call (.coin ())) ≠
      ((three ∅ c).simulated fun _ => .pure E).law (call (.coin ())) := by
  have a : ((three ∅ c).real (fun _ => unif _) fun _ => .pure E).law (call (.coin ())) =
      .pure (some (masked E univ fun _ : Fin 3 => c)) := by
    have j : ∀ ρ, (three ∅ c).masks () ρ = fun _ => c := fun ρ => funext fun i => dif_neg (notMem_empty i)
    simp only [Env.law, call, lawWith, Layout.real, PMF.pure_bind, PMF.bind_map, comp_def, j, PMF.pure_map,
      PMF.bind_const]
    rfl
  have b : ((three ∅ c).simulated fun _ => .pure E).law (call (.coin ())) = (unif Score).map some := by
    simp only [Env.law, comp_def, call, lawWith, Layout.simulated, PMF.pure_bind, PMF.pure_map, PMF.bind_map, PMF.map_bind]
    rfl
  intro h
  have := congrArg (PMF.map fun o : Option Score => o.getD 0) (a.symm.trans (h.trans b))
  rw [PMF.pure_map, PMF.map_comp] at this
  exact pure_ne_unif _ (this.trans (PMF.map_id _))

/-- `d + 2 o₀`. -/
def tie (x : Option Score × Option Score × Option Score) : Score := x.1.getD 0 + 2 * x.2.1.getD 0

/-- **Control.** The bits of two members must be separate. With one uniform mask for both, each mask is uniform, yet
`d + 2 o₀ = 0` at the coin 0 and the score 0, and the simulator fails. -/
theorem separate_masks_needed :
    ((three {0, 1} 0).real (fun _ => (unif Score).map fun x _ => x) fun _ => .pure 0).law (play 0 1 0 0) ≠
      ((three {0, 1} 0).simulated fun _ => .pure 0).law (play 0 1 0 0) := by
  have a0 : (three {0, 1} 0).Allowed (fun _ _ => none) () 0 := ⟨mem_insert_self .., rfl⟩
  have a : (((three {0, 1} 0).real (fun _ => (unif Score).map fun x _ => x) fun _ => .pure 0).law (play 0 1 0 0)).map tie =
      .pure 0 := by
    have z : ∀ (x : Score) (w : Option Score),
        tie (some (masked 0 univ ((three {0, 1} 0).masks () fun _ => x)),
          some (shown 0 ((three {0, 1} 0).masks () (fun _ => x) 0)), w) = 0 := fun x w => by
      simp [tie, masked, shown, Layout.masks, three, Fin.sum_univ_three]
      ring
    simp only [Env.law, play, lawWith, Layout.real, PMF.pure_bind, PMF.bind_map, comp_def, update_self, if_pos a0,
      PMF.pure_map, PMF.map_bind]
    exact (congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure (z x _))).trans (PMF.bind_const ..)
  intro h
  rw [h, simulated_play] at a
  have m : (1 : Score) ∈ (PMF.pure (0 : Score)).support := by
    rw [← a]
    simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.support_uniformOfFintype, PMF.mem_support_pure_iff]
    exact ⟨_, ⟨1, Set.mem_univ _, 0, Set.mem_univ _, 0, rfl, rfl⟩, by simp [tie]⟩
  exact one_ne_zero ((PMF.mem_support_pure_iff _ _).1 m)

/-- **Control.** One mask under two scores shows their difference, whatever the mask is. So the rule of one score for each
member and attempt is needed. -/
theorem one_score_needed (n n' : ℤ) :
    (unif Score).map (fun ρ => shown n ρ - shown n' ρ) = .pure ((n - n' : ℤ) : Score) := by
  simp only [shown, sub_sub_sub_cancel_right, Int.cast_sub]
  exact PMF.map_const ..

/-- With five signers and `f = 2`, a set without the owner exists, so bits can be kept. -/
theorem kept_exists : ∃ kept : Fin 13 → Sets 5 2, ∀ l, (0 : Fin 5) ∉ (kept l).1 :=
  ⟨fun _ => ⟨{3, 4}, by decide⟩, fun _ => (by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)))⟩

/-- **Control.** Bits at a set that holds the owner do not reach its mask. -/
theorem kept_outside_needed (b : Fin 13 → Sets 5 2 → Bool) :
    (unif (Fin 13 → Bool)).map (fun x => (mask 0 fun l => update (b l) ⟨{0, 1}, by decide⟩ (x l) : Score)) ≠ unif Score := by
  have e : ∀ (l : Fin 13) (x : Bool), bitSum 0 (update (b l) ⟨{0, 1}, by decide⟩ x) = bitSum 0 (b l) := fun l x => by
    unfold bitSum value
    refine sum_congr rfl fun V _ => ?_
    by_cases h : V = ⟨{0, 1}, by decide⟩
    · simp [h, without]
    · simp only [without, update_of_ne h]
  simp only [mask, maskBit, e]
  exact fun h => pure_ne_unif _ ((PMF.map_const ..).symm.trans h)

end Pingo.Coin.Witness
