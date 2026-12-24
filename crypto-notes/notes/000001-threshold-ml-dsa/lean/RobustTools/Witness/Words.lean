import RobustTools.Proof.Words
/-! Places under words at work: a caller that keeps all promises, a setting among four holders, and three controls. -/
noncomputable section
namespace RobustTools.Witness.Places
open Finset Function Classical Common Wording Proof
open SeedEngine (Points Sets Slots)

section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Wording H f} (g : G.Label) (fr : G.Pos → Shape H G.S) (t : H → G.Msg)

/-- The listed holders send under one label and one frame, and the program writes their messages into `m`. -/
def sends : List H → (H → G.Msg) → Prog G.Send (fun _ => G.Msg) (H → G.Msg)
  | [], m => .ret m
  | j :: l, m => .ask ⟨g, j, fr, t j⟩ fun x => sends l (update m j x)

theorem sends_real (w : G.Table) (l : List H) (m : H → G.Msg) :
    fixed (real w) (sends g fr t l m) = .pure fun j => if j ∈ l then real w ⟨g, j, fr, t j⟩ else m j := by
  induction l generalizing m with
  | nil => simp [sends, fixed]
  | cons j l ih =>
    rw [sends, fixed, ih]
    congr 1; funext k
    by_cases e : k = j
    · subst e; simp
    · simp [e]

theorem sends_fair (wide : ∀ p, (fr p).P.Nonempty → 2 * f + #(fr p).σ ≤ #(fr p).P) (l : List H) (nd : l.Nodup) (m : H → G.Msg) (s : G.Log)
    (new : ∀ j ∈ l, j ∉ G.corrupt ∧ s.sent g j = none) (same : ∀ j y, s.sent g j = some y → y.1 = fr) (fair : ¬ s.foul) :
    ∀ r ∈ (lawWith ideal (sends g fr t l m) s).support, ¬ r.2.foul := by
  induction l generalizing m s with
  | nil => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | cons j l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have ne (k : H) (hk : k ∈ l) : k ≠ j := fun e => (List.nodup_cons.1 nd).1 (e ▸ hk)
    refine ih nd.of_cons _ _ (fun k hk => ⟨(new k (by simp [hk])).1, by simpa [ne k hk] using (new k (by simp [hk])).2⟩) (fun k y e => ?_) ?_ r hr
    · by_cases a : k = j
      · subst a
        simp only [update_self, Option.some.injEq] at e
        rw [← e]
      · exact same k y (by simpa [a] using e)
    · rintro (h | h | h | ⟨k, y, e, h⟩ | ⟨p, hp, h⟩)
      exacts [fair h, (new j (by simp)).1 h, h (new j (by simp)).2, h (same k y e), not_le.2 h (wide p ⟨j, hp⟩)]

/-- **All honest holders send, with no foul.** Under one label and one frame with `|P| - |σ| ≥ 2f` at each place in use, the simulation
marks no foul and has the distribution of the honest steps. At an unpacked place the honest messages sum to the honest terms, and at a
packed place messages less terms form a word. -/
theorem placesPlay (ok : Hides G.corrupt G.hidden) (wide : ∀ p, (fr p).P.Nonempty → 2 * f + #(fr p).σ ≤ #(fr p).P) :
    let A := sends g fr t G.corruptᶜ.toList t
    (∀ r ∈ (lawWith ideal A (.start G)).support, ¬ r.2.foul) ∧
    (unif G.Table).bind (fun w => fixed (real w) A) = (lawWith ideal A (.start G)).map Prod.fst ∧
    ∀ m ∈ ((lawWith ideal A (.start G)).map Prod.fst).support, ∀ p,
      (∀ s, (fr p).how = .inr s → ∑ j ∈ (fr p).P \ G.corrupt, m j p = ∑ j ∈ (fr p).P \ G.corrupt, t j p) ∧
      ∀ σ, (fr p).how = .inl σ → IsWord (G.slots p) (fr p).P σ G.corrupt fun j => m j p - t j p := by
  intro A
  have fair := sends_fair g fr t wide _ (nodup_toList G.corruptᶜ) t (.start G) (fun j hj => ⟨mem_compl.1 (mem_toList.1 hj), rfl⟩)
    (fun _ _ e => by cases e) id
  have eq := Table.eq_of_fair (words H f G ok _ A) fair
  refine ⟨fair, eq, fun m hm p => ?_⟩
  rw [← eq] at hm
  obtain ⟨w, -, hm⟩ := (PMF.mem_support_bind_iff _ _ _).1 hm
  rw [sends_real, PMF.mem_support_pure_iff] at hm
  have word := Word.isWord_only (G.slots p) (P := (fr p).P) (σ := (fr p).σ) ok.2.1 (w g p)
  have val (j) (hj : j ∈ (fr p).P) : m j p - t j p = Place.factor (fr p) p j * Place.hid w g (fr p) p j := by
    by_cases c : j ∈ G.corrupt
    · rw [hm, Place.hid, word.2 j (mem_inter.2 ⟨c, hj⟩)]; simp [c]
    · rw [hm]; simp [c, Place.real_eq, hj]
  refine ⟨fun s e => sub_eq_zero.1 ?_, fun σ e => ?_⟩ <;> simp only [Place.factor, Place.hid, Shape.σ, e, Sum.elim_inl, Sum.elim_inr, id,
    one_mul] at val word
  · rw [← sum_sub_distrib, sum_congr rfl fun j hj => val j (mem_sdiff.1 hj).1, Word.sum_honest _ word]
  · exact Word.isWord_congr _ (fun j hj => (val j hj).symm) word

/-- The result of a caller against the honest steps on a uniform table. -/
def played {α : Type} (A : Prog G.Send (fun _ => G.Msg) α) : PMF α := (unif G.Table).bind fun w => fixed (real w) A
variable (G) in
/-- A uniform element for each position. -/
def anyMessage : PMF G.Msg := unif G.Msg

theorem first_uniform (ok : Hides G.corrupt G.hidden) (c : G.Send) (fair : ¬ (Log.start G).Fouls c) (all : ∀ u, (Log.start G).message c u = u) :
    played (call c) = anyMessage G := by
  have := Table.eq_of_fair (words _ f G ok _ (call c)) fun r hr => by
    rw [lawWith_call] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact fun h => h.elim id fair
  rw [lawWith_call, ideal, PMF.map_comp] at this
  exact this.trans ((congrArg (PMF.map · _) (funext all)).trans (PMF.map_id _))
end General

/-! ## Four holders over the field with seven elements -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- The points 1 to 4. -/
def four : Points (Fin 4) (ZMod 7) := ⟨fun l => (l.val + 1 : ℕ), fun j l h => isUnit_iff_ne_zero.2 (by revert j l; decide)⟩
/-- The slots 0, 5 and 6. -/
def three : Slots four (Fin 3) :=
  ⟨![0, 5, 6], fun s j => isUnit_iff_ne_zero.2 (by revert s j; decide), fun s t h => isUnit_iff_ne_zero.2 (by revert s t; decide)⟩
/-- The set of one holder. -/
def lone (c : Fin 4) : Sets (Fin 4) 1 := ⟨{c}, rfl⟩
theorem hides_lone (c : Fin 4) : Hides {c} {lone c} := by
  obtain ⟨d, hd⟩ := exists_ne c
  refine ⟨le_rfl, fun U hU => by rw [mem_singleton.1 hU]; rfl, {d, c}, by simp, card_pair hd, fun U h _ => mem_singleton.2 ?_⟩
  exact Subtype.ext (eq_of_subset_of_card_le h U.2.le).symm
/-- One label, two positions, and holder 0 corrupt. -/
abbrev small : Wording (Fin 4) 1 :=
  { Label := Unit, Pos := Bool, S := Fin 3, R := fun _ => ZMod 7, pts := fun _ => four, slots := fun _ => three, corrupt := {0},
    hidden := {lone 0} }
/-- All four send, at a place that is packed on two slots and at an unpacked place. -/
def both : Bool → Shape (Fin 4) (Fin 3) := fun p => ⟨univ, if p then .inl {0, 1} else .inr 0⟩

theorem room_both (p : Bool) : room (both p).P (both p).σ ({0} : Finset (Fin 4)) = if p then 1 else 2 := by
  cases p <;> simp [room, both, Shape.σ]

theorem first_fair (t : small.Msg) : ¬ (Log.start small).Fouls ⟨(), 1, both, t⟩ := by
  rintro (h | h | ⟨_, _, e, _⟩ | ⟨p, -, h⟩)
  · simp at h
  · exact h rfl
  · cases e
  · cases p <;> simp [both, Shape.σ] at h

theorem first_message (t u : small.Msg) : (Log.start small).message ⟨(), 1, both, t⟩ u = u := funext fun p => by
  have : (Log.start small).earlier ⟨(), 1, both, t⟩ p = ∅ := filter_eq_empty_iff.2 fun _ _ h => h rfl
  simp only [Log.message, this, room_both, card_empty]
  rw [if_pos (by simp [both]), if_pos (by split_ifs <;> omega)]

/-- **The premises can be met.** Among four holders with one corrupt, the family of its set is hidden, a place packed on two slots and
an unpacked place keep `|P| - |σ| ≥ 2f`, and the first honest message is uniform at both, whatever its term. -/
theorem placesMeet : Hides small.corrupt small.hidden ∧ (∀ p, 2 * 1 + #(both p).σ ≤ #(both p).P) ∧
    ∀ t, played (call (⟨(), 1, both, t⟩ : small.Send)) = anyMessage small :=
  ⟨hides_lone 0, fun p => by cases p <;> simp [both, Shape.σ], fun t => first_uniform (hides_lone 0) _ (first_fair t) (first_message t)⟩

/-! ## Controls -/

/-- One holder sends twice under one label, and the program tests whether the messages differ as the terms do. -/
def twice (t t' : small.Msg) : Prog small.Send (fun _ => small.Msg) Prop :=
  .ask ⟨(), 1, both, t⟩ fun m => .ask ⟨(), 1, both, t'⟩ fun m' => .ret (m false - m' false = t false - t' false)

theorem second_message (L : small.Log) (h : ∀ l ≠ 1, L.sent () l = none) (t u : small.Msg) : L.message ⟨(), 1, both, t⟩ u false = u false := by
  unfold Log.message
  dsimp only
  rw [if_pos (by simp [both]), if_pos]
  rw [room_both]
  refine (card_le_card (t := {1}) fun l hl => ?_).trans_lt (by simp)
  by_contra n
  simp [Log.earlier, h l (mem_singleton.not.1 n)] at hl

/-- **One label for two views.** If a holder sends two terms under one label, its messages show their difference. So the honest steps
and the simulation differ once the foul is ignored. -/
theorem oneLabel (t t' : small.Msg) : played (twice t t') = .pure True ∧
    (lawWith ideal (twice t t') (.start small)).map Prod.fst ≠ .pure True := by
  refine ⟨(congrArg _ (funext fun w => ?_)).trans (PMF.bind_const _ _), fun h => ?_⟩
  · simp [twice, fixed, Place.real_eq, both]
  · have : (0 - (t' - t + 1) false = t false - t' false) ∈ ((lawWith ideal (twice t t') (.start small)).map Prod.fst).support := by
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨(_, _), (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2
        ⟨0, by simp, rfl⟩, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨t' - t + 1, by simp, rfl⟩,
          mem_lawWith_pure.2 rfl⟩⟩, ?_⟩
      dsimp only
      rw [first_message, second_message]
      · rfl
      · exact fun l n => by simp [n, Log.start]
    rw [h, PMF.mem_support_pure_iff, eq_iff_iff, iff_true] at this
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at this
    exact one_ne_zero (show (1 : ZMod 7) = 0 by linear_combination -this)

/-- **More slots than `|P| - 2f`.** With three slots among four senders, one of them corrupt, the hidden word is zero. So one honest
message shows its term, and the place completes before `2f + 1 - |C| = 2` honest messages. -/
theorem manySlots : room (univ : Finset (Fin 4)) (univ : Finset (Fin 3)) {0} + 1 + #({0} : Finset (Fin 4)) < 2 * 1 + 1 ∧
    ∀ (w : small.Table) (t : small.Msg), real w ⟨(), 1, fun _ => ⟨univ, .inl univ⟩, t⟩ = t := by
  refine ⟨by simp [room], fun w t => funext fun p => ?_⟩
  have := Word.fixed three (C := {0}) (P := univ) (E := ∅) (σ := univ) (empty_subset _) (by simp [room])
    (Word.isWord_only three (hides_lone 0).2.1 (w () p)) (mem_univ 1)
  rw [Word.extend_eq three (g := 0) (empty_subset _) (by simp [room]) (WithBot.bot_lt_coe _) (by simp) fun l hl =>
    ((Word.isWord_only three (hides_lone 0).2.1 (w () p)).2 l (by simpa using hl)).trans (by simp)] at this
  simp [Place.real_eq, Place.hid, Shape.σ, this]

/-- The word with zeros on all of `U`, also at holders outside `P`. -/
def wideWord {H R S : Type} [Fintype H] [CommRing R] {π : Points H R} (T : Slots π S) {f : ℕ} (P : Finset H) (σ : Finset S)
    (r : Sets H f → Coeffs H R) (j : H) : R :=
  ∑ U : Sets H f with j ∉ U.1, ((∏ s ∈ σ, (π.x j - T.a s)) * ∏ u ∈ U.1, (π.x j - π.x u)) *
    ∑ i with i.val < #P - #σ - #U.1, r U i * π.x j ^ i.val

/-- **A zero at a holder outside `P`.** Let holder 3 be corrupt and no sender. If words vanish on all of `U`, their hidden part is not
uniform among the words that are zero on `C ∩ P`, although the family is hidden and `|P| - |σ| ≥ 2f`. -/
theorem zeroOutside : Hides {3} {lone 3} ∧ 2 * 1 + #({0} : Finset (Fin 3)) ≤ #({0, 1, 2} : Finset (Fin 4)) ∧
    (unif (Sets (Fin 4) 1 → Coeffs (Fin 4) (ZMod 7))).map
        (fun r j => if j ∈ ({0, 1, 2} : Finset (Fin 4)) then wideWord three {0, 1, 2} {0} (only {lone 3} r) j else 0) ≠
      given (unif (Fin 4 → ZMod 7)) fun w => IsWord three {0, 1, 2} {0} {3} w ∧ ∀ j ∉ ({0, 1, 2} : Finset (Fin 4)), w j = 0 := by
  refine ⟨hides_lone 3, by simp, fun h => ?_⟩
  let w : Fin 4 → ZMod 7 := fun j => if j ∈ ({0, 1, 2} : Finset (Fin 4)) then four.x j else 0
  have test : IsWord three {0, 1, 2} {0} {3} w ∧ ∀ j ∉ ({0, 1, 2} : Finset (Fin 4)), w j = 0 :=
    ⟨(Word.isWord_iff three).2 ⟨Polynomial.X, by rw [Polynomial.degree_X]; simp, by simp [three], by simp, fun j hj => by simp only [w, if_pos hj, Polynomial.eval_X]⟩,
      fun j hj => if_neg hj⟩
  have pos := event_ne_zero_iff.2 (⟨w, test, by simp⟩ : ∃ x ∈ {x | IsWord three {0, 1, 2} {0} {3} x ∧
    ∀ j ∉ ({0, 1, 2} : Finset (Fin 4)), x j = 0}, x ∈ (unif (Fin 4 → ZMod 7)).support)
  have mem : w ∈ (given (unif (Fin 4 → ZMod 7)) fun w => IsWord three {0, 1, 2} {0} {3} w ∧
      ∀ j ∉ ({0, 1, 2} : Finset (Fin 4)), w j = 0).support := by
    rw [PMF.mem_support_iff, given_apply pos, if_pos test]
    exact mul_ne_zero (by simp) (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
  rw [← h] at mem
  obtain ⟨r, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  have val (j : Fin 4) (hj : j ≠ 3) : wideWord three {0, 1, 2} {0} (only {lone 3} r) j = four.x j * (four.x j - 4) * r (lone 3) 0 := by
    rw [wideWord, sum_eq_single_of_mem (lone 3) (by simpa [lone] using hj) fun U _ ne => by simp [only, ne],
      sum_eq_single_of_mem 0 (by simp [lone]) fun i hi ne => absurd (Fin.ext (by simpa [lone] using hi)) ne]
    rw [only, if_pos (mem_singleton_self _)]
    simp only [lone, three, four, prod_singleton]
    norm_num
  have a := congrFun e 0
  have b := congrFun e 1
  simp only [w, mem_insert, mem_singleton, true_or, or_true, if_true, val 0 (by decide), val 1 (by decide)] at a b
  revert a b
  generalize r (lone 3) 0 = z
  revert z
  decide

end RobustTools.Witness.Places
