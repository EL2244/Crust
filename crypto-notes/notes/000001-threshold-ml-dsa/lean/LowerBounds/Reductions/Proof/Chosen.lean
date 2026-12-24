import LowerBounds.Reductions.Proof.Shown
/-! # Kinds that are chosen with the message

A *hit* is a drawn coin and an answer of the signer on the coin's message that is of the coin's kind. Either the coin was
drawn after the answer, and then it gave the same message by chance, or the answer came after the coin, and then it fell
into a kind that was already fixed. One potential counts both. -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Function
open scoped ENNReal
variable {PK SK Sig Msg Rep Coins α : Type} {S : Signer PK SK Sig} (L : Lister S Msg Rep Coins) (ν : PMF Coins)
  (pk : PK) (sk : SK)

def Hit (T : Table (Transcript Msg Rep) Coins) (log : Log Sig) : Prop :=
  ∃ z g s, T z = some g ∧ (L.message pk z.2 g, some s) ∈ log ∧ L.kind pk z.2 g s
/-- The chance that one answer on the coin's message is of the coin's kind. -/
def odds (v : Transcript Msg Rep) (g : Coins) : ℝ≥0∞ :=
  mean (S.sign sk (L.message pk v g)) fun o => ind (∃ s, o = some s ∧ L.kind pk v g s)
/-- The sum of these chances over the coins drawn so far. -/
def load (T : Table (Transcript Msg Rep) Coins) : ℝ≥0∞ := ∑' z, (T z).elim 0 (odds L pk sk z.2)

theorem draw_cases {View : Type} (c : ℕ) (v : View) (T : Table View Coins) :
    (∃ g, T (c, v) = some g ∧ draw ν c v T = .pure (g, T)) ∨ ∃ put : Coins → Table View Coins,
      draw ν c v T = ν.map (fun g => (g, put g)) ∧ ∀ g, put g (c, v) = some g ∧ ∀ y, y ≠ (c, v) → put g y = T y := by
  unfold draw
  cases T (c, v) with
  | some g => exact .inl ⟨g, rfl, rfl⟩
  | none => exact .inr ⟨_, rfl, fun g => ⟨update_self .., fun y h => update_of_ne h ..⟩⟩

theorem load_put {T T' : Table (Transcript Msg Rep) Coins} {z g} (h : T' z = some g) (h' : ∀ y, y ≠ z → T' y = T y) :
    load L pk sk T' ≤ load L pk sk T + odds L pk sk z.2 g := by
  rw [load, load, ← tsum_ite_eq z fun _ => odds L pk sk z.2 g, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases e : y = z
  · subst e; simp [h]
  · simp [e, h' y e]

theorem hit_sign (T log m) :
    mean (S.sign sk m) (fun o => ind (Hit L pk T ((m, o) :: log))) ≤ ind (Hit L pk T log) + load L pk sk T := by
  let E : ℕ × Transcript Msg Rep → Option Sig → Prop := fun z o =>
    ∃ g, T z = some g ∧ L.message pk z.2 g = m ∧ ∃ s, o = some s ∧ L.kind pk z.2 g s
  refine (mean_mono _ (g' := fun o => ind (Hit L pk T log) + ∑' z, ind (E z o)) fun o _ => ?_).trans ?_
  · by_cases h : Hit L pk T ((m, o) :: log)
    · obtain ⟨z, g, s, h1, h2, h3⟩ := h
      refine (ind_le_one _).trans ?_
      rcases List.mem_cons.1 h2 with e | e
      · exact le_add_left ((ind_pos ⟨g, h1, congrArg Prod.fst e, s, (congrArg Prod.snd e).symm, h3⟩).ge.trans
          (ENNReal.le_tsum (f := fun z => ind (E z o)) z))
      · exact le_add_right (ind_pos ⟨z, g, s, h1, e, h3⟩).ge
    · exact (ind_neg h).trans_le zero_le
  · rw [mean_add, mean_const]
    gcongr
    have : mean (S.sign sk m) (fun o => ∑' z, ind (E z o)) = ∑' z, mean (S.sign sk m) fun o => ind (E z o) := by
      simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    refine this.trans_le (ENNReal.tsum_le_tsum fun z => ?_)
    cases h : T z with
    | none => exact mean_le _ fun o _ => (ind_neg (by simp [E, h])).le
    | some g =>
      by_cases e : L.message pk z.2 g = m
      · subst e
        exact mean_mono _ fun o _ => ind_mono fun ⟨g', h1, _, h2⟩ => by rw [h] at h1; cases h1; exact h2
      · exact mean_le _ fun o _ => (ind_neg fun ⟨g', h1, h2, _⟩ => by rw [h] at h1; cases h1; exact e h2).trans_le zero_le

theorem mean_list {κ : ℝ≥0∞} (f : Coins → Bytes) (h : ∀ m, mean ν (fun g => ind (f g = m)) ≤ κ) (log : Log Sig) :
    mean ν (fun g => ind (∃ o, (f g, o) ∈ log)) ≤ log.length * κ := by
  induction log with
  | nil => simp
  | cons e log ih =>
    refine (mean_mono _ fun g _ => (ind_mono ?_).trans (ind_or_le (f g = e.1) (∃ o, (f g, o) ∈ log))).trans ?_
    · rintro ⟨o, ho⟩
      exact (List.mem_cons.1 ho).imp (congrArg Prod.fst) fun h => ⟨o, h⟩
    · rw [mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * κ)]
      exact add_le_add (h _) ih

variable {κ ε : ℝ≥0∞} (hκ : ∀ v m, mean ν (fun g => ind (L.message pk v g = m)) ≤ κ)
  (hε : ∀ v, mean ν (odds L pk sk v) ≤ ε)
include hκ hε

theorem hit_draw (Q : ℝ≥0∞) (c v T log) : mean (draw ν c v T) (fun r => ind (Hit L pk r.2 log) + Q * load L pk sk r.2) ≤
    ind (Hit L pk T log) + Q * load L pk sk T + (Q * ε + log.length * κ) := by
  obtain ⟨g, -, e⟩ | ⟨put, e, h⟩ := draw_cases ν c v T
  · rw [e]; simp
  · rw [e, mean_map]
    refine (mean_mono _ (g' := fun g => ind (Hit L pk T log) + Q * load L pk sk T +
      (Q * odds L pk sk v g + ind (∃ o, (L.message pk v g, o) ∈ log))) fun g _ => ?_).trans ?_
    · have : ind (Hit L pk (put g) log) ≤ ind (Hit L pk T log) + ind (∃ o, (L.message pk v g, o) ∈ log) :=
        (ind_mono fun ⟨z, g', s, h1, h2, h3⟩ => by
          by_cases e : z = (c, v)
          · subst e; rw [(h g).1] at h1; cases h1; exact .inr ⟨_, h2⟩
          · rw [(h g).2 z e] at h1; exact .inl ⟨z, g', s, h1, h2, h3⟩).trans (ind_or_le _ _)
      refine (add_le_add this (mul_le_mul_right (load_put L pk sk (h g).1 (h g).2) Q)).trans_eq ?_
      ring
    · simp only [mean_add, mean_const, mean_mul]
      gcongr
      exacts [hε v, mean_list ν _ (hκ v) log]

theorem hit_rule (Q : ℝ≥0∞) (c log) (p : Prog (Transcript Msg Rep) (fun _ => Coins) α) (b : ℕ)
    (hp : p.Calls (fun _ => true) b) (T) :
    mean (lawWith (draw ν c) p T) (fun r => ind (Hit L pk r.2 log) + Q * load L pk sk r.2) ≤
      ind (Hit L pk T log) + Q * load L pk sk T + b * (Q * ε + log.length * κ) := by
  induction p generalizing b T with
  | ret a => exact (mean_pure _ _).trans_le le_self_add
  | draw d k ih => exact (mean_bind ..).trans_le (mean_le _ fun x _ => ih x b (hp x) T)
  | ask v k ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have : 1 ≤ b := hp.1; omega⟩
    refine (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 b (hp.2 r.1) r.2).trans ?_)
    rw [mean_add_const]
    refine (add_le_add_left (hit_draw L ν pk sk hκ hε Q c v T log) _).trans_eq ?_
    push_cast; ring

omit hκ hε in
theorem look_eq (v) : L.watcher.look pk v = .ask (L.start v) fun g =>
    if L.ends pk v g then pure (.inr (L.shown v)) else Sum.inl <$> L.follow pk v := by
  refine congrArg (Prog.ask (L.start v)) (funext fun g => ?_)
  by_cases he : L.ends pk v g
  · simp only [Prog.bind, if_pos he]; rfl
  · simp only [Prog.bind, if_neg he]; rfl

omit hκ hε in
theorem found_hit (c v T) (f : Bytes × Sig) (T') (h : (.inr f, T') ∈ (lawWith (draw ν c) (L.watcher.look pk v) T).support)
    {log : Log Sig} (hf : (f.1, some f.2) ∈ log) : Hit L pk T' log := by
  rw [look_eq] at h
  obtain ⟨⟨g, T₁⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  have e : T₁ (c, L.start v) = some g := by
    obtain ⟨g', hT, e⟩ | ⟨put, e, h⟩ := draw_cases ν c (L.start v) T
    · rw [e] at h1; cases (PMF.mem_support_pure_iff _ _).1 h1; exact hT
    · rw [e] at h1
      obtain ⟨g', -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
      cases e; exact (h _).1
  by_cases he : L.ends pk v g
  · simp only [if_pos he] at h2
    cases mem_lawWith_pure.1 h2
    obtain ⟨-, h3, h4⟩ := L.sound pk v g he
    exact ⟨(c, L.start v), g, _, e, h3 ▸ hf, h4⟩
  · simp only [if_neg he] at h2
    obtain ⟨x, -, e⟩ := mem_lawWith_map.1 h2
    cases e

theorem chosen_run {b : ℕ} (hb : L.follow.Reads b) (p : Code Sig Msg Rep) (Q N : ℕ) (hQ : p.Calls Sum.isLeft Q)
    (hN : p.Calls Sum.isRight N) (T log) :
    mean (runW S ν pk sk L.watcher p (none, T) log) (fun r => ind (∃ f, r.1.2.1 = some f ∧ (f.1, some f.2) ∈ r.2)) ≤
      ind (Hit L pk T log) + Q * load L pk sk T + N * (b + 1) * (Q * ε + (log.length + Q) * κ) := by
  induction p generalizing Q N T log with
  | ret a => exact (mean_pure _ _).trans_le ((ind_neg (by simp)).trans_le zero_le)
  | draw d k ih => rw [runW_draw]; exact mean_le _ fun x _ => ih x Q N (hQ x) (hN x) T log
  | ask x k ih =>
    rcases x with m | ⟨c, v⟩
    · obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by have : 1 ≤ Q := hQ.1; omega⟩
      rw [runW_sign]
      refine (mean_mono _ fun s _ => ih s Q N (hQ.2 s) (hN.2 s) T _).trans ?_
      simp only [List.length_cons, mean_add, mean_const]
      refine (add_le_add_left (add_le_add_left (hit_sign L pk sk T log m) _) _).trans ?_
      push_cast
      rw [add_assoc (ind _), add_assoc (log.length : ℝ≥0∞), add_comm 1 (Q : ℝ≥0∞), add_comm (load ..), add_one_mul]
      gcongr; exact le_self_add
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have : 1 ≤ N := hN.1; omega⟩
      rw [runW_move]
      refine (mean_mono _ (g' := fun r => ind (Hit L pk r.2 log) + Q * load L pk sk r.2 +
        N * (b + 1) * (Q * ε + (log.length + Q) * κ)) fun r hr => ?_).trans ?_
      · obtain ⟨mv, T'⟩ := r
        cases mv with
        | inl x => exact ih _ Q N (hQ.2 _) (hN.2 _) T' log
        | inr f =>
          refine mean_le _ fun r hr' => le_add_right (le_add_right (ind_mono ?_))
          obtain ⟨e, e'⟩ := stopped S ν pk sk _ T' log _ f r hr'
          rintro ⟨f', h1, h2⟩
          rw [e] at h1; cases h1
          exact found_hit L ν pk c v T f T' hr (e' ▸ h2)
      · have hc : (L.watcher.look pk v).Calls (fun _ => true) (b + 1) := by
          rw [look_eq]; exact ⟨by simp, fun g => .ite trivial (hb pk v).map⟩
        rw [mean_add_const]
        refine (add_le_add_left (hit_rule L ν pk sk hκ hε Q c log _ _ hc T) _).trans ?_
        push_cast
        rw [add_assoc, add_mul (N : ℝ≥0∞), one_mul, add_mul ((N : ℝ≥0∞) * _), add_comm ((N : ℝ≥0∞) * _ * _)]
        gcongr; exact le_self_add

omit hκ hε in
theorem chosenKind : ChosenKind := fun _ _ _ _ _ _ S ν R L good Q N b κ ε hR hb hκ hε => by
  simp only [Watcher.given, chance_eq, Signer.run, mean_bind, mean_map] at hκ hε ⊢
  rw [← mean_add_const]
  refine mean_mono _ fun k hk => ?_
  by_cases hg : good k.1
  · refine (chosen_run L ν k.1 k.2 (hκ k.1) (hε k hk hg) hb (R k.1) Q N (hR k.1).1 (hR k.1).2 _ _).trans (le_add_left (le_of_eq ?_))
    rw [ind_neg (by simp [Hit])]
    simp only [load, Option.elim, tsum_zero, List.length_nil, Nat.cast_zero]; ring
  · exact (mean_ind_le_one _ _).trans (le_add_right (ind_pos hg).ge)

end LowerBounds.Reductions
