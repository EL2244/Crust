import Common.Channels.Statement.Prf
import Common.Channels.Proof.Joint
import Common.Channels.Proof.Digests
/-! # The hybrid argument over keys -/
noncomputable section
namespace Common.Channels
open Classical Function Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd
variable {O H K X Y υ : Type} {RO : O → Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO) (F : K → X → Y)

/-- Handles before number `m` get a random function, and the others get `F`. -/
def hybrid (m : ℕ) : (c : O ⊕ H × X) → Mixed H K X Y × E.σ → PMF (Two RO (fun _ => Y) c × Mixed H K X Y × E.σ)
  | .inl y, u => (E.answer y u.2).map fun r => (r.1, u.1, r.2)
  | .inr y, u => let L := seen u.1.1 y.1
    if L.idxOf y.1 < m then (peek u.1.2.2 y).map fun r => (r.1, (L, u.1.2.1, r.2), u.2)
    else (peek u.1.2.1 y.1).map fun r => (F r.1 y.2, (L, r.2, u.1.2.2), u.2)
variable {F} (G : (c : O ⊕ X) → υ → PMF (Two RO (fun _ => Y) c × υ)) (m : ℕ)
theorem one_inl (y : O) (s : Mixed H K X Y) (u : υ) :
    under G (around1 F m) (.inl y) (s, u) = (G (.inl y) u).map fun r => (r.1, s, r.2) := by
  simp only [under, around1, lawWith, PMF.map_bind, PMF.pure_map]; rfl
theorem one_inr (y : H × X) (s : Mixed H K X Y) (u : υ) : under G (around1 F m) (.inr y) (s, u) = let L := seen s.1 y.1
    if L.idxOf y.1 < m then (peek s.2.2 y).map fun r => (r.1, (L, s.2.1, r.2), u)
    else if L.idxOf y.1 = m then (G (.inr y.2) u).map fun r => (r.1, (L, s.2), r.2)
    else (peek s.2.1 y.1).map fun r => (F r.1 y.2, (L, r.2, s.2.2), u) := by
  simp only [under, around1]
  split_ifs
  · simp only [lawWith_map, lawWith_lookup, PMF.map_comp]; rfl
  · simp only [lawWith, PMF.map_bind, PMF.pure_map]; rfl
  · simp only [lawWith_map, lawWith_lookup, PMF.map_comp]; rfl
theorem idx_seen {L : List H} {h : H} (h' : H) (e : h ∈ L) : (seen L h').idxOf h = L.idxOf h := by
  unfold seen; split_ifs; exacts [rfl, List.idxOf_append_of_mem e]
theorem mem_seen {L : List H} {h h' : H} : h ∈ seen L h' ↔ h ∈ L ∨ h = h' := by
  unfold seen; split_ifs with c
  · exact ⟨.inl, fun x => x.elim id (· ▸ c)⟩
  · simp
theorem idx_new {L : List H} {h : H} (e : h ∉ L) : (seen L h).idxOf h = L.length := by
  rw [seen, if_neg e, List.idxOf_append_of_notMem e]; simp
/-- The handle `h` has the number `m`. -/
def At (L : List H) (m : ℕ) (h : H) : Prop := h ∈ L ∧ L.idxOf h = m
theorem At.seen {L : List H} {h h' : H} (a : At L m h) : At (seen L h') m h := ⟨mem_seen.2 (.inl a.1), (idx_seen h' a.1).trans a.2⟩
theorem At.eq {L : List H} {h h' : H} (a : At L m h) (b : At L m h') : h = h' := (List.idxOf_inj a.1).1 (a.2.trans b.2.symm)
theorem at_seen {L : List H} {h h' : H} (a : At (seen L h') m h) : At L m h ∨ h = h' :=
  (mem_seen.1 a.1).elim (fun c => .inl ⟨c, (idx_seen h' c).symm.trans a.2⟩) .inr

/-- The challenge under the key `k`. -/
def withKey (k : K) : (c : O ⊕ X) → E.σ → PMF (Two RO (fun _ => Y) c × E.σ)
  | .inl y, e => E.answer y e | .inr x, e => .pure (F k x, e)
variable {m} (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop)
/-- Once handle number `m` has its key. -/
theorem after_key (k : K) (h : H) {L : List H} (a : At L m h) (T R e) :
    wins (hybrid E F m) D ((L, update T h (some k), R), e) = wins (under (withKey (F := F) E k) (around1 F m)) D ((L, T, R), e) := by
  refine wins_eq (Inv := fun u u' => At u.1.1 m h ∧ u.1.1 = u'.1.1 ∧ u.1.2.1 = update u'.1.2.1 h (some k) ∧
    u.1.2.2 = u'.1.2.2 ∧ u.2 = u'.2) ?_ D ⟨a, rfl, rfl, rfl, rfl⟩
  rintro x ⟨⟨L, T₀, R⟩, e⟩ ⟨⟨L', T, R'⟩, e'⟩ ⟨a, h1, h2, h3, h4⟩
  dsimp only at a h1 h2 h3 h4
  subst h1 h2 h3 h4
  rcases x with y | y
  · rw [one_inl]; exact .map _ fun _ _ => ⟨a, rfl, rfl, rfl, rfl⟩
  · rw [one_inr, hybrid]
    dsimp only
    split_ifs with c c'
    · exact .map _ fun _ _ => ⟨a.seen m, rfl, rfl, rfl, rfl⟩
    · obtain rfl : h = y.1 := (a.seen m).eq m ⟨mem_seen.2 (.inr rfl), c'⟩
      rw [peek_some (update_self ..), withKey, PMF.pure_map, PMF.pure_map]
      exact .pure ⟨a.seen m, rfl, rfl, rfl, rfl⟩
    · have ne : y.1 ≠ h := fun x => c' (x ▸ (a.seen m).2)
      exact .peek (update_of_ne ne ..) (F · y.2) (f := fun T => ((seen L y.1, T, R), e)) (g := fun T => ((seen L y.1, T, R), e))
        fun _ _ => ⟨a.seen m, rfl, update_comm ne.symm .., rfl, rfl⟩
/-- The key of handle number `m` may be drawn at the start. -/
theorem real_eq {L : List H} (hL : L.length ≤ m) {T : H → Option K} (hT : ∀ h ∉ L, T h = none) (R e) :
    wins (hybrid E F m) D ((L, T, R), e) =
      mean (unif K) fun k => wins (under (withKey (F := F) E k) (around1 F m)) D ((L, T, R), e) := by
  induction D generalizing L T R e with
  | ret a => simp only [wins_ret, mean_const]
  | draw p k ih => simp only [wins_draw]; rw [mean_comm]; exact mean_congr p fun b _ => ih b hL hT R e
  | ask x k ih =>
    simp only [wins_ask]
    rcases x with y | y
    · simp only [one_inl, hybrid, withKey, mean_map]
      rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 hL hT R r.2
    · simp only [one_inr, hybrid]
      by_cases new : y.1 ∉ L ∧ L.length = m
      · have i : (seen L y.1).idxOf y.1 = m := (idx_new new.1).trans new.2
        simp only [i, lt_irrefl, if_false, if_true, withKey, PMF.pure_map, mean_pure, peek_none (hT _ new.1), mean_map]
        exact mean_congr _ fun c _ => after_key E _ c y.1 ⟨mem_seen.2 (.inr rfl), i⟩ T R e
      · have len : (seen L y.1).length ≤ m := by
          unfold seen; split_ifs with c
          · exact hL
          · have : L.length ≠ m := fun x => new ⟨c, x⟩
            simp only [List.length_append, List.length_singleton]; omega
        have lt : (seen L y.1).idxOf y.1 < m := (List.idxOf_lt_length_of_mem (mem_seen.2 (.inr rfl))).trans_le len
        simp only [lt, if_true, mean_map]
        rw [mean_comm]
        exact mean_congr _ fun r _ => ih r.1 len (fun h hh => hT h fun c => hh (mem_seen.2 (.inl c))) r.2 e
/-- A random function as the challenge gives the next hybrid. -/
theorem ideal_eq (e : E.σ) : wins (hybrid E F (m + 1)) D (([], fun _ => none, fun _ => none), e) =
    wins (under (under E.answer (keeps fun _ : X => unif Y)) (around1 F m)) D
      (([], fun _ => none, fun _ => none), (fun _ => none), e) := by
  refine wins_eq (Inv := fun u u' => u.1.1 = u'.1.1 ∧ u.1.2.1 = u'.1.2.1 ∧ u.2 = u'.2.2 ∧
    (∀ y, u.1.2.2 y = if At u.1.1 m y.1 then u'.2.1 y.2 else u'.1.2.2 y) ∧
    ((∀ h, ¬ At u.1.1 m h) → ∀ x, u'.2.1 x = none) ∧ ∀ y : H × X, y.1 ∉ u.1.1 → u'.1.2.2 y = none) ?_ D
    ⟨rfl, rfl, rfl, fun _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  rintro (y | y) ⟨⟨L, T, R⟩, e⟩ ⟨⟨_, _, R'⟩, U, _⟩ ⟨rfl, rfl, rfl, h1, h2, h3⟩ <;> dsimp only at h1 h2 h3
  · rw [one_inl, under_keeps_inl, PMF.map_comp]; exact .map _ fun _ _ => ⟨rfl, rfl, rfl, h1, h2, h3⟩
  · have h3' (z : H × X) (hz : z.1 ∉ seen L y.1) : R' z = none := h3 z fun c => hz (mem_seen.2 (.inl c))
    have same (c : (seen L y.1).idxOf y.1 ≠ m) (h) : At (seen L y.1) m h ↔ At L m h :=
      ⟨fun a => (at_seen m a).resolve_right fun x => c (x ▸ a.2), (·.seen m)⟩
    rw [one_inr, hybrid]
    dsimp only
    rcases lt_trichotomy ((seen L y.1).idxOf y.1) m with c | c | c
    · rw [if_pos c, if_pos (by omega)]
      have n : ¬ At L m y.1 := fun a => c.ne (a.seen m).2
      refine .peek ((h1 y).trans (if_neg n)) id (f := fun R => ((seen L y.1, T, R), e))
        (g := fun R => ((seen L y.1, T, R), U, e)) fun v _ => ⟨rfl, rfl, rfl, fun z => ?_, ?_, fun z hz => ?_⟩ <;> dsimp only
      · rw [same c.ne]
        by_cases x : z = y
        · rw [x, update_self, update_self, if_neg n]
        · rw [update_of_ne x, update_of_ne x, h1]
      · simpa only [same c.ne] using h2
      · rw [update_of_ne fun x : z = y => hz (x ▸ mem_seen.2 (.inr rfl)), h3' z hz]
    · rw [if_pos (by omega), if_neg c.not_lt, if_pos c]
      have a : At (seen L y.1) m y.1 := ⟨mem_seen.2 (.inr rfl), c⟩
      have g : under E.answer (keeps (V := RO) fun _ : X => unif Y) (.inr y.2) (U, e) =
          (peek U y.2).map fun r => (r.1, r.2, e) := by
        cases x : U y.2 with
        | some v => rw [under_keeps_some E x, peek_some x, PMF.pure_map]
        | none => rw [under_keeps_none E x, peek_none x, PMF.map_comp]; rfl
      have now (x : X) : R (y.1, x) = U x := by
        rw [h1]
        split_ifs with b
        · rfl
        · have new : y.1 ∉ L := fun i => b ⟨i, (idx_seen y.1 i).symm.trans c⟩
          rw [h3 (y.1, x) new, h2 fun h b' => new ((b'.seen m).eq m a ▸ b'.1)]
      rw [g, PMF.map_comp]
      refine .peek (now y.2) id (f := fun R => ((seen L y.1, T, R), e)) (g := fun U => ((seen L y.1, T, R'), U, e))
        fun v _ => ⟨rfl, rfl, rfl, fun z => ?_, fun n => absurd a (n _), h3'⟩
      dsimp only
      split_ifs with b
      · obtain ⟨h, x⟩ := z
        obtain rfl : h = y.1 := b.eq m a
        by_cases q : x = y.2
        · rw [q, update_self, update_self]
        · rw [update_of_ne q, update_of_ne fun w => q (congrArg Prod.snd w), now]
      · rw [update_of_ne fun w : z = y => b (w ▸ a), h1, if_neg fun w => b (w.seen m)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg c.ne']
      exact .map _ fun _ _ => ⟨rfl, rfl, rfl, fun z => by dsimp only; rw [same c.ne', h1], by simpa only [same c.ne'] using h2, h3'⟩
theorem hybrid_zero (e : E.σ) : wins (hybrid E F 0) D (([], fun _ => none, fun _ => none), e) =
    wins (under E.answer (underKeys F)) D (fun _ => none, e) := by
  refine wins_eq (Inv := fun u u' => u.1.2.1 = u'.1 ∧ u.2 = u'.2) ?_ D ⟨rfl, rfl⟩
  rintro (y | y) ⟨⟨L, T, R⟩, e⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  · simp only [hybrid, under, underKeys, lawWith_map, lawWith_call, PMF.map_comp]
    exact .map _ fun _ _ => ⟨rfl, rfl⟩
  · simp only [hybrid, under, underKeys, lawWith_map, lawWith_lookup, PMF.map_comp, Nat.not_lt_zero, if_false]
    exact .map _ fun _ _ => ⟨rfl, rfl⟩
theorem hybrid_last {n : ℕ} {L : List H} (nd : L.Nodup) (hD : Handles n D L.toFinset) (T) (R : H × X → Option Y) (e : E.σ) :
    wins (hybrid E F n) D ((L, T, R), e) = wins (under E.answer (keeps fun _ : H × X => unif Y)) D (R, e) := by
  induction D generalizing L R e with
  | ret a => rw [wins_ret, wins_ret]
  | draw p k ih => rw [wins_draw, wins_draw]; exact mean_congr p fun b _ => ih b nd (hD b) R e
  | ask x k ih =>
    rw [wins_ask, wins_ask]
    rcases x with y | y
    · rw [under_keeps_inl, hybrid, mean_map, mean_map]; exact mean_congr _ fun r _ => ih r.1 nd (hD r.1) R r.2
    · have fs : (seen L y.1).toFinset = insert y.1 L.toFinset := by ext; simp [mem_seen, or_comm]
      have nd' : (seen L y.1).Nodup := by
        unfold seen; split_ifs with c
        exacts [nd, List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun a ha b hb x => c (by simp at hb; rwa [← hb, ← x])⟩]
      have lt : (seen L y.1).idxOf y.1 < n := (List.idxOf_lt_length_of_mem (mem_seen.2 (.inr rfl))).trans_le (by
        rw [← List.toFinset_card_of_nodup nd', fs]; exact hD.1)
      have g : under E.answer (keeps (V := RO) fun _ : H × X => unif Y) (.inr y) (R, e) =
          (peek R y).map fun r => (r.1, r.2, e) := by
        cases x : R y with
        | some v => rw [under_keeps_some E x, peek_some x, PMF.pure_map]
        | none => rw [under_keeps_none E x, peek_none x, PMF.map_comp]; rfl
      simp only [g, hybrid, lt, if_true, mean_map]
      exact mean_congr _ fun r _ => ih r.1 nd' (fs ▸ hD.2 r.1) r.2 e
theorem manyKeys : ManyKeys := fun O H K X Y RO _ _ _ _ E F D n hD => by
  let P (m : ℕ) : ℝ := (mean E.start fun e => wins (hybrid E F m) D (([], fun _ => none, fun _ => none), e)).toReal
  have step (m : ℕ) : prf E (fun k x => pure (F k x)) (toOneKey F m D) = P m - P (m + 1) := by
    rw [prf, Env.pr_eq_mean, Env.pr_eq_mean]
    congr 2 <;> refine mean_congr _ fun e _ => ?_
    · rw [real_eq E D (Nat.zero_le m) fun _ _ => rfl, mean_lawWith_sample_seq]
      refine mean_congr _ fun k _ => ?_
      rw [lawWith_via, toOneKey, mean_lawWith_map, mean_lawWith_serve, wins]
      congr 3
      funext y e
      rcases y with y | y
      exacts [lawWith_call .., rfl]
    · rw [ideal_eq, aside, mean_lawWith_map, mean_lawWith_serve, toOneKey, mean_lawWith_map, mean_lawWith_serve, wins]
  rw [Finset.sum_congr rfl fun m _ => step m, Finset.sum_range_sub', prfMany, Env.pr_eq_mean, Env.pr_eq_mean]
  congr 2 <;> refine mean_congr _ fun e _ => ?_
  · rw [hybrid_zero, mean_lawWith_map, mean_lawWith_serve, wins]
  · rw [hybrid_last E D List.nodup_nil (by simpa using hD), aside, mean_lawWith_map, mean_lawWith_serve, wins]
end Common.Channels
