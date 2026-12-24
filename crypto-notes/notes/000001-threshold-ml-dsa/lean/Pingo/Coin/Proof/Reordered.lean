import Pingo.Coin.Proof.Masks

/-! # Lemma 9 (a) along a run, with the coins in view

Given the values `d` and the scores shown so far, the distribution of the masks fits them all, and is unchanged by each shift
that keeps the sum of the honest masks of every attempt and the masks of the members that have scored. While another
member has not scored, a shift between the two masks moves the next shown score by any amount, so this score is uniform.
The last mask is fixed by `d` and the others. -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Function Classical

/-- If each shift along a direction keeps `μ` and moves a value by its amount, the value is uniform, and `μ` given the value is
`μ` moved along the direction. -/
lemma resample {M G γ : Type} [AddCommGroup M] [AddCommGroup G] [Fintype G] (μ : PMF M) (val : M → G) (along : G → M)
    (h1 : ∀ m δ, val (m + along δ) = val m + δ) (h2 : ∀ δ, μ.map (· + along δ) = μ) (F : G → M → PMF γ) :
    (μ.bind fun m => F (val m) m) = (unif G).bind fun a => (μ.map fun m => m + along (a - val m)).bind (F a) := by
  refine ext_mean fun g => ?_
  calc mean (μ.bind fun m => F (val m) m) g
      = mean (unif G) fun δ => mean (μ.map (· + along δ)) fun m => mean (F (val m) m) g := by
        simp only [h2, mean_const, mean_bind]
    _ = mean μ fun m => mean (unif G) fun δ => mean (F (val m + δ) (m + along δ)) g := by
        simp only [mean_map, h1]
        exact mean_comm ..
    _ = mean μ fun m => mean (unif G) fun a => mean (F a (m + along (a - val m))) g := by
        refine mean_congr _ fun m _ => ?_
        conv_rhs => rw [← unif_map_add (val m), mean_map]
        simp only [add_sub_cancel_left]
    _ = _ := by
        simp only [mean_bind, mean_map]
        exact mean_comm ..

lemma bind_congr_support {β γ : Type} (p : PMF β) {f g : β → PMF γ} (h : ∀ b ∈ p.support, f b = g b) :
    p.bind f = p.bind g := ext_mean fun G => by
  simp only [mean_bind]
  exact mean_congr _ fun b hb => by rw [h b hb]

variable {K ι α : Type} [DecidableEq K] [DecidableEq ι] (Y : Layout K ι)

/-- A game between the two: it draws and keeps each coin at the first request, and answers as the simulator does. -/
def middle (coin : K → PMF ℤ) (x : Request K ι) (s : (K → ℤ) × (Y.simulated coin).σ) :
    PMF (Option Score × (K → ℤ) × (Y.simulated coin).σ) :=
  match x with
  | .coin k => match s.2.1.1 k with
    | some d => .pure (some d, s)
    | none => (coin k).bind fun e => (unif Score).map fun d =>
        (some d, update s.1 k e, (update s.2.1.1 k (some d), s.2.1.2), s.2.2)
  | .score k i n => ((Y.simulated fun k => .pure (s.1 k)).answer (.score k i n) s.2).map fun r => (r.1, s.1, r.2)

/-- The state of the game with true masks, from the drawn values `d`, the coins and the masks. -/
def pack (d : K → Option Score) (E : K → ℤ) (m : K → ι → Score) : K → Option (ℤ × (ι → Score)) :=
  fun k => (d k).map fun _ => (E k, m k)

/-- The sum of shown score and mask over the members that have scored. -/
def scored (b : Book K ι) (m : K → ι → Score) (k : K) : Score := ∑ j ∈ Y.honest k, (b k j).elim 0 (· + m k j)

/-- The distribution `μ` of the masks fits `d`, the sums `s` and the book `b`, and each shift that keeps them keeps it. -/
structure Fitting (E : K → ℤ) (d : K → Option Score) (s : K → ℤ) (b : Book K ι) (μ : PMF (K → ι → Score)) : Prop where
  fresh : ∀ k j, d k = none → b k j = none
  sums : ∀ m ∈ μ.support, ∀ k a, d k = some a →
    a = E k + ∑ j ∈ Y.honest k, m k j + ∑ j ∈ Y.active k \ Y.honest k, Y.known k j ∧ masked (E k) (Y.active k) (m k) = a
  fits : ∀ m ∈ μ.support, ∀ k, scored Y b m k = s k
  shift : ∀ e : K → ι → Score, (∀ k, ∑ j ∈ Y.honest k, e k j = 0) →
    (∀ k j, ¬ (d k ≠ none ∧ Y.Allowed b k j) → e k j = 0) → μ.map (· + e) = μ

variable {Y} {E : K → ℤ} {d : K → Option Score} {s : K → ℤ} {b : Book K ι} {μ : PMF (K → ι → Score)} {k : K} {i j : ι}
  {a : Score}

lemma pack_update (e : ℤ) (r : ι → Score) (m : K → ι → Score) :
    update (pack d E m) k (some (e, r)) = pack (update d k (some a)) (update E k e) (update m k r) := by
  funext k'
  by_cases c : k' = k
  · subst c
    simp [pack]
  · simp [pack, c]

lemma allowed_of_noted {o : Score} {k' : K} (h : Y.Allowed (b.noted k i o) k' j) :
    Y.Allowed b k' j ∧ ¬ (k' = k ∧ j = i) := by
  have c : ¬ (k' = k ∧ j = i) := fun c => by simpa [Book.noted, c] using h.2
  exact ⟨⟨h.1, (if_neg c).symm.trans h.2⟩, c⟩

lemma scored_noted (hx : Y.Allowed b k i) {m : K → ι → Score} {n : ℤ} {o : Score} (ho : shown n (m k i) = o)
    (h : ∀ k', scored Y b m k' = s k') (k' : K) : scored Y (b.noted k i o) m k' = (update s k (s k + n) k' : ℤ) := by
  by_cases c : k' = k
  · subst c
    have e : ∑ j ∈ (Y.honest k').erase i, (b.noted k' i o k' j).elim 0 (· + m k' j) =
        ∑ j ∈ (Y.honest k').erase i, (b k' j).elim 0 (· + m k' j) :=
      sum_congr rfl fun j hj => by simp [Book.noted, ne_of_mem_erase hj]
    have z := h k'
    rw [scored, ← add_sum_erase _ _ hx.1, hx.2, Option.elim_none, zero_add] at z
    rw [scored, ← add_sum_erase _ _ hx.1, e, z, update_self, ← ho]
    simp [Book.noted, shown, add_comm]
  · rw [update_of_ne c, ← h k']
    exact sum_congr rfl fun j _ => by simp [Book.noted, c]

lemma fresh_noted (h : ∀ k j, d k = none → b k j = none) (hd : d k = some a) (o : Score) (k' : K) (t : ι)
    (h' : d k' = none) : b.noted k i o k' t = none := by
  have c : ¬ (k' = k ∧ t = i) := by
    rintro ⟨rfl, -⟩
    rw [hd] at h'
    cases h'
  exact (if_neg c).trans (h k' t h')

omit [DecidableEq K] in
/-- The last shown score is the closing value. -/
lemma Fitting.last (h : Fitting Y E d s b μ) (hd : d k = some a) (hx : Y.Allowed b k i) (hl : Y.Last b k i) (n : ℤ)
    {m : K → ι → Score} (hm : m ∈ μ.support) : shown n (m k i) = Y.closing a b k i (E k + (s k + n)) := by
  have e : ∑ j ∈ (Y.honest k).erase i, (b k j).elim 0 (· + m k j) =
      ∑ j ∈ (Y.honest k).erase i, ((b k j).getD 0 + m k j) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hl j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
    rw [hp, Option.elim_some, Option.getD_some]
  have z := h.fits m hm k
  rw [scored, ← add_sum_erase _ _ hx.1, hx.2, Option.elim_none, zero_add, e, sum_add_distrib] at z
  rw [Layout.closing, (h.sums m hm k a hd).1, ← add_sum_erase _ (m k) hx.1, shown]
  push_cast
  linear_combination z

lemma Fitting.noted_last (h : Fitting Y E d s b μ) (hd : d k = some a) (hx : Y.Allowed b k i) (hl : Y.Last b k i) (n : ℤ) :
    Fitting Y E d (update s k (s k + n)) (b.noted k i (Y.closing a b k i (E k + (s k + n)))) μ :=
  ⟨fresh_noted h.fresh hd _, h.sums, fun m hm => scored_noted hx (h.last hd hx hl n hm) (h.fits m hm),
    fun e h0 he => h.shift e h0 fun k' j hb => he k' j fun c => hb ⟨c.1, (allowed_of_noted c.2).1⟩⟩

/-- The shift that takes `δ` from the mask of `i` and gives it to the mask of `j`, in attempt `k`. -/
def between (k : K) (i j : ι) (δ : Score) : K → ι → Score := fun k' t =>
  if k' = k then (if t = j then δ else 0) - (if t = i then δ else 0) else 0

lemma between_sum {S : K → Finset ι} (hi : i ∈ S k) (hj : j ∈ S k) (δ : Score) (k' : K) :
    ∑ t ∈ S k', between k i j δ k' t = 0 := by
  by_cases c : k' = k
  · subst c
    simp [between, sum_sub_distrib, hi, hj]
  · simp [between, c]

lemma between_self (hji : j ≠ i) (δ : Score) : between k i j δ k i = -δ := by simp [between, hji.symm]

lemma between_other {P : K → ι → Prop} (hi : P k i) (hj : P k j) (δ : Score) (k' : K) (t : ι) (h : ¬ P k' t) :
    between k i j δ k' t = 0 := by
  by_cases c : k' = k
  · subst c
    have a : t ≠ i := fun e => h (e ▸ hi)
    have a' : t ≠ j := fun e => h (e ▸ hj)
    simp [between, a, a']
  · simp [between, c]

lemma Fitting.noted_moved (hY : Y.Sound) (h : Fitting Y E d s b μ) (hd : d k = some a) (hx : Y.Allowed b k i)
    (hj : Y.Allowed b k j) (hji : j ≠ i) (n : ℤ) (o : Score) :
    Fitting Y E d (update s k (s k + n)) (b.noted k i o) (μ.map fun m => m + between k i j (o - shown n (m k i))) := by
  refine ⟨fresh_noted h.fresh hd _, fun m' hm' k' a' hk => ?_, fun m' hm' => ?_, fun e h0 he => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm'
    simp only [masked, Pi.add_apply, sum_add_distrib, between_sum hx.1 hj.1,
      between_sum ((hY k).1 hx.1) ((hY k).1 hj.1), add_zero]
    exact h.sums m hm k' a' hk
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm'
    refine scored_noted hx ?_ fun k' => Eq.trans (sum_congr rfl fun t _ => ?_) (h.fits m hm k')
    · simp only [Pi.add_apply, between_self hji, shown]
      ring
    · cases hb : b k' t with
      | none => rfl
      | some p =>
        simp only [Option.elim_some, Pi.add_apply,
          between_other (P := fun k t => b k t = none) hx.2 hj.2 _ k' t (by simp [hb]), add_zero]
  · have z : e k i = 0 := he _ _ fun c => (allowed_of_noted c.2).2 ⟨rfl, rfl⟩
    have hc : ((· + e) ∘ fun m : K → ι → Score => m + between k i j (o - shown n (m k i))) =
        (fun m : K → ι → Score => m + between k i j (o - shown n (m k i))) ∘ (· + e) := by
      funext m
      simp only [comp, Pi.add_apply, z, add_zero]
      abel
    rw [PMF.map_comp, hc, ← PMF.map_comp, h.shift e h0 fun k' t hb => he k' t fun c => hb ⟨c.1, (allowed_of_noted c.2).1⟩]

omit [DecidableEq K] in
lemma masked_masks (hY : Y.Sound) (e : ℤ) (r : Y.honest k → Score) : masked e (Y.active k) (Y.masks k r) =
    e + ∑ j ∈ Y.honest k, Y.masks k r j + ∑ j ∈ Y.active k \ Y.honest k, Y.known k j := by
  have a : ∑ j ∈ Y.active k \ Y.honest k, Y.masks k r j = ∑ j ∈ Y.active k \ Y.honest k, Y.known k j :=
    sum_congr rfl fun j hj => dif_neg (mem_sdiff.1 hj).2
  rw [masked, ← sum_sdiff (hY k).1, a]
  ring

omit [DecidableEq K] in
lemma masked_add (hY : Y.Sound) (e : ℤ) (r g : Y.honest k → Score) :
    masked e (Y.active k) (Y.masks k (r + g)) = masked e (Y.active k) (Y.masks k r) + ∑ j, g j := by
  have a : ∀ r : Y.honest k → Score, ∑ j ∈ Y.honest k, Y.masks k r j = ∑ j, r j := fun r => by
    rw [← sum_coe_sort (Y.honest k)]
    exact sum_congr rfl fun j _ => dif_pos j.2
  simp only [masked_masks hY, a, Pi.add_apply, sum_add_distrib]
  ring

/-- The honest masks of a new attempt, given that they lead from the coin `e` to the value `a`. -/
def opened (Y : Layout K ι) (k : K) (c : Y.honest k) (e : ℤ) (a : Score) : PMF (Y.honest k → Score) :=
  (unif (Y.honest k → Score)).map fun r => r + Pi.single c (a - masked e (Y.active k) (Y.masks k r))

lemma Fitting.open (hY : Y.Sound) (h : Fitting Y E d s b μ) (hd : d k = none) (c : Y.honest k) (e : ℤ) (a : Score) :
    Fitting Y (update E k e) (update d k (some a)) s b
      (μ.bind fun m => (opened Y k c e a).map fun r => update m k (Y.masks k r)) := by
  have mem : ∀ m' ∈ (μ.bind fun m => (opened Y k c e a).map fun r => update m k (Y.masks k r)).support,
      ∃ m ∈ μ.support, ∃ r, masked e (Y.active k) (Y.masks k r) = a ∧ m' = update m k (Y.masks k r) := fun m' hm' => by
    obtain ⟨m, hm, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 hm'
    obtain ⟨r', h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
    exact ⟨m, hm, _, by simp [masked_add hY], rfl⟩
  refine ⟨fun k' t hk => ?_, fun m' hm' k' a' hk => ?_, fun m' hm' k' => ?_, fun g h0 hg => ?_⟩
  · by_cases z : k' = k
    · exact h.fresh k' t (z ▸ hd)
    · exact h.fresh k' t ((update_of_ne z _ _).symm.trans hk)
  · obtain ⟨m, hm, r, hr, rfl⟩ := mem m' hm'
    by_cases z : k' = k
    · subst z
      simp only [update_self, Option.some.injEq] at hk ⊢
      exact ⟨by rw [← hk, ← hr, masked_masks hY], hr.trans hk⟩
    · simp only [update_of_ne z] at hk ⊢
      exact h.sums m hm k' a' hk
  · obtain ⟨m, hm, r, -, rfl⟩ := mem m' hm'
    rw [← h.fits m hm k']
    by_cases z : k' = k
    · subst z
      simp only [scored, h.fresh k' _ hd, Option.elim_none]
    · simp only [scored, update_of_ne z]
  · let g' : Y.honest k → Score := fun j => g k j
    have s0 : ∑ j, g' j = 0 := (sum_coe_sort (Y.honest k) (g k)).trans (h0 k)
    have inv : (opened Y k c e a).map (· + g') = opened Y k c e a := by
      have u : (unif (Y.honest k → Score)).map (· + g') = unif _ := by simpa only [add_comm] using unif_map_add g'
      conv_rhs => rw [opened, ← u]
      rw [opened, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      simp only [comp, masked_add hY, s0, add_zero]
      abel
    have old : μ.map (· + update g k 0) = μ := by
      refine h.shift _ (fun k' => ?_) fun k' t hb => ?_
      · by_cases z : k' = k
        · simp [z]
        · simp only [update_of_ne z, h0]
      · by_cases z : k' = k
        · simp [z]
        · rw [update_of_ne z]
          exact hg k' t (by rwa [update_of_ne z])
    conv_rhs => rw [← old, ← inv, PMF.bind_map]
    rw [PMF.map_bind]
    refine congrArg μ.bind (funext fun m => ?_)
    rw [PMF.map_comp, comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => funext fun k' => ?_)
    by_cases z : k' = k
    · subst z
      funext t
      simp only [comp, Pi.add_apply, update_self, Layout.masks]
      split_ifs with ht
      · rfl
      · rw [hg k' t fun c => ht c.2.1, add_zero]
    · simp only [comp, Pi.add_apply, update_of_ne z]

omit [DecidableEq K] in
lemma open_resample {γ : Type} (hY : Y.Sound) (c : Y.honest k) (e : ℤ) (F : Score → (Y.honest k → Score) → PMF γ) :
    ((unif (Y.honest k → Score)).bind fun r => F (masked e (Y.active k) (Y.masks k r)) r) =
      (unif Score).bind fun a => (opened Y k c e a).bind (F a) :=
  resample (unif (Y.honest k → Score)) (fun r => masked e (Y.active k) (Y.masks k r)) (fun δ => Pi.single c δ)
    (fun r δ => by simp [masked_add hY]) (fun δ => by simpa only [add_comm] using unif_map_add (Pi.single c δ : Y.honest k → Score)) F

variable {coin : K → PMF ℤ}

lemma real_open {source : (k : K) → PMF (Y.honest k → Score)} {p : K → Option (ℤ × (ι → Score))} (hp : p k = none)
    (c : Option Score → Prog (Request K ι) (fun _ => Option Score) α) :
    (lawWith (Y.real source coin).answer (.ask (.coin k) c) (p, b)).map Prod.fst =
      (coin k).bind fun e => (source k).bind fun r => (lawWith (Y.real source coin).answer
        (c (some (masked e (Y.active k) (Y.masks k r)))) (update p k (some (e, Y.masks k r)), b)).map Prod.fst := by
  simp only [lawWith, Layout.real, hp, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  rfl

lemma run_eq (hY : Y.Sound) (A : Prog (Request K ι) (fun _ => Option Score) α) :
    ∀ (E : K → ℤ) (d : K → Option Score) (s : K → ℤ) (b : Book K ι) (μ : PMF (K → ι → Score)), Fitting Y E d s b μ →
      (μ.bind fun m => (lawWith (Y.real (fun _ => unif _) coin).answer A (pack d E m, b)).map Prod.fst) =
        (lawWith (middle Y coin) A (E, (d, s), b)).map Prod.fst := by
  induction A with
  | ret a =>
    intro E d s b μ _
    simp only [lawWith, PMF.pure_map, PMF.bind_const]
  | draw p c ih =>
    intro E d s b μ h
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg p.bind (funext fun x => ih x E d s b μ h)
  | ask x c ih =>
    intro E d s b μ h
    rcases x with k | ⟨k, i, n⟩
    · cases hd : d k with
      | some a =>
        have p : ∀ m : K → ι → Score, pack d E m k = some (E k, m k) := fun m => by simp [pack, hd]
        simp only [lawWith, Layout.real, middle, hd, p, PMF.pure_bind]
        refine Eq.trans (bind_congr_support μ fun m hm => ?_) (ih (some a) E d s b μ h)
        rw [(h.sums m hm k a hd).2]
        rfl
      | none =>
        have p : ∀ m : K → ι → Score, pack d E m k = none := fun m => by simp [pack, hd]
        obtain ⟨c', hc'⟩ := (hY k).2
        have left : ∀ m : K → ι → Score,
            (lawWith (Y.real (fun _ => unif _) coin).answer (.ask (.coin k) c) (pack d E m, b)).map Prod.fst =
            (coin k).bind fun e => (unif Score).bind fun a => (opened Y k ⟨c', hc'⟩ e a).bind fun r =>
              (lawWith (Y.real (fun _ => unif _) coin).answer (c (some a))
                (pack (update d k (some a)) (update E k e) (update m k (Y.masks k r)), b)).map Prod.fst := fun m => by
          rw [real_open (p m)]
          refine congrArg (PMF.bind _) (funext fun e => ?_)
          rw [← open_resample hY]
          exact congrArg (PMF.bind _) (funext fun r => by rw [pack_update])
        have right : (lawWith (middle Y coin) (.ask (.coin k) c) (E, (d, s), b)).map Prod.fst =
            (coin k).bind fun e => (unif Score).bind fun a =>
              (lawWith (middle Y coin) (c (some a)) (update E k e, (update d k (some a), s), b)).map Prod.fst := by
          simp only [lawWith, middle, hd, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
          rfl
        simp only [left]
        rw [right, PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun e => ?_)
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun a => ?_)
        rw [← ih _ _ _ _ _ _ (h.open hY hd ⟨c', hc'⟩ e a), PMF.bind_bind]
        exact congrArg μ.bind (funext fun m => by rw [PMF.bind_map]; rfl)
    · cases hd : d k with
      | none =>
        have p : ∀ m : K → ι → Score, pack d E m k = none := fun m => by simp [pack, hd]
        simp only [lawWith, Layout.real, middle, Layout.simulated, hd, p, PMF.pure_bind, PMF.pure_map]
        exact ih none E d s b μ h
      | some a =>
        have p : ∀ m : K → ι → Score, pack d E m k = some (E k, m k) := fun m => by simp [pack, hd]
        by_cases hx : Y.Allowed b k i
        · have left : ∀ m : K → ι → Score,
              lawWith (Y.real (fun _ => unif _) coin).answer (.ask (.score k i n) c) (pack d E m, b) =
              lawWith (Y.real (fun _ => unif _) coin).answer (c (some (shown n (m k i))))
                (pack d E m, b.noted k i (shown n (m k i))) := fun m => by
            simp only [lawWith, Layout.real, p, if_pos hx, PMF.pure_bind]
          simp only [left]
          by_cases hl : Y.Last b k i
          · have right : lawWith (middle Y coin) (.ask (.score k i n) c) (E, (d, s), b) =
                lawWith (middle Y coin) (c (some (Y.closing a b k i (E k + (s k + n)))))
                  (E, (d, update s k (s k + n)), b.noted k i (Y.closing a b k i (E k + (s k + n)))) := by
              simp only [lawWith, middle, Layout.simulated, hd, if_pos hx, if_pos hl, PMF.pure_map,
                PMF.pure_bind]
            rw [right, ← ih _ _ _ _ _ μ (h.noted_last hd hx hl n)]
            exact bind_congr_support μ fun m hm => by rw [h.last hd hx hl n hm]
          · have right : lawWith (middle Y coin) (.ask (.score k i n) c) (E, (d, s), b) = (unif Score).bind fun o =>
                lawWith (middle Y coin) (c (some o)) (E, (d, update s k (s k + n)), b.noted k i o) := by
              simp only [lawWith, middle, Layout.simulated, hd, if_pos hx, if_neg hl, PMF.bind_map]
              rfl
            obtain ⟨j, hj, hji, hb⟩ : ∃ j ∈ Y.honest k, j ≠ i ∧ b k j = none := by
              by_contra z
              exact hl fun j hj hji hb => z ⟨j, hj, hji, hb⟩
            have dk : d k ≠ none := by simp [hd]
            rw [right, PMF.map_bind, resample μ (fun m => shown n (m k i)) (between k i j)
              (fun m δ => by simp only [Pi.add_apply, between_self hji, shown]; ring)
              (fun δ => h.shift _ (between_sum hx.1 hj δ)
                (between_other (P := fun k t => d k ≠ none ∧ Y.Allowed b k t) ⟨dk, hx⟩ ⟨dk, hj, hb⟩ δ))
              fun o m => (lawWith (Y.real (fun _ => unif _) coin).answer (c (some o))
                (pack d E m, b.noted k i o)).map Prod.fst]
            exact congrArg (PMF.bind _) (funext fun o => ih _ _ _ _ _ _ (h.noted_moved hY hd hx ⟨hj, hb⟩ hji n o))
        · simp only [lawWith, Layout.real, middle, Layout.simulated, hd, p, if_neg hx, PMF.pure_bind, PMF.pure_map]
          exact ih none E d s b μ h

end Pingo.Coin.Proof
