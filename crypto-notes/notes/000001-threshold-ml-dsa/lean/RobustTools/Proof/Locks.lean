import RobustTools.Proof.LocksEager
import SeedEngine.Proof.Join
/-! A preimage of a note is a guess until its owner locks. Each call meets a hidden string or a hidden note by chance only. -/
noncomputable section
namespace RobustTools.Proof
namespace Lock
open Finset Function Classical Common Locking
open SeedEngine.Proof (Join.fibres_le Chain.ro_holds Chain.ro_extends)
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Locking H} {α β : Type}

/-- The test `K` reads no string of a holder that has not locked. -/
def Blind (L : S.Name → H → Prop) (K : Ahead S → Prop) : Prop :=
  ∀ x j, ¬ L x j → ∀ y w, K (update w (x, j) (y, (w (x, j)).2)) ↔ K w
/-- No public entry holds the string or the digest of this holder, and its note is this digest. -/
def GoodAt (N : Notes S) (T : Tb S) (w : Ahead S) (x : S.Name) (j : H) : Prop :=
  (∀ y v, T (x, j, y) = some v → y ≠ (w (x, j)).1 ∧ v ≠ (w (x, j)).2) ∧ ∀ h, N (x, j) = some h → h = (w (x, j)).2
def Good (N : Notes S) (L : S.Name → H → Prop) (T : Tb S) (w : Ahead S) : Prop := ∀ x j, ¬ L x j → GoodAt N T w x j
/-- The mean of `f` over the tables that pass both tests. -/
def among (K G : Ahead S → Prop) (f : Ahead S → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Ahead S)) fun w => ind (K w) * (ind (G w) * f w)
def mass (K : Ahead S → Prop) : ℝ≥0∞ := mean (unif (Ahead S)) fun w => ind (K w)
/-- The price of one call. -/
def price (S : Locking H) : ℝ≥0∞ := 1 / (Fintype.card S.Seed : ℝ≥0∞) + 1 / Fintype.card S.Dg

variable {N : Notes S} {L : S.Name → H → Prop} {K : Ahead S → Prop} {T : Tb S}

theorem guess (hK : Blind L K) {x j} (no : ¬ L x j) (y : S.Seed) :
    mean (unif (Ahead S)) (fun w => ind (K w) * ind (y = (w (x, j)).1)) = 1 / Fintype.card S.Seed * mass K := by
  let e : S.Seed × Ahead S ≃ S.Seed × Ahead S :=
    Involutive.toPerm (fun p => ((p.2 (x, j)).1, update p.2 (x, j) (p.1, (p.2 (x, j)).2))) fun p => by simp
  have h := mean_unif_equiv e fun p => ind (K p.2) * ind (y = (p.2 (x, j)).1)
  have he (p : S.Seed × Ahead S) : (e p).2 = update p.2 (x, j) (p.1, (p.2 (x, j)).2) := rfl
  simp only [he, update_self, hK x j no] at h
  rw [mean_unif_prod, mean_unif_prod (fun p : S.Seed × Ahead S => ind (K p.2) * ind (y = (p.2 (x, j)).1))] at h
  simp only [mean_const, mean_mul_const] at h
  rw [← h, mean_mul, mul_comm, one_div, ← unif_apply y, ← mean_ind_eq]
  simp only [eq_comm]
  rfl

omit [Fintype H] in
theorem good_other {z : S.Hash} (hz : L z.1 z.2.1) {T' : Tb S} (e : ∀ z', z' ≠ z → T' z' = T z') (w : Ahead S) :
    Good N L T' w ↔ Good N L T w := by
  refine forall₃_congr fun x j no => and_congr_left fun _ => forall₂_congr fun y v => ?_
  rw [e _ fun k => no (by subst k; exact hz)]

omit [Fintype H] in
theorem hashAt_other (a : Prop) {z : S.Hash} {r} (hr : r ∈ (hashAt a N z T).support) : ∀ z', z' ≠ z → r.2 z' = T z' := by
  have lazy {r} (hr : r ∈ (lazyHash S z T).support) : ∀ z', z' ≠ z → r.2 z' = T z' := fun z' k => by
    rw [(mem_ro _ hr).1]; exact update_of_ne k _ _
  unfold hashAt at hr
  split at hr
  · split_ifs at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact fun z' k => update_of_ne k _ _
    · exact lazy hr
  · exact lazy hr

omit [Fintype H] in
theorem hashOn_miss {w : Ahead S} {z : S.Hash} (a : z.2.2 ≠ (w (z.1, z.2.1)).1) : hashOn w N z T = lazyHash S z T := by
  unfold hashOn hashAt
  split
  · rw [if_neg a]
  · rfl

omit [Fintype H] in
/-- A table that is good after a call on a holder that has not locked was good before, and the call missed the string. -/
theorem good_before {w : Ahead S} {z : S.Hash} (no : ¬ L z.1 z.2.1) {r} (hr : r ∈ (lazyHash S z T).support) (g : Good N L r.2 w) :
    Good N L T w ∧ z.2.2 ≠ (w (z.1, z.2.1)).1 :=
  ⟨fun x j k => ⟨fun y v e => (g x j k).1 y v (Chain.ro_extends hr _ _ e), (g x j k).2⟩, ((g _ _ no).1 _ _ (Chain.ro_holds hr)).1⟩

omit [Fintype H] in
/-- It stays good unless a new answer is the hidden digest. -/
theorem good_after {w : Ahead S} {z : S.Hash} (a : z.2.2 ≠ (w (z.1, z.2.1)).1) (g : Good N L T w) :
    mean (lazyHash S z T) (fun r => ind (¬ Good N L r.2 w)) ≤ 1 / Fintype.card S.Dg := by
  cases h : T z with
  | some v => rw [lazyHash, ro_some _ h, mean_pure, ind_neg (not_not.2 g)]; exact zero_le
  | none =>
    rw [lazyHash, ro_none _ h, mean_map, one_div, ← unif_apply (w (z.1, z.2.1)).2, ← mean_ind_eq]
    refine mean_ind_mono _ fun v _ bad => by_contra fun ne => bad fun x j k => ⟨fun y v' e => ?_, (g x j k).2⟩
    by_cases c : ((x, j, y) : S.Hash) = z
    · subst c
      obtain rfl : v = v' := by simpa using e
      exact ⟨a, ne⟩
    · exact (g x j k).1 y v' ((update_of_ne c _ _).symm.trans e)

/-- One call of the hash. -/
theorem call_le (hK : Blind L K) (z : S.Hash) {c : ℝ≥0∞} {f g : S.Dg × Tb S → Ahead S → ℝ≥0∞} (hf : ∀ r w, f r w ≤ 1)
    (ih : ∀ r K', Blind L K' → among K' (Good N L r.2) (f r) ≤ among K' (Good N L r.2) (g r) + c * mass K') :
    among K (Good N L T) (fun w => mean (hashOn w N z T) (f · w)) ≤
      among K (Good N L T) (fun w => mean (hashOn w N z T) (g · w)) + (c + price S) * mass K := by
  have swap (μ : PMF (S.Dg × Tb S)) (K' : Ahead S → Prop) (f : S.Dg × Tb S → Ahead S → ℝ≥0∞) :
      mean (unif (Ahead S)) (fun w => ind (K' w) * mean μ fun r => ind (Good N L r.2 w) * f r w) =
        mean μ fun r => among K' (Good N L r.2) (f r) := by
    simp only [← mean_mul]; exact mean_comm ..
  have each (μ : PMF (S.Dg × Tb S)) (K' : Ahead S → Prop) (hK' : Blind L K') :
      mean (unif (Ahead S)) (fun w => ind (K' w) * mean μ fun r => ind (Good N L r.2 w) * f r w) ≤
        mean (unif (Ahead S)) (fun w => ind (K' w) * mean μ fun r => ind (Good N L r.2 w) * g r w) + c * mass K' := by
    rw [swap, swap, ← mean_add_const]
    exact mean_mono _ fun r _ => ih r K' hK'
  by_cases hz : L z.1 z.2.1
  · refine le_trans ?_ (add_le_add_right (mul_le_mul_left le_self_add _) _)
    refine Join.fibres_le _ K (fun w => z.2.2 = (w (z.1, z.2.1)).1)
      (fun a w => ind (Good N L T w) * mean (hashAt a N z T) (f · w)) (fun a w => ind (Good N L T w) * mean (hashAt a N z T) (g · w)) c
      fun a => ?_
    have e (f : S.Dg × Tb S → Ahead S → ℝ≥0∞) (w) : ind (Good N L T w) * mean (hashAt a N z T) (f · w) =
        mean (hashAt a N z T) fun r => ind (Good N L r.2 w) * f r w := by
      rw [← mean_mul]
      exact mean_congr _ fun r hr => by rw [ind_congr (good_other hz (hashAt_other a hr) w)]
    simp only [e]
    refine each _ _ fun x j no y w => and_congr (hK x j no y w) ?_
    rw [update_of_ne fun k => no (by cases k; exact hz)]
  · have low (w : Ahead S) : ind (Good N L T w) * mean (hashOn w N z T) (f · w) ≤
        mean (lazyHash S z T) (fun r => ind (Good N L r.2 w) * f r w) + ind (z.2.2 = (w (z.1, z.2.1)).1) + 1 / Fintype.card S.Dg := by
      by_cases gd : Good N L T w
      · rw [ind_pos gd, one_mul]
        by_cases a : z.2.2 = (w (z.1, z.2.1)).1
        · rw [ind_pos a]
          exact (mean_le_one _ fun r => hf r w).trans (le_add_self.trans le_self_add)
        · rw [hashOn_miss a, ind_neg a, add_zero]
          refine (mean_le_add_bad _ (B := fun r => ¬ Good N L r.2 w) (fun r => hf r w) fun r _ k => ?_).trans
            (add_le_add_right (good_after a gd) _)
          rw [ind_pos (not_not.1 k), one_mul]
      · rw [ind_neg gd, zero_mul]; exact zero_le
    have high (w : Ahead S) : mean (lazyHash S z T) (fun r => ind (Good N L r.2 w) * g r w) ≤
        ind (Good N L T w) * mean (hashOn w N z T) (g · w) := by
      by_cases k : Good N L T w ∧ z.2.2 ≠ (w (z.1, z.2.1)).1
      · rw [ind_pos k.1, one_mul, hashOn_miss k.2]
        exact mean_mono _ fun r _ => mul_le_of_le_one_left' (ind_le_one _)
      · exact (mean_le _ fun r hr => by rw [ind_neg fun gd => k (good_before hz hr gd), zero_mul]).trans zero_le
    refine (mean_mono _ fun w _ => mul_le_mul_right (low w) _).trans ?_
    simp only [mul_add, mean_add, guess hK hz, mean_mul_const]
    refine (add_le_add_left (add_le_add_left ((each _ K hK).trans
      (add_le_add_left (mean_mono _ fun w _ => mul_le_mul_right (high w) _) _)) _) _).trans (le_of_eq ?_)
    simp only [among, mass, price]
    ring

/-- A program of calls of the hash. -/
theorem code_le (q : S.Code β) {m : ℕ} (hq : q.Calls (fun _ => true) m) (hK : Blind L K) {c : ℝ≥0∞}
    {f g : β × Tb S → Ahead S → ℝ≥0∞} (hf : ∀ r w, f r w ≤ 1)
    (ih : ∀ r K', Blind L K' → among K' (Good N L r.2) (f r) ≤ among K' (Good N L r.2) (g r) + c * mass K') :
    among K (Good N L T) (fun w => mean (lawWith (hashOn w N) q T) (f · w)) ≤
      among K (Good N L T) (fun w => mean (lawWith (hashOn w N) q T) (g · w)) + (c + m * price S) * mass K := by
  induction q generalizing m K T with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact (ih (a, T) K hK).trans (by gcongr; exact le_self_add)
  | draw l k ih' =>
    have e (f : β × Tb S → Ahead S → ℝ≥0∞) : among K (Good N L T) (fun w => mean (lawWith (hashOn w N) (.draw l k) T) (f · w)) =
        mean l fun a => among K (Good N L T) fun w => mean (lawWith (hashOn w N) (k a) T) (f · w) := by
      simp only [among, lawWith, mean_bind, ← mean_mul]; exact mean_comm ..
    rw [e, e, ← mean_add_const]
    exact mean_mono _ fun a _ => ih' a (hq a) hK
  | ask z k ih' =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hq.1; simp at this; omega⟩
    simp only [lawWith, mean_bind]
    refine (call_le hK z (c := c + m * price S) (f := fun r w => mean (lawWith (hashOn w N) (k r.1) r.2) (f · w))
      (g := fun r w => mean (lawWith (hashOn w N) (k r.1) r.2) (g · w)) (fun r w => mean_le_one _ fun r' => hf r' w)
      fun r K' hK' => ih' r.1 (hq.2 r.1) hK').trans (le_of_eq ?_)
    push_cast; ring

/-- The public table and the whole table hold this entry. -/
def Held (w : Ahead S) (N : Notes S) (T : Tb S) (z : S.Hash) (v : S.Dg) : Prop := T z = some v ∧ view w N T z = some v

theorem held_call {w : Ahead S} {z : S.Hash} {r} (hr : r ∈ (hashOn w N z T).support) :
    Held w N r.2 z r.1 ∧ ∀ z' v, Held w N T z' v → Held w N r.2 z' v := by
  have whole : (r.1, view w N r.2) ∈ (lazyHash S z (view w N T)).support := by
    rw [← view_hash, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  have now : r.2 z = some r.1 := by
    unfold hashOn hashAt at hr
    split at hr
    · split_ifs at hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact update_self ..
      · exact Chain.ro_holds hr
    · exact Chain.ro_holds hr
  refine ⟨⟨now, Chain.ro_holds whole⟩, fun z' v h => ⟨?_, Chain.ro_extends whole _ _ h.2⟩⟩
  by_cases k : z' = z
  · subst k
    rw [now, ← Chain.ro_holds whole]
    exact Chain.ro_extends whole _ _ h.2
  · rw [hashAt_other _ hr z' k, h.1]

theorem held_opens {w : Ahead S} (x : S.Name) (notes : H → S.Dg) (pre : H → S.Seed) (ls : List H) (T : Tb S) :
    ∀ r ∈ (lawWith (hashOn w N) (opens x notes pre ls) T).support,
      (r.1 → ∀ l ∈ ls, Held w N r.2 (x, l, pre l) (notes l)) ∧ ∀ z v, Held w N T z v → Held w N r.2 z v := by
  induction ls generalizing T with
  | nil => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; simp
  | cons l ls ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at ha
    obtain ⟨i₁, i₂⟩ := ih _ b hb
    refine ⟨fun ok l' hl' => ?_, fun z v h => i₂ _ _ ((held_call ha).2 _ _ h)⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact ok.1 ▸ i₂ _ _ (held_call ha).1
    · exact i₁ ok.2 l' hl'

theorem opens_calls (x : S.Name) (notes : H → S.Dg) (pre : H → S.Seed) (ls : List H) :
    (opens x notes pre ls).Calls (fun _ => true) ls.length := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind ih fun _ => Prog.Calls.pure _ 0) (by simp [add_comm])

/-- The steps and the strict steps on strings that are drawn ahead. -/
theorem run_le {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (A : Prog S.Act Act.Ans α) {m n : ℕ}
    (hm : A.Calls (fun | .hash _ => true | _ => false) m) (hn : A.Calls (fun | .test .. => true | _ => false) n) (p : Pub S)
    (tidy : ∀ x j, p.L x j → p.N (x, j) ≠ none) (hK : Blind p.L K) :
    among K (Good p.N p.L p.T) (val False F A p) ≤ among K (Good p.N p.L p.T) (val True F A p) + S.bound m n * mass K := by
  have one (b : Prop) (A : Prog S.Act Act.Ans α) (p : Pub S) (w : Ahead S) : val b F A p w ≤ 1 := mean_le_one _ fun r => hF _
  induction A generalizing m n p K with
  | ret a => exact le_self_add
  | draw l k ih =>
    have e (b : Prop) : among K (Good p.N p.L p.T) (val b F (.draw l k) p) =
        mean l fun a => among K (Good p.N p.L p.T) (val b F (k a) p) := by
      simp only [among, val, lawWith, mean_bind, ← mean_mul]; exact mean_comm ..
    rw [e, e, ← mean_add_const]
    exact mean_mono _ fun a _ => ih a (hm a) (hn a) p tidy hK
  | ask c k ih =>
    have right (b : Prop) : val b F (.ask c k) p = fun w => mean (host b w c p) fun r => val b F (k r.1) r.2 w := by
      funext w; simp only [val, lawWith, mean_bind]
    rw [right, right]
    cases c with
    | hash z =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
      simp only [host, mean_map]
      refine (call_le hK z (c := S.bound m n) (fun r w => one ..) fun r K' hK' =>
        ih r.1 (hm.2 r.1) (hn.2 r.1) { p with T := r.2 } tidy hK').trans (le_of_eq ?_)
      simp only [bound, price]; push_cast; ring
    | test x P notes pre =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hn.1; simp at this; omega⟩
      simp only [host, mean_map, IsEmpty.forall_iff, and_true, forall_const]
      have cut (w : Ahead S) : mean (lawWith (hashOn w p.N) (opens x notes pre P.toList) p.T)
          (fun r => val False F (k r.1) { p with T := r.2 } w) = mean (lawWith (hashOn w p.N) (opens x notes pre P.toList) p.T)
          fun r => ind (r.1 → ∀ l ∈ P, Held w p.N r.2 (x, l, pre l) (notes l)) * val False F (k r.1) { p with T := r.2 } w :=
        mean_congr _ fun r hr => by
          rw [ind_pos fun ok l hl => (held_opens x notes pre _ _ r hr).1 ok l (mem_toList.2 hl), one_mul]
      simp only [cut]
      refine (code_le _ (m := Fintype.card H) ((opens_calls x notes pre _).mono (by rw [length_toList]; exact card_le_univ P)) hK (c := S.bound m n)
        (g := fun r w => val True F (k (r.1 ∧ Clear p x P notes)) { p with T := r.2 } w) (fun r w => mul_le_one' (ind_le_one _) (one ..)) fun r K' hK' => ?_).trans (le_of_eq ?_)
      · by_cases ok : r.1 ∧ ¬ Clear p x P notes
        · refine le_trans (mean_le _ fun w _ => ?_) zero_le
          by_cases gd : Good p.N p.L r.2 w
          · have bad : ¬ (r.1 → ∀ l ∈ P, Held w p.N r.2 (x, l, pre l) (notes l)) := fun all => ok.2 fun l hl e =>
              by_contra fun no => ((gd x l no).1 _ _ (all ok.1 l hl).1).2 ((gd x l no).2 _ e)
            simp only [ind_neg bad, zero_mul, mul_zero, le_refl]
          · rw [ind_neg gd, zero_mul, mul_zero]
        · have same : (r.1 ∧ Clear p x P notes) = r.1 := propext ⟨And.left, fun a => ⟨a, by_contra fun b => ok ⟨a, b⟩⟩⟩
          rw [same]
          refine le_trans (mean_mono _ fun w _ => ?_) (ih r.1 (hm.2 r.1) (hn.2 r.1) { p with T := r.2 } tidy hK')
          gcongr
          exact mul_le_of_le_one_left' (ind_le_one _)
      · simp only [bound, price]; push_cast; ring
    | note x j =>
      simp only [host, mean_pure]
      split_ifs with h
      · have no : ¬ p.L x j := fun l => tidy x j l h.2
        have e (b : Prop) (w : Ahead S) : ind (Good p.N p.L p.T w) * val b F (k (some ((p.T (x, j, (w (x, j)).1)).getD (w (x, j)).2)))
            (noting p x j ((p.T (x, j, (w (x, j)).1)).getD (w (x, j)).2)) w = ind (Good (noting p x j (w (x, j)).2).N p.L p.T w) *
              val b F (k (some (w (x, j)).2)) (noting p x j (w (x, j)).2) w := by
          have iff : Good (noting p x j (w (x, j)).2).N p.L p.T w ↔ Good p.N p.L p.T w := by
            refine forall₃_congr fun x' l _ => and_congr_right fun _ => forall_congr' fun d => ?_
            by_cases c : (x', l) = (x, j)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
              simp [noting, h.2, eq_comm]
            · simp only [noting, update_of_ne c]
          rw [ind_congr iff]
          by_cases gd : Good p.N p.L p.T w
          · cases t : p.T (x, j, (w (x, j)).1) with
            | none => rfl
            | some v => exact absurd rfl ((gd x j no).1 _ _ t).1
          · simp only [ind_neg gd, zero_mul]
        simp only [among, e]
        refine Join.fibres_le _ K (fun w => (w (x, j)).2)
          (fun a w => ind (Good (noting p x j a).N p.L p.T w) * val False F (k (some a)) (noting p x j a) w)
          (fun a w => ind (Good (noting p x j a).N p.L p.T w) * val True F (k (some a)) (noting p x j a) w) _ fun a =>
          ih _ (hm.2 _) (hn.2 _) (noting p x j a) (fun x' l hl => ?_) fun x' l nl y w => and_congr (hK x' l nl y w) ?_
        · by_cases c : (x', l) = (x, j)
          · simp [noting, c]
          · simpa only [noting, update_of_ne c] using tidy x' l hl
        · by_cases c : (x, j) = (x', l)
          · rw [c, update_self]
          · rw [update_of_ne c]
      · exact ih _ (hm.2 _) (hn.2 _) p tidy hK
    | lock x j =>
      simp only [host, mean_pure]
      refine Join.fibres_le _ K (fun w => (p.N (x, j)).map fun _ => (w (x, j)).1)
        (fun a w => ind (Good p.N p.L p.T w) * val False F (k a) (locking p x j) w)
        (fun a w => ind (Good p.N p.L p.T w) * val True F (k a) (locking p x j) w) _ fun a => ?_
      let K' (w : Ahead S) : Prop := (K w ∧ ((p.N (x, j)).map fun _ => (w (x, j)).1) = a) ∧
        (p.N (x, j) ≠ none → ¬ p.L x j → GoodAt p.N p.T w x j)
      have split (w : Ahead S) (v : ℝ≥0∞) : ind (K w ∧ ((p.N (x, j)).map fun _ => (w (x, j)).1) = a) * (ind (Good p.N p.L p.T w) * v) =
          ind (K' w) * (ind (Good p.N (locking p x j).L p.T w) * v) := by
        rw [← mul_assoc, ← mul_assoc, ← ind_and, ← ind_and, and_assoc (a := _ ∧ _)]
        refine congrArg (ind · * v) (propext (and_congr_right fun _ => ⟨fun gd => ⟨fun _ => gd x j, fun x' l no => gd x' l fun c => no (.inl c)⟩,
          fun gd x' l no => ?_⟩))
        by_cases c : x' = x ∧ l = j ∧ p.N (x, j) ≠ none
        · obtain ⟨rfl, rfl, c⟩ := c
          exact gd.1 c no
        · exact gd.2 x' l fun d => d.elim no c
      simp only [split]
      refine (ih a (hm.2 _) (hn.2 _) (locking p x j) (fun x' l hl => hl.elim (tidy x' l) ?_) (K := K') fun x' l no y w => ?_).trans
        (add_le_add_right (mul_le_mul_right (mean_mono _ fun w _ => ind_mono And.left) _) _)
      · rintro ⟨rfl, rfl, c⟩; exact c
      · have k := hK x' l (fun c => no (.inl c)) y w
        by_cases c : (x, j) = (x', l)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
          have z : p.N (x, j) = none := by_contra fun d => no (.inr ⟨rfl, rfl, d⟩)
          simp only [K', k, z, Option.map_none, ne_eq, not_true_eq_false, false_implies]
        · simp only [K', k, GoodAt, update_of_ne c]
end Lock
open Common Classical

theorem locks : Locks := fun H _ S α A m n hm hn F hF => by
  let p : Lock.Pub S := ⟨fun _ => none, fun _ _ => False, fun _ => none⟩
  have start (b : Prop) : mean (S.oracle.law (A.serve (Locking.steps b) (.start S))) (fun r => F r.1) =
      mean (unif (Lock.Ahead S)) (Lock.val b F A p) := by
    rw [Env.mean_law]
    refine (mean_pure _ _).trans ((mean_lawWith_serve _ _ _ _ _ fun r => F r.1.1).trans ?_)
    exact Lock.eager b F A p (Classical.arbitrary _)
  have := Lock.run_le hF A hm hn p (fun _ _ h => h.elim) (K := fun _ => True) fun _ _ _ _ _ => Iff.rfl
  have good (w : Lock.Ahead S) : Lock.Good p.N p.L p.T w := fun _ _ _ => ⟨fun _ _ h => (nomatch h), fun _ h => nomatch h⟩
  simp only [Lock.among, Lock.mass, ind_true, ind_pos (good _), one_mul, mean_const, mul_one] at this
  rw [start, start]
  exact this

end RobustTools.Proof
