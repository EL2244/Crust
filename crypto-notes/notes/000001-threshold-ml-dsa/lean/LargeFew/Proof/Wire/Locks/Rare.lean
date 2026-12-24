import LargeFew.Proof.Wire.Locks.Leak

/-! # The chance that a guess at a shut key holds -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Locks (Reads lazy_or)
open MoulinTables.Wire.Locks (reads_off test_stays)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {α : Type} {B B' : Rec R} {K : Cells R} {v : View p} {j : p.Signer}
  {M : Sums R} {Λ : View p → Leak R} {s : St R}

def risk (Λ : View p → Leak R) (log : List (Guess R)) (K : Cells R) : ℝ≥0∞ := (log.map fun q => lazy Cell.law (q.check Λ) K True).sum
theorem any_le (log : List (Guess R)) : lazy Cell.law (anyTrue Λ log) K True ≤ risk Λ log K := by
  induction log with
  | nil => exact (lazy_ret ..).trans_le (ind_false.trans_le zero_le)
  | cons q l ih => exact (lazy_or ..).trans (add_le_add_right ih _)
theorem mean_risk {γ : Type} (μ : PMF γ) (Λ' : γ → View p → Leak R) (K' : γ → Cells R) (log : List (Guess R))
    (h : ∀ q : Guess R, mean μ (fun a => lazy Cell.law (q.check (Λ' a)) (K' a) True) = lazy Cell.law (q.check Λ) K True) :
    mean μ (fun a => risk (Λ' a) log (K' a)) = risk Λ log K := by
  induction log with
  | nil => exact mean_const ..
  | cons q l ih => simp only [risk, List.map_cons, List.sum_cons] at ih ⊢; rw [mean_add, ih, h]
theorem risk_stays (q : OnC R α) (log : List (Guess R)) : mean (run q K) (fun r => risk Λ log r.2) = risk Λ log K := mean_risk _ _ _ log fun _ => test_stays ..
variable (Cs) in
def Shut (B : Rec R) (K : Cells R) : Prop := ∀ q : KeyAt p, K q.cell ≠ none → Opened Cs B q
theorem Shut.run (h : Shut Cs B K) (l : Later B B') {q : OnC R α} (r : Reads (Free Cs B') q) : ∀ a ∈ (run q K).support, Shut Cs B' a.2 := fun a m c n => by
  by_cases f : Free (R := R) Cs B' c.cell
  · exact f c rfl
  · exact (h c (reads_off r m f ▸ n)).mono l
theorem check_xi {l x} (n : K (xiAt v l) = none) : lazy Cell.law ((Guess.xi v l x).check Λ) K True = mean (unif (Xi R.w R.s)) fun η => ind (x = keyOf (Λ v) l η) := by
  rw [Guess.check, map_eq_pure_bind, lazy_bind, run, cell, lawWith_call, ro_none _ n, mean_map]
  simp only [lazy_ret]; rfl
theorem mean_hit {A : Type} [Fintype A] [AddCommGroup A] (x c : A) : mean (unif A) (fun a => ind (x = a + c)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [Guess.mean_shift c fun a => ind (x = a)]; simp only [eq_comm (a := x)]; rw [mean_ind_eq, unif_apply]
theorem xi_small (ok : R.Ok) : (Fintype.card (Xi R.w R.s) : ℝ≥0∞)⁻¹ ≤ 1 / 2 ^ 256 := by
  rw [one_div, ENNReal.inv_le_inv, show Fintype.card (Xi R.w R.s) = 2 ^ (R.w * (R.s + 1)) by simp [← pow_mul, mul_comm]]
  exact_mod_cast Nat.pow_le_pow_right two_pos ok.large.2
/-- A new guess at a shut key. -/
theorem guess_le (ok : R.Ok) (h : Shut Cs B K) {acc} (paid : ∀ u e, Λ u = some e → Guess.weight R.wide e.2 ≤ acc) {q : Guess R} (n : ¬ Opened Cs B q.key) :
    lazy Cell.law (q.check Λ) K True ≤ 1 / 2 ^ 256 + acc ∧ ((∃ v i l b c, q = .sigma v i l b c) → lazy Cell.law (q.check Λ) K True ≤ 1 / 2 ^ 256) := by
  have new : K q.key.cell = none := by_contra fun x => n (h _ x)
  cases q with
  | sigma v i l b c =>
    have : lazy Cell.law ((Guess.sigma v i l b c).check Λ) K True ≤ 1 / 2 ^ 256 := by
      rw [Guess.check, map_eq_pure_bind, lazy_bind, run, cell, lawWith_call, ro_none Cell.law (show K (.table (.sigma v i l b)) = none from new), mean_map]
      simp only [lazy_ret]
      refine ((by simp only [add_zero]; rfl : _ = mean (unif R.K) fun a => ind (c = a + 0)).trans (mean_hit c 0)).trans_le ?_
      rw [one_div, ENNReal.inv_le_inv]; exact_mod_cast ok.large.1
    exact ⟨this.trans le_self_add, fun _ => this⟩
  | xi v l x =>
    refine ⟨?_, fun ⟨_, _, _, _, _, e⟩ => nomatch e⟩
    rw [check_xi new]
    have plain : mean (unif (Xi R.w R.s)) (fun η => ind (x = η)) ≤ 1 / 2 ^ 256 + acc := by
      simpa only [add_zero] using (mean_hit x 0).trans_le ((xi_small ok).trans le_self_add)
    rcases e₁ : Λ v with _ | e
    · exact plain
    · rcases e₂ : e.1 l with _ | r <;> simp only [keyOf, e₂, Option.elim]
      · exact plain
      · simp only [eq_comm (a := x)]; exact (Guess.mean_open R.wide e.2 r x).trans ((paid v e e₁).trans le_add_self)
/-- A leak on fresh values keeps the chance of each guess. -/
theorem risk_leak (none' : Λ v = none) (new : ∀ l, K (xiAt v l) = none) (ω : List R.P) (log : List (Guess R)) :
    mean (unif (p.Signer → Xi R.w R.s)) (fun r => risk (update Λ v (some (fun o => if o ∈ honest Cs v then some (r o) else none, ω))) log K) = risk Λ log K := by
  refine mean_risk _ _ (fun _ => K) log fun q => ?_
  cases q with
  | sigma => simp only [Guess.check]; exact mean_const ..
  | xi u l x =>
    by_cases c : u = v
    swap
    · simp only [Guess.check, update_of_ne c]; exact mean_const ..
    subst c
    simp only [check_xi (new l), update_self, none', keyOf, Option.elim]
    by_cases m : l ∈ honest Cs u
    · simp only [if_pos m]
      rw [mean_comm]
      have (η : Xi R.w R.s) := (Guess.mean_onto (Pi.evalAddMonoidHom (fun _ : p.Signer => Xi R.w R.s) l) (fun y => ⟨fun _ => y, rfl⟩)
        fun a => ind (x = a + 2 ^ Guess.depth R.wide ω • η)).trans (mean_hit ..)
      refine ((congrArg _ (funext this)).trans (mean_const ..)).trans ?_
      simpa only [add_zero] using (mean_hit x 0).symm
    · simp only [if_neg m]; exact mean_const ..
theorem weight_le (wrong : ¬ Right M v) : mean (unif (Fin 16 → R.P)) (fun key => Guess.weight R.wide (omegas M v key)) ≤ (R.s + 2) / 2 ^ (R.w * (R.s + 1)) := by
  simp only [Right, not_forall] at wrong
  obtain ⟨i, a, n⟩ := wrong
  rw [← mean_const (unif R.P) (mean _ _), congrArg (mean _) (funext fun x => (Guess.mean_shift (Pi.single i x) fun key => Guess.weight R.wide (omegas M v key)).symm), mean_comm]
  refine mean_le _ fun key _ => Guess.mean_weight (Guess.not_dvd_of_number n) (omega M v key i) _ fun x => List.mem_map.2 ⟨i, mem_toList.2 (mem_filter.2 ⟨mem_univ _, a⟩), ?_⟩
  simp only [omega, Pi.add_apply, Pi.single_eq_same]; ring

variable (C Cs k) in
structure Kept (B : Rec R) (s : St R) (K : Cells R) : Prop where
  (book : s.B = B) (good : Good C Cs k B) (noted : Noted Cs B s.M) (shut : Shut Cs B K)
  paid : ∀ u e, s.leak u = some e → Complete Cs B u ∧ Guess.weight R.wide e.2 ≤ s.acc
variable (Cs k) in
/-- What calls can still add. -/
def room (B : Rec R) (acc : ℝ≥0∞) (g u : ℕ) : ℝ≥0∞ := g * acc + g * (k - #(answered Cs B) : ℕ) * ((R.s + 2) / 2 ^ (R.w * (R.s + 1))) + (g + u) * (1 / 2 ^ 256)
theorem room_mono (gd : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (r acc g u) :
    room Cs k (B.after x r) acc g u + g * cost x * ((R.s + 2) / 2 ^ (R.w * (R.s + 1))) ≤ room Cs k B acc g u := by
  have := answered_step gd a r
  have := answered_le' (gd.after a r)
  rw [room, room, add_right_comm, add_assoc (g * acc : ℝ≥0∞), ← add_mul, ← mul_add, ← Nat.cast_add]
  gcongr; omega
theorem room_le {acc g g' u u'} (a : g' ≤ g) (b : u' ≤ u) : room (R := R) Cs k B acc g' u' ≤ room Cs k B acc g u := by unfold room; gcongr
theorem room_hash {acc g u} : 1 / 2 ^ 256 + acc + room (R := R) Cs k B acc g u ≤ room Cs k B acc (g + 1) u := by
  rw [room, room, Nat.cast_succ]
  calc _ ≤ 1 / 2 ^ 256 + acc + (g * acc + (g + 1) * (k - #(answered Cs B) : ℕ) * ((R.s + 2) / 2 ^ (R.w * (R.s + 1))) + (g + u) * (1 / 2 ^ 256)) := by
        gcongr; exact le_self_add
    _ = _ := by ring
theorem room_show {acc g u} : 1 / 2 ^ 256 + room (R := R) Cs k B acc g u ≤ room Cs k B acc g (u + 1) := le_of_eq (by rw [room, room, Nat.cast_succ]; ring)
variable (C Cs k) in
/-- The invariant is kept, and the potential does not grow in the mean. -/
def Pays (x : Post R) (s : St R) (K : Cells R) (g u g' u' : ℕ) : Prop := (∀ r ∈ (run (freshBoard C Cs x s) K).support, Kept C Cs k (s.B.after x r.1.1) r.1.2 r.2) ∧
  mean (run (freshBoard C Cs x s) K) (fun r => risk r.1.2.leak r.1.2.log r.2 + room Cs k (s.B.after x r.1.1) r.1.2.acc g' u') ≤ risk s.leak s.log K + room Cs k s.B s.acc g u
theorem room_after (gd : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (r acc g u) : room Cs k (B.after x r) acc g u ≤ room Cs k B acc g u :=
  le_self_add.trans (room_mono gd a r acc g u)
theorem pays_other (F : Fine R C Cs C') {x : Post R} (n : ∀ j v y d, x ≠ .step j v y d) (a : s.B.Allows C Cs k x) (h : Kept C Cs k s.B s K) {g u : ℕ}
    (hg : (isHash x).toNat ≤ g) (hu : (isShow x).toNat ≤ u) : Pays C Cs k x s K g u (g - (isHash x).toNat) (u - (isShow x).toNat) := by
  obtain ⟨-, gd, nt, sh, paid⟩ := h
  have lv := lawWith_leaves (h := ro Cell.law) (leaves_other (C := C) (Cs := Cs) (midFresh Cs) (byStreams C Cs) n s) K
  have st := sh.run (.refl _) (reads_free (C := C) (midFresh Cs) (byStreams C Cs) n s)
  refine ⟨fun r m => ⟨(lv r m).1, gd.after a _, noted_other gd a (fun j v y d => n j v y _) _ nt (lv r m).2.1, fun c e => (st r m c e).mono (later ..),
    fun w e q => ?_⟩, ?_⟩
  · rw [(lv r m).2.2.1] at q
    exact ⟨(paid w e q).1.mono (later ..), (paid w e q).2.trans_eq (lv r m).2.2.2.1.symm⟩
  rw [← risk_stays (freshBoard C Cs x s), ← mean_add_const]
  refine mean_mono _ fun r m => ?_
  obtain ⟨-, -, e₁, e₂, e₃⟩ := lv r m
  rw [e₁, e₂]
  refine (add_le_add_right (room_after gd a ..) _).trans ?_
  rcases e₃ with e₃ | ⟨q, e₃, no, kind⟩ <;> rw [e₃]
  · exact add_le_add_right (room_le (Nat.sub_le ..) (Nat.sub_le ..)) _
  have := guess_le F.rings (st r m) (fun w e c => (paid w e c).2) no
  rw [risk, List.map_cons, List.sum_cons, ← risk, add_comm (lazy _ _ _ _), add_assoc]
  refine add_le_add_right ?_ _
  rcases kind with c | ⟨c, d⟩
  · rw [c, Bool.toNat_true] at hg ⊢
    exact (add_le_add this.1 le_rfl).trans (room_hash.trans (room_le (by omega) (Nat.sub_le ..)))
  · rw [c, Bool.toNat_true] at hu ⊢
    exact (add_le_add (this.2 d) le_rfl).trans (room_show.trans (room_le (Nat.sub_le ..) (by omega)))
theorem pays_early {y} (a : s.B.Allows C Cs k (.step j v y none)) (h : Kept C Cs k s.B s K) (g u : ℕ) : Pays C Cs k (.step j v y none) s K g u g u := by
  obtain ⟨-, gd, nt, sh, paid⟩ := h
  have lv : Leaves (fun r => r.2.B = s.B.after (.step j v y none) 0 ∧ r.2.M.masked = s.M.masked ∧ r.2.log = s.log ∧ r.2.leak = s.leak ∧ r.2.acc = s.acc)
      (freshBoard C Cs (.step j v y none) s) := fun _ => leaves_seq (bodiesBy ownSpot v j) fun _ => ⟨rfl, rfl, rfl, update_eq_self .., add_zero _⟩
  have lv := lawWith_leaves (h := ro Cell.law) lv K
  have st := sh.run (later s.B (.step j v y none) 0) (q := freshBoard C Cs (.step j v y none) s) fun m => reads_finish s y none (m, s.M, none)
  refine ⟨fun r m => ⟨(lv r m).1, gd.after a _, noted_other gd a nofun _ nt (lv r m).2.1, st r m, fun w e q => ?_⟩, ?_⟩
  · rw [(lv r m).2.2.2.1] at q
    exact ⟨(paid w e q).1.mono (later ..), (paid w e q).2.trans_eq (lv r m).2.2.2.2.symm⟩
  rw [← risk_stays (freshBoard C Cs (.step j v y none) s), ← mean_add_const]
  exact mean_mono _ fun r m => by rw [(lv r m).2.2.1, (lv r m).2.2.2.1, (lv r m).2.2.2.2]; exact add_le_add_right (room_after gd a ..) _
theorem mean_rest (none' : s.leak v = none) (y d f T) (G : ℝ≥0∞ → ℝ≥0∞) : mean (run (rest C Cs s j v y d f T) K) (fun r => risk r.1.2.leak r.1.2.log r.2 + G r.1.2.acc) =
    risk (update s.leak v T.2) s.log K + G (s.acc + T.2.elim 0 fun e => Guess.weight R.wide e.2) := by
  rw [← risk_stays (rest C Cs s j v y d f T), ← mean_add_const]
  refine mean_congr _ fun r m => ?_
  obtain ⟨-, -, b₁, b₂, b₃⟩ := lawWith_leaves (leaves_rest s y d f T) _ r m
  rw [b₁, b₂, b₃, none', Option.or_none]
theorem leak_none {y d} (a : s.B.Allows C Cs k (.step j v y d)) (h : Kept C Cs k s.B s K) : s.leak v = none := by
  rcases e : s.leak v with _ | e'
  exacts [rfl, (not_complete a (h.paid v e' e).1).elim]
theorem kept_last (F : Fine R C Cs C') {y d} (a : s.B.Allows C Cs k (.step j v y (some d))) (h : Kept C Cs k s.B s K) :
    ∀ r ∈ (run (onC (front C s.M y (fun i => (d.1 i).getD 0) v) >>= fun f => midFresh Cs f.2 v >>= fun T => rest C Cs s j v y d f T) K).support,
      Kept C Cs k (s.B.after (.step j v y (some d)) 0) r.1.2 r.2 := by
  have none' := leak_none a h
  obtain ⟨-, gd, nt, sh, paid⟩ := h
  have l := later s.B (.step j v y (some d)) 0
  obtain ⟨J, e, -⟩ := a.2.2.2.2.2.2.1
  intro r m
  obtain ⟨f, m₁, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨T, m₂, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨W, E, e₂⟩ := lawWith_leaves leaves_front _ f m₁
  have rd : Reads (Free Cs (s.B.after (.step j v y (some d)) 0)) (midFresh Cs f.1.2 v) := by
    unfold midFresh; split_ifs with ok
    · exact reads_mid fun o mo _ => free_key (q := .xi v o) ⟨mo, (complete_step a).2 (.inr ⟨rfl, nofun⟩), J, e, (right_iff gd a e nt _ W E).1 (by rw [← e₂]; exact ok)⟩
    · exact fun _ _ _ => trivial
  obtain ⟨b₀, b₁, -, b₂, b₃⟩ := lawWith_leaves (leaves_rest s y d f.1 T.1) _ r m
  refine ⟨b₀, gd.after a _, noted_close F.rings gd a nt W E (by rw [← e₂]; exact b₁),
    Shut.run (Shut.run (sh.run l reads_front f m₁) (.refl _) rd T m₂) (.refl _) (reads_rest a s f.1 T.1) r m, fun w e' q => ?_⟩
  rw [b₂, none', Option.or_none, update_apply] at q
  rw [b₃]
  split_ifs at q with c
  · exact ⟨(complete_step a).2 (.inr ⟨c, nofun⟩), by rw [q]; exact le_add_self⟩
  · exact ⟨(paid w e' q).1.mono l, (paid w e' q).2.trans le_self_add⟩
theorem mean_mid (none' : Λ v = none) (new : ∀ l, K (xiAt v l) = none) (log : List (Guess R)) (acc c : ℝ≥0∞) (g : ℕ) :
    mean (run (midFresh Cs M v) K) (fun T => risk (update Λ v T.1.2) log T.2 + (g * (acc + T.1.2.elim 0 fun e => Guess.weight R.wide e.2) + c)) ≤
      risk Λ log K + (g * acc + c + if Right M v then (0 : ℝ≥0∞) else g * ((R.s + 2) / 2 ^ (R.w * (R.s + 1)) : ℝ≥0∞)) := by
  unfold midFresh; split_ifs with ok
  · rw [← risk_stays (midKeys Cs M v), ← mean_add_const]
    refine mean_mono _ fun T m' => ?_
    rw [lawWith_leaves (leaves_mid _ _) _ T m', Option.elim_none, add_zero, add_zero, ← none', update_eq_self]
  · have e : mean (run (do
          let r ← sample (unif (p.Signer → Xi R.w R.s))
          (fun t => (t.1, some (fun o => if o ∈ honest Cs v then some (r o) else none, t.2))) <$> totals M v fun o => if o ∈ honest Cs v then r o else 0) K)
          (fun T : ((p.Signer → R.P) × Leak R) × Cells R => risk (update Λ v T.1.2) log T.2 + (g * (acc + T.1.2.elim 0 fun e => Guess.weight R.wide e.2) + c)) =
        mean (unif (p.Signer → Xi R.w R.s)) fun r => mean (unif (Fin 16 → R.P)) fun key =>
          risk (update Λ v (some (fun o => if o ∈ honest Cs v then some (r o) else none, omegas M v key))) log K +
            (g * (acc + Guess.weight R.wide (omegas M v key)) + c) := by
      simp only [totals, run, mean_lawWith_map, mean_lawWith_sample_seq, mean_lawWith_pure, mean_const, Option.elim_some]; rfl
    rw [e, mean_comm]
    simp only [mean_add, mean_const, risk_leak none' new, mean_mul, mul_add]
    rw [add_right_comm (g * acc : ℝ≥0∞)]
    exact add_le_add_right (add_le_add_right (mul_le_mul_right (by simpa only [mul_add] using weight_le ok) _) _) _
theorem mean_last {y d} (a : s.B.Allows C Cs k (.step j v y (some d))) (h : Kept C Cs k s.B s K) (g u : ℕ) {f : (Slot R → Rows R) × Sums R} {L : Cells R}
    (new : ∀ o, L (xiAt v o) = none) : mean (run (midFresh Cs f.2 v >>= fun T => rest C Cs s j v y d f T) L) (fun r => risk r.1.2.leak r.1.2.log r.2 +
      room Cs k (s.B.after (.step j v y (some d)) 0) r.1.2.acc g u) ≤ risk s.leak s.log L + room Cs k s.B s.acc g u := by
  have none' := leak_none a h
  have pay := room_mono h.good a 0 s.acc g u
  generalize s.B.after (.step j v y (some d)) 0 = B' at pay ⊢
  rw [run, mean_lawWith_seq]
  have e (T : ((p.Signer → R.P) × Leak R) × Cells R) := mean_rest (C := C) (Cs := Cs) (j := j) (K := T.2) none' y d f T.1 fun acc => room Cs k B' acc g u
  simp only [run] at e
  simp only [e]
  have form (acc : ℝ≥0∞) : room Cs k B' acc g u = g * acc + room Cs k B' 0 g u := by rw [room, room, mul_zero, zero_add, add_assoc]
  rw [form] at pay
  refine (congrArg (mean _) (funext fun T => by rw [form])).trans_le ((mean_mid none' new s.log s.acc _ g).trans (add_le_add_right (le_trans (add_le_add_right ?_ _) pay) _))
  split_ifs with ok
  · exact zero_le
  · simp only [Right, not_forall] at ok
    obtain ⟨i, b, -⟩ := ok
    have one : 1 ≤ cost (.step j v y (some d)) := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, b⟩⟩
    exact mul_le_mul_left (le_mul_of_one_le_right' (by exact_mod_cast one)) _
theorem pays_last (F : Fine R C Cs C') {y d} (a : s.B.Allows C Cs k (.step j v y (some d))) (h : Kept C Cs k s.B s K) (g u : ℕ) :
    Pays C Cs k (.step j v y (some d)) s K g u g u := by
  rw [Pays, freshBoard, last_eq]
  refine ⟨kept_last F a h, ?_⟩
  rw [run, mean_lawWith_seq, ← risk_stays (onC (front C s.M y (fun i => (d.1 i).getD 0) v)), ← mean_add_const]
  exact mean_mono _ fun f m => mean_last a h g u fun o => by_contra fun n => not_complete a (h.shut.run (.refl _) reads_front f m (.xi v o) n).2.1
theorem rare_step (F : Fine R C Cs C') {x : Post R} (a : s.B.Allows C Cs k x) (h : Kept C Cs k s.B s K) {g u : ℕ} (hg : (isHash x).toNat ≤ g)
    (hu : (isShow x).toNat ≤ u) : Pays C Cs k x s K g u (g - (isHash x).toNat) (u - (isShow x).toNat) := by
  by_cases z : ∃ j v y d, x = .step j v y d
  · obtain ⟨j, v, y, _ | d, rfl⟩ := z
    exacts [pays_early a h g u, pays_last F a h g u]
  · exact pays_other F (fun j v y d h => z ⟨j, v, y, d, h⟩) a h hg hu
theorem rare (F : Fine R C Cs C') {D : Prog (Post R) Post.Reply Prop} {g u} (fair : Sum.Always C Cs k D {}) (calls : Sum.Calls D g u) :
    ends (freshBoard C Cs) {} D lost ≤ (g + u) / 2 ^ 256 + (R.s + 2) * k * g / 2 ^ (R.w * (R.s + 1)) := by
  have H (D : Prog (Post R) Post.Reply Prop) : ∀ B s K g u, Sum.Always C Cs k D B → Sum.Calls D g u → Kept C Cs k B s K →
      lazy Cell.law (D.serve (freshBoard C Cs) s >>= lost) K True ≤ risk s.leak s.log K + room Cs k B s.acc g u := by
    induction D with
    | ret a => exact fun _ s _ _ _ _ _ _ => (any_le s.log).trans le_self_add
    | draw l f ih =>
      intro B s K g u fr c h
      exact (mean_ind_true _).symm.trans_le ((mean_bind ..).trans_le (mean_le _ fun b hb => (mean_ind_true _).trans_le (ih b B s K g u (fr b hb) ⟨c.1 b hb, c.2 b hb⟩ h)))
    | ask x f ih =>
      intro B s K g u fr c h
      obtain rfl := h.book
      obtain ⟨a, b⟩ := rare_step F fr.1 h c.1.1 c.2.1
      refine le_trans ?_ b
      rw [Prog.serve, ← bind_eq, bind_assoc, lazy_bind]
      exact mean_mono _ fun r m => ih _ _ _ _ _ _ (fr.2 _ trivial) ⟨c.1.2 _, c.2.2 _⟩ (a r m)
  refine (H D _ _ _ g u fair calls ⟨rfl, .start, fun _ _ _ c => (c.2.ne_empty rfl).elim, fun _ n => (n rfl).elim,
    fun _ _ e => (Option.some_ne_none _ e.symm).elim⟩).trans ?_
  rw [show risk _ _ _ = 0 from rfl, zero_add, room, show ({} : St R).acc = 0 from rfl, mul_zero, zero_add, add_comm, mul_one_div, ← mul_div_assoc, mul_comm, ← mul_assoc,
    mul_right_comm]
  gcongr; omega

end LargeFew.Wire.Locks
