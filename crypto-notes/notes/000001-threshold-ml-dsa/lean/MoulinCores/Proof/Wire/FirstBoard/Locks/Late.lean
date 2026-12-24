import MoulinCores.Proof.Wire.FirstBoard.Locks.Forms

/-! # The hidden values of the signer apart are drawn at the last Answer -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum

section General
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem reads_mono {A A' : Z → Prop} (h : ∀ z, A z → A' z) {x : Prog Z V α} (hx : Reads A x) : Reads A' x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hx b)
  | ask z k ih => exact ⟨h z hx.1, fun v => ih v (hx.2 v)⟩
theorem reads_ite {A : Z → Prop} {c : Prop} {_ : Decidable c} {x y : Prog Z V α} (hx : c → Reads A x) (hy : ¬ c → Reads A y) :
    Reads A (if c then x else y) := by split_ifs with h; exacts [hx h, hy h]
theorem mem_after {x : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} {T : Tab V}
    (h : ∀ a T, ∀ r ∈ (lawWith (ro ν) (f a) T).support, P r.1) : ∀ r ∈ (lawWith (ro ν) (x >>= f) T).support, P r.1 := fun r hr => by
  obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
  exact h _ _ r hr
end General

variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party}
variable {M : Notes R} {j : p.Party} {a : Name} {v : View} {e : Twin R} {J : Job R} {ξ : p.Party → Twin R}
theorem reads_reads {A : Z R → Prop} (h : ∀ z, Plain z → A z) (h₁ : A (oneZ (a, v, e))) (h₂ : A (twoZ (a, v, e))) (b : Prop) :
    Reads A (reads panel C C' M a v e J b) :=
  (reads_sums (fun _ => h _ trivial) J).bind fun _ => (reads_ite (fun _ => reads_call h₁) fun _ => reads_pure _ _).bind fun _ =>
    (reads_ite (fun _ => (reads_call (h (.inl (.inr (.blind₂ J.kit.1))) trivial)).map _) fun _ => reads_pure _ _).bind fun _ =>
      (reads_ite (fun _ => reads_call h₂) fun _ => reads_pure _ _).bind fun _ => trivial
theorem reads_sends {A : Z R → Prop} (h : ∀ z, ownerOf z = j → labOf z = (a, v, e) → j ≠ apart C J.crew j → A (hashZ z)) (y) :
    Reads A (sends C M j a v e J ξ y) :=
  (reads_ite (fun _ => reads_pure _ _) fun c => reads_cover (h _ rfl rfl c) (h _ rfl rfl c) _).bind fun _ => trivial
theorem sends_notes {T : Tab (V R)} {y r} (hr : r ∈ (lawWith (ro (ν R)) (sends C M j a v e J ξ y) T).support) :
    r.1.2 = y.2 (noted M j (.answer a v e) y.1) := by
  obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
theorem early_who (d u ι) (M' : Notes R) : ((early panel C C' M j a v e J ξ d u ι).2 M').who = M'.who := by
  simp only [early]; split_ifs <;> rfl
theorem late_who (d u w) (M' : Notes R) : ((late panel C C' M j a v e J ξ d u w).2 M').who = M'.who := by
  simp only [late]; split_ifs <;> rfl
theorem answer_who {b b' : Prop} {T : Tab (V R)} : ∀ r ∈ (lawWith (ro (ν R)) (answer' panel C C' M j a v e J b b') T).support,
    r.1.2.who = update M.who (.answer a v e) (insert j (M.who (.answer a v e))) := by
  refine mem_after (P := fun r : Reply' R × Notes R => r.2.who = _) fun ξ T => ?_
  split_ifs
  · refine mem_after (P := fun r : Reply' R × Notes R => r.2.who = _) fun d T => mem_after (P := fun r : Reply' R × Notes R => r.2.who = _)
      fun u T => mem_after (P := fun r : Reply' R × Notes R => r.2.who = _) fun w T r hr => ?_
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [sends_notes hr]
    split_ifs at hy
    · rw [lawWith_map, PMF.mem_support_map_iff] at hy
      obtain ⟨ι, -, rfl⟩ := hy
      exact early_who ..
    · rw [mem_lawWith_pure.1 hy]; exact late_who ..
  · exact mem_after (P := fun r : Reply' R × Notes R => r.2.who = _) fun u T r hr => by rw [sends_notes hr]; rfl

/-! ## The reads that form 4 does not need -/
theorem blur_reads : Blur (ν R) (answer' panel C C' M j a v e J True False) (answer' panel C C' M j a v e J False False) := by
  refine Blur.right _ fun ξ => ?_
  split_ifs
  swap
  · exact .refl _
  simp only [last, reads, bind_assoc, pure_bind, true_or, false_or, false_and, if_false, if_true, and_true]
  refine Blur.right _ fun x => ?_
  by_cases c : Opens panel C C' M J x a v e
  · simp only [c, if_true, and_true]; exact .refl _
  · have this (c₂ k₂ u w) : late panel C C' M j a v e J ξ (x, 0, c₂, k₂) u w = late panel C C' M j a v e J ξ (x, 0, False, 0) u w := by
      simp only [late, firsts, if_neg c]
    simp only [c, if_false, and_false, pure_bind, this]
    exact (Blur.right _ fun _ => Blur.drop _ _).trans (Blur.drop _ _)

/-! ## The late draw -/
theorem rest_noted (hj : j ∈ crowd C J) {i : p.Party} (ne : j ≠ i) (l : Label R) (y : l.Msg) :
    rest panel C C' (noted M j l y) J l (p.signers J.crew) {i} = rest panel C C' M J l (p.signers J.crew) {j, i} + y := by
  have m : j ∈ (p.signers J.crew \ C) \ {i} := mem_sdiff.2 ⟨hj, by simpa using ne⟩
  have s : ((p.signers J.crew \ C) \ {i}).erase j = (p.signers J.crew \ C) \ {j, i} := by ext; simp; tauto
  simp only [rest, sent_noted]
  have u : ∑ x ∈ (p.signers J.crew \ C) \ {j, i}, update (M.sent l) j y x = ∑ x ∈ (p.signers J.crew \ C) \ {j, i}, M.sent l x :=
    sum_congr rfl fun k hk => update_of_ne (by rintro rfl; simp at hk) ..
  rw [← add_sum_erase _ _ m, update_self, s, u, add_comm y, add_assoc]
/-- The draws of form 3 and those of form 4. -/
def twist (c : Prop) (S : Finset p.Party) (h : Hid R) (out : p.Party → R.Λ .pass) :
    (p.Party → R.Λ .pass) × Hid R ≃ Hid R × (p.Party → R.Λ .pass) where
  toFun x := ((if c then fun i => if i ∈ S then h.1 i - x.2.1 i else x.1 i else x.1, h.2 - x.2.2),
    fun i => if i ∈ S then (if c then x.1 i else out i - x.2.1 i) else x.2.1 i)
  invFun y := (if c then fun i => if i ∈ S then y.2 i else y.1.1 i else y.1.1,
    fun i => if i ∈ S then (if c then h.1 i - y.1.1 i else out i - y.2 i) else y.2 i, h.2 - y.1.2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (by simp)) <;> by_cases c <;> by_cases i ∈ S <;> simp [*]
  right_inv y := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (funext fun i => ?_) <;> by_cases c <;> by_cases i ∈ S <;> simp [*]
theorem early_late (hj : j ∈ crowd C J) (ne : j ≠ apart C J.crew j) (d : Got R) (u₁ u₂ u₃) (ι : Hid R) :
    let y := twist d.2.2.1 (p.signers J.crew) (whole C j v J ξ d (rest panel C C' M J (.answer a v e) (p.signers J.crew) {j, apart C J.crew j}))
      (M.sent (.answer a v e) (apart C J.crew j)).2.1 (u₂, ι)
    sends C M j a v e J ξ (early panel C C' M j a v e J ξ d (u₁, u₂, u₃) ι) = sends C M j a v e J ξ (late panel C C' M j a v e J ξ d (u₁, y.1) y.2) := by
  intro y
  have e₁ : (early panel C C' M j a v e J ξ d (u₁, u₂, u₃) ι).1 = (late panel C C' M j a v e J ξ d (u₁, y.1) y.2).1 := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    by_cases c : d.2.2.1 <;> by_cases s : i ∈ p.signers J.crew <;> simp [early, late, pack, y, twist, c, s]
  simp only [sends, ← e₁]
  refine congrArg _ (funext fun out => congrArg (fun n => pure (out, n)) ?_)
  have s₀ (m) : (noted M j (.answer a v e) m).sent (.answer a v e) (apart C J.crew j) = M.sent (.answer a v e) (apart C J.crew j) := by
    rw [sent_noted, update_of_ne ne.symm]
  simp only [late, rest_noted hj ne, s₀]
  simp only [early, s₀]
  by_cases o : Opens panel C C' M J d.1 a v e
  swap
  · rw [if_neg o, if_neg o]
  rw [if_pos o, if_pos o]
  refine congrArg₂ (setAt _ a v e _ _) (funext fun i => ?_) ?_
  · by_cases c : d.2.2.1 <;> by_cases s : i ∈ p.signers J.crew <;> simp [whole, pack, y, twist, c, s]
    ring
  · by_cases c : d.2.2.1 <;> simp [whole, pack, c]
    abel

def Outer (z : Z R) : Prop := ∀ y, z ≠ innZ y
theorem outer_plain (z : Z R) (h : Plain z) : Outer z := by rintro y rfl; exact h
variable (C) in
def Drawn (B : Board R) (T : Tab (V R)) : Prop := ∀ y, T (innZ y) ≠ none → ∃ J, B.1.jobs (ans y) = some J ∧ crowd C J ⊆ B.2.1.who (ans y)
theorem late_sim : Sim (fun s t => s.1 = t.1 ∧ (∀ z, Outer z → s.2 z = t.2 z) ∧ Drawn C s.1 s.2)
    (under (ro (ν R)) (withAnswer panel C C' fun M j a v e J => answer' panel C C' M j a v e J True True))
    (under (ro (ν R)) (withAnswer panel C C' fun M j a v e J => answer' panel C C' M j a v e J True False)) := by
  rintro x ⟨B, T⟩ ⟨_, U⟩ ⟨rfl, ag, dr⟩
  dsimp only at ag dr
  refine Coupled.map ?_
  have inn (y : Lab R) : ¬ Outer (innZ y) := fun h => h y rfl
  rcases call_cases x with ⟨z, rfl⟩ | ⟨j, ⟨a, v, e⟩, J, rfl⟩ | ⟨hz, ha⟩
  · rw [hash_step, hash_step, lawWith_map, lawWith_map]
    have : Reads Outer ((B.2.1.set z).elim (call (R := V R) (hashZ z)) pure) := by
      rcases B.2.1.set z with _ | _
      exacts [reads_call (by rintro y ⟨⟩), trivial]
    exact Coupled.map ((reads_couple this ag).mono (fun r r' c => ⟨c.1, rfl, c.2.1, fun y h => dr y ((c.2.2 _ (inn y)).1 ▸ h)⟩) le_rfl le_rfl)
  · by_cases ok : B.1.Allows panel C B.2.1.who (.send j (ans (a, v, e)) J)
    swap
    · rw [withAnswer, withAnswer, side_no ok, side_no ok]; exact Coupled.pure ⟨rfl, rfl, ag, dr⟩
    have fresh : T (innZ (a, v, e)) = none := by
      by_contra n
      obtain ⟨J', e₁, e₂⟩ := dr _ n
      exact not_closed ok e₁ e₂
    rw [answer_step ok, answer_step ok, lawWith_map, lawWith_map]
    refine Coupled.map ?_
    suffices h : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, Outer z → r.2 z = r'.2 z) ∧ (∀ y, y ≠ (a, v, e) → r.2 (innZ y) = T (innZ y)) ∧
        (¬ Done C B.2.1 J j (.answer a v e) → r.2 (innZ (a, v, e)) = none)) 1 0
        (lawWith (ro (ν R)) (answer' panel C C' B.2.1 j a v e J True True) T) (lawWith (ro (ν R)) (answer' panel C C' B.2.1 j a v e J True False) U) by
      refine (coupled_on h).mono (fun r r' ⟨c, m⟩ => ⟨by rw [c.1], by rw [c.1], c.2.1, fun y hy => ?_⟩) le_rfl le_rfl
      have w := answer_who r' m
      dsimp only at hy ⊢
      rw [jobs_send, c.1, w]
      by_cases n : y = (a, v, e)
      · subst n
        refine ⟨J, update_self .., ?_⟩
        rw [update_self]
        exact subset_insert_iff.2 (by_contra fun k => hy (c.2.2.2 k))
      · rw [update_of_ne fun k => n (ans_inj k), update_of_ne fun k => n (ans_inj k)]
        exact dr y (c.2.2.1 y n ▸ hy)
    have oh (z : Hash R) : Outer (hashZ z) := by rintro y ⟨⟩
    have same {α : Type} {q : Run R α} (hq : Reads Outer q) {T' U' : Tab (V R)} (ag : ∀ z, Outer z → T' z = U' z)
        (k : ∀ y, y ≠ (a, v, e) → T' (innZ y) = T (innZ y)) {P : Prop} (k' : P → T' (innZ (a, v, e)) = none) :
        Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, Outer z → r.2 z = r'.2 z) ∧ (∀ y, y ≠ (a, v, e) → r.2 (innZ y) = T (innZ y)) ∧
          (P → r.2 (innZ (a, v, e)) = none)) 1 0 (lawWith (ro (ν R)) q T') (lawWith (ro (ν R)) q U') :=
      (reads_couple hq ag).mono (fun r r' c => ⟨c.1, c.2.1, fun y n => (c.2.2 _ (inn y)).1.trans (k y n),
        fun h => (c.2.2 _ (inn _)).1.trans (k' h)⟩) le_rfl le_rfl
    have rs (ξ y) : Reads Outer (sends C B.2.1 j a v e J ξ y) := reads_sends (fun z _ _ _ => oh z) y
    have rr : Reads Outer (reads panel C C' B.2.1 a v e J True) := reads_reads outer_plain (by rintro y ⟨⟩) (by rintro y ⟨⟩) True
    simp only [answer']
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (same (P := True) (q := look (.keys a v e)) (reads_call (by rintro y ⟨⟩)) ag (fun _ _ => rfl) fun _ => fresh) ?_
    rintro ⟨ξ, T₁⟩ ⟨_, U₁⟩ ⟨rfl, ag₁, k₁, f₁⟩
    dsimp only at ag₁ k₁ f₁ ⊢
    by_cases c : Done C B.2.1 J j (.answer a v e)
    swap
    · rw [if_neg c, if_neg c]
      exact same ((reads_sample _ _).bind fun _ => rs _ _) ag₁ k₁ fun _ => f₁ trivial
    rw [if_pos c, if_pos c]
    by_cases ne : j ≠ apart C J.crew j
    swap
    · simp only [last, ne, and_false, if_false, pure_bind]
      exact same (rr.bind fun _ => (reads_sample _ _).bind fun _ => (reads_sample _ _).bind fun _ => rs _ _) ag₁ k₁ fun _ => f₁ trivial
    simp only [last, ne, ne_eq, not_false_eq_true, and_true, if_true, if_false, pure_bind]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (same (P := True) rr ag₁ k₁ fun _ => f₁ trivial) ?_
    rintro ⟨d, T₂⟩ ⟨_, U₂⟩ ⟨rfl, ag₂, k₂, f₂⟩
    dsimp only at ag₂ k₂ f₂ ⊢
    have rd : lawWith (ro (ν R)) (cell (.inner a v e)) T₂ = (unif (Hid R)).map fun ι => (ι, update T₂ (innZ (a, v, e)) (some ι)) :=
      (lawWith_call ..).trans (ro_none _ (f₂ trivial))
    simp only [lawWith_sample_seq, PMF.bind_const, bind_map_left]
    simp only [lawWith_seq _ (cell _), rd, PMF.bind_map, comp_def]
    rw [unif_split, unif_split]
    refine coupled_binds _ fun u₁ _ => ?_
    rw [unif_split, PMF.bind_comm]
    refine coupled_left _ fun u₃ _ => coupled_pairs (twist d.2.2.1 (p.signers J.crew)
      (whole C j v J ξ d (rest panel C C' B.2.1 J (.answer a v e) (p.signers J.crew) {j, apart C J.crew j}))
      (B.2.1.sent (.answer a v e) (apart C J.crew j)).2.1) fun u₂ ι => ?_
    rw [early_late ok.1 ne]
    refine same (rs _ _) (fun z hz => (update_of_ne (hz _) ..).trans (ag₂ z hz)) (fun y n => ?_) fun k => absurd c k
    exact (update_of_ne (fun k => n (by cases y; cases k; rfl)) ..).trans (k₂ y n)
  · obtain ⟨α, q, r, Rc, K, n, hq, e₁, e₂, jb, hn⟩ := plain_step (panel := panel) (C := C) (C' := C') (B := B) (B' := B) rfl rfl rfl
      (fun _ _ => rfl) x hz ha
    rw [e₁, e₂, lawWith_map, lawWith_map]
    refine Coupled.map ((reads_couple (reads_mono outer_plain hq) ag).mono (fun s s' c => ⟨by rw [c.1], by rw [c.1], c.2.1, fun y h => ?_⟩)
      le_rfl le_rfl)
    obtain ⟨J, a₁, a₂⟩ := dr y ((c.2.2 _ (inn y)).1 ▸ h)
    refine ⟨J, (jb _ _).trans a₁, ?_⟩
    rcases hn s.1 with k | ⟨j, l, m, hl, k⟩ <;> simp only [k]
    · exact a₂
    · rwa [who_noted, if_neg (hl y).symm]

theorem late_step : Exact R (mid panel C C' 3 3) (mid panel C C' 3 4) := fun D => by
  rw [mid_eq _ _ _ (by decide), mid_eq _ _ _ (by decide)]
  exact ((((Blur.run (blur_answer panel C C' fun M j a v e J => blur_of_same (answer_same panel C C' M j a v e J (.inl rfl) (b := True)
    (by simp))) _ _).trans (late_sim.under ⟨rfl, fun _ _ => rfl, fun _ h => absurd rfl h⟩)).trans
      (Blur.run (blur_answer panel C C' fun _ _ _ _ _ _ => blur_reads) _ _)).trans (Blur.run (blur_answer panel C C' fun M j a v e J =>
        (blur_of_same (answer_same panel C C' M j a v e J (.inr rfl) (b := False) (by simp))).symm) _ _)) Prop D ind ind_le_one

end MoulinCores.Wire.First.Mid.Locks
