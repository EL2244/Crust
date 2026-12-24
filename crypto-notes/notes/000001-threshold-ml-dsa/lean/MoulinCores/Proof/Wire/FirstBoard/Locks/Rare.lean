import MoulinCores.Proof.Wire.FirstBoard.Locks.Late

/-! # A call of the hash seldom holds the keys of the signer apart -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

variable (C) in
/-- The table answers, and the point has no job or is that of the signer apart. -/
def Asks (B : Board R) (z : Hash R) : Prop := B.2.1.set z = none ∧ ∀ J, B.1.jobs (ans (labOf z)) = some J → Lone C J (ownerOf z)
/-- The point holds the keys in the cells. -/
def holds : Hash R → Run R Prop
  | .wrap a v e _ k => (fun y : R.Λ .mask => y = k) <$> call (R := V R) (oneZ (a, v, e))
  | .lock a v e _ k => do
    let y : R.Λ .mask ← call (R := V R) (oneZ (a, v, e))
    (fun y' : R.Λ .pass => y = k.1 ∧ y' = k.2) <$> call (R := V R) (twoZ (a, v, e))
variable (C) in
def guess : Bytes ⊕ Post R → Board R → Run R Prop
  | .inr (.hash z), B => if Asks C B z then holds z else pure False
  | _, _ => pure False
def Keyed (T : Tab (V R)) : Hash R → Prop
  | .wrap a v e _ k => T (oneZ (a, v, e)) = some k
  | .lock a v e _ k => T (oneZ (a, v, e)) = some k.1 ∧ T (twoZ (a, v, e)) = some k.2
theorem odds_keyed {T : Tab (V R)} {z : Hash R} (h : Keyed T z) : odds (ν R) (holds z) T = 1 := by
  cases z with
  | wrap a v e j k => exact (odds_drawn h _).trans (ind_pos rfl)
  | lock a v e j k =>
    rw [holds, odds_seq, lawWith_call, ro_some _ h.1, mean_pure]
    exact (odds_drawn h.2 _).trans (ind_pos ⟨rfl, rfl⟩)

theorem unif_le (F : Fine (R := R) panel C C' ε) (t : Tested) (k : R.Λ t) : mean (unif (R.Λ t)) (fun y => ind (y = k)) ≤ .ofReal ε := by
  rw [mean_ind_eq, unif_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (F.rings.large t))
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]

variable (C) in
/-- Keys are drawn at the last Answer, and the points of keys that have shown are set. -/
def Shown (B : Board R) (T : Tab (V R)) : Prop := ∀ y : Lab R,
  (T (oneZ y) ≠ none ∨ T (twoZ y) ≠ none → ∃ J, B.1.jobs (ans y) = some J ∧ crowd C J ⊆ B.2.1.who (ans y)) ∧
  ∀ J i k, B.1.jobs (ans y) = some J → Lone C J i → T (oneZ y) = some k → B.2.1.set (.wrap y.1 y.2.1 y.2.2 i k) ≠ none ∧
    ∀ k', T (twoZ y) = some k' → B.2.1.set (.lock y.1 y.2.1 y.2.2 i (k, k')) ≠ none
theorem rare (F : Fine (R := R) panel C C' ε) (x : Bytes ⊕ Post R) (B : Board R) (T : Tab (V R)) (h : Shown C B T) :
    odds (ν R) (guess C x B) T ≤ (isHash R x).toNat * ENNReal.ofReal ε := by
  have no (T : Tab (V R)) (n : ℝ≥0∞) : odds (ν R) (pure False) T ≤ n := by rw [odds_pure, ind_neg id]; exact zero_le
  rcases x with _ | _ | z | _ | _ | _ <;> try exact no _ _
  simp only [guess, isHash, Bool.toNat_true, Nat.cast_one, one_mul]
  split_ifs with ask
  swap
  · exact no _ _
  cases z with
  | wrap a v e j k =>
    rcases c : T (oneZ (a, v, e)) with _ | k₁
    · exact (odds_fresh c _).le.trans (unif_le F .mask k)
    · refine (odds_drawn c _).le.trans ((ind_neg ?_).le.trans zero_le)
      rintro rfl
      obtain ⟨J, e₁, -⟩ := (h (a, v, e)).1 (.inl (by rw [c]; exact nofun))
      exact ((h (a, v, e)).2 J j _ e₁ (ask.2 J e₁) c).1 ask.1
  | lock a v e j k =>
    rw [holds, odds_seq, lawWith_call]
    rcases c : T (oneZ (a, v, e)) with _ | k₁
    · rw [ro_none _ c, mean_map]
      refine le_trans (mean_mono _ fun y _ => ?_) (unif_le F .mask k.1)
      rw [odds_map]
      exact mean_le _ fun _ _ => ind_mono (·.1)
    · rw [ro_some _ c, mean_pure]
      rcases c' : T (twoZ (a, v, e)) with _ | k₂
      · exact (odds_fresh c' _).le.trans ((mean_ind_mono _ fun _ _ => (·.2)).trans (unif_le F .pass k.2))
      · refine (odds_drawn c' _).le.trans ((ind_neg ?_).le.trans zero_le)
        rintro ⟨rfl, rfl⟩
        obtain ⟨J, e₁, -⟩ := (h (a, v, e)).1 (.inl (by rw [c]; exact nofun))
        exact ((h (a, v, e)).2 J j _ e₁ (ask.2 J e₁) c).2 _ c' ask.1

/-- The cells that are no keys of the signer apart. -/
def Keyless (z : Z R) : Prop := ∀ y, z ≠ oneZ y ∧ z ≠ twoZ y
theorem keyless_plain (z : Z R) (h : Plain z) : Keyless z := fun y => ⟨by rintro rfl; exact h, by rintro rfl; exact h⟩
theorem one_keyed (y : Lab R) : ¬ Keyless (oneZ y) := fun h => (h y).1 rfl
theorem two_keyed (y : Lab R) : ¬ Keyless (twoZ y) := fun h => (h y).2 rfl
variable {M : Notes R} {j : p.Party} {a : Name} {v : View} {e : Twin R} {J : Job R} {ξ : p.Party → Twin R}
/-- What the reads of the last Answer draw. -/
theorem reads_draw {T : Tab (V R)} (h₁ : T (oneZ (a, v, e)) = none) (h₂ : T (twoZ (a, v, e)) = none) {r}
    (hr : r ∈ (lawWith (ro (ν R)) (reads panel C C' M a v e J True) T).support) :
    (∀ k, r.2 (oneZ (a, v, e)) = some k → Opens panel C C' M J r.1.1 a v e ∧ k = r.1.2.1) ∧
    ∀ k, r.2 (twoZ (a, v, e)) = some k → r.1.2.2.1 ∧ k = r.1.2.2.2 := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨k₁, hk₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨k₂, hk₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  have s (z) (hz : ¬ Plain z) : x.2 z = T z := reads_keep (reads_sums (fun _ => trivial) J) hx hz
  have b (z) (hz : ¬ Plain z) : c.2 z = k₁.2 z := reads_keep (reads_ite (A := Plain) (fun _ =>
    (reads_call (show Plain (.inl (.inr (.blind₂ J.kit.1))) from trivial)).map _) fun _ => reads_pure _ _) hc hz
  have n₁ : k₂.2 (oneZ (a, v, e)) = c.2 (oneZ (a, v, e)) := reads_keep (A := (· = twoZ (a, v, e)))
    (reads_ite (fun _ => reads_call rfl) fun _ => reads_pure _ _) hk₂ (by rintro ⟨⟩)
  have n₂ : k₁.2 (twoZ (a, v, e)) = x.2 (twoZ (a, v, e)) := reads_keep (A := (· = oneZ (a, v, e)))
    (reads_ite (fun _ => reads_call rfl) fun _ => reads_pure _ _) hk₁ (by rintro ⟨⟩)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only at hk ⊢
    rw [n₁, b _ id] at hk
    split_ifs at hk₁ with o
    · rw [(read_call hk₁).1, update_self] at hk; exact ⟨o, (Option.some.inj hk).symm⟩
    · rw [mem_lawWith_pure.1 hk₁, s _ id, h₁] at hk; cases hk
  · dsimp only at hk ⊢
    split_ifs at hk₂ with o
    · rw [(read_call hk₂).1, update_self] at hk; exact ⟨o.1, (Option.some.inj hk).symm⟩
    · rw [mem_lawWith_pure.1 hk₂, b _ id, n₂, s _ id, h₂] at hk; cases hk
/-- What the last Answer sets. -/
def Sets (o : Prop) (i : p.Party) (a : Name) (v : View) (e : Twin R) (d : Got R) (f : Notes R → Notes R) : Prop := ∀ M',
  (∀ z, M'.set z ≠ none → (f M').set z ≠ none) ∧ (o → (f M').set (.wrap a v e i d.2.1) ≠ none ∧
    (d.2.2.1 → (f M').set (.lock a v e i (d.2.1, d.2.2.2)) ≠ none))
theorem early_sets (d u ι) : Sets (Opens panel C C' M J d.1 a v e) (apart C J.crew j) a v e d (early panel C C' M j a v e J ξ d u ι).2 := fun M' => by
  simp only [early]
  refine ⟨fun z h => ?_, fun o => ?_⟩
  · split_ifs <;> first | exact h | exact setAt_keeps h _ _ _ _ _ _ _
  · rw [if_pos o]; exact ⟨setAt_wrap _ _ _ _ _ _ _ _, fun c => by rw [if_pos c]; exact setAt_lock _ _ _ _ _ _ _ _⟩
theorem late_sets (d u w) : Sets (Opens panel C C' M J d.1 a v e) (apart C J.crew j) a v e d (late panel C C' M j a v e J ξ d u w).2 := fun M' => by
  simp only [late]
  refine ⟨fun z h => ?_, fun o => ?_⟩
  · split_ifs <;> first | exact h | exact setAt_keeps h _ _ _ _ _ _ _
  · rw [if_pos o]; exact ⟨setAt_wrap _ _ _ _ _ _ _ _, fun c => by rw [if_pos c, if_pos c]; exact setAt_lock _ _ _ _ _ _ _ _⟩
theorem answer_shows {T : Tab (V R)} (h₁ : T (oneZ (a, v, e)) = none) (h₂ : T (twoZ (a, v, e)) = none) {r}
    (hr : r ∈ (lawWith (ro (ν R)) (answer' panel C C' M j a v e J True True) T).support) :
    (∀ y, y ≠ (a, v, e) → r.2 (oneZ y) = T (oneZ y) ∧ r.2 (twoZ y) = T (twoZ y)) ∧ (∀ z, M.set z ≠ none → r.1.2.set z ≠ none) ∧
    (r.2 (oneZ (a, v, e)) ≠ none ∨ r.2 (twoZ (a, v, e)) ≠ none → Done C M J j (.answer a v e)) ∧
    ∀ k, r.2 (oneZ (a, v, e)) = some k → r.1.2.set (.wrap a v e (apart C J.crew j) k) ≠ none ∧
      ∀ k', r.2 (twoZ (a, v, e)) = some k' → r.1.2.set (.lock a v e (apart C J.crew j) (k, k')) ≠ none := by
  have kh (z : Hash R) : Keyless (hashZ z) := fun _ => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩
  have rs (ξ y) : Reads Keyless (sends C M j a v e J ξ y) := reads_sends (fun z _ _ _ => kh z) y
  obtain ⟨ξ, hξ, hr⟩ := mem_lawWith_seq.1 hr
  have s (z) (hz : ¬ Keyless z) : ξ.2 z = T z := reads_keep (x := look (.keys a v e)) (reads_call fun _ => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩) hξ hz
  split_ifs at hr with c
  · obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have t (z) (hz : ¬ Keyless z) : r.2 z = d.2 z := by
      rw [reads_keep (rs _ _) hr hz, reads_keep (reads_ite (fun _ => (reads_call (A := Keyless) (z := innZ (a, v, e))
        fun _ => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩).map _) fun _ => reads_pure _ _) hy hz, reads_keep (reads_sample _ _) hw hz,
        reads_keep (reads_sample _ _) hu hz]
    have st : Sets (Opens panel C C' M J d.1.1 a v e) (apart C J.crew j) a v e d.1 y.1.2 := by
      split_ifs at hy
      · rw [lawWith_map, PMF.mem_support_map_iff] at hy
        obtain ⟨ι, -, rfl⟩ := hy
        exact early_sets _ _ _
      · rw [mem_lawWith_pure.1 hy]; exact late_sets _ _ _
    have dr := reads_draw ((s _ (one_keyed _)).trans h₁) ((s _ (two_keyed _)).trans h₂) hd
    rw [sends_notes hr]
    refine ⟨fun y' n => ?_, fun z h => (st _).1 z h, fun _ => c, fun k hk => ?_⟩
    · have o (z) (hz : ¬ Keyless z) (n₁ : z ≠ oneZ (a, v, e)) (n₂ : z ≠ twoZ (a, v, e)) : r.2 z = T z := by
        rw [t z hz, reads_keep (A := fun z => Keyless z ∨ z = oneZ (a, v, e) ∨ z = twoZ (a, v, e))
          (reads_reads (fun z h => .inl (keyless_plain z h)) (.inr (.inl rfl)) (.inr (.inr rfl)) True) hd (by tauto), s z hz]
      exact ⟨o _ (one_keyed _) (fun k => n (by cases y'; cases k; rfl)) (by rintro ⟨⟩),
        o _ (two_keyed _) (by rintro ⟨⟩) fun k => n (by cases y'; cases k; rfl)⟩
    · rw [t _ (one_keyed _)] at hk
      obtain ⟨o, rfl⟩ := dr.1 k hk
      refine ⟨((st _).2 o).1, fun k' hk' => ?_⟩
      rw [t _ (two_keyed _)] at hk'
      obtain ⟨c₂, rfl⟩ := dr.2 k' hk'
      exact ((st _).2 o).2 c₂
  · have t (z) (hz : ¬ Keyless z) : r.2 z = T z := (reads_keep ((reads_sample _ _).bind fun _ => rs _ _) hr hz).trans (s z hz)
    obtain ⟨u, -, hr⟩ := mem_lawWith_seq.1 hr
    rw [sends_notes hr, t _ (one_keyed _), t _ (two_keyed _), h₁, h₂]
    exact ⟨fun y _ => ⟨t _ (one_keyed _), t _ (two_keyed _)⟩, fun _ h => h, fun h => by simp at h, fun _ h => by cases h⟩

theorem keeps (x : Bytes ⊕ Post R) (B : Board R) (T : Tab (V R)) (h : Shown C B T) :
    ∀ r ∈ (lawWith (ro (ν R)) (withAnswer panel C C' (fun M j a v e J => answer' panel C C' M j a v e J True True) x B) T).support,
      Shown C r.1.2 r.2 := fun r hr => by
  have move {B' : Board R} {T' : Tab (V R)} (t : ∀ z, ¬ Keyless z → T' z = T z) (jb : ∀ y, B'.1.jobs (ans y) = B.1.jobs (ans y))
      (w : ∀ y, B'.2.1.who (ans y) = B.2.1.who (ans y)) (st : B'.2.1.set = B.2.1.set) : Shown C B' T' := fun y => by
    simpa only [t _ (one_keyed y), t _ (two_keyed y), jb, w, st] using h y
  rcases call_cases x with ⟨z, rfl⟩ | ⟨j, ⟨a, v, e⟩, J, rfl⟩ | ⟨hz, ha⟩
  · rw [hash_step, lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    refine move (fun y hy => reads_keep ?_ hr hy) (fun _ => rfl) (fun _ => rfl) rfl
    rcases B.2.1.set z with _ | _
    exacts [reads_call fun _ => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩, trivial]
  · by_cases ok : B.1.Allows panel C B.2.1.who (.send j (ans (a, v, e)) J)
    swap
    · rw [withAnswer, side_no ok] at hr; rw [mem_lawWith_pure.1 hr]; exact h
    have fresh : T (oneZ (a, v, e)) = none ∧ T (twoZ (a, v, e)) = none := by
      by_contra n
      obtain ⟨J', e₁, e₂⟩ := (h (a, v, e)).1 (by tauto)
      exact not_closed ok e₁ e₂
    rw [answer_step ok, lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    obtain ⟨s₁, s₂, s₃, s₄⟩ := answer_shows fresh.1 fresh.2 hr
    intro y
    dsimp only
    rw [jobs_send, answer_who r hr]
    by_cases n : y = (a, v, e)
    · subst n
      rw [update_self, update_self]
      refine ⟨fun k => ⟨J, rfl, subset_insert_iff.2 (s₃ k)⟩, fun J' i k e₁ l hk => ?_⟩
      cases e₁
      obtain rfl := (lone_iff ok.1).1 l
      exact s₄ k hk
    · rw [update_of_ne fun k => n (ans_inj k), update_of_ne fun k => n (ans_inj k), (s₁ y n).1, (s₁ y n).2]
      exact ⟨(h y).1, fun J' i k e₁ l hk => ⟨s₂ _ ((h y).2 J' i k e₁ l hk).1, fun k' hk' => s₂ _ (((h y).2 J' i k e₁ l hk).2 k' hk')⟩⟩
  · obtain ⟨α, q, f, Rc, K, n, hq, e₁, -, jb, hn⟩ := plain_step (panel := panel) (C := C) (C' := C') (B := B) (B' := B)
      (g' := fun M j a v e J => answer' panel C C' M j a v e J True True) rfl rfl rfl (fun _ _ => rfl) x hz ha
    rw [e₁, lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    refine move (fun y hy => reads_keep (reads_mono keyless_plain hq) hr hy) (jb _) (fun y => ?_) ?_ <;>
      rcases hn r.1 with k | ⟨j, l, m, hl, k⟩ <;> simp only [k]
    · rfl
    · rw [who_noted, if_neg (hl y).symm]
    · rfl
    · rfl

end MoulinCores.Wire.First.Mid.Locks
