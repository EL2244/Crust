import MoulinCores.Proof.Wire.FirstBoard.Locks.Rare

/-! # The relation between the board where all signers wrap and lock and the board where one is apart -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {p : Profile} {R : Rings p} (C : Finset p.Party)

abbrev wrapAt (y : Lab R) (i : p.Party) (k : R.Λ .mask) : Hash R := .wrap y.1 y.2.1 y.2.2 i k
abbrev lockAt (y : Lab R) (i : p.Party) (k : Twin R) : Hash R := .lock y.1 y.2.1 y.2.2 i k
/-- The signer apart has sent under this wrap or lock. -/
def Sealed (jobs : Lab R → Option (Job R)) (M : Notes R) (T : Tab (V R)) (z : Hash R) : Prop :=
  ∃ J, jobs (labOf z) = some J ∧ Lone C J (ownerOf z) ∧ ownerOf z ∈ M.who (ans (labOf z)) ∧ Keyed T z
variable (R) in
abbrev Log := List ((Bytes ⊕ Post R) × Board R)
def Asked (L : Log R) (z : Hash R) : Prop := ∃ B, (.inr (.hash z), B) ∈ L ∧ Asks C B z
/-- The message `m` before wrap and lock, and the values of wrap and lock, from the message `out` and the hidden values `ι`. -/
def Under' (J : Job R) (S : Tab (V R)) (y : Lab R) (i : p.Party) (k : Twin R) (m out : Reply' R) (ι : Hid R) : Prop :=
  m = (out.1, fun l => if l ∈ p.signers J.crew then ι.1 l else 0, ι.2) ∧
  S (hashZ (wrapAt y i k.1)) = some (fun l => if l ∈ p.signers J.crew then out.2.1 l - ι.1 l else ι.1 l) ∧
  S (hashZ (lockAt y i k)) = some (out.2.2 - ι.2)
structure Core (jobs : Lab R → Option (Job R)) (M M' : Notes R) (S T : Tab (V R)) (L : Log R) : Prop where
  who : M.who = M'.who
  unset : ∀ z, M.set z = none
  plain : ∀ l, (∀ y, l ≠ ans y) → M.sent l = M'.sent l
  other : ∀ y i, (∀ J, jobs y = some J → ¬ Lone C J i) → M.sent (ans y) i = M'.sent (ans y) i
  cells : ∀ z, Plain z → S z = T z
  fresh : ∀ y, jobs y = none → M'.who (ans y) = ∅ ∧ S (keysZ y) = none ∧ T (keysZ y) = none ∧ T (oneZ y) = none ∧ T (twoZ y) = none ∧
    T (innZ y) = none
  begun : ∀ y J, jobs y = some J → ∃ i ξ k, Lone C J i ∧ T (keysZ y) = some ξ ∧ T (oneZ y) = some k.1 ∧ T (twoZ y) = some k.2 ∧
    S (keysZ y) = some (update ξ i k) ∧ (i ∉ M'.who (ans y) → T (innZ y) = none) ∧
    (i ∈ M'.who (ans y) → ¬ crowd C J ⊆ M'.who (ans y) → ∃ ι, T (innZ y) = some ι ∧ Under' J S y i k (M.sent (ans y) i) (M'.sent (ans y) i) ι)
  hash : ∀ z, ¬ Sealed C jobs M' T z → S (hashZ z) = T (hashZ z)
  set : ∀ z w, M'.set z = some w → Sealed C jobs M' T z ∧ S (hashZ z) = some w
  logged : ∀ z, T (hashZ z) ≠ none → Asked C L z ∨ ∃ J, jobs (labOf z) = some J ∧ ¬ Lone C J (ownerOf z)

variable {C} {jobs : Lab R → Option (Job R)} {M M' : Notes R} {S T S' T' : Tab (V R)} {L L' : Log R}
theorem keyed_congr (h₁ : ∀ y, T' (oneZ y) = T (oneZ y)) (h₂ : ∀ y, T' (twoZ y) = T (twoZ y)) (z : Hash R) : Keyed T' z ↔ Keyed T z := by
  cases z <;> simp only [Keyed, h₁, h₂]
theorem keyed_cases {y : Lab R} {k : Twin R} (h₁ : T (oneZ y) = some k.1) (h₂ : T (twoZ y) = some k.2) {z : Hash R} (e : labOf z = y)
    (h : Keyed T z) : z = wrapAt y (ownerOf z) k.1 ∨ z = lockAt y (ownerOf z) k := by
  subst e
  cases z with
  | wrap a v e j k' => exact .inl (by cases Option.some.inj (h.symm.trans h₁); rfl)
  | lock a v e j k' =>
    obtain rfl : k' = k := Prod.ext (Option.some.inj (h.1.symm.trans h₁)) (Option.some.inj (h.2.symm.trans h₂))
    exact .inr rfl
/-- Both tables grow at plain cells and at points that are not sealed. -/
theorem Core.grow (r : Core C jobs M M' S T L) (hl : L ⊆ L') (g : ∀ z, S' z = S z ∧ T' z = T z ∨ Plain z ∧ S' z = T' z ∨
    ∃ h, z = hashZ h ∧ ¬ Sealed C jobs M' T h ∧ S' z = T' z ∧ (Asked C L' h ∨ ∃ J, jobs (labOf h) = some J ∧ ¬ Lone C J (ownerOf h))) :
    Core C jobs M M' S' T' L' := by
  have fix (z) (h₁ : ¬ Plain z) (h₂ : ∀ h, z ≠ hashZ h) : S' z = S z ∧ T' z = T z := by
    rcases g z with c | c | ⟨h, c, -⟩
    exacts [c, absurd c.1 h₁, absurd c (h₂ h)]
  have ks (y) := fix (keysZ y) id (by rintro _ ⟨⟩)
  have k₁ (y) := (fix (oneZ y) id (by rintro _ ⟨⟩)).2
  have k₂ (y) := (fix (twoZ y) id (by rintro _ ⟨⟩)).2
  have ki (y) := (fix (innZ y) id (by rintro _ ⟨⟩)).2
  have sl (z) : Sealed C jobs M' T' z ↔ Sealed C jobs M' T z := by simp only [Sealed, keyed_congr k₁ k₂]
  have keep (z) (h : Sealed C jobs M' T z) : S' (hashZ z) = S (hashZ z) := by
    rcases g (hashZ z) with c | c | ⟨_, c, c', -⟩
    · exact c.1
    · exact c.1.elim
    · cases c; exact absurd h c'
  refine ⟨r.who, r.unset, r.plain, r.other, fun z h => ?_, fun y h => ?_, fun y J h => ?_, fun z h => ?_, fun z w h => ?_, fun z h => ?_⟩
  · rcases g z with c | c | ⟨_, rfl, -⟩
    exacts [c.1.trans ((r.cells z h).trans c.2.symm), c.2, h.elim]
  · simpa only [(ks _).1, (ks _).2, k₁, k₂, ki] using r.fresh y h
  · obtain ⟨i, ξ, k, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := r.begun y J h
    refine ⟨i, ξ, k, a₁, (ks _).2.trans a₂, (k₁ _).trans a₃, (k₂ _).trans a₄, (ks _).1.trans a₅, fun c => (ki _).trans (a₆ c), fun c c' => ?_⟩
    obtain ⟨ι, b₁, b₂, b₃, b₄⟩ := a₇ c c'
    exact ⟨ι, (ki _).trans b₁, b₂, (keep (wrapAt y i k.1) ⟨J, h, a₁, c, a₃⟩).trans b₃, (keep (lockAt y i k) ⟨J, h, a₁, c, a₃, a₄⟩).trans b₄⟩
  · rcases g (hashZ z) with c | c | ⟨_, -, -, c, -⟩
    exacts [c.1.trans ((r.hash z fun k => h ((sl z).2 k)).trans c.2.symm), c.1.elim, c]
  · exact ⟨(sl z).2 (r.set z w h).1, (keep z (r.set z w h).1).trans (r.set z w h).2⟩
  · rcases g (hashZ z) with c | c | ⟨_, c, -, -, c'⟩
    · exact (r.logged z (c.2 ▸ h)).imp_left fun ⟨B, a, b⟩ => ⟨B, hl a, b⟩
    · exact c.1.elim
    · cases c; exact c'
theorem Core.plainly (r : Core C jobs M M' S T L) (h₁ : ∀ z, Plain z → S' z = T' z) (h₂ : ∀ z, ¬ Plain z → S' z = S z ∧ T' z = T z) :
    Core C jobs M M' S' T' L := r.grow (List.Subset.refl _) fun z => by
  by_cases c : Plain z
  exacts [.inr (.inl ⟨c, h₁ z c⟩), .inl (h₂ z c)]
theorem Core.more (r : Core C jobs M M' S T L) (x) : Core C jobs M M' S T (x :: L) :=
  r.grow (List.subset_cons_self _ _) fun _ => .inl ⟨rfl, rfl⟩
theorem noted_same (r : Core C jobs M M' S T L) (j l m m') : (noted M j l m).who = (noted M' j l m').who := by simp only [noted, r.who]
theorem Core.note_plain (r : Core C jobs M M' S T L) {l : Label R} (hl : ∀ y, l ≠ ans y) (j m) :
    Core C jobs (noted M j l m) (noted M' j l m) S T L := by
  have e₁ (y) : (noted M' j l m).who (ans y) = M'.who (ans y) := by rw [who_noted, if_neg (hl y).symm]
  have e₂ (y) (N : Notes R) : (noted N j l m).sent (ans y) = N.sent (ans y) := sent_noted_ne _ _ _ _ (hl y).symm
  refine ⟨noted_same r .., r.unset, fun l' h => ?_, ?_, r.cells, ?_, ?_, ?_, ?_, r.logged⟩
  · by_cases c : l' = l
    · subst c; rw [sent_noted, sent_noted, r.plain _ h]
    · rw [sent_noted_ne _ _ _ _ c, sent_noted_ne _ _ _ _ c, r.plain _ h]
  · simpa only [e₂] using r.other
  · simpa only [e₁] using r.fresh
  · simpa only [e₁, e₂] using r.begun
  · simpa only [Sealed, e₁] using r.hash
  · intro z w h; simpa only [Sealed, e₁] using r.set z w h

/-- The first message under a label draws the keys. -/
theorem Core.begin (r : Core C jobs M M' S T L) {y : Lab R} (h : jobs y = none) {J : Job R} {i} (hi : Lone C J i) (ξ : p.Party → Twin R) (k : Twin R) :
    Core C (update jobs y (some J)) M M' (update S (keysZ y) (some (update ξ i k)))
      (update (update (update T (oneZ y) (some k.1)) (twoZ y) (some k.2)) (keysZ y) (some ξ)) L := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := r.fresh y h
  have off {z : Z R} (a : z ≠ oneZ y) (b : z ≠ twoZ y) (c : z ≠ keysZ y) :
      update (update (update T (oneZ y) (some k.1)) (twoZ y) (some k.2)) (keysZ y) (some ξ) z = T z := by
    rw [update_of_ne c, update_of_ne b, update_of_ne a]
  have ks {y'} (c : y' ≠ y) : keysZ y' ≠ keysZ y := fun e => c (by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases e; rfl)
  have k₁ {y'} (c : y' ≠ y) := off (z := oneZ y') (fun e => c (by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases e; rfl)) (by rintro ⟨⟩) (by rintro ⟨⟩)
  have k₂ {y'} (c : y' ≠ y) := off (z := twoZ y') (by rintro ⟨⟩) (fun e => c (by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases e; rfl)) (by rintro ⟨⟩)
  have kk {y'} (c : y' ≠ y) := off (z := keysZ y') (by rintro ⟨⟩) (by rintro ⟨⟩) (ks c)
  have ki (y') := off (z := innZ y') (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
  have kh (z) := off (z := hashZ z) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
  have sh (z) : update S (keysZ y) (some (update ξ i k)) (hashZ z) = S (hashZ z) := update_of_ne (by rintro ⟨⟩) ..
  have sl (z) : Sealed C (update jobs y (some J)) M' (update (update (update T (oneZ y) (some k.1)) (twoZ y) (some k.2)) (keysZ y) (some ξ)) z ↔
      Sealed C jobs M' T z := by
    by_cases c : labOf z = y
    · simp [Sealed, c, f₁, h]
    · have : Keyed (update (update (update T (oneZ y) (some k.1)) (twoZ y) (some k.2)) (keysZ y) (some ξ)) z ↔ Keyed T z := by
        cases z with
        | wrap a v e _ _ => rw [Keyed, Keyed, k₁ (y' := (a, v, e)) c]
        | lock a v e _ _ => rw [Keyed, Keyed, k₁ (y' := (a, v, e)) c, k₂ (y' := (a, v, e)) c]
      simp only [Sealed, update_of_ne c, this]
  refine ⟨r.who, r.unset, r.plain, fun y' l hl => r.other y' l fun J' e => hl J' ?_, fun z hz => ?_, fun y' h' => ?_, fun y' J' h' => ?_,
    fun z hz => ?_, fun z w hz => ?_, fun z hz => ?_⟩
  · rwa [update_of_ne (by rintro rfl; rw [h] at e; cases e)]
  · rw [update_of_ne (by rintro rfl; exact hz), off (by rintro rfl; exact hz) (by rintro rfl; exact hz) (by rintro rfl; exact hz), r.cells z hz]
  · have c : y' ≠ y := by rintro rfl; simp at h'
    rw [update_of_ne c] at h'
    rw [kk c, k₁ c, k₂ c, ki, update_of_ne (ks c)]; exact r.fresh y' h'
  · by_cases c : y' = y
    · subst c
      rw [update_self] at h'; cases h'
      refine ⟨i, ξ, k, hi, update_self .., ?_, ?_, update_self .., fun _ => (ki _).trans f₆, fun c => by simp [f₁] at c⟩
      · rw [update_of_ne (by rintro ⟨⟩), update_of_ne (by rintro ⟨⟩), update_self]
      · rw [update_of_ne (by rintro ⟨⟩), update_self]
    · rw [update_of_ne c] at h'
      rw [kk c, k₁ c, k₂ c, ki, update_of_ne (ks c)]
      simpa only [Under', sh] using r.begun y' J' h'
  · rw [sh, kh, r.hash z fun c => hz ((sl z).2 c)]
  · rw [sh, sl]; exact r.set z w hz
  · refine (r.logged z (kh z ▸ hz)).imp_right fun ⟨J', a, b⟩ => ⟨J', ?_, b⟩
    rwa [update_of_ne (by rintro e; rw [e, h] at a; cases a)]

section Note
variable {y : Lab R} {J : Job R} {j : p.Party}
theorem who_ans (N : Notes R) (y y' : Lab R) (j m) : (noted N j (ans y) m).who (ans y') = if y' = y then insert j (N.who (ans y)) else N.who (ans y') := by
  rw [who_noted]; exact if_congr ⟨ans_inj, congrArg _⟩ rfl rfl
theorem sent_ans (N : Notes R) (y y' : Lab R) (j i) (m : Reply' R) : (noted N j (ans y) m).sent (ans y') i =
    if y' = y ∧ i = j then m else N.sent (ans y') i := by
  by_cases c : y' = y
  · subst c; rw [sent_noted]; by_cases d : i = j <;> simp [d, update_of_ne]
  · rw [if_neg (c ·.1), sent_noted_ne _ _ _ _ fun e => c (ans_inj e)]
theorem who_grows (N : Notes R) (y y' : Lab R) (j m) : N.who (ans y') ⊆ (noted N j (ans y) m).who (ans y') := by
  rw [who_ans]; split_ifs with c
  exacts [c ▸ subset_insert _ _, subset_rfl]
/-- A message of another signer. -/
theorem Core.note_other (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : ¬ Lone C J j) (m : Reply' R) :
    Core C jobs (noted M j (ans y) m) (noted M' j (ans y) m) S T L := by
  have ne {y' J' i} (e : jobs y' = some J') (l : Lone C J' i) : ¬ (y' = y ∧ i = j) := by
    rintro ⟨rfl, rfl⟩; rw [h] at e; cases e; exact hj l
  have lw {y' J' i} (e : jobs y' = some J') (l : Lone C J' i) : i ∈ (noted M' j (ans y) m).who (ans y') ↔ i ∈ M'.who (ans y') := by
    rw [who_ans]; split_ifs with c
    · subst c; exact mem_insert.trans (or_iff_right fun k => ne e l ⟨rfl, k⟩)
    · rfl
  have sl (z) : Sealed C jobs (noted M' j (ans y) m) T z ↔ Sealed C jobs M' T z :=
    exists_congr fun J' => and_congr_right fun e => and_congr_right fun l => and_congr_left' (lw e l)
  refine ⟨noted_same r .., r.unset, fun l h' => ?_, fun y' i hi => ?_, r.cells, fun y' h' => ?_, fun y' J' h' => ?_,
    fun z hz => r.hash z fun c => hz ((sl z).2 c), fun z w hz => ⟨(sl z).2 (r.set z w hz).1, (r.set z w hz).2⟩, r.logged⟩
  · rw [sent_noted_ne _ _ _ _ (h' y), sent_noted_ne _ _ _ _ (h' y), r.plain l h']
  · rw [sent_ans, sent_ans, r.other y' i hi]
  · rw [who_ans, if_neg (by rintro rfl; rw [h] at h'; cases h')]; exact r.fresh y' h'
  · obtain ⟨i, ξ, k, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := r.begun y' J' h'
    refine ⟨i, ξ, k, a₁, a₂, a₃, a₄, a₅, fun c => a₆ fun d => c ((lw h' a₁).2 d), fun c c' => ?_⟩
    rw [sent_ans, sent_ans, if_neg (ne h' a₁), if_neg (ne h' a₁)]
    exact a₇ ((lw h' a₁).1 c) fun d => c' (d.trans (who_grows ..))
/-- The message of the signer apart. -/
theorem Core.note_lone (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : Lone C J j) (hw : j ∉ M'.who (ans y)) {k : Twin R}
    (k₁ : T (oneZ y) = some k.1) (k₂ : T (twoZ y) = some k.2) (m out : Reply' R) (w lk) (hT : ∀ z, z ≠ innZ y → T' z = T z)
    (hi : ¬ crowd C J ⊆ insert j (M'.who (ans y)) → ∃ ι, T' (innZ y) = some ι ∧
      Under' J (update (update S (hashZ (wrapAt y j k.1)) (some w)) (hashZ (lockAt y j k)) (some lk)) y j k m out ι) :
    Core C jobs (noted M j (ans y) m) (noted M' j (ans y) out)
      (update (update S (hashZ (wrapAt y j k.1)) (some w)) (hashZ (lockAt y j k)) (some lk)) T' L := by
  have off {z : Z R} (a : z ≠ hashZ (wrapAt y j k.1)) (b : z ≠ hashZ (lockAt y j k)) :
      update (update S (hashZ (wrapAt y j k.1)) (some w)) (hashZ (lockAt y j k)) (some lk) z = S z := by rw [update_of_ne b, update_of_ne a]
  have t₁ (y') := hT (oneZ y') (by rintro ⟨⟩)
  have t₂ (y') := hT (twoZ y') (by rintro ⟨⟩)
  have tk (y') := hT (keysZ y') (by rintro ⟨⟩)
  have th (z) := hT (hashZ z) (by rintro ⟨⟩)
  have ti {y'} (c : y' ≠ y) := hT (innZ y') fun e => c (by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases e; rfl)
  have sk (y') := off (z := keysZ y') (by rintro ⟨⟩) (by rintro ⟨⟩)
  have old (z) (s : Sealed C jobs M' T z) : update (update S (hashZ (wrapAt y j k.1)) (some w)) (hashZ (lockAt y j k)) (some lk) (hashZ z) =
      S (hashZ z) := by
    obtain ⟨J', -, -, c, -⟩ := s
    refine off ?_ ?_ <;> rintro ⟨⟩ <;> exact hw c
  have up (z) (s : Sealed C jobs M' T z) : Sealed C jobs (noted M' j (ans y) out) T' z := by
    obtain ⟨J', a, b, c, d⟩ := s
    exact ⟨J', a, b, who_grows _ _ _ _ _ c, (keyed_congr t₁ t₂ z).2 d⟩
  have mine : j ∈ (noted M' j (ans y) out).who (ans y) := by rw [who_ans, if_pos rfl]; exact mem_insert_self _ _
  refine ⟨noted_same r .., r.unset, fun l h' => ?_, fun y' i hl => ?_, fun z hz => ?_, fun y' h' => ?_, fun y' J' h' => ?_,
    fun z hz => ?_, fun z w hz => ⟨up z (r.set z w hz).1, (old z (r.set z w hz).1).trans (r.set z w hz).2⟩, fun z hz => r.logged z (th z ▸ hz)⟩
  · rw [sent_noted_ne _ _ _ _ (h' y), sent_noted_ne _ _ _ _ (h' y), r.plain l h']
  · have : ¬ (y' = y ∧ i = j) := by rintro ⟨rfl, rfl⟩; exact hl J h hj
    rw [sent_ans, sent_ans, if_neg this, if_neg this, r.other y' i hl]
  · rw [off (by rintro rfl; exact hz) (by rintro rfl; exact hz), hT z (by rintro rfl; exact hz), r.cells z hz]
  · have c : y' ≠ y := by rintro rfl; rw [h] at h'; cases h'
    simpa only [who_ans, if_neg c, sk, tk, t₁, t₂, ti c] using r.fresh y' h'
  · obtain ⟨i, ξ, k', a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := r.begun y' J' h'
    refine ⟨i, ξ, k', a₁, (tk _).trans a₂, (t₁ _).trans a₃, (t₂ _).trans a₄, (sk _).trans a₅, ?_⟩
    by_cases c : y' = y
    · subst c
      rw [h] at h'; cases h'
      obtain rfl := a₁.unique hj
      obtain rfl : k' = k := Prod.ext (Option.some.inj (a₃.symm.trans k₁)) (Option.some.inj (a₄.symm.trans k₂))
      simp only [who_ans, sent_ans, and_self, if_true]
      exact ⟨fun c => absurd (mem_insert_self _ _) c, fun _ => hi⟩
    · simp only [who_ans, sent_ans, c, false_and, if_false, ti c]
      refine ⟨a₆, fun d d' => ?_⟩
      obtain ⟨ι, b₁, b₂, b₃, b₄⟩ := a₇ d d'
      exact ⟨ι, b₁, b₂, (old (wrapAt y' i k'.1) ⟨J', h', a₁, d, a₃⟩).trans b₃, (old (lockAt y' i k') ⟨J', h', a₁, d, a₃, a₄⟩).trans b₄⟩
  · rw [off, th, r.hash z fun c => hz (up z c)]
    · rintro ⟨⟩; exact hz ⟨J, h, hj, mine, (t₁ _).trans k₁⟩
    · rintro ⟨⟩; exact hz ⟨J, h, hj, mine, (t₁ _).trans k₁, (t₂ _).trans k₂⟩
/-- Values are set where the first table holds them. -/
theorem Core.setting (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : Lone C J j) (hw : j ∈ M'.who (ans y)) {k₁ w lock}
    (h₁ : T (oneZ y) = some k₁) (h₂ : S (hashZ (wrapAt y j k₁)) = some w)
    (h₃ : ∀ x, lock = some x → T (twoZ y) = some x.1 ∧ S (hashZ (lockAt y j (k₁, x.1))) = some x.2) :
    Core C jobs M (setAt M' y.1 y.2.1 y.2.2 j k₁ w lock) S T L :=
  ⟨r.who, r.unset, r.plain, r.other, r.cells, r.fresh, r.begun, r.hash, setAt_all (P := fun z w => Sealed C jobs M' T z ∧ S (hashZ z) = some w) r.set
    ⟨⟨J, h, hj, hw, h₁⟩, h₂⟩ fun x e => ⟨⟨J, h, hj, hw, h₁, (h₃ x e).1⟩, (h₃ x e).2⟩, r.logged⟩
end Note

end MoulinCores.Wire.First.Mid.Locks
