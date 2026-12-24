import GyreHelped.Proof.Blame.LazyProb
/-! # Public blame: the chance of a false value passing a hidden key

Under the kernel each hidden checker's key is fresh, so a false value passes its test with chance `q^-r`, and the test then
decides the key. The potential `ind Bad + q^-r · (hidden checkers)` therefore rises in the mean only when a batch adds
checkers, which bounds the chance that a signer takes a false sum and that an honest coordinator takes a false message. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Defs
variable (Γ : Setting N)

/-- Some signer took a sum that is not the true one. -/
def BadS (st : State N r) : Prop := ∃ b a B t i row M, find st b a = some (B, t) ∧ t.took i row = some M ∧
  M ≠ sumTrue B t row (t.chalOf Γ i)
/-- Some honest coordinator took a message that is not the true one. -/
def BadCo (st : State N r) : Prop := ∃ b a B t j row m, find st b a = some (B, t) ∧ B.honest = true ∧
  t.got j row = some m ∧ ¬ TrueM B t j row (t.chal0 Γ B.S) m

/-- The number of hidden signers, over all batches. -/
def cntS (st : State N r) : ℕ := (st.map fun B => (univ.filter fun i => HidS Γ B i).card).sum
/-- The number of batches whose coordinator is hidden. -/
def cntC (st : State N r) : ℕ := (st.map fun B => if HidC Γ B then 1 else 0).sum

/-- The potential for the signers' sums. -/
def PsiS (δ : ℝ≥0∞) (st : State N r) : ℝ≥0∞ := ind (BadS Γ st) + δ * cntS Γ st
/-- The potential for the coordinators' messages. -/
def PsiC (δ : ℝ≥0∞) (st : State N r) : ℝ≥0∞ := ind (BadCo Γ st) + δ * cntC Γ st
end Defs

section Refill
variable {Γ : Setting N}

theorem badS_fill (st : State N r) (K : ℕ → BKeys N r) : BadS Γ (fill Γ st K) ↔ BadS Γ st := by
  unfold BadS
  constructor
  · rintro ⟨b, a, B, t, i, row, M, hf, ht, hM⟩
    rw [fill_find] at hf
    obtain ⟨⟨B₀, t₀⟩, hf₀, e⟩ := Option.map_eq_some_iff.1 hf
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨b, a, B₀, t₀, i, row, M, hf₀, ht, by rwa [sumTrue_fill, chalOf_fill] at hM⟩
  · rintro ⟨b, a, B, t, i, row, M, hf, ht, hM⟩
    exact ⟨b, a, fillB Γ B (K b), fillA Γ B (K b) t, i, row, M, by rw [fill_find, hf]; rfl, ht,
      by rwa [sumTrue_fill, chalOf_fill]⟩

theorem badCo_fill (st : State N r) (K : ℕ → BKeys N r) : BadCo Γ (fill Γ st K) ↔ BadCo Γ st := by
  unfold BadCo TrueM
  constructor
  · rintro ⟨b, a, B, t, j, row, m, hf, hh, ht, hM⟩
    rw [fill_find] at hf
    obtain ⟨⟨B₀, t₀⟩, hf₀, e⟩ := Option.map_eq_some_iff.1 hf
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨b, a, B₀, t₀, j, row, m, hf₀, hh, ht, by simpa [message_fill, chal0_fill] using hM⟩
  · rintro ⟨b, a, B, t, j, row, m, hf, hh, ht, hM⟩
    exact ⟨b, a, fillB Γ B (K b), fillA Γ B (K b) t, j, row, m, by rw [fill_find, hf]; rfl, hh, ht,
      by simpa [message_fill, chal0_fill] using hM⟩

theorem fill_getElem (st : State N r) (K : ℕ → BKeys N r) (n : ℕ) (h : n < (fill Γ st K).length) :
    (fill Γ st K)[n] = fillB Γ (st[n]'(by rwa [fill_length] at h)) (K n) := by
  simp [fill, List.getElem_mapIdx]

theorem cntS_fill (st : State N r) (K : ℕ → BKeys N r) : cntS Γ (fill Γ st K) = cntS Γ st := by
  have : (fill Γ st K).map (fun B => (univ.filter fun i => HidS Γ B i).card) =
      st.map (fun B => (univ.filter fun i => HidS Γ B i).card) := by
    refine List.ext_getElem (by simp [fill_length]) fun n h1 h2 => ?_
    simp only [List.getElem_map, fill_getElem, hidS_fill]
  unfold cntS; rw [this]

theorem cntC_fill (st : State N r) (K : ℕ → BKeys N r) : cntC Γ (fill Γ st K) = cntC Γ st := by
  have : (fill Γ st K).map (fun B => if HidC Γ B then 1 else 0) = st.map (fun B => if HidC Γ B then 1 else 0) := by
    refine List.ext_getElem (by simp [fill_length]) fun n h1 h2 => ?_
    simp only [List.getElem_map, fill_getElem, hidC_fill]
  unfold cntC; rw [this]

theorem psiS_fill (δ : ℝ≥0∞) (st : State N r) (K : ℕ → BKeys N r) : PsiS Γ δ (fill Γ st K) = PsiS Γ δ st := by
  unfold PsiS; rw [cntS_fill, ind_congr (badS_fill st K)]
theorem psiC_fill (δ : ℝ≥0∞) (st : State N r) (K : ℕ → BKeys N r) : PsiC Γ δ (fill Γ st K) = PsiC Γ δ st := by
  unfold PsiC; rw [cntC_fill, ind_congr (badCo_fill st K)]
end Refill


section Batches
variable (Γ : Setting N)

/-- Some signer of the batch took a sum that is not the true one. -/
def BadB (B : Batch N r) : Prop := ∃ (a : ℕ) (t : Attempt N r) (i : Fin N) (row : Row) (M : Vec 6 Fq), B.attempts[a]? = some t ∧ t.took i row = some M ∧
  M ≠ sumTrue B t row (t.chalOf Γ i)
/-- The batch's coordinator is honest and took a message that is not the true one. -/
def BadCoB (B : Batch N r) : Prop := B.honest = true ∧ ∃ (a : ℕ) (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r), B.attempts[a]? = some t ∧
  t.got j row = some m ∧
  ¬ TrueM B t j row (t.chal0 Γ B.S) m

theorem badS_iff (st : State N r) : BadS Γ st ↔ ∃ (b : ℕ) (B : Batch N r), st[b]? = some B ∧ BadB Γ B := by
  unfold BadS BadB find
  constructor
  · rintro ⟨b, a, B, t, i, row, M, hf, ht, hM⟩
    obtain ⟨B', hB', hf'⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨t', ht', e⟩ := Option.map_eq_some_iff.1 hf'
    cases e
    exact ⟨b, B, hB', a, t, i, row, M, ht', ht, hM⟩
  · rintro ⟨b, B, hB, a, t, i, row, M, ht', ht, hM⟩
    exact ⟨b, a, B, t, i, row, M, by rw [hB]; simp [ht'], ht, hM⟩

theorem badCo_iff (st : State N r) : BadCo Γ st ↔ ∃ (b : ℕ) (B : Batch N r), st[b]? = some B ∧ BadCoB Γ B := by
  unfold BadCo BadCoB find
  constructor
  · rintro ⟨b, a, B, t, j, row, m, hf, hh, ht, hM⟩
    obtain ⟨B', hB', hf'⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨t', ht', e⟩ := Option.map_eq_some_iff.1 hf'
    cases e
    exact ⟨b, B, hB', hh, a, t, j, row, m, ht', ht, hM⟩
  · rintro ⟨b, B, hB, hh, a, t, j, row, m, ht', ht, hM⟩
    exact ⟨b, a, B, t, j, row, m, by rw [hB]; simp [ht'], hh, ht, hM⟩

theorem sum_map_set {α : Type} (f : α → ℕ) (l : List α) (b : ℕ) (x y : α) (hb : l[b]? = some x) :
    ((l.set b y).map f).sum + f x = (l.map f).sum + f y := by
  induction l generalizing b with
  | nil => simp at hb
  | cons a l ih =>
    cases b with
    | zero => simp at hb; subst hb; simp [List.set]; omega
    | succ b => simp only [List.set, List.map_cons, List.sum_cons]; simp at hb; have := ih b hb; omega

theorem badS_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) :
    BadS Γ (st.set b B') → BadS Γ st ∨ BadB Γ B' := by
  rw [badS_iff, badS_iff]
  rintro ⟨b', B'', h, hB⟩
  rw [List.getElem?_set] at h
  split_ifs at h with e
  · subst e; cases h; exact Or.inr hB
  · exact Or.inl ⟨b', B'', h, hB⟩

theorem badS_of_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) :
    BadS Γ st → BadS Γ (st.set b B') ∨ BadB Γ B := by
  rw [badS_iff, badS_iff]
  rintro ⟨b', B'', h, hB⟩
  by_cases e : b' = b
  · subst e; rw [hb] at h; cases h; exact Or.inr hB
  · exact Or.inl ⟨b', B'', by rw [List.getElem?_set_ne (Ne.symm e)]; exact h, hB⟩

theorem badCo_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) :
    BadCo Γ (st.set b B') → BadCo Γ st ∨ BadCoB Γ B' := by
  rw [badCo_iff, badCo_iff]
  rintro ⟨b', B'', h, hB⟩
  rw [List.getElem?_set] at h
  split_ifs at h with e
  · subst e; cases h; exact Or.inr hB
  · exact Or.inl ⟨b', B'', h, hB⟩

theorem cntS_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) :
    cntS Γ (st.set b B') + (univ.filter fun i => HidS Γ B i).card =
      cntS Γ st + (univ.filter fun i => HidS Γ B' i).card := by
  unfold cntS; exact sum_map_set _ st b B B' hb

theorem cntC_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) :
    cntC Γ (st.set b B') + (if HidC Γ B then 1 else 0) = cntC Γ st + (if HidC Γ B' then 1 else 0) := by
  unfold cntC; exact sum_map_set (fun B => if HidC Γ B then 1 else 0) st b B B' hb

/-- **A batch updated in place** without new bad takes and without newly hidden checkers keeps the potential. -/
theorem psiS_set_le (δ : ℝ≥0∞) (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B)
    (hbad : BadB Γ B' → BadB Γ B) (hh : ∀ i, HidS Γ B' i → HidS Γ B i) :
    PsiS Γ δ (st.set b B') ≤ PsiS Γ δ st := by
  unfold PsiS
  have hc := cntS_set Γ st b B B' hb
  have hle : (univ.filter fun i => HidS Γ B' i).card ≤ (univ.filter fun i => HidS Γ B i).card :=
    card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hh i hi
  have hcnt : cntS Γ (st.set b B') ≤ cntS Γ st := by omega
  gcongr
  · unfold ind; split_ifs with h1 h2 <;> try simp
    rcases badS_set Γ st b B B' hb h1 with h | h
    · exact absurd h h2
    · exact absurd (badS_iff Γ st |>.2 ⟨b, B, hb, hbad h⟩) h2

theorem psiC_set_le (δ : ℝ≥0∞) (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B)
    (hbad : BadCoB Γ B' → BadCoB Γ B) (hh : HidC Γ B' → HidC Γ B) :
    PsiC Γ δ (st.set b B') ≤ PsiC Γ δ st := by
  unfold PsiC
  have hc := cntC_set Γ st b B B' hb
  have hcnt : cntC Γ (st.set b B') ≤ cntC Γ st := by
    by_cases h' : HidC Γ B'
    · have := hh h'; simp only [if_pos h', if_pos this] at hc; omega
    · simp only [if_neg h'] at hc; split_ifs at hc <;> omega
  gcongr
  · unfold ind; split_ifs with h1 h2 <;> try simp
    rcases badCo_set Γ st b B B' hb h1 with h | h
    · exact absurd h h2
    · exact absurd (badCo_iff Γ st |>.2 ⟨b, B, hb, hbad h⟩) h2
end Batches

section Frames
variable {Γ : Setting N}

theorem badB_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t)
    (hpub : t'.pub = t.pub) (hsg : t'.sg = t.sg)
    (hsame : ∀ i row M, t'.took i row = some M → t.took i row = some M ∧ t'.chalOf Γ i = t.chalOf Γ i) :
    BadB Γ (B.put a t') → BadB Γ B := by
  rintro ⟨a', u, i, row, M, hu, hM, hne⟩
  rw [put_get ha] at hu
  split_ifs at hu with e
  · subst e; cases hu
    obtain ⟨h1, h2⟩ := hsame i row M hM
    refine ⟨a, t, i, row, M, ha, h1, fun h => hne ?_⟩
    rw [h2, h, sumTrue_att (B := B) (t := t) (B' := B.put a t') rfl rfl rfl hpub hsg]
  · exact ⟨a', u, i, row, M, hu, hM, hne⟩

theorem badCoB_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t)
    (hsg : t'.sg = t.sg)
    (hsame : ∀ j row m, t'.got j row = some m → t.got j row = some m ∧ t'.chal0 Γ B.S = t.chal0 Γ B.S) :
    BadCoB Γ (B.put a t') → BadCoB Γ B := by
  rintro ⟨hh, a', u, j, row, m, hu, hm, hne⟩
  refine ⟨hh, ?_⟩
  rw [put_get ha] at hu
  split_ifs at hu with e
  · subst e; cases hu
    obtain ⟨h1, h2⟩ := hsame j row m hm
    refine ⟨a, t, j, row, m, ha, h1, fun h => hne ?_⟩
    have hmsg : ∀ c, message (B.put a t') t' j row c = message B t j row c := fun c => by
      simp only [message, Batch.put, hsg]
    unfold TrueM at h ⊢
    simp only [show (B.put a t').S = B.S from rfl, h2, hmsg]; exact h
  · exact ⟨a', u, j, row, m, hu, hm, hne⟩

theorem badB_append {B : Batch N r} {t : Attempt N r} (ht : ∀ i row, t.took i row = none) :
    BadB Γ { B with attempts := B.attempts ++ [t] } → BadB Γ B := by
  rintro ⟨a, u, i, row, M, hu, hM, hne⟩
  simp only [List.getElem?_append] at hu
  split at hu
  · exact ⟨a, u, i, row, M, hu, hM, hne⟩
  · rw [List.getElem?_singleton] at hu
    split at hu
    · cases hu; simp [ht] at hM
    · simp at hu

theorem badCoB_append {B : Batch N r} {t : Attempt N r} (ht : ∀ j row, t.got j row = none) :
    BadCoB Γ { B with attempts := B.attempts ++ [t] } → BadCoB Γ B := by
  rintro ⟨hh, a, u, j, row, m, hu, hm, hne⟩
  refine ⟨hh, ?_⟩
  simp only [List.getElem?_append] at hu
  split at hu
  · exact ⟨a, u, j, row, m, hu, hm, hne⟩
  · rw [List.getElem?_singleton] at hu
    split at hu
    · cases hu; simp [ht] at hm
    · simp at hu
end Frames

section NeutralPsi
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (E : Engine Q R N r σ) (δ : ℝ≥0∞)

/-- Both potentials stay or fall. -/
def PsiLe (st st' : State N r) : Prop := PsiS Γ δ st' ≤ PsiS Γ δ st ∧ PsiC Γ δ st' ≤ PsiC Γ δ st

theorem psiLe_set (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B)
    (h1 : BadB Γ B' → BadB Γ B) (h2 : ∀ i, HidS Γ B' i → HidS Γ B i) (h3 : BadCoB Γ B' → BadCoB Γ B)
    (h4 : HidC Γ B' → HidC Γ B) : PsiLe Γ δ st (st.set b B') :=
  ⟨psiS_set_le Γ δ st b B B' hb h1 h2, psiC_set_le Γ δ st b B B' hb h3 h4⟩

theorem psiLe_refl (st : State N r) : PsiLe Γ δ st st := ⟨le_rfl, le_rfl⟩

theorem psi_request (s : State N r) (e : σ) (b : ℕ) (β : Binding) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ E (.inr (.request b β)) (s, e)) := by
  simp only [parties]
  split
  · rename_i B hb
    split
    · exact psiLe_set Γ δ s b B _ hb id (fun _ h => h) id id
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_bind (s : State N r) (e : σ) (b : ℕ) (j : Fin N) (β : Binding) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ E (.inr (.bind b j β)) (s, e)) := by
  simp only [parties]
  split
  · rename_i B hb
    split
    · exact psiLe_set Γ δ s b B _ hb id (fun _ h => h) id id
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_start (hT : Γ.C.card < Γ.T) (s : State N r) (hR : Real Γ sh s) (e : σ) (b a : ℕ) (β : Binding) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ E (.inr (.start b a β)) (s, e)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    split
    · rename_i hc
      have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
      have hng : ∀ j row, t.got j row = none := fun j row =>
        no_got hA hc.1 ((hR b B hb).nonempty hT) hc.2.2.1 j row
      obtain ⟨hs, hcC⟩ := hid_put (Γ := Γ) (t' := { t with started := some β }) ha rfl rfl (fun _ => rfl) rfl rfl
        (fun i h => absurd rfl h) (fun _ => hng)
      exact psiLe_set Γ δ s b B _ hb (badB_put ha rfl rfl fun i row M h => ⟨h, rfl⟩) (fun i h => (hs i).1 h)
        (badCoB_put ha rfl fun j row m h => by simp [hng] at h) hcC.1
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_first (s : State N r) (hR : Real Γ sh s) (e : σ) (b a : ℕ) (j : Fin N) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ E (.inr (.first b a j)) (s, e)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    split
    · rename_i β hβ
      split
      · rename_i hc
        have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
        have hnt : ∀ row, t.took j row = none := fun row => by
          cases e' : t.took j row with
          | none => rfl
          | some _ => have := hA.tookUnder j row (by simp [e']); simp [hc.2.2.1] at this
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun me _ => ?_
        obtain ⟨m, e₁⟩ := me
        set t' : Attempt N r := { t.send j .digits m with under := update t.under j (some β) }
        have hu : ∀ i, t'.under i ≠ t.under i → ∀ row, t.took i row = none := fun i hi => by
          by_cases e₂ : i = j
          · subst e₂; exact hnt
          · simp [t', update_of_ne e₂] at hi
        obtain ⟨hs, hcC⟩ := hid_put (Γ := Γ) (t' := t') ha rfl rfl (fun _ => rfl) rfl rfl hu (fun h => absurd rfl h)
        refine psiLe_set Γ δ s b B _ hb (badB_put (t' := t') ha rfl rfl fun i row M h => ⟨h, ?_⟩) (fun i h => (hs i).1 h)
          (badCoB_put (t' := t') ha rfl fun j' row m' h => ⟨h, rfl⟩) hcC.1
        by_cases e₂ : i = j
        · subst e₂; simp [t', Attempt.send, hnt] at h
        · simp only [Attempt.chalOf, t', update_of_ne e₂]; rfl
      · exact psiLe_refl Γ δ s
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s

theorem psi_prepare (s : State N r) (e : σ) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) :
    Leaves (fun v => PsiLe Γ δ s v.2.1) (parties up Γ E (.inr (.prepare b d sg co)) (s, e)) := by
  simp only [parties]
  split
  · rename_i B hb
    split
    · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun pe _ => ?_
      obtain ⟨pub, e'⟩ := pe
      exact psiLe_set Γ δ s b B _ hb (badB_append fun _ _ => rfl) (fun i h => (hidS_append (fun _ _ => rfl) i).1 h)
        (badCoB_append fun _ _ => rfl) (fun h => (hidC_append fun _ _ => rfl).1 h)
    · exact psiLe_refl Γ δ s
  · exact psiLe_refl Γ δ s
end NeutralPsi

section BatchPsi
variable (Γ : Setting N) {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (E : Engine Q R N r σ) (δ : ℝ≥0∞)

theorem psi_batch (s : State N r) (e : σ) (S : Finset (Fin N)) (honest : Bool) (sg : Fin N → SignerBatch N r)
    (co : CoordBatch N r) :
    Leaves (fun v => PsiS Γ δ v.2.1 ≤ PsiS Γ δ s + Γ.T * δ ∧ PsiC Γ δ v.2.1 ≤ PsiC Γ δ s + δ)
      (parties up Γ E (.inr (.batch S honest sg co)) (s, e)) := by
  simp only [parties]
  split
  · exact ⟨le_self_add, le_self_add⟩
  · rename_i hS
    refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
    refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
    refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun pub _ => ?_
    set Bn : Batch N r := ⟨S, honest, fun j => if j ∈ Γ.C then sg j else sg₀ j, if honest then co₀ else co, pub, [], [],
      fun _ => [], 0, fun _ => none⟩
    have hBS : ¬ BadB Γ Bn := by rintro ⟨a, t, i, row, M, h, -⟩; simp [Bn] at h
    have hBC : ¬ BadCoB Γ Bn := by rintro ⟨-, a, t, j, row, m, h, -⟩; simp [Bn] at h
    have hS' : ∀ i, HidS Γ Bn i → i ∈ S := fun i h => (mem_sdiff.1 h.1).1
    have hT : S.card = Γ.T := not_not.1 hS
    show PsiS Γ δ (s ++ [Bn]) ≤ PsiS Γ δ s + Γ.T * δ ∧ PsiC Γ δ (s ++ [Bn]) ≤ PsiC Γ δ s + δ
    have hbS : BadS Γ (s ++ [Bn]) ↔ BadS Γ s := by
      rw [badS_iff, badS_iff]
      constructor
      · rintro ⟨b, B, h, hB⟩
        rw [List.getElem?_append] at h
        split at h
        · exact ⟨b, B, h, hB⟩
        · rw [List.getElem?_singleton] at h; split at h
          · cases h; exact absurd hB hBS
          · simp at h
      · rintro ⟨b, B, h, hB⟩
        exact ⟨b, B, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, hB⟩
    have hbC : BadCo Γ (s ++ [Bn]) ↔ BadCo Γ s := by
      rw [badCo_iff, badCo_iff]
      constructor
      · rintro ⟨b, B, h, hB⟩
        rw [List.getElem?_append] at h
        split at h
        · exact ⟨b, B, h, hB⟩
        · rw [List.getElem?_singleton] at h; split at h
          · cases h; exact absurd hB hBC
          · simp at h
      · rintro ⟨b, B, h, hB⟩
        exact ⟨b, B, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, hB⟩
    have hcS : cntS Γ (s ++ [Bn]) ≤ cntS Γ s + Γ.T := by
      unfold cntS
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hT]
      have : (univ.filter fun i => HidS Γ Bn i).card ≤ S.card :=
        card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi; exact hS' i hi
      omega
    have hcC : cntC Γ (s ++ [Bn]) ≤ cntC Γ s + 1 := by
      unfold cntC
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      split <;> omega
    constructor
    · unfold PsiS
      rw [ind_congr hbS, add_assoc]
      gcongr
      calc δ * (cntS Γ (s ++ [Bn]) : ℝ≥0∞) ≤ δ * ((cntS Γ s + Γ.T : ℕ) : ℝ≥0∞) := by gcongr
        _ = δ * cntS Γ s + Γ.T * δ := by push_cast; ring
    · unfold PsiC
      rw [ind_congr hbC, add_assoc]
      gcongr
      calc δ * (cntC Γ (s ++ [Bn]) : ℝ≥0∞) ≤ δ * ((cntC Γ s + 1 : ℕ) : ℝ≥0∞) := by gcongr
        _ = δ * cntC Γ s + δ := by push_cast; ring
end BatchPsi

section SlotCount
variable {Γ : Setting N}

theorem card_hid_drop {B B' : Batch N r} {i : Fin N} (h : HidS Γ B i) (h' : ¬ HidS Γ B' i)
    (hot : ∀ j, j ≠ i → (HidS Γ B' j ↔ HidS Γ B j)) :
    (univ.filter fun j => HidS Γ B' j).card + 1 = (univ.filter fun j => HidS Γ B j).card := by
  have e : (univ.filter fun j => HidS Γ B' j) = (univ.filter fun j => HidS Γ B j).erase i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases e : j = i
    · subst e; simp [h']
    · simp [e, hot j e]
  rw [e, card_erase_of_mem (by simp [h])]
  have : 0 < (univ.filter fun j => HidS Γ B j).card := card_pos.2 ⟨i, by simp [h]⟩
  omega

theorem card_hid_le {B B' : Batch N r} (h : ∀ j, HidS Γ B' j → HidS Γ B j) :
    (univ.filter fun j => HidS Γ B' j).card ≤ (univ.filter fun j => HidS Γ B j).card :=
  card_le_card fun j hj => by simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact h j hj

/-- A signer of `S \ C` that has not opened and is not hidden took a false sum. -/
theorem badB_of_not_hid {B : Batch N r} {i : Fin N} (hi : i ∈ B.S \ Γ.C) (hc : B.cert (some i) = none)
    (h : ¬ HidS Γ B i) : BadB Γ B := by
  unfold HidS at h
  push_neg at h
  obtain ⟨a, t, ha, row, M, hM, hne⟩ := h hi hc
  exact ⟨a, t, i, row, M, ha, hM, hne⟩

/-- **The signers' potential after a batch is updated in place**, with one signer decided. -/
theorem psiS_set_dec (δ : ℝ≥0∞) (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) {i : Fin N}
    (h : HidS Γ B i) (h' : ¬ HidS Γ B' i) (hot : ∀ j, j ≠ i → (HidS Γ B' j ↔ HidS Γ B j)) {P : Prop}
    (hbad : BadB Γ B' → BadB Γ B ∨ P) :
    PsiS Γ δ (st.set b B') + δ ≤ PsiS Γ δ st + ind P := by
  unfold PsiS
  have hc := cntS_set Γ st b B B' hb
  have hd := card_hid_drop h h' hot
  have hcnt : cntS Γ (st.set b B') + 1 = cntS Γ st := by omega
  have hind : ind (BadS Γ (st.set b B')) ≤ ind (BadS Γ st) + ind P := by
    unfold ind; split_ifs with h1 h2 h3 h3 <;> try simp
    rcases badS_set Γ st b B B' hb h1 with h4 | h4
    · exact absurd h4 h2
    · rcases hbad h4 with h5 | h5
      · exact absurd (badS_iff Γ st |>.2 ⟨b, B, hb, h5⟩) h2
      · exact absurd h5 h3
  calc ind (BadS Γ (st.set b B')) + δ * (cntS Γ (st.set b B') : ℝ≥0∞) + δ
      = ind (BadS Γ (st.set b B')) + δ * ((cntS Γ (st.set b B') + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ind (BadS Γ st) + ind P + δ * (cntS Γ st : ℝ≥0∞) := by rw [hcnt]; gcongr
    _ = _ := by ring
end SlotCount

section SecondPsi
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (δ : ℝ≥0∞)

theorem badB_second {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) {i : Fin N}
    (hpub : t'.pub = t.pub) (hsg : t'.sg = t.sg) (hd : t'.d = t.d) (hu : t'.under = t.under) (M : Vec 6 Fq)
    (htk : ∀ row, t.took i row = none) (htook : ∀ row, t'.took i row = if row = .digits then some M else none)
    (hot : ∀ j, j ≠ i → ∀ row, t'.took j row = t.took j row) :
    BadB Γ (B.put a t') → BadB Γ B ∨ M ≠ sumTrue B t .digits 0 := by
  rintro ⟨a', u, j, row, M', hu', hM', hne⟩
  rw [put_get ha] at hu'
  split_ifs at hu' with e
  · subst e; cases hu'
    by_cases ej : j = i
    · subst ej
      rw [htook] at hM'
      split at hM'
      · rename_i er; subst er; cases hM'
        right; intro h; apply hne
        rw [h, sumTrue_att (B := B) (t := t) (B' := B.put a t') rfl rfl rfl hpub hsg]
        exact (sumTrue_digits B t _).symm
      · simp at hM'
    · left
      refine ⟨a, t, j, row, M', ha, by rw [← hot j ej]; exact hM', fun h => hne ?_⟩
      have hch : t'.chalOf Γ j = t.chalOf Γ j := by simp only [Attempt.chalOf, hd, hu, hot j ej]
      rw [h, hch, sumTrue_att (B := B) (t := t) (B' := B.put a t') rfl rfl rfl hpub hsg]
  · exact Or.inl ⟨a', u, j, row, M', hu', hM', hne⟩

/-- **The potentials at round 2**, from the tests that it makes. -/
theorem psi_second_act (s : State N r) (hR : Real Γ sh s) (X : Hidden) (b a : ℕ) (i : Fin N) (s₁ : Vec 6 Fq × Tag r)
    {B : Batch N r} {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding} (hu : t.under i = some β)
    {s' : Vec 6 Fq × Tag r} (hr : received B t .digits i s₁ = some s')
    (hc : B.cert (some i) = none ∧ t.took i .digits = none) :
    Leaves (fun v => PsiC Γ δ v.2.1 ≤ PsiC Γ δ s ∧
      (HidS Γ B i → ¬ (s'.1 = sumTrue B t .digits 0 ∧ s'.2 = sumTag B t i .digits 0 s'.1) →
        PsiS Γ δ v.2.1 + δ ≤ PsiS Γ δ s + ind (s'.1 ≠ sumTrue B t .digits 0 ∧ s'.2 = sumTag B t i .digits 0 s'.1)) ∧
      ((HidS Γ B i → s'.1 = sumTrue B t .digits 0 ∧ s'.2 = sumTag B t i .digits 0 s'.1) →
        PsiS Γ δ v.2.1 ≤ PsiS Γ δ s))
      (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
  have hiS : i ∈ B.S \ Γ.C := (hA.under i (by simp [hu])).1
  have htk0 : ∀ row, t.took i row = none := fun row => by
    cases e : t.took i row with
    | none => rfl
    | some _ => have := (hA.tookOrder i row (by simp [e])).1; simp [hc.2] at this
  simp only [parties, hf, hu, hr, eq_true hc, if_true, trueEngine_accepts, and_true]
  by_cases hp : s'.2 = sumTag B t i .digits 0 s'.1
  · rw [if_pos hp]
    rw [trueEngine_send, pure_bind', trueEngine_send, pure_bind']
    set t'' := ((t.take i .digits s'.1).send i .nonce (message B (t.take i .digits s'.1) i .nonce
      (Attempt.chalOf Γ (t.take i .digits s'.1) i))).send i .rounding (message B ((t.take i .digits s'.1).send i .nonce
        (message B (t.take i .digits s'.1) i .nonce (Attempt.chalOf Γ (t.take i .digits s'.1) i))) i .rounding
          (Attempt.chalOf Γ (t.take i .digits s'.1) i))
    have htook'' : ∀ row, t''.took i row = if row = .digits then some s'.1 else none := fun row => by
      simp only [t'', send_took, take_took, true_and]
      split <;> simp_all
    have hot : ∀ j, j ≠ i → ∀ row, t''.took j row = t.took j row := fun j e row => by
      simp only [t'', send_took, take_took, e, false_and, ite_false]
    have hT := hidS_take_digits (Γ := Γ) ha htk0 s'.1 (t' := t'') rfl (fun _ => rfl) htook''
    have hoth : ∀ j, j ≠ i → (HidS Γ (B.put a t'') j ↔ HidS Γ B j) := fun j e =>
      hidS_put (t' := t'') (j := j) ha rfl rfl (fun _ => rfl) (hot j e) rfl
    have hcC : HidC Γ (B.put a t'') ↔ HidC Γ B := hidC_put (t' := t'') ha rfl rfl (fun _ => rfl) rfl rfl
    have hbad := badB_second (Γ := Γ) (t' := t'') ha rfl rfl rfl rfl s'.1 htk0 htook'' hot
    refine ⟨psiC_set_le Γ δ s b B _ hb (badCoB_put (t' := t'') ha rfl fun j row m h => ⟨h, rfl⟩) hcC.1,
      fun hH hD => ?_, fun hD => ?_⟩
    · have hM : s'.1 ≠ sumTrue B t .digits 0 := fun h => hD ⟨h, hp⟩
      refine psiS_set_dec δ s b B _ hb hH (fun h => hM (hT.1 h).2) hoth (fun h => ?_)
      rcases hbad h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', hp⟩
    · refine psiS_set_le Γ δ s b B _ hb (fun h => ?_) (fun j h => ?_)
      · rcases hbad h with h' | h'
        · exact h'
        · by_cases hH : HidS Γ B i
          · exact absurd (hD hH).1 h'
          · exact badB_of_not_hid hiS hc.1 hH
      · by_cases e : j = i
        · subst e; exact (hT.1 h).1
        · exact (hoth j e).1 h
  · rw [if_neg hp]
    have hcC : HidC Γ { B with cert := update B.cert (some i) (some (.sum b a .digits 0 i s'.1 s'.2)) } ↔ HidC Γ B :=
      hidC_cert_signer _
    refine ⟨psiC_set_le Γ δ s b B _ hb id hcC.1, fun hH _ => ?_, fun _ => ?_⟩
    · exact psiS_set_dec δ s b B _ hb hH (not_hidS_cert _) (fun j e => hidS_cert_other e _) (fun h => Or.inl h)
    · refine psiS_set_le Γ δ s b B _ hb id (fun j h => ?_)
      by_cases e : j = i
      · subst e; exact absurd h (not_hidS_cert _)
      · exact (hidS_cert_other e _).1 h
end SecondPsi

section ThirdPsi
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (δ : ℝ≥0∞)

/-- New sums taken at rows that had none, with the binding and the sum of the digits kept: a false take is a false new sum. -/
theorem badB_takes {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t) {i : Fin N}
    (hpub : t'.pub = t.pub) (hsg : t'.sg = t.sg) (hd : t'.d = t.d) (hu : t'.under = t.under)
    (hdig : t'.took i .digits = t.took i .digits)
    (hnew : ∀ row, t'.took i row ≠ t.took i row → t.took i row = none)
    (hot : ∀ j, j ≠ i → ∀ row, t'.took j row = t.took j row) :
    BadB Γ (B.put a t') → BadB Γ B ∨ ∃ row M, t'.took i row = some M ∧ t.took i row = none ∧
      M ≠ sumTrue B t row (t.chalOf Γ i) := by
  have hch : ∀ j, t'.chalOf Γ j = t.chalOf Γ j := fun j => by
    by_cases e : j = i
    · subst e; simp only [Attempt.chalOf, hd, hu, hdig]
    · simp only [Attempt.chalOf, hd, hu, hot j e]
  rintro ⟨a', u, j, row, M', hu', hM', hne⟩
  rw [put_get ha] at hu'
  split_ifs at hu' with e
  · subst e; cases hu'
    have hne' : M' ≠ sumTrue B t row (t.chalOf Γ j) := by
      rwa [hch, sumTrue_att (B := B) (t := t) (B' := B.put a t') rfl rfl rfl hpub hsg] at hne
    by_cases ej : j = i
    · subst ej
      by_cases hn : t.took j row = none
      · exact Or.inr ⟨row, M', hM', hn, hne'⟩
      · have : t'.took j row = t.took j row := by by_contra h; exact hn (hnew row h)
        exact Or.inl ⟨a, t, j, row, M', ha, by rw [← this]; exact hM', hne'⟩
    · exact Or.inl ⟨a, t, j, row, M', ha, by rw [← hot j ej]; exact hM', hne'⟩
  · exact Or.inl ⟨a', u, j, row, M', hu', hM', hne⟩

/-- The event that a false sum passes at round 3: the first false row's tag passes. -/
def Pass3 (B : Batch N r) (t : Attempt N r) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) : Prop :=
  (s₂.1 ≠ sumTrue B t .nonce (t.chalOf Γ i) ∧ s₂.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂.1) ∨
  (s₂.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃.1 ≠ sumTrue B t .rounding (t.chalOf Γ i) ∧
    s₃.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃.1)

/-- **The potentials at round 3.** -/
theorem psi_third_act (s : State N r) (hR : Real Γ sh s) (X : Hidden) (b a : ℕ) (i : Fin N)
    (s₂ s₃ : Vec 6 Fq × Tag r) {B : Batch N r} {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding}
    (hu : t.under i = some β) {E₁ : Vec 6 Fq} (hE : t.took i .digits = some E₁) {s₂' s₃' : Vec 6 Fq × Tag r}
    (hr₂ : received B t .nonce i s₂ = some s₂') (hr₃ : received B t .rounding i s₃ = some s₃')
    (hc : B.cert (some i) = none ∧ t.took i .nonce = none) :
    Leaves (fun v => PsiC Γ δ v.2.1 ≤ PsiC Γ δ s ∧
      (HidS Γ B i → ¬ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1) →
        PsiS Γ δ v.2.1 + δ ≤ PsiS Γ δ s + ind (Pass3 Γ B t i s₂' s₃')) ∧
      ((HidS Γ B i → s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1) →
        PsiS Γ δ v.2.1 ≤ PsiS Γ δ s))
      (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
  have hiS : i ∈ B.S \ Γ.C := (hA.under i (by simp [hu])).1
  have htr : t.took i .rounding = none := by
    cases e : t.took i .rounding with
    | none => rfl
    | some _ => have := (hA.tookOrder i .rounding (by simp [e])).2 (by decide); simp [hc.2] at this
  simp only [parties, hf, hu, hE, hr₂, hr₃, eq_true hc, if_true, trueEngine_accepts, and_true]
  -- a take of both rows
  have hput : ∀ u : Attempt N r, u.sg = t.sg → u.pub = t.pub → u.d = t.d → u.under = t.under → u.got = t.got →
      u.started = t.started → u.took = ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).took →
      s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 → s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1 →
      PsiC Γ δ (s.set b (B.put a u)) ≤ PsiC Γ δ s ∧
      (HidS Γ B i → ¬ (s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1) →
        PsiS Γ δ (s.set b (B.put a u)) + δ ≤ PsiS Γ δ s + ind (Pass3 Γ B t i s₂' s₃')) ∧
      ((HidS Γ B i → s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i) ∧ s₃'.1 = sumTrue B t .rounding (t.chalOf Γ i) ∧
        s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1) →
        PsiS Γ δ (s.set b (B.put a u)) ≤ PsiS Γ δ s) := fun u hsg hpub hd hu' hgot hst htk h2 h3 => by
    have hdig : u.took i .digits = t.took i .digits := by rw [htk]; simp [take_took]
    have hnew : ∀ row, u.took i row ≠ t.took i row → t.took i row = none := fun row h => by
      rw [htk] at h; simp only [take_took, true_and] at h
      split_ifs at h with h1 h2
      · subst h1; exact htr
      · subst h2; exact hc.2
      · exact absurd rfl h
    have hot : ∀ j, j ≠ i → ∀ row, u.took j row = t.took j row := fun j e row => by
      rw [htk]; simp only [take_took, e, false_and, ite_false]
    have hT := hidS_take_rows (Γ := Γ) (i := i) (t' := u) ha hd hpub (fun _ => by rw [hsg]) (by rw [hu']) hdig hnew
    have hoth : ∀ j, j ≠ i → (HidS Γ (B.put a u) j ↔ HidS Γ B j) := fun j e =>
      hidS_put (t' := u) (j := j) ha hd hpub (fun _ => by rw [hsg]) (hot j e) (by rw [hu'])
    have hcC : HidC Γ (B.put a u) ↔ HidC Γ B := hidC_put (t' := u) ha hd hpub (fun _ => by rw [hsg]) hgot hst
    have hbad := badB_takes (Γ := Γ) (t' := u) ha hpub hsg hd hu' hdig hnew hot
    have hnewv : ∀ row M, u.took i row = some M → t.took i row = none →
        (row = .nonce ∧ M = s₂'.1) ∨ (row = .rounding ∧ M = s₃'.1) := fun row M h hn => by
      rw [htk] at h; simp only [take_took, true_and] at h
      split_ifs at h with h1 h2
      · cases h; exact Or.inr ⟨h1, rfl⟩
      · cases h; exact Or.inl ⟨h2, rfl⟩
      · rw [h] at hn; cases hn
    refine ⟨psiC_set_le Γ δ s b B _ hb (badCoB_put (t' := u) ha hsg fun j row m h => ⟨by rw [← hgot]; exact h, ?_⟩)
      hcC.1, fun hH hD => ?_, fun hD => ?_⟩
    · simp only [Attempt.chal0, Attempt.sum, hst, hd, hgot, hpub]
    · -- one of the sums is false, and the slot is decided
      have hF : s₂'.1 ≠ sumTrue B t .nonce (t.chalOf Γ i) ∨ s₃'.1 ≠ sumTrue B t .rounding (t.chalOf Γ i) := by
        by_contra h; push_neg at h; exact hD ⟨h.1, h.2, h2, h3⟩
      refine psiS_set_dec δ s b B _ hb hH (fun h => ?_) hoth (fun h => ?_)
      · have := (hT.1 h).2
        rcases hF with hF | hF
        · exact hF (this .nonce s₂'.1 (by rw [htk]; simp [take_took]) hc.2)
        · exact hF (this .rounding s₃'.1 (by rw [htk]; simp [take_took]) htr)
      · rcases hbad h with h' | ⟨row, M, hM, hn, hne⟩
        · exact Or.inl h'
        · right
          unfold Pass3
          by_cases h4 : s₂'.1 = sumTrue B t .nonce (t.chalOf Γ i)
          · rcases hnewv row M hM hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd h4 hne
            · exact Or.inr ⟨h4, hne, h3⟩
          · exact Or.inl ⟨h4, h2⟩
    · refine psiS_set_le Γ δ s b B _ hb (fun h => ?_) (fun j h => ?_)
      · rcases hbad h with h' | ⟨row, M, hM, hn, hne⟩
        · exact h'
        · by_cases hH : HidS Γ B i
          · obtain ⟨e2, e3, -, -⟩ := hD hH
            rcases hnewv row M hM hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd e2 hne
            · exact absurd e3 hne
          · exact badB_of_not_hid hiS hc.1 hH
      · by_cases e : j = i
        · subst e; exact (hT.1 h).1
        · exact (hoth j e).1 h
  by_cases hp : s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 ∧ s₃'.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃'.1
  · rw [if_pos hp]
    split
    · rw [trueEngine_send, pure_bind']
      exact hput _ rfl rfl rfl rfl rfl rfl (by simp [send_took]) hp.1 hp.2
    · exact hput _ rfl rfl rfl rfl rfl rfl rfl hp.1 hp.2
  · rw [if_neg hp]
    have hcC := hidC_cert_signer (Γ := Γ) (B := B) (i := i) (if s₂'.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂'.1 then
      Stmt.sum b a .rounding 0 i s₃'.1 s₃'.2 else Stmt.sum b a .nonce (t.chalOf Γ i) i s₂'.1 s₂'.2)
    refine ⟨psiC_set_le Γ δ s b B _ hb id hcC.1, fun hH _ => ?_, fun _ => ?_⟩
    · exact psiS_set_dec δ s b B _ hb hH (not_hidS_cert _) (fun j e => hidS_cert_other e _) (fun h => Or.inl h)
    · refine psiS_set_le Γ δ s b B _ hb id (fun j h => ?_)
      by_cases e : j = i
      · subst e; exact absurd h (not_hidS_cert _)
      · exact (hidS_cert_other e _).1 h
end ThirdPsi

section FourthPsi
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (δ : ℝ≥0∞)

/-- **The potentials at round 4.** -/
theorem psi_fourth_act (s : State N r) (hR : Real Γ sh s) (X : Hidden) (b a : ℕ) (i : Fin N) (s₄ : Vec 6 Fq × Tag r)
    {B : Batch N r} {t : Attempt N r} (hf : find s b a = some (B, t)) {β : Binding} (hu : t.under i = some β)
    {m₀ : Msg N r} (hm : t.sent i .mask = some m₀) {v : Gyre.Online.View} (hv : t.viewOf Γ i = some v)
    {s₄' : Vec 6 Fq × Tag r} (hr : received B t .mask i s₄ = some s₄')
    (hc : B.cert (some i) = none ∧ t.took i .mask = none) :
    Leaves (fun v => PsiC Γ δ v.2.1 ≤ PsiC Γ δ s ∧
      (HidS Γ B i → ¬ (s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = sumTag B t i .mask 0 s₄'.1) →
        PsiS Γ δ v.2.1 + δ ≤ PsiS Γ δ s + ind (s₄'.1 ≠ sumTrue B t .mask 0 ∧ s₄'.2 = sumTag B t i .mask 0 s₄'.1)) ∧
      ((HidS Γ B i → s₄'.1 = sumTrue B t .mask 0 ∧ s₄'.2 = sumTag B t i .mask 0 s₄'.1) →
        PsiS Γ δ v.2.1 ≤ PsiS Γ δ s))
      (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
  have hiS : i ∈ B.S \ Γ.C := (hA.under i (by simp [hu])).1
  simp only [parties, hf, hu, hm, hv, hr, eq_true hc, if_true, trueEngine_accepts, and_true]
  by_cases hp : s₄'.2 = sumTag B t i .mask 0 s₄'.1
  · rw [if_pos hp]
    set u := t.take i .mask s₄'.1
    have hdig : u.took i .digits = t.took i .digits := by simp [u, take_took]
    have hnew : ∀ row, u.took i row ≠ t.took i row → t.took i row = none := fun row h => by
      simp only [u, take_took, true_and] at h
      split_ifs at h with h1
      · subst h1; exact hc.2
      · exact absurd rfl h
    have hot : ∀ j, j ≠ i → ∀ row, u.took j row = t.took j row := fun j e row => by
      simp only [u, take_took, e, false_and, ite_false]
    have hT := hidS_take_rows (Γ := Γ) (i := i) (t' := u) ha rfl rfl (fun _ => rfl) rfl hdig hnew
    have hoth : ∀ j, j ≠ i → (HidS Γ (B.put a u) j ↔ HidS Γ B j) := fun j e =>
      hidS_put (t' := u) (j := j) ha rfl rfl (fun _ => rfl) (hot j e) rfl
    have hcC : HidC Γ (B.put a u) ↔ HidC Γ B := hidC_put (t' := u) ha rfl rfl (fun _ => rfl) rfl rfl
    have hbad := badB_takes (Γ := Γ) (t' := u) ha rfl rfl rfl rfl hdig hnew hot
    have hnewv : ∀ row M, u.took i row = some M → t.took i row = none → row = .mask ∧ M = s₄'.1 :=
      fun row M h hn => by
        simp only [u, take_took, true_and] at h
        split_ifs at h with h1
        · cases h; exact ⟨h1, rfl⟩
        · rw [h] at hn; cases hn
    have hmc : sumTrue B t .mask (t.chalOf Γ i) = sumTrue B t .mask 0 := by
      simp only [sumTrue]; congr 1
    refine ⟨psiC_set_le Γ δ s b B _ hb (badCoB_put (t' := u) ha rfl fun j row m h => ⟨h, rfl⟩) hcC.1,
      fun hH hD => ?_, fun hD => ?_⟩
    · have hM : s₄'.1 ≠ sumTrue B t .mask 0 := fun h => hD ⟨h, hp⟩
      refine psiS_set_dec δ s b B _ hb hH (fun h => ?_) hoth (fun h => ?_)
      · exact hM ((hT.1 h).2 .mask s₄'.1 (by simp [u, take_took]) hc.2 |>.trans hmc)
      · rcases hbad h with h' | ⟨row, M, hM', hn, hne⟩
        · exact Or.inl h'
        · obtain ⟨rfl, rfl⟩ := hnewv row M hM' hn
          exact Or.inr ⟨fun h => hne (h.trans hmc.symm), hp⟩
    · refine psiS_set_le Γ δ s b B _ hb (fun h => ?_) (fun j h => ?_)
      · rcases hbad h with h' | ⟨row, M, hM', hn, hne⟩
        · exact h'
        · by_cases hH : HidS Γ B i
          · obtain ⟨rfl, rfl⟩ := hnewv row M hM' hn
            exact absurd ((hD hH).1.trans hmc.symm) hne
          · exact badB_of_not_hid hiS hc.1 hH
      · by_cases e : j = i
        · subst e; exact (hT.1 h).1
        · exact (hoth j e).1 h
  · rw [if_neg hp]
    have hcC := hidC_cert_signer (Γ := Γ) (B := B) (i := i) (Stmt.sum b a .mask 0 i s₄'.1 s₄'.2)
    refine ⟨psiC_set_le Γ δ s b B _ hb id hcC.1, fun hH _ => ?_, fun _ => ?_⟩
    · exact psiS_set_dec δ s b B _ hb hH (not_hidS_cert _) (fun j e => hidS_cert_other e _) (fun h => Or.inl h)
    · refine psiS_set_le Γ δ s b B _ hb id (fun j h => ?_)
      by_cases e : j = i
      · subst e; exact absurd h (not_hidS_cert _)
      · exact (hidS_cert_other e _).1 h
end FourthPsi

section DeliverPsi
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
  (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (δ : ℝ≥0∞)

theorem psiC_set_dec (st : State N r) (b : ℕ) (B B' : Batch N r) (hb : st[b]? = some B) (h : HidC Γ B)
    (h' : ¬ HidC Γ B') {P : Prop} (hbad : BadCoB Γ B' → BadCoB Γ B ∨ P) :
    PsiC Γ δ (st.set b B') + δ ≤ PsiC Γ δ st + ind P := by
  unfold PsiC
  have hc := cntC_set Γ st b B B' hb
  simp only [if_pos h, if_neg h'] at hc
  have hcnt : cntC Γ (st.set b B') + 1 = cntC Γ st := by omega
  have hind : ind (BadCo Γ (st.set b B')) ≤ ind (BadCo Γ st) + ind P := by
    unfold ind; split_ifs with h1 h2 h3 h3 <;> try simp
    rcases badCo_set Γ st b B B' hb h1 with h4 | h4
    · exact absurd h4 h2
    · rcases hbad h4 with h5 | h5
      · exact absurd (badCo_iff Γ st |>.2 ⟨b, B, hb, h5⟩) h2
      · exact absurd h5 h3
  calc ind (BadCo Γ (st.set b B')) + δ * (cntC Γ (st.set b B') : ℝ≥0∞) + δ
      = ind (BadCo Γ (st.set b B')) + δ * ((cntC Γ (st.set b B') + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ind (BadCo Γ st) + ind P + δ * (cntC Γ st : ℝ≥0∞) := by rw [hcnt]; gcongr
    _ = _ := by ring

theorem badCoB_of_not_hidC {B : Batch N r} (hh : B.honest = true) (hc : B.cert none = none) (h : ¬ HidC Γ B) :
    BadCoB Γ B := by
  unfold HidC at h
  simp only [hh, hc, true_and, not_forall] at h
  obtain ⟨a, t, ha, j, row, m, hm, hne⟩ := h
  exact ⟨hh, a, t, j, row, m, ha, hm, hne⟩

/-- **The potentials at the coordinator's take.** -/
theorem psi_deliver_act (s : State N r) (hR : Real Γ sh s) (X : Hidden) (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r)
    {B : Batch N r} {t : Attempt N r} (hf : find s b a = some (B, t)) {m' : Msg N r}
    (hm' : (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
      else none) = some m')
    (hc : B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none) :
    Leaves (fun v => PsiS Γ δ v.2.1 ≤ PsiS Γ δ s ∧
      (HidC Γ B → ¬ (TrueM B t j row (t.chal0 Γ B.S) m' ∧
          m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1) →
        PsiC Γ δ v.2.1 + δ ≤ PsiC Γ δ s + ind (¬ TrueM B t j row (t.chal0 Γ B.S) m' ∧
          m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1)) ∧
      ((HidC Γ B → TrueM B t j row (t.chal0 Γ B.S) m' ∧
          m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1) →
        PsiC Γ δ v.2.1 ≤ PsiC Γ δ s))
      (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (s, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hstab := stab_of_real Γ sh hR hf hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 m'
  simp only [parties, hf]
  rw [hm']
  simp only [eq_true hc, if_true]
  by_cases hp : m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1
  · rw [if_pos hp]
    set u : Attempt N r := { t with got := update t.got j (update (t.got j) row (some m')) }
    have hT := hidC_got (Γ := Γ) (m := m') ha hc.2.2.2.2 hstab
    have hbad : BadCoB Γ (B.put a u) → BadCoB Γ B ∨ ¬ TrueM B t j row (t.chal0 Γ B.S) m' := by
      rintro ⟨hh, a', u', j', row', m'', hu', hm'', hne⟩
      rw [put_get ha] at hu'
      split_ifs at hu' with e
      · subst e; cases hu'
        have hmsg : ∀ c, message (B.put a u) u j' row' c = message B t j' row' c := fun _ => rfl
        have hS : (B.put a u).S = B.S := rfl
        have hc0 : u.chal0 Γ B.S = t.chal0 Γ B.S ∨ row' ≠ .nonce := by
          by_cases er : row' = .nonce
          · subst er; exact Or.inl (hstab j' m'' hm'')
          · exact Or.inr er
        have hne' : ¬ TrueM B t j' row' (t.chal0 Γ B.S) m'' := by
          unfold TrueM at hne ⊢
          rw [hS, hmsg] at hne
          rcases hc0 with h0 | h0
          · rwa [h0] at hne
          · rwa [message_ne_nonce B t j' h0 (u.chal0 Γ B.S), ← message_ne_nonce B t j' h0 (t.chal0 Γ B.S)] at hne
        by_cases e2 : j' = j ∧ row' = row
        · obtain ⟨rfl, rfl⟩ := e2
          simp only [u, update_self, Option.some.injEq] at hm''
          subst hm''
          exact Or.inr hne'
        · have : t.got j' row' = some m'' := by
            by_cases e3 : j' = j
            · subst e3
              have er : row' ≠ row := fun h => e2 ⟨rfl, h⟩
              simpa [u, update_of_ne er] using hm''
            · simpa [u, update_of_ne e3] using hm''
          exact Or.inl ⟨hh, a, t, j', row', m'', ha, this, hne'⟩
      · exact Or.inl ⟨hh, a', u', j', row', m'', hu', hm'', hne⟩
    refine ⟨psiS_set_le Γ δ s b B _ hb (badB_put (t' := u) ha rfl rfl fun i row M h => ⟨h, rfl⟩)
      (fun i h => (hidS_put (t' := u) (j := i) ha rfl rfl (fun _ => rfl) (fun _ => rfl) rfl).1 h),
      fun hH hD => ?_, fun hD => ?_⟩
    · have hTr : ¬ TrueM B t j row (t.chal0 Γ B.S) m' := fun h => hD ⟨h, hp⟩
      refine psiC_set_dec Γ δ s b B _ hb hH (fun h => hTr (hT.1 h).2) (fun h => ?_)
      rcases hbad h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', hp⟩
    · refine psiC_set_le Γ δ s b B _ hb (fun h => ?_) (fun h => (hT.1 h).1)
      rcases hbad h with h' | h'
      · exact h'
      · by_cases hH : HidC Γ B
        · exact absurd (hD hH).1 h'
        · exact badCoB_of_not_hidC Γ hc.1 hc.2.1 hH
  · rw [if_neg hp]
    refine ⟨psiS_set_le Γ δ s b B _ hb id (fun i h => (hidS_cert_coord _).1 h), fun hH _ => ?_, fun _ => ?_⟩
    · exact psiC_set_dec Γ δ s b B _ hb hH (not_hidC_cert _) (fun h => Or.inl h)
    · exact psiC_set_le Γ δ s b B _ hb id (fun h => absurd h (not_hidC_cert _))
end DeliverPsi
end GyreHelped.Blame
