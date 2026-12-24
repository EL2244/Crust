import Adaptive.Statement.Masked
import Adaptive.Proof.Session
import Adaptive.Proof.ZeroSum

set_option linter.unusedSectionVars false

namespace Adaptive.Masked

open Finset Session ZeroSum

variable {N m : ℕ} {L F V W X Γ : Type} [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [AddCommGroup Γ]

theorem head_eq {A O T T' : Type} {sys : System A O T} {sys' : System A O T'} {t : T} {u : T'} {as : List A}
    (h : replay sys t as = replay sys' u as) {a : A} {bs : List A} (hs : a :: bs <:+ as) :
    sys bs a t = sys' bs a u := by
  obtain ⟨p, rfl⟩ := hs
  induction p with
  | nil => simp only [List.nil_append, replay, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2
  | cons c p ih => simp only [List.cons_append, replay, List.cons.injEq] at h; exact ih h.2

theorem cases_act (a : Act N L F V) : (∃ i, a = .corrupt i) ∨
    ((∀ as, falls (a :: as) = falls as) ∧ ∀ (k : Kind N L F V) (v : List (Act N L F V) → L → Fin N → Γ) as,
      step k v as a = (k as a).map fun x => .send x.2 x.1 (v as x.1 x.2)) := by
  cases a with
  | corrupt i => exact .inl ⟨i, rfl⟩
  | _ => exact .inr ⟨fun _ => rfl, fun _ _ _ => rfl⟩

variable (S : L → Finset (Fin N)) (k : Kind N L F V) (v : List (Act N L F V) → L → Fin N → Γ)

/-- The values of a session stay as they are from its first message on. -/
structure Stable (Fixed : List (Act N L F V) → L → Prop) : Prop where
  first : ∀ as a ℓ i, k as a = some (ℓ, i) → Fixed as ℓ
  stays : ∀ as a ℓ, Fixed as ℓ → Fixed (a :: as) ℓ ∧ ∀ j, v (a :: as) ℓ j = v as ℓ j

variable {k v} {Fixed : List (Act N L F V) → L → Prop}

/-- The true book against the book with no values. -/
structure Rel (k : Kind N L F V) (v : List (Act N L F V) → L → Fin N → Γ) (Fixed : List (Act N L F V) → L → Prop)
    (as : List (Act N L F V)) : Prop where
  corrupt : (book S (steps k v as)).corrupt = (book S (steps k (fun _ _ _ => (0 : Γ)) as)).corrupt
  sent : ∀ ℓ j, (book S (steps k v as)).sent ℓ j =
    ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).map fun _ => v as ℓ j
  fixed : ∀ ℓ j, ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).isSome = true → Fixed as ℓ
  order : ∀ i, i ∈ (book S (steps k v as)).corrupt ↔ i ∈ order (falls as)

theorem Rel.maySend {as} (h : Rel S k v Fixed as) (i ℓ) :
    (book S (steps k v as)).MaySend S i ℓ ↔ (book S (steps k (fun _ _ _ => (0 : Γ)) as)).MaySend S i ℓ := by
  simp only [Book.MaySend, h.corrupt, h.sent, Option.isSome_map]

theorem Rel.closed {as} (h : Rel S k v Fixed as) (ℓ) :
    (book S (steps k v as)).Closed S ℓ ↔ (book S (steps k (fun _ _ _ => (0 : Γ)) as)).Closed S ℓ := by
  simp only [Book.Closed, h.corrupt, h.sent, Option.isSome_map]

theorem Rel.total {as} (h : Rel S k v Fixed as) (ℓ) (hc : (book S (steps k v as)).Closed S ℓ) :
    (book S (steps k v as)).total S ℓ = ∑ j ∈ S ℓ with j ∉ Session.order (falls as), v as ℓ j := by
  have : S ℓ \ (book S (steps k v as)).corrupt = (S ℓ).filter (· ∉ Session.order (falls as)) := by
    ext j; simp [h.order]
  rw [Book.total, ← this]
  refine sum_congr rfl fun j hj => ?_
  have := hc j hj
  rw [h.sent] at this ⊢
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (by simpa using this :
    ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).isSome = true)
  simp [hx]

theorem rel (hs : Stable (k := k) (v := v) Fixed) (as : List (Act N L F V)) : Rel S k v Fixed as := by
  induction as with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ _ h => by simp [steps, book] at h, fun _ => by simp [steps, book, falls, Session.order]⟩
  | cons a as ih =>
    have keep : ∀ ℓ j, (((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).map fun _ => v as ℓ j) =
        ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).map fun _ => v (a :: as) ℓ j := by
      intro ℓ j
      cases e : (book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j with
      | none => rfl
      | some x => simp [(hs.stays as a ℓ (ih.fixed ℓ j (by simp [e]))).2 j]
    have fix : ∀ ℓ j, ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ j).isSome = true → Fixed (a :: as) ℓ :=
      fun ℓ j h => (hs.stays as a ℓ (ih.fixed ℓ j h)).1
    rcases cases_act (Γ := Γ) a with ⟨i, rfl⟩ | ⟨hf, hst⟩
    · refine ⟨?_, fun ℓ j => ?_, fix, fun j => ?_⟩
      · simp [steps, step, book, Book.step, ih.corrupt]
      · exact (ih.sent ℓ j).trans (keep ℓ j)
      · simp only [steps, step, Option.toList_some, List.singleton_append, book, Book.step, mem_insert, ih.order,
          falls, Session.order]
        split
        · rename_i h; constructor
          · rintro (rfl | e) <;> assumption
          · exact .inr
        · simp [or_comm]
    · cases e : k as a with
      | none =>
        have e1 : ∀ w : List (Act N L F V) → L → Fin N → Γ, steps k w (a :: as) = steps k w as := fun w => by
          simp [steps, hst, e]
        refine ⟨by rw [e1, e1]; exact ih.corrupt, fun ℓ j => ?_, fun ℓ j h => fix ℓ j (by rwa [e1] at h),
          fun j => by rw [e1, hf]; exact ih.order j⟩
        rw [e1, e1]; exact (ih.sent ℓ j).trans (keep ℓ j)
      | some x =>
        obtain ⟨ℓ', i⟩ := x
        have e1 : ∀ w : List (Act N L F V) → L → Fin N → Γ,
            steps k w (a :: as) = .send i ℓ' (w as ℓ' i) :: steps k w as := fun w => by simp [steps, hst, e]
        have hfx := hs.stays as a ℓ' (hs.first as a ℓ' i e)
        by_cases hm : (book S (steps k (fun _ _ _ => (0 : Γ)) as)).MaySend S i ℓ'
        · have hm' := (ih.maySend S i ℓ').mpr hm
          refine ⟨?_, fun ℓ j => ?_, fun ℓ j h => ?_, fun j => ?_⟩
          · simp only [e1, book, Book.step, if_pos hm, if_pos hm']; exact ih.corrupt
          · simp only [e1, book, Book.step, if_pos hm, if_pos hm']
            split
            · rename_i c; obtain ⟨rfl, rfl⟩ := c; simp [hfx.2]
            · exact (ih.sent ℓ j).trans (keep ℓ j)
          · simp only [e1, book, Book.step, if_pos hm] at h
            split at h
            · rename_i c; obtain ⟨rfl, rfl⟩ := c; exact hfx.1
            · exact fix ℓ j h
          · simp only [e1, book, Book.step, if_pos hm', hf]; exact ih.order j
        · have hm' := mt (ih.maySend S i ℓ').mp hm
          refine ⟨?_, fun ℓ j => ?_, fun ℓ j h => ?_, fun j => ?_⟩
          · simp only [e1, book, Book.step, if_neg hm, if_neg hm']; exact ih.corrupt
          · simp only [e1, book, Book.step, if_neg hm, if_neg hm']; exact (ih.sent ℓ j).trans (keep ℓ j)
          · simp only [e1, book, Book.step, if_neg hm] at h; exact fix ℓ j h
          · simp only [e1, book, Book.step, if_neg hm', hf]; exact ih.order j

variable {total : List (Act N L F V) → L → Γ} {own : List (Act N L F V) → L → Fin N → Γ}

/-- The simulator is told the truth at the act `a` after `as`. -/
def True' (S : L → Finset (Fin N)) (Fixed : List (Act N L F V) → L → Prop)
    (v : List (Act N L F V) → L → Fin N → Γ) (total : List (Act N L F V) → L → Γ)
    (own : List (Act N L F V) → L → Fin N → Γ) (as : List (Act N L F V)) (a : Act N L F V) : Prop :=
  (∀ ℓ, (Fixed (a :: as) ℓ →
      total (a :: as) ℓ = ∑ j ∈ S ℓ with j ∉ Session.order (falls (a :: as)), v (a :: as) ℓ j) ∧
      (¬ Fixed (a :: as) ℓ → total (a :: as) ℓ = 0)) ∧
    ∀ i, a = .corrupt i → ∀ ℓ, i ∈ S ℓ → own as ℓ i = v as ℓ i

theorem leak_eq (hs : Stable (k := k) (v := v) Fixed) (as : List (Act N L F V)) (a : Act N L F V)
    (ht : True' S Fixed v total own as a) :
    (step k v as a).map (leak S 0 (steps k v as)) = told S k total own as a := by
  have h := rel S hs as
  have h' := rel S hs (a :: as)
  have tot : ∀ ℓ, (book S (steps k v (a :: as))).Closed S ℓ →
      (book S (steps k v (a :: as))).total S ℓ = total (a :: as) ℓ := by
    intro ℓ hc
    rw [h'.total S ℓ hc]
    by_cases f : Fixed (a :: as) ℓ
    · exact ((ht.1 ℓ).1 f).symm
    · rw [(ht.1 ℓ).2 f]
      refine sum_eq_zero fun j hj => absurd (h'.fixed ℓ j ?_) f
      have := hc j (mem_sdiff.mpr ⟨(mem_filter.mp hj).1, mt (h'.order j).mp (mem_filter.mp hj).2⟩)
      simpa [h'.sent] using this
  rcases cases_act (Γ := Γ) a with ⟨i, rfl⟩ | ⟨hf, hst⟩
  · have c := h'.closed S
    have t := tot
    simp only [steps, step, Option.toList_some, List.singleton_append, book] at c t
    simp only [told, step, Option.map_some, leak, ← h.corrupt]
    congr 1
    split
    · rfl
    · congr 1
      · funext ℓ
        by_cases q : (book S (steps k v as)).MaySend S i ℓ ∧ ((book S (steps k v as)).step S (.corrupt i)).Closed S ℓ
        · rw [if_pos q, if_pos ⟨(h.maySend S i ℓ).mp q.1, (c ℓ).mp q.2⟩, t ℓ q.2]; simp
        · rw [if_neg q, if_neg fun r => q ⟨(h.maySend S i ℓ).mpr r.1, (c ℓ).mpr r.2⟩]
      · funext ℓ
        rw [h.sent]
        cases e : (book S (steps k (fun _ _ _ => (0 : Γ)) as)).sent ℓ i with
        | none => rfl
        | some x => simp [ht.2 i rfl ℓ (sent_mem S _ (by rw [e]; rfl))]
  · cases e : k as a with
    | none => simp [told, hst, e]
    | some x =>
      obtain ⟨ℓ, i⟩ := x
      have e1 : ∀ w : List (Act N L F V) → L → Fin N → Γ,
          steps k w (a :: as) = .send i ℓ (w as ℓ i) :: steps k w as := fun w => by simp [steps, hst, e]
      have c := h'.closed S ℓ
      have t := tot ℓ
      simp only [e1, book] at c t
      simp only [told, hst, e, Option.map_some, leak]
      congr 1
      by_cases q : (book S (steps k v as)).MaySend S i ℓ
      · rw [if_pos q, if_pos ((h.maySend S i ℓ).mp q)]
        congr 1
        by_cases r : ((book S (steps k v as)).step S (.send i ℓ (v as ℓ i))).Closed S ℓ
        · rw [if_pos r, if_pos (c.mp r), t r]; simp
        · rw [if_neg r, if_neg (mt c.mpr r)]
      · rw [if_neg q, if_neg (mt (h.maySend S i ℓ).mpr q)]

theorem leaks_eq (hs : Stable (k := k) (v := v) Fixed) (as : List (Act N L F V))
    (ht : ∀ a bs, a :: bs <:+ as → True' S Fixed v total own bs a) :
    leaks S 0 (steps k v as) = allTold S k total own as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have i1 := ih fun b bs h => ht b bs (h.trans (List.suffix_cons a as))
    have i2 := leak_eq S hs as a (ht a as List.suffix_rfl)
    simp only [steps, allTold, ← i2, ← i1]
    cases step k v as a <;> simp [leaks]

theorem steps_suffix {as bs : List (Act N L F V)} (h : bs <:+ as) : steps k v bs <:+ steps k v as := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact List.suffix_rfl
  | cons c p ih => exact ih.trans (List.suffix_append _ _)

/-- One family of masks: a translation of the tape turns the real messages into the simulator's. -/
theorem family (hs : Stable (k := k) (v := v) Fixed) (as : List (Act N L F V))
    (hA : ∀ ℓ, ∃ j ∈ S ℓ, j ∉ Session.order (falls as)) :
    ∃ φ : Tape N L Γ ≃ Tape N L Γ, ∀ (total : List (Act N L F V) → L → Γ) (own : List (Act N L F V) → L → Fin N → Γ),
      (∀ a bs, a :: bs <:+ as → True' S Fixed v total own bs a) → ∀ t a bs, a :: bs <:+ as →
        ((step k v bs a).map fun b => ZeroSum.real S 0 (steps k v bs) b t) =
          (told S k total own bs a).map fun l => ZeroSum.simulator S (allTold S k total own bs) l (φ t) := by
  obtain ⟨φ, hφ⟩ := shift S 0 0 (steps k v as)
    (fun ℓ => let ⟨j, hj, hn⟩ := hA ℓ; ⟨j, hj, mt ((rel S hs as).order j).mp hn⟩) (by simp) (by simp)
  refine ⟨φ, fun total own ht t a bs h => ?_⟩
  rw [← leak_eq S hs bs a (ht a bs h),
    ← leaks_eq S hs bs fun b cs e => ht b cs (e.trans ((List.suffix_cons a bs).trans h))]
  cases e : step k v bs a with
  | none => rfl
  | some b =>
    have : b :: steps k v bs <:+ steps k v as := by
      have := steps_suffix (k := k) (v := v) h
      simpa [steps, e] using this
    simpa [ZeroSum.ideal] using head_eq (hφ t) this

theorem order_falls {as bs : List (Act N L F V)} (h : bs <:+ as) :
    Session.order (falls bs) <+: Session.order (falls as) := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact List.prefix_rfl
  | cons c p ih =>
    rcases cases_act (Γ := V) c with ⟨i, rfl⟩ | ⟨hf, -⟩
    · exact ih.trans (Session.order_prefix _ _)
    · rw [List.cons_append, hf]; exact ih

theorem challenge_stays (a : Act N L F V) (as : List (Act N L F V)) (ℓ : L) (h : (challenge as ℓ).isSome = true) :
    challenge (a :: as) ℓ = challenge as ℓ := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  cases a <;> simp [challenge, hc]

theorem replay_of {A O T T' : Type} {sys : System A O T} {sys' : System A O T'} {t : T} {u : T'} (as : List A)
    (h : ∀ a bs, a :: bs <:+ as → sys bs a t = sys' bs a u) : replay sys t as = replay sys' u as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay]
    rw [h a as List.suffix_rfl, ih fun b bs e => h b bs (e.trans (List.suffix_cons a as))]

theorem claim : Claim := by
  intro N m d L F V W X _ _ _ _ _ _ _ _ _ P hi h0 hd hm hS s env n E hE
  refine chance_eq _ _ (fun as => (Session.order (falls as)).length ≤ m) ?_ (fun as hA => ?_) env n E hE
  · rw [Fintype.card_prod, Session.cards P hS, ← Fintype.card_prod]
  obtain ⟨ψ, hψ⟩ := matching P hi h0 hd hm hS s (falls as) hA
  have alive : ∀ ℓ, ∃ j ∈ P.signers ℓ, j ∉ Session.order (falls as) := by
    intro ℓ
    by_contra c
    push Not at c
    have : (P.signers ℓ).card ≤ (Session.order (falls as)).toFinset.card :=
      card_le_card fun j hj => List.mem_toFinset.mpr (c j hj)
    have := this.trans (List.toFinset_card_le _)
    have := hS ℓ
    omega
  let T := ((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V)
  let w : T → List (Act N L F V) → L → Fin N → W := fun t _ ℓ i => commitment P (nonce P t.1 ℓ i)
  let z : T → List (Act N L F V) → L → Fin N → V := fun t as ℓ i =>
    response P as ℓ i (nonce P t.1 ℓ i) (share P s t.2 i)
  have sw : ∀ t, Stable (k := opening) (v := w t) fun _ _ => True := fun t =>
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, fun _ => rfl⟩⟩
  have sz : ∀ t, Stable (k := answering) (v := z t) fun as ℓ => (challenge as ℓ).isSome = true := by
    intro t
    refine ⟨fun as a ℓ i h => ?_, fun as a ℓ h => ⟨by rw [challenge_stays a as ℓ h]; exact h, fun j => ?_⟩⟩
    · cases a with
      | answers ℓ' i' =>
        simp only [answering] at h
        split at h
        · obtain ⟨rfl, rfl⟩ := h; assumption
        · cases h
      | _ => cases h
    · simp only [z, response, challenge_stays a as ℓ h]
  choose φw hw using fun t => family P.signers (sw t) as alive
  choose φz hz using fun t => family P.signers (sz t) as alive
  refine ⟨(Equiv.prodCongrRight fun t => (φw t).prodCongr (φz t)).trans (ψ.prodCongr (Equiv.refl _)), fun t => ?_⟩
  have ask : ∀ (bs : List (Session.Act N L F V)) b, Session.order (b :: bs) <+: Session.order (falls as) →
      Session.ideal P s bs b (ψ t.1) = Session.real P s bs b t.1 := fun bs b h =>
    (head_eq (hψ t.1 _ h) List.suffix_rfl).symm
  have sub : ∀ {M : Type} [AddCommMonoid M] (ℓ : L) (o : List (Fin N)) (f : {i // i ∈ P.signers ℓ} → M) (g : Fin N → M),
      (∀ i, f i = g i.1) → ∑ i with i.1 ∉ o, f i = ∑ j ∈ P.signers ℓ with j ∉ o, g j := by
    intro M _ ℓ o f g h
    rw [sum_filter, sum_filter, ← sum_coe_sort (P.signers ℓ)]
    exact sum_congr rfl fun i _ => by rw [h]
  refine replay_of as fun a bs h => ?_
  have st : ∀ i (bs : List (Act N L F V)), .corrupt i :: bs <:+ as →
      Session.ideal P s (falls bs) (.corrupt i) (ψ t.1) = Session.real P s (falls bs) (.corrupt i) t.1 :=
    fun i bs h => ask _ _ (order_falls h)
  have e1 := hw t.1 (fun as ℓ => sumW (Session.ideal P s (falls as) (.commit ℓ) (ψ t.1)))
    (fun as ℓ i => commitment P (nonceIn (Session.ideal P s (falls as) (.corrupt i) (ψ t.1)) ℓ))
    (fun a bs h => ⟨fun ℓ => ⟨fun _ => by
        beta_reduce
        rw [ask _ (.commit ℓ) (order_falls h)]
        exact sub ℓ _ _ _ fun i => by simp [w, commitment, nonce, i.2], fun f => absurd trivial f⟩,
      fun i e ℓ _ => by subst e; beta_reduce; rw [st i bs h]; rfl⟩) t.2.1 a bs h
  have e2 := hz t.1
    (fun as ℓ => (challenge as ℓ).elim 0 fun c => sumV (Session.ideal P s (falls as) (.respond ℓ c) (ψ t.1)))
    (fun as ℓ i => response P as ℓ i (nonceIn (Session.ideal P s (falls as) (.corrupt i) (ψ t.1)) ℓ)
      (shareIn (Session.ideal P s (falls as) (.corrupt i) (ψ t.1))))
    (fun a bs h => ⟨fun ℓ => ⟨fun f => by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp f
        simp only [hc, Option.elim_some]
        rw [ask _ (.respond ℓ _) (order_falls h)]
        exact sub ℓ _ _ _ fun i => by simp [z, response, nonce, i.2, hc],
        fun f => by simp [Option.not_isSome_iff_eq_none.mp f]⟩,
      fun i e ℓ _ => by subst e; beta_reduce; rw [st i bs h]; rfl⟩) t.2.2 a bs h
  have e0 : shown (Session.real P s) t.1 bs a = shown (Session.ideal P s) (ψ t.1) bs a := by
    cases a with
    | corrupt i => exact congrArg some (st i bs h).symm
    | _ => rfl
  exact congr (congr (congrArg Out.mk e0) e1) e2

theorem challenge_suffix {as bs : List (Act N L F V)} (h : bs <:+ as) {ℓ : L} {c} (hc : challenge bs ℓ = some c) :
    challenge as ℓ = some c := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact hc
  | cons a p ih => rw [List.cons_append, challenge_stays a _ ℓ (by simp [ih]), ih]

end Adaptive.Masked

namespace Adaptive.Masked

open Finset Session ZeroSum

variable {N : ℕ} {L F V Γ : Type} [DecidableEq L] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Γ]

theorem step_mono (S : L → Finset (Fin N)) (b : Book N L Γ) (x : ZeroSum.Act N L Γ) (ℓ : L) (h : b.Closed S ℓ) :
    (b.step S x).Closed S ℓ := by
  intro j hj
  cases x with
  | send i ℓ' v =>
    simp only [Book.step] at hj ⊢
    split at hj <;> rename_i c
    · simp only [c, if_true]
      split
      · rfl
      · exact h j hj
    · simp only [c, if_false]; exact h j hj
  | corrupt i =>
    simp only [Book.step, mem_sdiff, mem_insert, not_or] at hj ⊢
    exact h j (mem_sdiff.mpr ⟨hj.1, hj.2.2⟩)

theorem shut_mono (S : L → Finset (Fin N)) (k : Kind N L F V) {as bs : List (Masked.Act N L F V)} (h : bs <:+ as) (ℓ : L)
    (c : Shut Γ S k bs ℓ) : Shut Γ S k as ℓ := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact c
  | cons a p ih =>
    simp only [Shut, List.cons_append, steps] at ih ⊢
    cases e : step k (fun _ _ _ => (0 : Γ)) (p ++ bs) a with
    | none => simpa using ih
    | some x => simpa [book] using step_mono S _ x ℓ ih

theorem told_congr (S : L → Finset (Fin N)) (k : Kind N L F V) (total total' : List (Masked.Act N L F V) → L → Γ)
    (own : List (Masked.Act N L F V) → L → Fin N → Γ) (as : List (Masked.Act N L F V)) (a : Masked.Act N L F V)
    (h : ∀ ℓ, Shut Γ S k (a :: as) ℓ → total (a :: as) ℓ = total' (a :: as) ℓ) :
    told S k total own as a = told S k total' own as a := by
  simp only [told]
  cases e : step k (fun _ _ _ => (0 : Γ)) as a with
  | none => rfl
  | some x =>
    have hb : ∀ ℓ, Shut Γ S k (a :: as) ℓ ↔
        ((book S (steps k (fun _ _ _ => (0 : Γ)) as)).step S x).Closed S ℓ := by
      intro ℓ; simp [Shut, steps, e, book]
    have hx : ∀ i ℓ v, x = .send i ℓ v → v = 0 := by
      intro i ℓ v hv
      subst hv
      cases a <;> simp only [step] at e <;> first
        | (obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp e; cases hy; rfl)
        | cases e
    cases x with
    | send i ℓ v =>
      obtain rfl := hx i ℓ v rfl
      simp only [Option.map_some]
      split
      · split
        · rename_i c; rw [h ℓ ((hb ℓ).mpr c)]
        · rfl
      · rfl
    | corrupt i =>
      simp only [Option.map_some]
      split
      · rfl
      · congr 2
        funext ℓ
        split
        · rename_i c; rw [h ℓ ((hb ℓ).mpr c.2)]
        · rfl

theorem allTold_congr' (S : L → Finset (Fin N)) (k : Kind N L F V) (total total' : List (Masked.Act N L F V) → L → Γ)
    (own : List (Masked.Act N L F V) → L → Fin N → Γ) (as : List (Masked.Act N L F V))
    (h : ∀ bs, bs <:+ as → ∀ ℓ, Shut Γ S k bs ℓ → total bs ℓ = total' bs ℓ) :
    allTold S k total own as = allTold S k total' own as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [allTold]
    rw [told_congr S k total total' own as a (h _ List.suffix_rfl),
      ih fun bs e => h bs (e.trans (List.suffix_cons a as))]

theorem atClosure : AtClosure := by
  intro N m d L F V W X _ _ _ _ _ P A A' B B' as a hA hB
  funext t
  have kw : ∀ bs, bs <:+ a :: as → ∀ ℓ, Shut W P.signers opening bs ℓ →
      sumW (Session.simulator P A B (falls bs) (.commit ℓ) t.1) =
        sumW (Session.simulator P A' B' (falls bs) (.commit ℓ) t.1) := by
    intro bs h ℓ c
    simp only [Session.simulator, hA ℓ (shut_mono _ _ h ℓ c)]
  have kz : ∀ bs, bs <:+ a :: as → ∀ ℓ, Shut V P.signers answering bs ℓ →
      ((challenge bs ℓ).elim 0 fun c => sumV (Session.simulator P A B (falls bs) (.respond ℓ c) t.1)) =
        (challenge bs ℓ).elim 0 fun c => sumV (Session.simulator P A' B' (falls bs) (.respond ℓ c) t.1) := by
    intro bs h ℓ cl
    cases e : challenge bs ℓ with
    | none => rfl
    | some c => simp only [Option.elim_some, Session.simulator, hB ℓ c (shut_mono _ _ h ℓ cl) (challenge_suffix h e)]
  have h0 : shown (Session.simulator P A B) t.1 as a = shown (Session.simulator P A' B') t.1 as a := by
    cases a <;> rfl
  simp only [onTop]
  rw [h0]
  congr 1
  · rw [told_congr _ _ _ (fun bs ℓ => sumW (Session.simulator P A' B' (falls bs) (.commit ℓ) t.1)) _ as a (kw _ List.suffix_rfl),
      allTold_congr' _ _ _ (fun bs ℓ => sumW (Session.simulator P A' B' (falls bs) (.commit ℓ) t.1)) _ as fun bs e => kw bs (e.trans (List.suffix_cons a as))]
    rfl
  · rw [told_congr _ _ _ (fun bs ℓ => (challenge bs ℓ).elim 0 fun c => sumV (Session.simulator P A' B' (falls bs) (.respond ℓ c) t.1)) _ as a (kz _ List.suffix_rfl),
      allTold_congr' _ _ _ (fun bs ℓ => (challenge bs ℓ).elim 0 fun c => sumV (Session.simulator P A' B' (falls bs) (.respond ℓ c) t.1)) _ as fun bs e => kz bs (e.trans (List.suffix_cons a as))]
    rfl

end Adaptive.Masked
