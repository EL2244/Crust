import GyreHelped.Proof.Blame.GoodMove
/-! # Public blame: more of what every run keeps true

Beside `GyreHelped.Blame.Real`, each run keeps these facts. The hidden rows of an attempt are those of an attempt of
helped Gyre, and its public values are the true ones for these rows. A signer that took the sum of the digits sent
the nonce row, and one that took the next two sums sent the mask row if its view passes. Under an honest coordinator the
sums that a signer took are the coordinator's, and what the coordinator took from an honest signer is what the signer sent.
A started attempt lies at or above the first index of its binding, which all honest signers signed, and below the first
index of any newer request. A signer publishes sums and the coordinator publishes shares. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common

variable {N r : ℕ}

/-- More of what a run keeps true of attempt `a` of batch `b`. -/
structure AttMore (Γ : Setting N) (A : Mat) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) : Prop where
  rows : ∃ xi u, ∃ e ∈ maskKey.support, X (b, a) = drawnRows A t.d xi u e
  pub : t.pub = attPub B t.sg t.co (X (b, a))
  two : ∀ i, (t.took i .digits).isSome → (t.sent i .nonce).isSome
  three : ∀ i, (t.took i .nonce).isSome → (t.took i .digits).isSome ∧ (t.took i .rounding).isSome ∧
    ∀ v, t.viewOf Γ i = some v → Passes t.d Γ.t (t.chalOf Γ i) v → (t.sent i .mask).isSome
  took : B.honest = true → ∀ i row M, t.took i row = some M → (t.sum B.S row).map Prod.fst = some M
  got : ∀ j row m, t.got j row = some m → j ∉ Γ.C → t.sent j row = some m
  started : ∀ β, t.started = some β → β.first ≤ a ∧ B.Bound Γ β ∧
    ∀ β', B.requests.head? = some β' → β = β' ∨ a < β'.first

/-- More of what a run keeps true of batch `b`. -/
structure BatchMore (Γ : Setting N) (A : Mat) (X : Hidden) (b : ℕ) (B : Batch N r) : Prop where
  att : ∀ (a : ℕ) t, B.attempts[a]? = some t → AttMore Γ A X b a B t
  cert : ∀ v x, B.cert v = some x → (x.author = none ↔ v ≠ none)
  asked : B.honest = true → ∀ i, ∀ β ∈ B.bindings i, β ∈ B.requests
  order : B.requests.Pairwise fun x y => y.counter < x.counter
  top : ∀ i, B.top i = 0 ∨ ∃ (a : ℕ) (t : Attempt N r), B.attempts[a]? = some t ∧ (t.under i).isSome ∧ B.top i ≤ a + 1

/-- More of what a run keeps true. -/
def More (Γ : Setting N) (A : Mat) (z : State N r × Hidden) : Prop := ∀ b B, z.1[b]? = some B → BatchMore Γ A z.2 b B

variable {Γ : Setting N} {A : Mat} {sh : Fin N → Vec 5 Fq} {X X' : Hidden} {b a : ℕ} {B B' : Batch N r}
  {t t' : Attempt N r} {st : State N r}

theorem AttMore.congr (h : AttMore Γ A X b a B t) (hX : X' (b, a) = X (b, a)) (hS : B'.S = B.S)
    (hh : B'.honest = B.honest) (hsg : B'.sg = B.sg) (hco : B'.co = B.co) (hbd : ∀ β, B.Bound Γ β → B'.Bound Γ β)
    (hq : ∀ β, t.started = some β → ∀ β', B'.requests.head? = some β' → β = β' ∨ a < β'.first) :
    AttMore Γ A X' b a B' t where
  rows := by rw [hX]; exact h.rows
  pub := by rw [hX, h.pub]; simp only [attPub, hS, hsg, hco]
  two := h.two
  three := h.three
  took := fun hh' => by rw [hS]; exact h.took (hh ▸ hh')
  got := h.got
  started := fun β hβ => ⟨(h.started β hβ).1, hbd β (h.started β hβ).2.1, hq β hβ⟩

theorem More.set (h : More Γ A (st, X)) (hX : ∀ b' (a : ℕ), b' ≠ b → X' (b', a) = X (b', a)) (hB' : BatchMore Γ A X' b B') :
    More Γ A (st.set b B', X') := by
  intro b₀ B₀ h₀
  dsimp only at h₀
  rw [List.getElem?_set] at h₀
  split at h₀
  · rename_i e; subst e
    split at h₀
    · cases h₀; exact hB'
    · simp at h₀
  · rename_i e
    have k := h b₀ B₀ h₀
    exact ⟨fun a t ha => (k.att a t ha).congr (hX b₀ a (Ne.symm e)) rfl rfl rfl rfl (fun _ h => h)
      fun β hβ => ((k.att a t ha).started β hβ).2.2, k.cert, k.asked, k.order, k.top⟩

/-- A change of one attempt, and perhaps of the marks. -/
theorem BatchMore.put (h : BatchMore Γ A X b B) (ha : B.attempts[a]? = some t) (top : Fin N → ℕ)
    (hok : AttMore Γ A X b a B t') (hu : ∀ i, (t.under i).isSome → (t'.under i).isSome)
    (htop : ∀ i, top i = B.top i ∨ (top i ≤ a + 1 ∧ (t'.under i).isSome)) :
    BatchMore Γ A X b { B.put a t' with top := top } := by
  have hl := (List.getElem?_eq_some_iff.1 ha).1
  have hset : (B.attempts.set a t')[a]? = some t' := by simp [hl]
  refine ⟨fun a₀ t₀ h₀ => ?_, h.cert, h.asked, h.order, fun i => ?_⟩
  · change (B.attempts.set a t')[a₀]? = some t₀ at h₀
    by_cases e : a = a₀
    · subst e
      rw [hset] at h₀; cases h₀
      exact hok.congr rfl rfl rfl rfl rfl (fun _ h => h) fun β hβ => (hok.started β hβ).2.2
    · rw [List.getElem?_set_ne e] at h₀
      exact (h.att a₀ t₀ h₀).congr rfl rfl rfl rfl rfl (fun _ h => h) fun β hβ => ((h.att a₀ t₀ h₀).started β hβ).2.2
  · change top i = 0 ∨ ∃ (a₀ : ℕ) (t₀ : Attempt N r), (B.attempts.set a t')[a₀]? = some t₀ ∧ (t₀.under i).isSome ∧ top i ≤ a₀ + 1
    rcases htop i with e | ⟨e, e'⟩
    · rw [e]
      rcases h.top i with k | ⟨a₀, t₀, h₀, k, k'⟩
      · exact Or.inl k
      · right
        by_cases e : a = a₀
        · subst e
          rw [ha] at h₀; cases h₀
          exact ⟨a, t', hset, hu i k, k'⟩
        · exact ⟨a₀, t₀, by rw [List.getElem?_set_ne e]; exact h₀, k, k'⟩
    · exact Or.inr ⟨a, t', hset, e', e⟩

theorem More.put (h : More Γ A (st, X)) (hfd : find st b a = some (B, t)) (hok : AttMore Γ A X b a B t')
    (hu : t'.under = t.under) : More Γ A (st.set b (B.put a t'), X) :=
  h.set (fun _ _ _ => rfl) ((h b B (find_some hfd).1).put (find_some hfd).2 B.top hok (fun _ k => hu ▸ k)
    fun _ => Or.inl rfl)

/-- A step of signer `i` that changes only its records of sums and messages. -/
theorem AttMore.signer (h : AttMore Γ A X b a B t) (i : Fin N) (hd : t'.d = t.d) (hsg : t'.sg = t.sg)
    (hco : t'.co = t.co) (hpub : t'.pub = t.pub) (hst : t'.started = t.started) (hu : t'.under = t.under)
    (hgot : t'.got = t.got) (htook : ∀ k, k ≠ i → t'.took k = t.took k)
    (hsent : ∀ k row m, t.sent k row = some m → t'.sent k row = some m)
    (h2 : (t'.took i .digits).isSome → (t'.sent i .nonce).isSome)
    (h3 : (t'.took i .nonce).isSome → (t'.took i .digits).isSome ∧ (t'.took i .rounding).isSome ∧
      ∀ v, t'.viewOf Γ i = some v → Passes t'.d Γ.t (t'.chalOf Γ i) v → (t'.sent i .mask).isSome)
    (h4 : B.honest = true → ∀ row M, t'.took i row = some M → (t.sum B.S row).map Prod.fst = some M) :
    AttMore Γ A X b a B t' := by
  have grow : ∀ k row, (t.sent k row).isSome → (t'.sent k row).isSome := fun k row hk => by
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hk
    rw [hsent k row m hm]; rfl
  have hsum : ∀ row, t'.sum B.S row = t.sum B.S row := fun row => by simp only [Attempt.sum, hgot, hpub]
  refine ⟨by rw [hd]; exact h.rows, by rw [hpub, hsg, hco]; exact h.pub, fun k hk => ?_, fun k hk => ?_,
    fun hh k row M hk => ?_, fun j row m hm hj => hsent j row m (h.got j row m (hgot ▸ hm) hj),
    fun β hβ => h.started β (hst ▸ hβ)⟩
  · by_cases e : k = i
    · subst e; exact h2 hk
    · rw [htook k e] at hk; exact grow k _ (h.two k hk)
  · by_cases e : k = i
    · subst e; exact h3 hk
    · have hc : t'.chalOf Γ k = t.chalOf Γ k := by simp only [Attempt.chalOf, hd, hu, htook k e]
      have hv : t'.viewOf Γ k = t.viewOf Γ k := by simp only [Attempt.viewOf, hc, hd, htook k e]
      rw [htook k e] at hk ⊢
      obtain ⟨k1, k2, k3⟩ := h.three k hk
      exact ⟨k1, k2, fun v h1 h2 => grow k _ (k3 v (hv ▸ h1) (by rw [← hc, ← hd]; exact h2))⟩
  · rw [hsum]
    by_cases e : k = i
    · subst e; exact h4 hh row M hk
    · rw [htook k e] at hk; exact h.took hh k row M hk

theorem received_sum {row : Row} {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} (hr : received B t row i s₀ = some s)
    (hh : B.honest = true) : (t.sum B.S row).map Prod.fst = some s.1 := by
  unfold received at hr
  rw [if_pos hh] at hr
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hr
  rw [hs']; rfl

theorem take_took_ne (t : Attempt N r) {i k : Fin N} (row : Row) (M : Vec 6 Fq) (e : k ≠ i) :
    (t.take i row M).took k = t.took k := update_of_ne e _ _

/-- **Each move keeps the second invariant.** -/
theorem More.move {z z' : State N r × Hidden} (hR : Real Γ sh z.1) (h : More Γ A z) (hm : Move Γ A sh z z') :
    More Γ A z' := by
  cases hm with
  | stay => exact h
  | batch st X S honest sg co hS =>
    intro b B hb
    dsimp only at hb
    rw [List.getElem?_append] at hb
    split at hb
    · exact h b B hb
    · rw [List.getElem?_singleton] at hb
      split at hb
      · cases hb
        exact ⟨fun a t ha => by simp at ha, fun v x hx => by simp at hx, fun _ i β hβ => by simp at hβ,
          List.Pairwise.nil, fun _ => Or.inl rfl⟩
      · cases hb
  | @prepare st X b B hb hn d sg co xi u e he =>
    have k := h b B hb
    refine h.set (fun b' a hb' => update_of_ne (by simp [hb']) _ _) ⟨fun a t ha => ?_, k.cert, k.asked, k.order, fun i => ?_⟩
    · dsimp only at ha
      rw [List.getElem?_append] at ha
      split at ha
      · rename_i hl
        exact (k.att a t ha).congr (update_of_ne (by simp; omega) _ _) rfl rfl rfl rfl (fun _ h => h)
          fun β hβ => ((k.att a t ha).started β hβ).2.2
      · rw [List.getElem?_singleton] at ha
        split at ha
        · cases ha
          obtain rfl : a = B.attempts.length := by omega
          exact ⟨⟨xi, u, e, he, update_self ..⟩, by rw [update_self]; rfl, fun _ h => by simp at h,
            fun _ h => by simp at h, fun _ _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
        · cases ha
    · rcases k.top i with k | ⟨a, t, ha, k⟩
      · exact Or.inl k
      · exact Or.inr ⟨a, t, by
          dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, k⟩
  | @request st X b B hb β hh hc hf =>
    have k := h b B hb
    refine h.set (fun _ _ _ => rfl) ⟨fun a t ha => ?_, k.cert, fun hh i β' hβ' => List.mem_cons_of_mem _ (k.asked hh i β' hβ'),
      List.Pairwise.cons hc k.order, k.top⟩
    refine (k.att a t ha).congr rfl rfl rfl rfl rfl (fun _ h => h) fun β₀ h₀ β' hβ' => ?_
    cases hβ'
    exact Or.inr (hf a t ha (by rw [h₀]; rfl))
  | @bind st X b B hb j β hq =>
    have k := h b B hb
    refine h.set (fun _ _ _ => rfl) ⟨fun a t ha => ?_, k.cert, fun hh i β' hβ' => ?_, k.order, k.top⟩
    · refine (k.att a t ha).congr rfl rfl rfl rfl rfl (fun β₀ h₀ i hi => ?_) fun β hβ => ((k.att a t ha).started β hβ).2.2
      have := h₀ i hi
      by_cases e : i = j
      · subst e; simp [this]
      · simp [update_of_ne e, this]
    · by_cases e : i = j
      · subst e
        simp only [update_self, List.mem_cons] at hβ'
        rcases hβ' with rfl | hβ'
        · exact hq hh
        · exact k.asked hh i β' hβ'
      · simp only [update_of_ne e] at hβ'; exact k.asked hh i β' hβ'
  | @start st X b a B t hfd β hh hs hq hbd hf =>
    have k := (h b B (find_some hfd).1).att a t (find_some hfd).2
    refine h.put hfd ⟨k.rows, k.pub, k.two, k.three, k.took, k.got, fun β₀ h₀ => ?_⟩ rfl
    cases h₀
    exact ⟨hf, hbd, fun β' hβ' => Or.inl (Option.some.inj (hq.symm.trans hβ'))⟩
  | @first st X b a B t hfd j β hu m =>
    obtain ⟨hb, ha⟩ := find_some hfd
    have kB := h b B hb
    have k := kB.att a t ha
    have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
    have hsj : ∀ row, t.sent j row = none := fun row => by
      cases e : t.sent j row with
      | none => rfl
      | some m => have := (hA.sent j row m e).2.2.1; simp [hu] at this
    have grow : ∀ i row m', t.sent i row = some m' → (t.send j .digits m).sent i row = some m' := fun i row m' e => by
      have : i ≠ j := by rintro rfl; simp [hsj] at e
      simp [send_sent, this, e]
    have grow' : ∀ i row, (t.sent i row).isSome → ((t.send j .digits m).sent i row).isSome := fun i row e => by
      obtain ⟨m', e⟩ := Option.isSome_iff_exists.1 e
      rw [grow i row m' e]; rfl
    refine h.set (fun _ _ _ => rfl) (kB.put ha _ ⟨k.rows, k.pub, fun i hi => grow' i _ (k.two i hi), fun i hi => ?_,
      k.took, fun i row m' e hi => grow i row m' (k.got i row m' e hi), k.started⟩ (fun i hi => ?_) fun i => ?_)
    · obtain ⟨k1, k2, k3⟩ := k.three i hi
      have e : i ≠ j := by rintro rfl; have := k.two i k1; simp [hsj] at this
      refine ⟨k1, k2, fun v h1 h2 => grow' i _ (k3 v ?_ ?_)⟩
      · simp only [Attempt.viewOf, Attempt.chalOf, update_of_ne e] at h1 ⊢; exact h1
      · simp only [Attempt.chalOf, update_of_ne e] at h2 ⊢; exact h2
    · by_cases e : i = j
      · subst e; simp
      · simpa [update_of_ne e] using hi
    · by_cases e : i = j
      · subst e
        simp only [update_self]
        rcases le_total (B.top i) (a + 1) with l | l
        · exact Or.inr ⟨by rw [max_eq_right l], rfl⟩
        · exact Or.inl (max_eq_left l)
      · exact Or.inl (update_of_ne e _ _)
  | @second st X b a B t hfd i s₀ s hr htk m₂ m₃ =>
    obtain ⟨hb, ha⟩ := find_some hfd
    have k := (h b B hb).att a t ha
    have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
    refine h.put hfd (k.signer i rfl rfl rfl rfl rfl rfl rfl (fun _ e => take_took_ne t _ _ e) (fun j row m e => ?_)
      (fun _ => by simp [send_sent]) (fun e => ?_) fun hh row M e => ?_) rfl
    · have : ¬ (j = i ∧ row ≠ .digits) := by
        rintro ⟨rfl, hrow⟩
        have := (hA.sent j row m e).2.2.2.1 hrow
        simp [htk] at this
      have h2 : ¬ (j = i ∧ row = .nonce) := fun ⟨a, b⟩ => this ⟨a, by simp [b]⟩
      have h3 : ¬ (j = i ∧ row = .rounding) := fun ⟨a, b⟩ => this ⟨a, by simp [b]⟩
      rw [send_sent, if_neg h3, send_sent, if_neg h2]; exact e
    · have : (t.took i .nonce).isSome := by simpa [send_took, take_took] using e
      have := (k.three i this).1
      simp [htk] at this
    · simp only [send_took, take_took, true_and] at e
      split at e
      · rename_i er; subst er; cases e; exact received_sum hr hh
      · exact k.took hh i row M e
  | @third st X b a B t hfd i E hE n₀ s₂ r₀ s₃ hr₂ hr₃ htk m₄ =>
    obtain ⟨hb, ha⟩ := find_some hfd
    have k := (h b B hb).att a t ha
    have hA := (hR b B hb).att t (List.mem_of_getElem? ha)
    refine h.put hfd (k.signer i rfl rfl rfl rfl rfl rfl rfl
      (fun _ e => (take_took_ne _ _ _ e).trans (take_took_ne t _ _ e)) (fun j row m e => ?_)
      (fun _ => ?_) (fun _ => ?_) fun hh row M e => ?_) rfl
    · have : ¬ (j = i ∧ row = .mask) := by
        rintro ⟨rfl, rfl⟩
        have := (hA.sent j .mask m e).2.2.2.2 rfl
        simp [htk] at this
      rw [send_sent, if_neg this]; exact e
    · simpa [send_sent, take_sent] using k.two i (by simp [hE])
    · exact ⟨by simp [send_took, take_took, hE], by simp [send_took, take_took], fun _ _ _ => by simp [send_sent]⟩
    · simp only [send_took, take_took, true_and] at e
      split at e
      · rename_i er; subst er; cases e; exact received_sum hr₃ hh
      · split at e
        · rename_i er; subst er; cases e; exact received_sum hr₂ hh
        · exact k.took hh i row M e
  | @reject st X b a B t hfd i E hE n₀ s₂ r₀ s₃ hr₂ hr₃ htk hp =>
    obtain ⟨hb, ha⟩ := find_some hfd
    have k := (h b B hb).att a t ha
    refine h.put hfd (k.signer i rfl rfl rfl rfl rfl rfl rfl
      (fun _ e => (take_took_ne _ _ _ e).trans (take_took_ne t _ _ e)) (fun j row m e => e)
      (fun _ => k.two i (by simp [hE])) (fun _ => ?_) fun hh row M e => ?_) rfl
    · refine ⟨by simp [take_took, hE], by simp [take_took], fun v h1 h2 => absurd ?_ hp⟩
      rw [take_chalOf _ _ (by decide), take_chalOf _ _ (by decide)] at h2
      simp only [Attempt.viewOf] at h1
      rw [take_chalOf _ _ (by decide), take_chalOf _ _ (by decide)] at h1
      simp [take_took, hE] at h1
      subst h1
      exact h2
    · simp only [take_took, true_and] at e
      split at e
      · rename_i er; subst er; cases e; exact received_sum hr₃ hh
      · split at e
        · rename_i er; subst er; cases e; exact received_sum hr₂ hh
        · exact k.took hh i row M e
  | @fourth st X b a B t hfd i s₀ s hr =>
    obtain ⟨hb, ha⟩ := find_some hfd
    have k := (h b B hb).att a t ha
    refine h.put hfd (k.signer i rfl rfl rfl rfl rfl rfl rfl (fun _ e => take_took_ne t _ _ e) (fun j row m e => e)
      (fun e => k.two i (by simpa [take_took] using e)) (fun e => ?_) fun hh row M e => ?_) rfl
    · obtain ⟨k1, k2, k3⟩ := k.three i (by simpa [take_took] using e)
      refine ⟨by simpa [take_took] using k1, by simpa [take_took] using k2, fun v h1 h2 => k3 v ?_ ?_⟩
      · simp only [Attempt.viewOf] at h1 ⊢
        rw [take_chalOf _ _ (by decide)] at h1
        simp only [take_took, reduceCtorEq, and_false, if_false] at h1
        exact h1
      · rw [take_chalOf _ _ (by decide)] at h2; exact h2
    · simp only [take_took, true_and] at e
      split at e
      · rename_i er; subst er; cases e; exact received_sum hr hh
      · exact k.took hh i row M e
  | @deliver st X b a B t hfd j row m hg hm =>
    have k := (h b B (find_some hfd).1).att a t (find_some hfd).2
    have hgot : ∀ i row', update t.got j (update (t.got j) row (some m)) i row' =
        if i = j ∧ row' = row then some m else t.got i row' := fun i row' => by
      by_cases e : i = j
      · subst e; by_cases e' : row' = row
        · subst e'; simp
        · simp [e']
      · simp [e]
    have grows : AGrows t { t with got := update t.got j (update (t.got j) row (some m)) } :=
      ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun i row' m' e => by
        change update t.got j _ i row' = _
        rw [hgot, if_neg]
        · exact e
        · rintro ⟨rfl, rfl⟩; rw [hg] at e; cases e⟩
    refine h.put hfd ⟨k.rows, k.pub, k.two, k.three, fun hh i row' M e => ?_, fun i row' m' e hi => ?_, k.started⟩ rfl
    · obtain ⟨s, hs, e'⟩ := Option.map_eq_some_iff.1 (k.took hh i row' M e)
      rw [grows.sum hs, ← e']; rfl
    · change update t.got j _ i row' = _ at e
      rw [hgot] at e
      split at e
      · rename_i er; obtain ⟨rfl, rfl⟩ := er; cases e; exact hm hi
      · exact k.got i row' m' e hi
  | @drop st X b B hb i x hx =>
    have k := h b B hb
    refine h.set (fun _ _ _ => rfl) ⟨fun a t ha => (k.att a t ha).congr rfl rfl rfl rfl rfl (fun _ h => h)
      fun β hβ => ((k.att a t ha).started β hβ).2.2, fun v y hy => ?_, k.asked, k.order, k.top⟩
    by_cases e : v = some i
    · subst e; simp only [update_self, Option.some.injEq] at hy; subst hy; simp [hx]
    · simp only [update_of_ne e] at hy; exact k.cert v y hy
  | @close st X b B hb x hx =>
    have k := h b B hb
    refine h.set (fun _ _ _ => rfl) ⟨fun a t ha => (k.att a t ha).congr rfl rfl rfl rfl rfl (fun _ h => h)
      fun β hβ => ((k.att a t ha).started β hβ).2.2, fun v y hy => ?_, k.asked, k.order, k.top⟩
    by_cases e : v = none
    · subst e; simp only [update_self, Option.some.injEq] at hy; subst hy; simp [hx]
    · simp only [update_of_ne e] at hy; exact k.cert v y hy

/-! ## The ends of runs -/

/-- What holds at the end of each run. -/
structure Reach (f : Final N r) : Prop where
  real : Real f.Γ f.share f.st
  more : More f.Γ f.Γ.a.2 (f.st, f.X)
  few : f.Γ.C.card < f.Γ.T
  key : f.s ∈ Stock.key.support
  t : f.Γ.t = image f.Γ.a.2 f.s
  share : ∃ coef : Fin (f.Γ.T - 1) → Vec 5 Fq, f.share = Layer.shamir (modq f.s.1) coef

theorem law_bind_le {α : Type} {p : Prog Empty (fun _ => Unit) α} {P : α → Prop} (hp : Always P p)
    {f g : α → Prog Empty (fun _ => Unit) Prop} (h : ∀ a, P a → LowerBounds.Exact.law (f a) True ≤ LowerBounds.Exact.law (g a) True) :
    LowerBounds.Exact.law (p >>= f) True ≤ LowerBounds.Exact.law (p >>= g) True := by
  rw [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_bind, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ (LowerBounds.Exact.law p).support
  · exact mul_le_mul_right (h a (hp.law a ha)) _
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]

theorem law_pure_le {P P' : Prop} (h : P → P') :
    LowerBounds.Exact.law (pure P : Prog Empty (fun _ => Unit) Prop) True ≤
      LowerBounds.Exact.law (pure P' : Prog Empty (fun _ => Unit) Prop) True := by
  rw [LowerBounds.Exact.law_pure, LowerBounds.Exact.law_pure, PMF.pure_apply, PMF.pure_apply]
  split
  · rename_i e; rw [if_pos (eq_true (h (e ▸ trivial))).symm]
  · exact zero_le

/-- **An event that implies another at the end of each run is no more likely.** -/
theorem play_mono {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r) {goal goal' : Final N r → Prop}
    (hg : ∀ f : Final N r, f.Γ.T = T → Reach f → goal f → goal' f) :
    (W H expandA).Pr (play T F goal) ≤ (W H expandA).Pr (play T F goal') := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  change LowerBounds.Exact.law (play T F goal) True ≤ LowerBounds.Exact.law (play T F goal') True
  unfold play
  refine law_bind_le (Always.any _) fun a _ => law_bind_le (Always.sample _) fun s hs => ?_
  refine law_bind_le (Always.any _) fun Cx _ => ?_
  obtain ⟨C, x⟩ := Cx
  dsimp only
  by_cases hT : T ≤ C.card
  · rw [if_pos hT, if_pos hT]
  · rw [if_neg hT, if_neg hT]
    have hT' : (⟨H, a, image a.2 s, T, C⟩ : Setting N).C.card < (⟨H, a, image a.2 s, T, C⟩ : Setting N).T := not_le.1 hT
    refine law_bind_le (Always.any _) fun coef _ => ?_
    refine law_bind_le (Always.serve (I := fun z : State N r × Hidden =>
        Real ⟨H, a, image a.2 s, T, C⟩ (Layer.shamir (modq s.1) coef) z.1 ∧ More ⟨H, a, image a.2 s, T, C⟩ a.2 z) _
        (fun y z hz => ((Always.of_leaves (parties_real _ a.2 hT' y z hz.1)).and (parties_move _ a.2 y z)).mono
          fun _ k => ⟨k.1, hz.2.move hz.1 k.2⟩) _ _
        ⟨fun b B h => by simp at h, fun b B h => by simp at h⟩) fun res hres => ?_
    obtain ⟨out, st, X⟩ := res
    exact law_pure_le (hg _ rfl ⟨hres.1, hres.2, hT', hs, rfl, coef, rfl⟩)
end GyreHelped.Blame
