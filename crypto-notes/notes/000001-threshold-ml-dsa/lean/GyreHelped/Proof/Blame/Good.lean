import GyreHelped.Proof.Blame.GoodShows
import GyreHelped.Proof.Blame.EndsSign
import GyreHelped.Proof.Layer.Shamir
/-! # Public blame: an honest coordinator that takes only true messages

If each message that an honest coordinator took is the true one, then its sums are true and pass each signer's test. So no
certificate names it, no honest signer drops its batch, its signature verifies, and each honest signer pays what it owes. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (weight)

variable {N r : ℕ}

/-- The message is the true one, on the share and on the tag shares for the signers. -/
def TrueMsg (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (m : Msg N r) : Prop :=
  m.1 = (message B t j row c).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row c).2.1 i

/-- An honest coordinator took a message that is not the true one under its challenge. -/
def BadC (f : Final N r) : Prop := ∃ b a B t j row m, find f.st b a = some (B, t) ∧ B.honest = true ∧
  t.got j row = some m ∧ ¬ TrueMsg B t j row (t.chal0 f.Γ B.S) m

section Sums
variable {Γ : Setting N} {B : Batch N r} {t : Attempt N r} {row : Row} {M : Vec 6 Fq} {tags : Fin N → Tag r}
  {c : Fin 256 → ℤ}

theorem sum_true (hg : ∀ j m, t.got j row = some m → TrueMsg B t j row c m) (hs : t.sum B.S row = some (M, tags)) :
    M = t.pub.handed row + ∑ j ∈ B.S, (message B t j row c).1 ∧
      ∀ i ∈ B.S, tags i = ∑ j ∈ B.S, (message B t j row c).2.1 i := by
  unfold Attempt.sum at hs
  split at hs
  · rename_i hall
    have k : ∀ j ∈ B.S, TrueMsg B t j row c ((t.got j row).getD 0) := fun j hj => by
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hall j hj)
      rw [hm]; exact hg j m hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hs)
    refine ⟨h1.symm.trans (congrArg _ (Finset.sum_congr rfl fun j hj => (k j hj).1)), fun i hi => ?_⟩
    rw [← h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => (k j hj).2 i hi
  · cases hs

/-- A sum of true messages passes each signer's test. -/
theorem sum_passes {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq} (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X) (hg : ∀ j m, t.got j row = some m → TrueMsg B t j row c m)
    (hs : t.sum B.S row = some (M, tags)) {i : Fin N} (hi : i ∈ B.S) {c' : Fin 256 → ℤ}
    (hc : rowChal row c' = rowChal row c) : tags i = sumTag B t i row c' M := by
  obtain ⟨h1, h2⟩ := sum_true hg hs
  have e : sumTag B t i row c' M = sumTag B t i row c M := by simp only [sumTag, hc]
  rw [e, h2 i hi, h1]
  exact (sumTag_messages hpub hatt hi row c).symm

theorem received_of {i : Fin N} (hh : B.honest = true) (hs : t.sum B.S row = some (M, tags)) (s₀ : Vec 6 Fq × Tag r) :
    received B t row i s₀ = some (M, tags i) := by
  unfold received; rw [if_pos hh, hs]; rfl

theorem view0_some {S : Finset (Fin N)} {v : Gyre.Online.View} (h : t.view0 Γ S = some v) :
    ∃ s₁ s₂ s₃, t.sum S .digits = some s₁ ∧ t.sum S .nonce = some s₂ ∧ t.sum S .rounding = some s₃ ∧
      v = Γ.view t.d (t.chal0 Γ S) s₁.1 s₂.1 s₃.1 := by
  unfold Attempt.view0 at h
  cases h1 : t.sum S .digits with
  | none => simp [h1] at h
  | some s₁ =>
  cases h2 : t.sum S .nonce with
  | none => simp [h1, h2] at h
  | some s₂ =>
  cases h3 : t.sum S .rounding with
  | none => simp [h1, h2, h3] at h
  | some s₃ => exact ⟨s₁, s₂, s₃, rfl, rfl, rfl, by simpa [h1, h2, h3, eq_comm] using h⟩

/-- A started attempt is in one of the states, by the definitions. -/
theorem states (S : Finset (Fin N)) (hs : t.started.isSome) : (t.signature Γ S).isSome ∨
    (∃ v, t.view0 Γ S = some v ∧ ¬ Passes t.d Γ.t (t.chal0 Γ S) v) ∨ ∃ j ∈ S, ∃ row, t.Due Γ S row ∧ t.got j row = none := by
  by_contra hn
  rw [not_or, not_or] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have all : ∀ row, t.Due Γ S row → ∃ s, t.sum S row = some s := fun row hd =>
    Option.isSome_iff_exists.1 (sum_isSome.2 fun j hj => Option.isSome_iff_ne_none.2 fun e => n3 ⟨j, hj, row, hd, e⟩)
  obtain ⟨s₁, h1⟩ := all .digits hs
  have d : (t.sum S .digits).isSome := by rw [h1]; rfl
  obtain ⟨s₂, h2⟩ := all .nonce d
  obtain ⟨s₃, h3⟩ := all .rounding d
  have hv : t.view0 Γ S = some (Γ.view t.d (t.chal0 Γ S) s₁.1 s₂.1 s₃.1) := by simp [Attempt.view0, h1, h2, h3]
  obtain ⟨s₄, h4⟩ := all .mask ⟨_, hv, not_not.1 fun e => n2 ⟨_, hv, e⟩⟩
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hs
  exact n1 (by simp [Attempt.signature, hβ, hv, h4])
end Sums

variable {f : Final N r}

theorem true_of_not_badC (hn : ¬ BadC f) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find f.st b a = some (B, t))
    (hh : B.honest = true) (row : Row) (j : Fin N) (m : Msg N r) (hm : t.got j row = some m) :
    TrueMsg B t j row (t.chal0 f.Γ B.S) m := not_not.1 fun e => hn ⟨b, a, B, t, j, row, m, hfd, hh, hm, e⟩

/-- **A certificate names an honest coordinator only if it took a false message.** -/
theorem badC_of_framesCoord (hR : Real f.Γ f.share f.st) (h : f.FramesCoord) : BadC f := by
  by_contra hn
  obtain ⟨x, B, hb, hh, hj⟩ := h
  unfold judge at hj
  split at hj
  · rename_i hvf
    obtain ⟨hv, hf⟩ := hvf
    cases x with
    | share => simp [Stmt.author] at hj
    | sum b a row c i M tag =>
      obtain ⟨B', t, hfd, hi, hne⟩ := hf
      obtain ⟨hb', ha⟩ := find_some hfd
      obtain rfl : B' = B := Option.some.inj (hb'.symm.trans hb)
      obtain ⟨tags, hs, rfl, rfl⟩ := hv B' t hfd hh
      obtain ⟨X, hX⟩ := ((hR b B' hb').att t (List.mem_of_getElem? ha)).pub
      exact hne (sum_passes (hR b B' hb').pub hX (true_of_not_badC hn hfd hh row) hs hi (rowChal_idem _ _))
  · cases hj

/-- With true messages no honest signer drops a batch of an honest coordinator. -/
theorem no_drop (h : Reach f) (hn : ¬ BadC f) {b : ℕ} {B : Batch N r} (hb : f.st[b]? = some B) (hh : B.honest = true)
    (i : Fin N) : B.cert (some i) = none := by
  cases e : B.cert (some i) with
  | none => rfl
  | some x =>
    refine absurd (badC_of_framesCoord h.real ⟨x, B, ?_, hh, ?_⟩) hn
    · rw [((h.real b B hb).cert _ x e).1]; exact hb
    · rw [convicts_of h.real B (List.mem_of_getElem? hb) _ x e, ((h.more b B hb).cert _ x e).2 (by simp)]

theorem head_eq {l : List Binding} (h : l.Pairwise fun x y => y.counter < x.counter) {β β' : Binding}
    (hβ : l.head? = some β) (hβ' : β' ∈ l) (hc : β.counter ≤ β'.counter) : β' = β := by
  by_contra e
  have := head_max h hβ hβ'
  rcases pairwise_ne h hβ' (List.mem_of_mem_head? hβ) e with k | k <;> omega

/-- With true messages each attempt of an honest coordinator is in good order. -/
theorem inOrder_of (h : Reach f) (hN : N < q) (hn : ¬ BadC f) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hb : f.st[b]? = some B) (ha : B.attempts[a]? = some t) (hh : B.honest = true) : f.InOrder b a B t := by
  have hfd := find_of hb ha
  have hB := h.real b B hb
  have hA := hB.att t (List.mem_of_getElem? ha)
  have kB := h.more b B hb
  have k := kB.att a t ha
  have tr := true_of_not_badC hn hfd hh
  have nd := no_drop h hn hb hh
  have hne := hB.nonempty h.few
  have truth : ∀ row M tags, t.sum B.S row = some (M, tags) → M = f.truth b a row (t.chal0 f.Γ B.S) := by
    intro row M tags hs
    obtain ⟨coef, hcoef⟩ := h.share
    have hc : #B.S = f.Γ.T - 1 + 1 := by have := h.few; rw [hB.card]; omega
    rw [(sum_true (tr row) hs).1, sum_messages hB.pub k.pub, hcoef, Layer.lagrange hN hc]
    rfl
  have pass : ∀ row M tags, t.sum B.S row = some (M, tags) → ∀ i ∈ B.S, ∀ c,
      rowChal row c = rowChal row (t.chal0 f.Γ B.S) → tags i = sumTag B t i row c M :=
    fun row M tags hs i hi c hc => sum_passes hB.pub k.pub (tr row) hs hi hc
  refine ⟨fun j row m hm => tr row j m hm, truth, fun hs => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · rcases states (Γ := f.Γ) B.S hs with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  · unfold Attempt.signature at hx
    cases hβ : t.started with
    | none => simp [hβ] at hx
    | some β =>
    cases hv : t.view0 f.Γ B.S with
    | none => simp [hβ, hv] at hx
    | some v =>
    cases h4 : t.sum B.S .mask with
    | none => simp [hβ, hv, h4] at hx
    | some s₄ =>
    obtain rfl : f.Γ.sign β.msg (t.chal0 f.Γ B.S) v s₄.1 = x := by simpa [hβ, hv, h4] using hx
    obtain ⟨j, hj⟩ := hne
    obtain ⟨v', hv', hp⟩ := (hA.got hh j .mask (sum_isSome.1 (by rw [h4]; rfl) j hj)).2
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    obtain ⟨s₁, s₂, s₃, h1, h2, h3, rfl⟩ := view0_some hv
    obtain ⟨xi, u, e, he, hX⟩ := k.rows
    have tr' : ∀ row (s : Vec 6 Fq × (Fin N → Tag r)), t.sum B.S row = some s →
        s.1 = trueSum (drawnRows f.Γ.a.2 t.d xi u e) (modq f.s.1) row (t.chal0 f.Γ B.S) := fun row s e => by
      rw [← hX]; exact truth row s.1 s.2 e
    exact verifies_true f.Γ h.key h.t t.d xi u he β (by rw [Attempt.chal0, hβ, h1]; rfl) (tr' _ _ h1) (tr' _ _ h2)
      (tr' _ _ h3) (tr' _ _ h4) hp
  · obtain ⟨hiS, hiC⟩ := mem_sdiff.1 hi
    have sent : ∀ row s, t.sum B.S row = some s → ∃ m, t.sent i row = some m := fun row s hs => by
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (sum_isSome.1 (by rw [hs]; rfl) i hiS)
      exact ⟨m, k.got i row m hm hiC⟩
    have chal : (t.under i).isSome → (t.took i .digits).isSome → t.chalOf f.Γ i = t.chal0 f.Γ B.S := fun hu ht => by
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 ht
      rw [Attempt.chalOf, Attempt.chal0, hA.coord hh i hu, hA.coordTook hh i E hE, hE]
    refine ⟨fun β hs hq hβ h1 => ?_, fun hd h2 s₀ => ?_, fun hd h4 n₀ r₀ => ?_, fun hd h4 s₀ => ?_,
      fun row hd hs hg hc m₀ => ?_⟩
    · have hhead : (B.bindings i).head? = some β := by
        cases e : (B.bindings i).head? with
        | none => rw [List.head?_eq_none_iff] at e; simp [e] at hβ
        | some β' =>
          rw [head_eq kB.order hq (kB.asked hh i β' (List.mem_of_mem_head? e)) (head_max (hB.order i) e hβ)]
      refine shows_first hfd hhead ⟨hi, nd i, ?_, (k.started β hs).1, (k.started β hs).2.1, fun _ => hs⟩
      cases e : t.under i with
      | none => rfl
      | some _ => have := (hA.under i (by rw [e]; rfl)).2; simp [h1] at this
    · obtain ⟨⟨E, tags⟩, h1⟩ := Option.isSome_iff_exists.1 (show (t.sum B.S .digits).isSome from hd)
      obtain ⟨m, hm⟩ := sent _ _ h1
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (hA.sent i _ m hm).2.2.1
      refine shows_second hfd hβ (received_of hh h1 s₀) ⟨nd i, ?_⟩
        (pass _ _ _ h1 i hiS 0 (by rw [rowChal_ne (by decide), rowChal_ne (by decide)]))
      cases e : t.took i .digits with
      | none => rfl
      | some _ => have := k.two i (by rw [e]; rfl); simp [h2] at this
    · obtain ⟨v, hv, hp⟩ := hd
      obtain ⟨⟨E, t₁⟩, ⟨M₂, t₂⟩, ⟨M₃, t₃⟩, h1, h2, h3, rfl⟩ := view0_some hv
      obtain ⟨m, hm⟩ := sent _ _ h2
      obtain ⟨-, -, hu, htd, -⟩ := hA.sent i _ m hm
      have htd := htd (by decide)
      have hc := chal hu htd
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
      have same : ∀ row M M' tags, t.took i row = some M → t.sum B.S row = some (M', tags) → M = M' :=
        fun row M M' tags e e' => by
          have := k.took hh i row M e
          rw [e'] at this
          exact (Option.some.inj this).symm
      obtain ⟨E', hE⟩ := Option.isSome_iff_exists.1 htd
      obtain rfl := same _ _ _ _ hE h1
      refine shows_third hfd hβ hE (received_of hh h2 n₀) (received_of hh h3 r₀) ⟨nd i, ?_⟩
        (pass _ _ _ h2 i hiS _ (by rw [hc])) (pass _ _ _ h3 i hiS _ (by rw [hc])) (by rw [hc]; exact hp)
      cases e : t.took i .nonce with
      | none => rfl
      | some M =>
        obtain ⟨-, k2, k3⟩ := k.three i (by rw [e]; rfl)
        obtain ⟨M', e'⟩ := Option.isSome_iff_exists.1 k2
        obtain rfl := same _ _ _ _ e h2
        obtain rfl := same _ _ _ _ e' h3
        have := k3 (f.Γ.view t.d (t.chalOf f.Γ i) E' M M') (by simp [Attempt.viewOf, hE, e, e']) (by rw [hc]; exact hp)
        simp [h4] at this
    · obtain ⟨⟨M, tags⟩, hs⟩ := Option.isSome_iff_exists.1 hd
      obtain ⟨m, hm⟩ := sent _ _ hs
      obtain ⟨-, -, hu, -, hn2⟩ := hA.sent i _ m hm
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
      obtain ⟨k1, k2, -⟩ := k.three i (hn2 rfl)
      obtain ⟨E, e1⟩ := Option.isSome_iff_exists.1 k1
      obtain ⟨M₂, e2⟩ := Option.isSome_iff_exists.1 (hn2 rfl)
      obtain ⟨M₃, e3⟩ := Option.isSome_iff_exists.1 k2
      exact shows_fourth hfd hβ hm (v := f.Γ.view t.d (t.chalOf f.Γ i) E M₂ M₃) (by simp [Attempt.viewOf, e1, e2, e3])
        (received_of hh hs s₀) ⟨nd i, h4⟩ (pass _ _ _ hs i hiS 0 (by rw [rowChal_ne (by decide), rowChal_ne (by decide)]))
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨-, e, hu, htd, -⟩ := hA.sent i row m hm
      have hc' : rowChal row (t.chalOf f.Γ i) = rowChal row (t.chal0 f.Γ B.S) := by
        by_cases er : row = .nonce
        · rw [chal hu (htd (by rw [er]; decide))]
        · rw [rowChal_ne er, rowChal_ne er]
      refine shows_deliver hfd hiC hc' hm ⟨hh, hc, hiS, hd, hg⟩ ?_ m₀
      have := shareTag_message hB.pub k.pub hiS row (rowChal row (t.chalOf f.Γ i))
      rw [message_rowChal, ← e, hc'] at this
      exact this.symm

/-- **With true messages all is in good order.** -/
theorem good_of (h : Reach f) (hN : N < q) (hn : ¬ BadC f) : f.Good := by
  intro b B hb hh
  have hB := h.real b B hb
  have kB := h.more b B hb
  refine ⟨no_drop h hn hb hh, fun x hx => ?_, fun i hi β hq hβ => ?_, fun a t ha => inOrder_of h hN hn hb ha hh⟩
  · have hj := convicts_of h.real B (List.mem_of_getElem? hb) _ x hx
    cases e : x.author with
    | none => exact absurd rfl ((kB.cert _ x hx).1 e)
    | some j =>
      rw [e] at hj
      exact ⟨j, not_not.1 fun hC => not_framesHolder h.real x j hC hj, hj⟩
  · refine shows_bind hb ⟨hi, no_drop h hn hb hh i, fun _ => List.mem_of_mem_head? hq, fun β' hβ' => ?_, ?_⟩
    · exact not_le.1 fun l => hβ (head_eq kB.order hq (kB.asked hh i β' hβ') l ▸ hβ')
    · rcases kB.top i with e | ⟨a, t, ha, hu, e⟩
      · rw [e]; exact Nat.zero_le _
      · obtain ⟨β₀, h₀⟩ := Option.isSome_iff_exists.1 hu
        have hs : t.started = some β₀ := ((hB.att t (List.mem_of_getElem? ha)).coord hh i hu).symm.trans h₀
        rcases ((kB.att a t ha).started β₀ hs).2.2 β hq with rfl | l
        · exact absurd (hB.bound a t ha i β₀ h₀).1 hβ
        · omega

section Play
variable {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r)
/-- **Disorder under an honest coordinator is no more likely than a false message that it takes.** -/
theorem good_le (hN : N < q) : (W H expandA).Pr (play T F fun f => ¬ f.Good) ≤ (W H expandA).Pr (play T F BadC) :=
  play_mono T F fun _ _ h hg => not_not.1 fun hn => hg (good_of h hN hn)
/-- **A certificate against an honest coordinator is no more likely than a false message that it takes.** -/
theorem framesCoord_le : (W H expandA).Pr (play T F Final.FramesCoord) ≤ (W H expandA).Pr (play T F BadC) :=
  play_mono T F fun _ _ h => badC_of_framesCoord h.real
end Play

/-- **Soundness**, from a bound on false messages that an honest coordinator takes. -/
theorem soundness_of (hC : ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r),
    F.Bounds nb n → (W H expandA).Pr (play T F BadC) ≤ nb / (q : ℝ) ^ r) : Soundness :=
  fun H expandA N r T nb n F hF => ⟨framesHolder_zero T F, (framesCoord_le T F).trans (hC H expandA N r T nb n F hF)⟩
end GyreHelped.Blame
