import OneRound.TicketsProofCouple

/-! The probability of the events (i) to (iv) in the simulation. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed
local notation "Book'" => Book X Server W V Key C I T L
local notation "World'" => World Y W V Key D I T L M

variable (F) in
/-- `ω'` agrees with `ω` on what the simulation has read up to `b`. -/
structure Same (b : Book') (ω ω' : World') : Prop where
  O : ω'.O = ω.O
  σ : ω'.σ = ω.σ
  c : ω'.c = ω.c
  CK : ω'.CK = ω.CK
  e : ω'.e = ω.e
  H₁ : ∀ p, .h₁ p ∈ b.asked → ω'.H₁ p = ω.H₁ p
  H₂ : ∀ p, .h₂ p ∈ b.asked → ω'.H₂ p = ω.H₂ p
  salt : ∀ k n z, z ∈ b.session k (.inl n) → ω'.tab F k (.inl z) = ω.tab F k (.inl z)
  answer : ∀ k z d, (k, .digest z d, true) ∈ b.requests → ω'.tab F k (.inr (z, d)) = ω.tab F k (.inr (z, d))

variable {m₀ : I} {b : Book X Server W V Key C I T L}

theorem Same.read {ω ω' : World'} {x : (𝒢).Move} (h : Same F (b.step (ω.sim F m₀) x).2 ω ω') :
    Same F b ω ω' ∧ b.step (ω'.sim F m₀) x = b.step (ω.sim F m₀) x := by
  have le := b.le_step (v := ω.sim F m₀) x
  have corrupt (k) (hk : k ∈ M) (i) : ω'.tab F k i = ω.tab F k i := by rw [tab_corrupt hk, tab_corrupt hk, h.O, h.σ]
  refine ⟨⟨h.O, h.σ, h.c, h.CK, h.e, fun p hp => h.H₁ p (le.asked hp), fun p hp => h.H₂ p (le.asked hp),
    fun k n z hz => h.salt k n z (le.session _ _ hz), fun k z d hr => h.answer k z d (le.requests hr)⟩,
    step_congr ⟨congrArg Prod.fst h.CK, h.c, congrFun h.O, h.H₁, h.H₂, h.salt, h.answer,
      fun c a m _ => congrFun h.e _⟩ fun c m' a m d _ _ => ?_⟩
  have prescribed : ω'.Prescribed F a ↔ ω.Prescribed F a :=
    forall₂_congr fun k hk => by simp only [Tickets.salt, corrupt k hk]
  simp only [World.sim, prescribed, h.CK, sum_congr rfl fun k hk => corrupt k (mem_inter.1 hk).2 _]

section Bets
variable {U : Finset (World Y W V Key D I T L M)} (closed : ∀ ω ∈ U, ∀ ω', Same F b ω ω' → ω' ∈ U)

include closed

theorem bet_s (g : World' → V) (hg : ∀ ω v, g { ω with s := v } = g ω) :
    count U (fun ω => ω.s = g ω) ≤ 1 / Fintype.card V * #U := by
  simpa using count_le (q := fun _ => True) (p := fun ω => ω.s = g ω) (·.s) (fun ω v => { ω with s := v }) 1
    (fun ω hω _ v => ⟨closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩, trivial⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun ω _ => ⟨{g ω}, by simp, by simp [hg]⟩

theorem bet_pw (g : World' → W → Prop) (hg : ∀ ω pw, g { ω with pw := pw } = g ω) :
    count U (fun ω => ∀ w, g ω w ↔ w = word ω.pw) ≤ 1 / Fintype.card D * #U := by
  simpa using count_le (q := fun _ => True) (p := fun ω => ∀ w, g ω w ↔ w = word ω.pw) (·.pw)
    (fun ω v => { ω with pw := v }) 1
    (fun ω hω _ v => ⟨closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩, trivial⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun ω _ =>
    ⟨univ.filter fun v => ∀ w, g ω w ↔ w = word v, card_le_one.2 fun a ha a' ha' =>
      word.injective (((mem_filter.1 ha').2 _).1 (((mem_filter.1 ha).2 _).2 rfl)), by simp [hg]⟩

theorem bet_salt {p : Salted Server W V T L} (hidden : ¬ b.Exposed M p.1) :
    count U (·.Salted F p) ≤ 1 / Fintype.card V * #U := by
  obtain ⟨k, hk, hkM, unread⟩ : ∃ k ∈ p.1.1.1, k ∉ M ∧ ∀ n, p.1 ∉ b.session k (.inl n) := by
    simpa [Book.Exposed] using hidden
  let i : ↥Mᶜ × Input Server V T L := (⟨k, mem_compl.2 hkM⟩, .inl p.1)
  have other (ω : World') (v k' x) (h : (k', x) ≠ (k, .inl p.1)) :
      World.tab F { ω with f := Function.update ω.f i v } k' x = ω.tab F k' x := by
    by_cases hk' : k' ∈ M
    · rw [tab_corrupt hk', tab_corrupt hk']
    · rw [tab_honest hk', tab_honest hk']
      exact Function.update_of_ne (by simpa [i] using h) ..
  simpa using count_le (q := fun _ => True) (p := (·.Salted F p)) (·.f i)
    (fun ω v => { ω with f := Function.update ω.f i v }) 1
    (fun ω hω _ v => ⟨closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun k' n z hz => other _ _ _ _ (by rintro ⟨⟩; exact unread n hz), fun _ _ _ _ => other _ _ _ _ (by simp)⟩, trivial⟩)
    (by simp) (by simp) fun ω _ => ⟨{(p.2.1 k).getD 0}, by simp, fun v h => by
      have h := h k hk hkM
      rw [tab_honest hkM] at h
      simp [h, i]⟩

theorem bet_H₁ (p : World' → Salted Server W V T L) (g : World' → V) (q : World' → Prop)
    (hp : ∀ ω H, p { ω with H₁ := H } = p ω) (hq : ∀ ω H, q { ω with H₁ := H } = q ω)
    (hq' : ∀ ω, q ω → .h₁ (p ω) ∉ b.asked)
    (hg : ∀ ω v, q ω → g { ω with H₁ := Function.update ω.H₁ (p ω) v } = g ω) :
    count U (fun ω => q ω ∧ ω.H₁ (p ω) = g ω) ≤ 1 / Fintype.card V * #U := by
  simpa using count_le (q := q) (p := fun ω => ω.H₁ (p ω) = g ω) (fun ω => ω.H₁ (p ω))
    (fun ω v => { ω with H₁ := Function.update ω.H₁ (p ω) v }) 1
    (fun ω hω h v => ⟨closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, fun p' hp' => Function.update_of_ne
        (by rintro rfl; exact hq' ω h hp') .., fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, by rwa [hq]⟩)
    (by simp [hp]) (by simp [hp]) fun ω h => ⟨{g ω}, by simp, by simp [hp, hg ω _ h]⟩

theorem bet_H₂ (p : World' → V × W) (hp : ∀ ω H, p { ω with H₂ := H } = p ω) :
    count U (fun ω => .h₂ (p ω) ∉ b.asked ∧ (ω.H₂ (p ω)).1 = ω.CK.1) ≤ 1 / Fintype.card V * #U := by
  have := count_le (q := fun ω => .h₂ (p ω) ∉ b.asked) (p := fun ω => (ω.H₂ (p ω)).1 = ω.CK.1) (fun ω => ω.H₂ (p ω))
    (fun ω v => { ω with H₂ := Function.update ω.H₂ (p ω) v }) (Fintype.card V)
    (fun ω hω h v => ⟨closed ω hω _ ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun p' hp' => Function.update_of_ne
        (by rintro rfl; exact h hp') .., fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, by rwa [hp]⟩)
    (by simp [hp]) (by simp [hp]) fun ω _ => ⟨{ω.CK.1} ×ˢ univ, by simp, by simp [hp]⟩
  rwa [Fintype.card_prod, Nat.cast_mul, div_mul_cancel_right₀ (by simp), ← one_div] at this

end Bets

noncomputable def weight (b : Book') : (𝒢).Move → ℝ
  | .query (.h₁ _) _ => 1 / Fintype.card V
  | .query (.h₂ _) _ => 1 / Fintype.card V + 1 / Fintype.card V
  | .request k n (.digest z d) => if b.Completes B M k n z d then 1 / Fintype.card D + 1 / Fintype.card V else 0
  | .advance c _ => if ∃ a m d, b.Runs c a m d then 1 / Fintype.card V + (1 / Fintype.card V + 1 / Fintype.card V) else 0
  | _ => 0

theorem bet (x : (𝒢).Move) {U : Finset World'} (closed : ∀ ω ∈ U, ∀ ω', Same F b ω ω' → ω' ∈ U) :
    count U (fun ω => Bad F word typed m₀ ω b x) ≤ weight b x * #U := by
  have point (z d) := bet_H₁ closed (·.point F word z) (fun _ => d) (fun ω => .h₁ (ω.point F word z) ∉ b.asked)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => id) fun _ _ _ => rfl
  match x with
  | .query (.pub _) _ | .query (.prf ..) _ | .request _ _ (.salt ..) | .start .. | .deliver .. | .reply .. | .refuse .. =>
    exact count_none fun _ => id
  | .query (.h₁ p) _ =>
    by_cases ex : b.Exposed M p.1
    · refine (count_mono fun ω h => ?_).trans (bet_H₁ closed (fun _ => p) (fun ω => ω.H₁ (ω.point F word p.1))
        (fun ω => .h₁ p ∉ b.asked ∧ p ≠ ω.point F word p.1) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => And.left)
        fun ω v h => Function.update_of_ne h.2.symm ..)
      obtain ⟨-, h₁, h₂, h₃⟩ := h.resolve_left fun h => h.1 ex
      exact ⟨⟨h₁, h₂⟩, h₃⟩
    · exact (count_mono fun ω h => (h.resolve_right fun h => ex h.1).2).trans (bet_salt closed ex)
  | .query (.h₂ p) _ =>
    have := count_or (bet_s closed (fun _ => p.1) fun _ _ => rfl) (bet_H₂ closed (fun _ => p) fun _ _ => rfl)
    exact this
  | .request k n (.digest z d) =>
    simp only [weight]
    split_ifs with h
    · have := count_or (bet_pw (word := word) closed (fun ω w =>
        .h₁ (z, salt (ω.tab F) z, w) ∈ b.asked ∧ ω.H₁ (z, salt (ω.tab F) z, w) = d) fun _ _ => rfl) (point z d)
      exact (count_mono fun _ bad => bad.2).trans this
    · exact count_none fun _ bad => h bad.1
  | .advance c _ =>
    simp only [weight]
    split_ifs with h
    · obtain ⟨a, m, d, ⟨tried, hc⟩, -⟩ := h
      refine (count_mono (q := fun ω => Bad₅ F word typed m₀ ω b a m d (corrupt M a.1.1 (b.replies c))) ?_).trans
        (count_or (bet_H₂ closed (fun ω => (ω.unmasked F word m₀ a d (corrupt M a.1.1 (b.replies c)), typed m ω.pw))
          fun _ _ => rfl) (count_or (point a.1 d) (bet_s closed (fun ω => ω.c a.1 -
            (∑ k ∈ a.1.1.1 \ M, ω.tab F k (.inr (a.1, d)) + corrupt M a.1.1 (b.replies c))) fun _ _ => rfl)))
      rintro ω ⟨a', m', d', ⟨⟨tried', hc'⟩, -⟩, bad⟩
      cases hc.symm.trans hc'
      exact bad
    · exact count_none fun ω ⟨a, m, d, runs, _⟩ => h ⟨a, m, d, runs⟩

variable (M) in
noncomputable def Book.complete (b : Book') : Finset (Ticket Server T L × V) := {p | b.Complete M p.1 p.2}

variable (M D) in
noncomputable def Book.spent (b : Book') : ℝ :=
  #(b.complete M) * (1 / Fintype.card D + 1 / Fintype.card V) + b.hashes * (2 / Fintype.card V) +
    b.tests * (3 / Fintype.card V)

variable {v : Vals Y Server W V Key I T L}

theorem counts_le (x : (𝒢).Move) : b.hashes ≤ (b.step v x).2.hashes ∧ b.tests ≤ (b.step v x).2.tests := by
  cases x with
  | query x hx => exact ⟨by simp [Book.step, Book.hashes, List.countP_cons], le_rfl⟩
  | request k n req => simp only [Book.step]; split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  | start c S => simp only [Book.step]; split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  | deliver c k =>
    simp only [Book.step]
    split
    · exact ⟨le_rfl, le_rfl⟩
    · split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  | reply c k rep => simp only [Book.step]; split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  | refuse c k => exact ⟨le_rfl, le_rfl⟩
  | advance c m =>
    simp only [Book.step]
    split
    · exact ⟨le_rfl, le_rfl⟩
    · split_ifs
      · exact ⟨le_rfl, le_rfl⟩
      · refine ⟨le_rfl, ?_⟩
        simp only [Book.moved]
        split_ifs <;> omega

theorem pay (hM : #M < T) (h : Inv M v b) (x : (𝒢).Move) : b.spent M D + weight b x ≤ (b.step v x).2.spent M D := by
  have sub : b.complete M ⊆ (b.step v x).2.complete M := fun p hp =>
    mem_filter.2 ⟨mem_univ _, fun k hk hkM => (b.le_step x).requests ((mem_filter.1 hp).2 k hk hkM)⟩
  have gain (i j k : ℕ) (hi : #(b.complete M) + i ≤ #((b.step v x).2.complete M)) (hj : b.hashes + j ≤ (b.step v x).2.hashes)
      (hk : b.tests + k ≤ (b.step v x).2.tests) :
      b.spent M D + (i * (1 / Fintype.card D + 1 / Fintype.card V) + j * (2 / Fintype.card V) + k * (3 / Fintype.card V)) ≤
        (b.step v x).2.spent M D := by
    calc _ = ((#(b.complete M) + i : ℕ) : ℝ) * (1 / Fintype.card D + 1 / Fintype.card V) +
          (b.hashes + j : ℕ) * (2 / Fintype.card V) + (b.tests + k : ℕ) * (3 / Fintype.card V) := by
          simp only [Book.spent]; push_cast; ring
      _ ≤ _ := by unfold Book.spent; gcongr
  have hc := card_le_card sub
  obtain ⟨hh, ht⟩ := counts_le (b := b) (v := v) x
  have none := gain 0 0 0 hc hh ht
  have pos : (0 : ℝ) ≤ 1 / Fintype.card V := by positivity
  have counted (y hy) (h : Call.Counted y) : b.hashes + 1 ≤ (b.step v (.query y hy : (𝒢).Move)).2.hashes := by
    simp [Book.step, Book.hashes, h]
  match x with
  | .query (.pub _) _ | .query (.prf ..) _ | .request _ _ (.salt ..) | .start .. | .deliver .. | .reply .. | .refuse .. =>
    simpa [weight] using none
  | .query (.h₁ p) _ =>
    refine le_trans ?_ (gain 0 1 0 hc (counted _ _ trivial) ht)
    simp only [weight]; push_cast; ring_nf at pos ⊢; linarith
  | .query (.h₂ p) _ =>
    refine le_trans (le_of_eq ?_) (gain 0 1 0 hc (counted _ _ trivial) ht)
    simp only [weight]; push_cast; ring
  | .request k n (.digest z d) =>
    simp only [weight]
    split_ifs with hk
    · refine le_trans (le_of_eq (by simp)) (gain 1 0 0 (card_lt_card ⟨sub, fun sup => hk.2.2.1 ?_⟩) hh ht)
      refine (mem_filter.1 (sup (x := (z, d)) (mem_filter.2 ⟨mem_univ _, fun i hi hiM => ?_⟩))).2
      rcases hk.2.2.2 i hi hiM with rfl | old
      · simp [Book.step, hiM, hk.2.1, Act.reply]
      · exact (b.le_step _).requests old
    · simpa using none
  | .advance c m' =>
    simp only [weight]
    split_ifs with hr
    · obtain ⟨a, m, d, ⟨tried, hc'⟩, waits, answers⟩ := hr
      have sent := (h.fits c _ hc').1
      have test : b.Test c := by
        obtain ⟨k, hk, -⟩ := exists_honest hM a.1.1
        refine ⟨⟨k, a.1, d, by simp [sent, hk]⟩, fun i hi e => answers i (by_contra fun hS => hi (by simp [sent, hS])) ?_⟩
        simp [Book.replies, e]
      refine le_trans (le_of_eq ?_) (gain 0 0 1 hc hh (by simp [Book.step, hc', waits, Book.moved, test]))
      push_cast; ring
    · simpa using none

theorem complete_le (b : Book') : #(b.complete M) * (T - #M) ≤ b.answers := by
  calc #(b.complete M) * (T - #M) = ∑ _p ∈ b.complete M, (T - #M) := by simp
    _ ≤ ∑ p ∈ b.complete M, #(p.1.1.1 \ M) := sum_le_sum fun p _ => by
        have := le_card_sdiff M p.1.1.1
        rwa [p.1.1.2] at this
    _ = #((b.complete M).sigma fun p => p.1.1.1 \ M) := (card_sigma _ _).symm
    _ ≤ #(b.requests.filter fun r => r.2.2 ∧ r.2.1.Last).toFinset := by
        refine card_le_card_of_injOn (fun p => (p.2, .digest p.1.1 p.1.2, true)) (fun p hp => ?_) fun p _ p' _ e => ?_
        · obtain ⟨h, hk⟩ := mem_sigma.1 hp
          simpa [Req.Last] using (mem_filter.1 h).2 _ (mem_sdiff.1 hk).1 (mem_sdiff.1 hk).2
        · simp only [Prod.mk.injEq, Req.digest.injEq, and_true] at e
          exact Sigma.ext (Prod.ext e.2.1 e.2.2) (heq_of_eq e.1)
    _ ≤ b.answers := by rw [Book.answers, List.countP_eq_length_filter]; exact List.toFinset_card_le _

theorem Pr_Ever [Fintype World'] (hM : #M < T) (A : (𝒢).Adversary) (qS qH qU : ℕ) :
    Pr (Ever A qS qH qU m₀) ≤ (qS / (T - #M) : ℕ) / Fintype.card D + (2 * qH + qS + 3 * qU) / Fintype.card V := by
  have zero : (Book.init : Book').spent M D = 0 := by
    have : (Book.init : Book').complete M = ∅ := filter_eq_empty_iff.2 fun p _ h => by
      obtain ⟨k, hk, hkM⟩ := exists_honest hM p.1.1
      simpa [Book.init] using h k hk hkM
    rw [Book.spent, this]
    simp [Book.init, Book.hashes]
  have := Pr_ever (fun ω : World' => A ω.CK.2 fun k => stored (ω.sim F m₀) ω.σ k) (fun ω b x => Book.step (ω.sim F m₀) b x)
    (Book.Within qS qH qU) (Bad F word typed m₀) (fun ω => Inv M (ω.sim F m₀)) (Same F) weight (Book.spent M D)
    ((qS / (T - #M) : ℕ) / Fintype.card D + (2 * qH + qS + 3 * qU) / Fintype.card V) .init (fun _ => Inv.init _)
    (fun ω ω' h => by simp only [stored, World.sim, h.CK, h.σ, h.c]) (by rw [zero]; positivity)
    (fun _ _ x h _ => h.step x) (fun _ _ _ _ _ _ h => h.read) (fun _ x _ _ => bet x) (fun _ _ x h _ => pay hM h x)
    fun _ b _ ⟨hS, hH, hU⟩ => ?_
  · rwa [zero, sub_zero] at this
  have h₁ : #(b.complete M) ≤ qS / (T - #M) := (Nat.le_div_iff_mul_le (by omega)).2 ((complete_le b).trans hS)
  have h₂ : #(b.complete M) ≤ qS := h₁.trans (Nat.div_le_self _ _)
  calc b.spent M D = #(b.complete M) / Fintype.card D + (2 * b.hashes + #(b.complete M) + 3 * b.tests) / Fintype.card V := by
        rw [Book.spent]; ring
    _ ≤ _ := by gcongr

end OneRound.Tickets
