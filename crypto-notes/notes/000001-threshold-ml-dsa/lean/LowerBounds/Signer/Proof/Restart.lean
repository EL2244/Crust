import LowerBounds.Signer.Statement.Restart
import LowerBounds.Copies.Proof.Nonce
/-! # Proofs on restarts

One lemma serves all claims. Two runs of one schedule that start alike outside a set of parties stay alike there, if
that set takes no step and none of its messages arrives. -/
namespace LowerBounds.Signer.Restart.Proof
open Finset Function

variable {P : Type} [DecidableEq P] {D : Design P}

/-- The moments agree outside `S`, and the first has the posts `pre` before those of the second. -/
def Alike (S : Finset P) (pre : List (P × D.Msg)) (c c' : Cfg D) : Prop :=
  (∀ p, p ∉ S → c.slot p = c'.slot p) ∧ c.posts = pre ++ c'.posts

omit [DecidableEq P] in
theorem apart_cons {S : Finset P} {e : Event D} {es : List (Event D)} (h : Apart S (e :: es)) :
    Apart S [e] ∧ Apart S es :=
  ⟨fun e' h' => h e' (by rw [List.mem_singleton.1 h']; exact List.mem_cons_self),
    fun e' h' => h e' (List.mem_cons_of_mem _ h')⟩

theorem alike_act {S : Finset P} {pre : List (P × D.Msg)} {c c' : Cfg D} (h : Alike S pre c c') {e : Event D}
    (he : Apart S [e]) (coin : D.Coin) : Alike S pre (act c coin e) (act c' coin e) := by
  have he := he e List.mem_cons_self
  cases e with
  | restart p => exact ⟨fun q hq => by simp only [act, restart, h.1 q hq], h.2⟩
  | step p pick shown =>
    have inbox : (fun q => ((c.slot q).sent p).take (pick q)) = fun q => ((c'.slot q).sent p).take (pick q) := by
      funext q
      by_cases hq : q ∈ S
      · simp [he.2 q hq]
      · rw [h.1 q hq]
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [act, inbox, h.1 p he.1, h.1 q hq]
    · simp only [act, inbox, h.1 p he.1, h.2, List.append_assoc]

theorem alike_run {S : Finset P} {pre : List (P × D.Msg)} {es : List (Event D)} (he : Apart S es) (tape : ℕ → D.Coin)
    {c c' : Cfg D} (h : Alike S pre c c') : Alike S pre (run es tape c) (run es tape c') := by
  induction es generalizing tape c c' with
  | nil => exact h
  | cons e es ih => exact ih (apart_cons he).2 _ (alike_act h (apart_cons he).1 _)

/-- The slots outside `S` do not depend on the slots in `S` or on earlier posts. -/
theorem slot_run {S : Finset P} {es : List (Event D)} (he : Apart S es) (tape : ℕ → D.Coin) {c c' : Cfg D}
    (h : ∀ p, p ∉ S → c.slot p = c'.slot p) (p : P) (hp : p ∉ S) : (run es tape c).slot p = (run es tape c').slot p :=
  ((alike_run (pre := c.posts) he tape (c := c) (c' := ⟨c'.slot, []⟩) ⟨h, by simp⟩).1 p hp).trans
    ((alike_run (pre := c'.posts) he tape (c := c') (c' := ⟨c'.slot, []⟩) ⟨fun _ _ => rfl, by simp⟩).1 p hp).symm

/-- The slots of parties that are apart do not change. -/
theorem frame {S : Finset P} {es : List (Event D)} (he : Apart S es) (tape : ℕ → D.Coin) (c : Cfg D) (q : P)
    (hq : q ∈ S) : (run es tape c).slot q = c.slot q := by
  induction es generalizing tape c with
  | nil => rfl
  | cons e es ih =>
    rw [run, ih (apart_cons he).2]
    have h := he e List.mem_cons_self
    cases e with
    | restart p =>
      have : q ≠ p := fun e => h (e ▸ hq)
      simp [act, restart, this]
    | step p pick shown =>
      have : q ≠ p := fun e => h.1 (e ▸ hq)
      simp [act, this, h.2 q hq]

/-- Parties that are apart post nothing. -/
theorem author {S : Finset P} {es : List (Event D)} (he : Apart S es) (tape : ℕ → D.Coin) (c : Cfg D)
    (hc : ∀ m ∈ c.posts, m.1 ∉ S) : ∀ m ∈ (run es tape c).posts, m.1 ∉ S := by
  induction es generalizing tape c with
  | nil => exact hc
  | cons e es ih =>
    refine ih (apart_cons he).2 _ _ fun m hm => ?_
    have h := he e List.mem_cons_self
    cases e with
    | restart p => exact hc m hm
    | step p pick shown =>
      rcases List.mem_append.1 hm with hm | hm
      · exact hc m hm
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm
        exact h.1

/-- The attack's value is the object's part on the attack's coins. -/
theorem guess_eq {Ω Pub M : Type} [AddCommGroup M] {σ : Spending D Ω Pub M} {W S : Finset P} {g : Pub → P → Slot D}
    {ω : Ω} (hS : σ.Silent S) (hW : σ.HeldBy W S g ω) (coins : ℕ → D.Coin) :
    σ.guess W g coins ω = σ.part (σ.pub ω) coins (σ.moment ω) := by
  refine sum_congr rfl fun p hp => congrArg _ (congrArg Slot.state ?_)
  refine slot_run (hS _).1 coins (fun q hq => ?_) p (disjoint_left.1 (hS _).2 hp)
  by_cases h : q ∈ W
  · simp [h]
  · simp [h, hW q h hq]

theorem holders : Holders := by
  intro P _ D Ω Pub M _ σ W S g ω hS hW hω coins
  rw [guess_eq hS hW, hω, Spending.response, sum_add_distrib]
  exact add_sub_cancel_right _ _

theorem stall : Stall := by
  intro P _ D Ω Pub M _ σ W S g value ω ω' hS hW hW' hω hp hv h h'
  have part : ∀ ω, σ.Correct value ω → value ω = σ.part (σ.pub ω) (σ.tape ω) (σ.moment ω) := fun ω h => by
    rw [Spending.Correct, Spending.response, sum_add_distrib] at h
    exact (add_left_cancel h).symm
  rw [part ω h, part ω' h', ← hω (σ.tape ω'), ← guess_eq hS hW, ← guess_eq hS hW', Spending.guess, Spending.guess, hp]
  exact congrArg _ (funext fun p => hv p p.2)

theorem keyUnit : KeyUnit := by
  intro P _ D Ω Pub R M _ _ _ σ W g ω c s h hk hc coins
  rw [h coins, hk, smul_smul, Ring.inverse_mul_cancel c hc, one_smul]

open Common LowerBounds.Copies in
theorem keyShort : KeyShort := by
  intro P _ D Ω Pub n σ W g ω c s h hk hc h49 hs coins
  have e := nonceShort n c 0 (σ.guess W g coins ω) s hc h49 (by simp) hs
  have z : scale 0 (modq s) = (0 : Vec n Fq) := by
    have := scale_sub (S := Fq) c c (modq s)
    simpa using this.symm
  rw [z, add_zero, ← hk, ← h coins, add_sub_cancel] at e
  exact e

omit [DecidableEq P] in
theorem who_apart {S : Finset P} {e : Event D} (h : Apart S [e]) : e.who ∉ S := by
  have h := h e List.mem_cons_self
  cases e with
  | restart p => exact h
  | step p pick shown => exact h.1

/-- The slots outside `S` follow the events outside `S` alone, if each event is apart from `S` or from the rest. -/
theorem play_outside [Fintype P] (S : Finset P) (es : List (Event D × D.Coin))
    (h : ∀ e ∈ es, Apart S [e.1] ∨ Apart Sᶜ [e.1]) {c c' : Cfg D} (hc : ∀ p, p ∉ S → c.slot p = c'.slot p) :
    ∀ p, p ∉ S → (play es c).slot p = (play (es.filter fun e => e.1.who ∉ S) c').slot p := by
  induction es generalizing c c' with
  | nil => exact hc
  | cons e es ih =>
    have ih := @ih fun e' h' => h e' (List.mem_cons_of_mem _ h')
    rcases h e List.mem_cons_self with he | he
    · rw [List.filter_cons_of_pos (by simpa using who_apart he)]
      exact ih (slot_run he (fun _ => e.2) hc)
    · rw [List.filter_cons_of_neg (by simpa using who_apart he)]
      exact ih fun p hp => (frame he (fun _ => e.2) c p (mem_compl.2 hp)).trans (hc p hp)

theorem play_frame {S : Finset P} (es : List (Event D × D.Coin)) (h : ∀ e ∈ es, Apart S [e.1]) (c : Cfg D) (p : P)
    (hp : p ∈ S) : (play es c).slot p = c.slot p := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    exact (ih (fun e' h' => h e' (List.mem_cons_of_mem _ h')) _).trans (frame (h e List.mem_cons_self) (fun _ => e.2) c p hp)

theorem reorder : Reorder := by
  intro P _ _ D Y es c h
  funext p
  by_cases hp : p ∈ Y
  · have := play_outside Yᶜ es (fun e he => by rw [compl_compl]; exact (h e he).symm) (c := c)
      (c' := play (es.filter fun e => e.1.who ∉ Y) c) (fun q hq => (play_frame _ (fun e he => (h e (List.mem_of_mem_filter he)).resolve_right
        fun h' => who_apart h' (by simpa using List.of_mem_filter he)) c q (by simpa using hq)).symm) p (by simpa)
    simpa using this
  · rw [play_frame (S := Yᶜ) _ (fun e he => (h e (List.mem_of_mem_filter he)).resolve_left
      fun h' => who_apart h' (by simpa using List.of_mem_filter he)) _ p (mem_compl.2 hp)]
    exact play_outside Y es h (fun _ _ => rfl) p hp

theorem restarts : Restarts := by
  intro P _ _ f B Y S R D Ω Pub M _ σ early start chain hN hY hd hf hE hS W g
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
  obtain ⟨⟨hBY, hBS, hBR⟩, ⟨hYS, hYR⟩, hSR, -⟩ := hd
  have hc : #(B ∪ Y ∪ S ∪ R) = #B + f + #S + #R := by
    rw [card_union_of_disjoint (by simp [*]), card_union_of_disjoint (by simp [*]), card_union_of_disjoint hBY, hY]
  have hW : #W = 3 * f + 1 + #B - (#B + f + #S + #R) := by rw [card_compl, hN, hc]
  have hle : #B + f + #S + #R ≤ 3 * f + 1 + #B := by rw [← hN, ← hc]; exact card_le_univ _
  refine ⟨by omega, by omega, fun ω disk coins => ?_⟩
  intro c hm sY sR sB
  refine (fun h => ⟨h, holders P D Ω Pub M σ _ S _ ω hS h⟩) fun p hp hpS => ?_
  rw [hm]
  by_cases hR : p ∈ R
  · simp only [g, restart, hR, if_true, sR p hR, disjoint_right.1 hBR hR, if_false]
  · by_cases hB : p ∈ B
    · simp only [g, restart, hR, if_false, hB, if_true, sB p hB]
    · have hY : p ∈ Y := by
        simp only [W, mem_union, mem_compl, not_not] at hp
        tauto
      simp only [g, restart, hR, hB, if_false, c, frame (hE _) _ _ p hY, launch, sY p hY]

theorem twice : Twice := by
  intro P _ _ f C X Y G j D _ le c₀ es es' tape tape' a b hN hC hX hY hU h0 first second he he' ha hb o1 o2 o3 hj both
  have out : j ∉ C ∪ X ∪ Y := fun h => by
    have h1 := congrArg card hU
    rw [insert_eq_of_mem h, card_univ] at h1
    have h2 := card_union_le (C ∪ X) Y
    have h3 := card_union_le C X
    omega
  simp only [mem_union, not_or] at out
  have like : Alike X first.posts both second := by
    refine alike_run he' tape' ⟨fun p hp => ?_, by simp [rewind, restart, h0, first]⟩
    by_cases e : p = j
    · subst e
      simp only [rewind, restart, out.1.1, if_false, mem_singleton, if_true]
      rw [← hj]
    · by_cases hc : p ∈ C
      · simp [rewind, restart, hc, e]
      · have : p ∈ Y := by
          have := hU ▸ mem_univ p
          simp only [mem_insert, mem_union] at this
          tauto
        simp [rewind, restart, hc, e, frame he tape c₀ p this]
  have sa : signers first a ⊆ signers both a := fun p hp => by
    simp only [signers, mem_filter, mem_univ, true_and, like.2, List.mem_append] at hp ⊢
    exact Or.inl hp
  have sb : signers second b ⊆ signers both b := fun p hp => by
    simp only [signers, mem_filter, mem_univ, true_and, like.2, List.mem_append] at hp ⊢
    exact Or.inr hp
  have full : ∀ (T Z : Finset P), #Z = f → T ⊆ Zᶜ → 2 * f + 1 ≤ #T → j ∉ Z → j ∈ T := fun T Z hZ hT h hz => by
    rw [eq_of_subset_of_card_le hT (by rw [card_compl]; omega)]
    exact mem_compl.2 hz
  refine ⟨by rw [shown, List.filterMap_append]; exact List.pairwise_append.2 ⟨o1, o2, o3⟩, like.2, ha.trans (card_le_card sa), hb.trans (card_le_card sb), out.1.1, sa (full _ Y hY ?_ ha out.2),
    sb (full _ X hX ?_ hb out.1.2)⟩
  · exact fun p hp => mem_compl.2 (author he tape c₀ (by simp [h0]) _ (mem_filter.1 hp).2)
  · exact fun p hp => mem_compl.2 (author he' tape' _ (by simp [restart, h0]) _ (mem_filter.1 hp).2)

end LowerBounds.Signer.Restart.Proof
