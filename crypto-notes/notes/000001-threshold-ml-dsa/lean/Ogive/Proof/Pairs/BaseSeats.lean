import Ogive.Proof.Plan.PairsCalls
/-! # Places, seats, and what a sound trace says -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting}

/-! ## Places -/
theorem mate_mate (p : Fin 4) : mateOf (mateOf p) = p := by revert p; decide
theorem group_mate (p : Fin 4) : groupOf (mateOf p) = groupOf p + 1 := by revert p; decide
theorem partner_partner (p : Fin 4) : partner (partner p) = p := by revert p; decide
theorem group_partner (p : Fin 4) : groupOf (partner p) = groupOf p := by revert p; decide
theorem partner_ne (p : Fin 4) : partner p ≠ p := by revert p; decide
theorem group_seat (c b : Fin 2) : groupOf (seat c b) = c := by revert c b; decide
theorem seat_ne (c : Fin 2) : seat c 0 ≠ seat c 1 := by revert c; decide
theorem eq_seat {p : Fin 4} {c : Fin 2} : groupOf p = c ↔ p = seat c 0 ∨ p = seat c 1 := by revert p c; decide
theorem partner_seat (c : Fin 2) : partner (seat c 0) = seat c 1 ∧ partner (seat c 1) = seat c 0 := by revert c; decide
theorem two_succ (c : Fin 2) : c + 1 + 1 = c := by revert c; decide
theorem succ_ne (c : Fin 2) : c + 1 ≠ c := by revert c; decide
theorem ne_iff_succ {c c' : Fin 2} : c ≠ c' ↔ c = c' + 1 := by revert c c'; decide
theorem holds_iff {p : Fin 4} {c : Fin 2} : (Form.pairs slots).Holds p c ↔ groupOf p = c := by
  simp only [Form.Holds, groupOf, Fin.ext_iff]
theorem partners_iff {p l : Fin 4} : (Form.pairs slots).Partners p l ↔ l = partner p := by
  simp only [Form.Partners, holds_iff]
  show (p ≠ l ∧ ∃ c : Fin 2, groupOf p = c ∧ groupOf l = c) ↔ _
  revert p l; decide
theorem inner_iff {S : Seats slots Γ} {p : Fin 4} : Ogive.Front.Inner (f := .pairs slots) Hid S p ↔ groupOf p = hidden Γ := by
  simp only [Ogive.Front.Inner, Hid, holds_iff, exists_eq_left]
theorem group_inB (b : Fin 2) : groupOf (inB Γ b) = hidden Γ := group_seat _ _
theorem group_inA (b : Fin 2) : groupOf (inA Γ b) = hidden Γ + 1 := group_seat _ _
theorem group_inA_ne (b : Fin 2) : groupOf (inA Γ b) ≠ hidden Γ := group_inA b ▸ succ_ne _
theorem eq_inB {p : Fin 4} : groupOf p = hidden Γ ↔ p = inB Γ 0 ∨ p = inB Γ 1 := eq_seat
theorem eq_inA {p : Fin 4} : groupOf p ≠ hidden Γ ↔ p = inA Γ 0 ∨ p = inA Γ 1 := ne_iff_succ.trans eq_seat
theorem coinWith_hidden (κ x : Key) : coinWith Γ κ x (hidden Γ) = x := update_self ..
theorem coinWith_other (κ x : Key) : coinWith Γ κ x (hidden Γ + 1) = κ := update_of_ne (succ_ne _) ..
theorem coinWith_self (coin : Fin 2 → Key) : coinWith Γ (coin (hidden Γ + 1)) (coin (hidden Γ)) = coin := by
  funext c; by_cases h : c = hidden Γ
  · rw [h, coinWith_hidden]
  · rw [ne_iff_succ.1 h, coinWith_other]

/-! ## Seats -/
theorem not_inB_u : ¬ InB Γ.u := by simp only [InB]; tauto
theorem InB.ne_u {i : Γ.Party} (h : InB i) : i ≠ Γ.u := fun e => not_inB_u (e ▸ h)
section
variable {S : Seats slots Γ} (h : Seated (.pairs slots) S)
include h
theorem seated_injective : Injective S := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  intro p l m
  fin_cases p <;> fin_cases l <;> first | rfl | (simp only [Fin.zero_eta, Fin.mk_one] at m; exfalso; grind)
theorem seated_inB {p : Fin 4} : InB (S p) ↔ groupOf p = hidden Γ := by
  obtain ⟨-, -, c, d, e, f⟩ := h
  unfold InB hidden
  fin_cases p <;> by_cases u : Γ.u ∈ Γ.team <;> simp [u, c, d, e, f, groupOf]
theorem seated_inB_B (b : Fin 2) : InB (S (inB Γ b)) := (seated_inB h).2 (group_inB b)
theorem seated_inA (b : Fin 2) : ¬ InB (S (inA Γ b)) := fun m => group_inA_ne b ((seated_inB h).1 m)
theorem seated_honest : ∃ b, S (inA Γ b) ≠ Γ.u := by
  by_contra! m
  exact seat_ne _ (seated_injective h ((m 0).trans (m 1).symm))
theorem mem_group {c : Fin 2} {p : Fin 4} : S p ∈ S.group c ↔ groupOf p = c := by
  simp only [Ogive.Seats.group, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, holds_iff]
  exact ⟨fun ⟨l, e, m⟩ => seated_injective h m ▸ e, fun e => ⟨p, e, rfl⟩⟩
theorem group_hidden : ∀ i ∈ S.group (hidden Γ), InB i := fun i m => by
  simp only [Ogive.Seats.group, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, holds_iff] at m
  obtain ⟨l, e, rfl⟩ := m; exact (seated_inB h).2 e
theorem group_other {c : Fin 2} (e : c ≠ hidden Γ) : ∃ i ∈ S.group c, ¬ InB i :=
  ⟨S (seat c 0), (mem_group h).2 (group_seat _ _), fun m => e ((group_seat c 0).symm.trans ((seated_inB h).1 m))⟩
end

/-! ## Longer traces -/
variable {ℓ ℓ' : Trace slots Γ} {g : Table slots Γ} {x y : Op slots Γ}
theorem Follows.mono {pid S d k b c} (h : Follows ℓ pid S d k b c) (i : ℓ ⊆ ℓ') : Follows ℓ' pid S d k b c := by
  cases c <;> exact ⟨i h.1, i h.2⟩
theorem Proper.mono {h : Hd slots Γ} (m : Proper ℓ g h) (i : ℓ ⊆ ℓ') : Proper ℓ' g h := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _
  exacts [m, m, m, m, ⟨m.1, i m.2⟩, i m, ⟨m.1, i m.2.1, m.2.2.imp_right (i ·)⟩, ⟨m.1, i m.2.1, i m.2.2⟩, ⟨i m.1, i m.2⟩, ⟨i m.1, i m.2⟩,
    ⟨i m.1, m.2.mono i⟩, ⟨i m.1, m.2.mono i⟩, ⟨i m.1, m.2.mono i⟩, ⟨i m.1, i m.2⟩, ⟨i m.1, m.2.mono i⟩]
theorem Shows.mono {h : Hd slots Γ} (m : Shows ℓ h) (i : ℓ ⊆ ℓ') : Shows ℓ' h := by
  rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | ⟨_, _, _, _, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> try trivial
  · exact let ⟨a, b, c, e⟩ := m; ⟨a, b, c, i e⟩
  · exact m.imp (i ·) (i ·)
  · exact m.imp_right (·.imp_right (·.imp (i ·) (i ·)))
  · exact m.imp_right (·.imp_right (i ·))
  · exact m.imp_right (·.imp_right (i ·))
  · exact i m
theorem Sound.suffix (h : Sound ℓ') (e : ℓ <:+ ℓ') : Sound ℓ := by
  obtain ⟨u, rfl⟩ := e
  induction u with
  | nil => exact h
  | cons z u ih => exact ih h.2
/-- A call in a sound trace was fine on the trace before it. -/
theorem Sound.fine (h : Sound ℓ) (m : x ∈ ℓ) : ∃ ℓ₀, x :: ℓ₀ <:+ ℓ ∧ Fine ℓ₀ x ∧ Sound ℓ₀ := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem m
  exact ⟨w, List.suffix_append _ _, h.suffix (List.suffix_append u _)⟩
/-- Of two calls in a sound trace, one was fine on a trace that holds the other, or they are one entry. -/
theorem Sound.pair (h : Sound ℓ) (m : x ∈ ℓ) (m' : y ∈ ℓ) : x = y ∨ (∃ ℓ₀ ⊆ ℓ, y ∈ ℓ₀ ∧ Fine ℓ₀ x) ∨ ∃ ℓ₀ ⊆ ℓ, x ∈ ℓ₀ ∧ Fine ℓ₀ y := by
  induction ℓ with
  | nil => cases m
  | cons z ℓ ih =>
    have i := List.subset_cons_self z ℓ
    rcases List.mem_cons.1 m with rfl | k <;> rcases List.mem_cons.1 m' with rfl | k'
    exacts [.inl rfl, .inr (.inl ⟨ℓ, i, k', h.1⟩), .inr (.inr ⟨ℓ, i, k, h.1⟩),
      (ih h.2 k k').imp_right (·.imp (fun ⟨a, b, c⟩ => ⟨a, List.Subset.trans b i, c⟩) fun ⟨a, b, c⟩ => ⟨a, List.Subset.trans b i, c⟩)]
section
variable (h : Sound ℓ)
include h
theorem Sound.check {p : Prop} (m : .check p ∈ ℓ) : p := let ⟨_, _, f, _⟩ := h.fine m; f
theorem Sound.seated {pid S} (m : .mark (.seat pid S) ∈ ℓ) : Seated (.pairs slots) S := let ⟨_, _, f, _⟩ := h.fine m; f.1
theorem Sound.seat_of_home {d pid S} (m : .mark (.home d pid S) ∈ ℓ) : .mark (.seat pid S) ∈ ℓ :=
  let ⟨_, e, f, _⟩ := h.fine m; e.subset (List.mem_cons_of_mem _ f.1)
theorem Sound.summed_of_placed {pid j w mu c b} (m : .mark (.placed pid j w mu c b) ∈ ℓ) : .mark (.summed pid j w) ∈ ℓ :=
  let ⟨_, e, f, _⟩ := h.fine m; e.subset (List.mem_cons_of_mem _ f.1)
theorem Sound.placed_of_frees {pid j c} (m : .mark (.frees pid j c) ∈ ℓ) : ∃ w mu, .mark (.placed pid j w mu (some c) true) ∈ ℓ :=
  let ⟨_, e, ⟨w, mu, f⟩, _⟩ := h.fine m; ⟨w, mu, e.subset (List.mem_cons_of_mem _ f)⟩
theorem Sound.made_of_unlock {l k} (m : .unlock l ∈ ℓ) (i : k ∈ l) : k.late ∧ .make k ∈ ℓ :=
  let ⟨_, e, f, _⟩ := h.fine m; ⟨(f.2 k i).1, e.subset (List.mem_cons_of_mem _ (f.2 k i).2.1)⟩
theorem Sound.seat_unique {pid S S'} (m : .mark (.seat pid S) ∈ ℓ) (m' : .mark (.seat pid S') ∈ ℓ) : S = S' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; rfl, (f.2 _ i).symm, f.2 _ i]
theorem Sound.home_unique {d pid pid' S S'} (m : .mark (.home d pid S) ∈ ℓ) (m' : .mark (.home d pid' S') ∈ ℓ) : pid = pid' ∧ S = S' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl⟩, (f.2 _ _ i).imp .symm .symm, f.2 _ _ i]
theorem Sound.token_unique {i label pid pid' a a' K K'} (m : .mark (.token i label pid a K) ∈ ℓ) (m' : .mark (.token i label pid' a' K') ∈ ℓ) :
    pid = pid' ∧ a = a' ∧ K = K' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl, rfl⟩, (f _ _ _ i).imp .symm (·.imp .symm .symm), f _ _ _ i]
theorem Sound.took_unique {i pid δ δ'} (m : .mark (.took i pid δ) ∈ ℓ) (m' : .mark (.took i pid δ') ∈ ℓ) : δ = δ' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; rfl, (f _ i).symm, f _ i]
theorem Sound.opens_block {i l l' pid a K ct ct'} (m : .mark (.opens i l pid a K ct) ∈ ℓ) (m' : .mark (.opens i l' pid a K ct') ∈ ℓ) :
    l = l' ∧ ct = ct' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl⟩, (f.1 _ _ i).elim, (f.1 _ _ i).elim]
theorem Sound.opens_content {i l l' pid pid' a a' K K' ct} (m : .mark (.opens i l pid a K ct) ∈ ℓ) (m' : .mark (.opens i l' pid' a' K' ct) ∈ ℓ) :
    l = l' ∧ pid = pid' ∧ a = a' ∧ K = K' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl, rfl, rfl⟩, (f.2 _ _ _ _ i).elim, (f.2 _ _ _ _ i).elim]
theorem Sound.side_unique {d b b'} (m : .mark (.side d b) ∈ ℓ) (m' : .mark (.side d b') ∈ ℓ) : b = b' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  · cases e; rfl
  all_goals cases b <;> cases b' <;> first | rfl | exact (f i).elim
theorem Sound.bit_unique {d k b b'} (m : .mark (.bit d k b) ∈ ℓ) (m' : .mark (.bit d k b') ∈ ℓ) : b = b' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  · cases e; rfl
  all_goals cases b <;> cases b' <;> first | rfl | exact (f i).elim
theorem Sound.link_unique {ch d d' k k'} (m : .mark (.link ch d k) ∈ ℓ) (m' : .mark (.link ch d' k') ∈ ℓ) : d = d' ∧ k = k' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl⟩, (f _ _ i).imp .symm .symm, f _ _ i]
theorem Sound.step_unique {d c k k'} (m : .mark (.step d c k) ∈ ℓ) (m' : .mark (.step d c k') ∈ ℓ) : k = k' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; rfl, (f _ i).symm, f _ i]
theorem Sound.known_unique {d κ κ'} (m : .mark (.known d κ) ∈ ℓ) (m' : .mark (.known d κ') ∈ ℓ) : κ = κ' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; rfl, (f _ i).symm, f _ i]
theorem Sound.summed_unique {pid j w w'} (m : .mark (.summed pid j w) ∈ ℓ) (m' : .mark (.summed pid j w') ∈ ℓ) : w = w' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; rfl, (f _ i).elim, (f _ i).elim]
theorem Sound.placed_unique {pid j w w' mu mu' c c' b b'} (m : .mark (.placed pid j w mu c b) ∈ ℓ) (m' : .mark (.placed pid j w' mu' c' b') ∈ ℓ) :
    w = w' ∧ mu = mu' ∧ c = c' ∧ b = b' := by
  rcases h.pair m m' with e | ⟨_, -, i, f⟩ | ⟨_, -, i, f⟩
  exacts [by cases e; exact ⟨rfl, rfl, rfl, rfl⟩, (f.2 _ _ _ _ i).elim, (f.2 _ _ _ _ i).elim]
end
theorem sound_cons : Sound (x :: ℓ) ↔ Fine ℓ x ∧ Sound ℓ := Iff.rfl
theorem Lawful.fine (h : Lawful ℓ g x) : Fine ℓ x := h.1
end Ogive.Pairs.Sym
