import Flurry.Witness.Odds
/-! # The three controls -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
variable {N : ℕ} {g : (z : Bytes ⊕ GIn (small N)) → Low (small N) z} {A : Mat} {rho : Rho} {p}
  {en : En (small N)} {tk : Tk (small N)}

theorem go {σ : Type} {h : (x : Call (small N)) → Act σ (Low (small N)) x.Value} {x s P} (hd : Does g (h x) s P) :
    Plays g h (send x) s P := (plays_send x).2 hd
theorem two {i j : Fin 3} (hj : i ≠ j) : 2 ≤ #({i, j} : Finset (Fin 3)) := (card_pair hj).ge
theorem cost {i j : Fin 3} (hj : i ≠ j) : charge (640 * 2 ^ 32) (#({i, j} : Finset (Fin 3)) - 2 + 1) = peak := by
  rw [card_pair hj]; decide
theorem start {j : Fin 3} (hj : 0 ≠ j) (N : ℕ) : initial 2 N #({0, j} : Finset (Fin 3)) = 2 ^ 32 * N := by
  rw [card_pair hj]; simp [initial]
theorem first (i j : Fin 3) : i ∈ ({i, j} : Finset (Fin 3)) := mem_insert_self ..
theorem afford {j : Fin 3} (hj : 0 ≠ j) :
    charge (640 * 2 ^ 32) (#({0, j} : Finset (Fin 3)) - 2 + 1) ≤ initial 2 640 #({0, j} : Finset (Fin 3)) := by
  rw [cost hj, start hj]; decide
theorem gain_own (i : Fin 3) (γ : ℕ) : gain 2 i {i} (fun _ => γ) = γ := by simp [gain, less]
/-- The opening in birth. -/
abbrev asked (j : Fin 3) (a b : Dig) : Opening (small N) := ⟨[], {0, j}, fun i => if i = 0 then a else b, [], []⟩
abbrev bornKey (j : Fin 3) (a : Dig × Cover) (b kid : Dig) : Key (small N) := newKey (asked j a.1 b) ⟨[], 0, a⟩ 0 kid
/-- The history after birth, with the first party's key at the number 0. -/
abbrev born (j : Fin 3) (a : Dig × Cover) (b kid : Dig) (pk : Bytes) (v : Tag) : Mem (small N) :=
  ((Mem.empty.afterOffer [] 0 a).afterOpen 0 (bornKey j a b kid)).afterFinish 0 (bornKey j a b kid) pk v
theorem play_birth {j : Fin 3} (hj : 0 ≠ j) {P}
    (hp : ∀ a b kid pk v seed F, v = tagAt g (pairKey Mem.empty p 0) 0 [] {0, j} (asked (N := N) j a.1 b).ds
        ⟨{0, j}, kid, pk, []⟩ (byPlace {0, j} (hv g (.turn kid))) 0 →
      P ((asked (N := N) j a.1 b).ds, v, ⟨{0, j}, kid, pk, []⟩) (born j a b kid pk v, ⟨(pairKey · p), seed, 0, F⟩)) :
    Plays g (step (code A en tk) rho A) (birth j) (.empty, ⟨(pairKey · p), 0, 0, 0⟩) P := by
  simp only [birth, finishedLast, plays_bind, plays_pure]
  refine go (do_offer (show (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide) fun sd w u => ?_)
  refine go (do_h ?_)
  refine go (do_open rfl ⟨rfl, first 0 j, two hj, rfl, Nat.zero_lt_two⟩ ?_)
  refine go (do_finish rfl rfl (fun i hi => ?_) fun pk v F _ e => go (do_peek (hp _ _ _ _ _ _ _ e)))
  rcases mem_insert.1 hi with rfl | hi
  · rfl
  · obtain rfl := mem_singleton.1 hi
    simp [newKey, hj.symm]
    exact congrArg (fun s => (hv g (.commit (.piece [] i) s)).1) (if_neg hj.symm)
theorem only {i : Fin 3} (hi : i ≠ 2) : ∀ j ∈ ({i, 2} : Finset (Fin 3)).erase i, j = 2 := by revert i; decide

theorem control_agree : breaks noAgree unagreed = 1 := breaks_one fun g A p rho => by
  refine at_player (h := step (code A (real A).enter (noAgree A).take) rho A) (P := fun _ s => Broken s.1) ?_
  rw [plays_bind]
  refine play_birth (by decide) fun a b kid pk v seed F _ => ?_
  simp only [spend, plays_bind, plays_pure]
  refine go (do_check rfl rfl rfl (fun _ _ => (does_pure _).2 ⟨trivial, rfl⟩) ?_)
  refine go (do_commit rfl fun sd w y => ?_)
  refine go (do_reveal rfl rfl rfl ⟨rfl, two (by decide), subset_rfl, first .., rfl, rfl, rfl, fun _ => afford (by decide)⟩ ?_)
  refine .inl (.inr ⟨1, show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) \ {2} by decide, fun ⟨k, hk⟩ => ?_⟩)
  cases (List.mem_singleton.1 hk)

theorem control_keep : breaks noKeep entered = 1 := breaks_one fun g A p rho => by
  refine at_player (h := step (code A (noKeep A).enter (real A).take) rho A) (P := fun _ s => Broken s.1) ?_
  rw [plays_bind]
  refine play_birth (by decide) fun a b kid pk v seed F _ => ?_
  simp only [spend, corruptTag, plays_bind, plays_pure]
  refine go (do_h (go (do_check rfl rfl rfl (fun j hj => ?_) ?_)))
  · obtain rfl := only (i := 0) (by decide) j hj; exact does_take rfl
  refine go (do_enter ⟨by decide, first 1 2, two (by decide)⟩ ?_)
  simp only [noKeep, does_bind, does_up, at_sample]
  refine does_share fun F nu => ?_
  refine go (do_give rfl ⟨rfl, fun _ => (cost (i := 0) (j := 2) (by decide)).symm.trans_le (afford (by decide))⟩ ?_)
  refine go (do_h (go (do_take (k := { Flurry.entered [] 1 ⟨{1, 2}, kid, pk, []⟩ _ 0 with nu := nu }) rfl rfl (fun j hj => ?_) ?_)))
  · rcases mem_insert.1 hj with rfl | hj
    · exact does_take rfl
    · obtain rfl := mem_singleton.1 hj; exact does_take rfl
  refine go (do_commit rfl fun sd w y => ?_)
  refine go (do_reveal rfl rfl rfl ⟨rfl, two (by decide), subset_rfl, first .., rfl, rfl, rfl, fun _ =>
    (cost (i := 1) (j := 2) (by decide)).trans_le (show peak ≤ 0 + gain 2 (1 : Fin 3) {0, 2} fun _ => peak by decide +kernel)⟩ ?_)
  refine .inl (.inr ⟨1, show (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) \ {2} by decide, fun ⟨k, hk⟩ => ?_⟩)
  cases (List.mem_singleton.1 hk)

theorem alone : ∀ j ∈ ({0, 2} : Finset (Fin 3)) \ {2}, j = 0 := by decide
theorem overdrawn {m : Mem (small 640)} {κ k ct ct' r r' msg msg'} (hk : m.keys κ = some k) (h : (0, r, msg, ct) ∈ m.revealed)
    (h' : (0, r', msg', ct') ∈ m.revealed) (e : ct.kid = k.kid) (e' : ct'.kid = k.kid) (s : ct.S = {0, 2})
    (s' : ct'.S = {0, 2}) (ne : ct.salt ≠ ct'.salt) (hc : m.charged = []) : Broken m := by
  refine .inr ⟨κ, k, hk, {ct, ct'}, fun _ => peak, 0, fun x hx => ?_, fun _ => le_rfl, by simp [hc], ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    · exact ⟨e, s ▸ two (by decide), fun j hj => by obtain rfl := alone j (s ▸ hj); exact ⟨_, _, h⟩⟩
    · obtain rfl := mem_singleton.1 hx
      exact ⟨e', s' ▸ two (by decide), fun j hj => by obtain rfl := alone j (s' ▸ hj); exact ⟨_, _, h'⟩⟩
  · rw [sum_pair fun c => ne (congrArg _ c), s, s', show #({0, 2} : Finset (Fin 3)) = 2 by decide]
    norm_num
theorem control_gift : breaks noGift gifted = 1 := breaks_one fun g A p rho => by
  refine at_player (h := step (code A (real A).enter (noGift A).take) rho A) (P := fun _ s => Broken s.1) ?_
  rw [plays_bind]
  refine play_birth (by decide) fun a b kid pk v seed F hv => ?_
  simp only [spend, corruptTag, plays_bind, plays_pure]
  refine go (do_h (go (do_check rfl rfl rfl (fun j hj => ?_) ?_)))
  · obtain rfl := only (i := 0) (by decide) j hj; exact does_take (A := A) rfl
  refine go (do_commit rfl fun sd w y => ?_)
  refine go (do_reveal rfl rfl rfl ⟨rfl, two (by decide), subset_rfl, first .., rfl, rfl, rfl, fun _ => afford (by decide)⟩ ?_)
  refine go (do_enter ⟨by decide, first 0 2, two (by decide)⟩ (does_enter hv fun nu F => ?_))
  refine go (do_take (k := { Flurry.entered [] 0 ⟨{0, 2}, kid, pk, []⟩ _ v with nu := nu }) rfl rfl
    (fun _ _ => (does_pure _).2 ⟨trivial, rfl⟩) ?_)
  refine go (do_commit rfl fun sd' w' y' => ?_)
  refine go (do_reveal rfl rfl rfl ⟨rfl, two (by decide), subset_rfl, first .., rfl, rfl, rfl, fun _ =>
    (cost (i := 0) (j := 2) (by decide)).trans_le ((gain_own 0 peak).ge.trans (Nat.le_add_left _ _))⟩ ?_)
  exact overdrawn (κ := 2) rfl (.tail _ (.head _)) (.head _) rfl rfl rfl rfl (by simp) rfl

theorem controls : Controls := ⟨control_agree, control_keep, control_gift, counts, bound_small⟩
end Flurry.Wit
