import Rime.Estimates.Repair.Proof.MoveKemGive
import Rime.Estimates.Repair.Proof.MoveKemGiveCouple
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
omit M in
theorem law_coin (l : Lab G) (d : Gift G) : (law5 (T := T) (.inr (.inr (l, d)))).map Prod.fst = law3 (T := T) (.inl (coinCell d)) := by
  show (unif (Key × Key)).map Prod.fst = unif Key
  exact unif_fst
theorem couple_give_new {s₁ : Over G} (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g₁ : Good s₁ b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hd : (h, gid, i, q, ek) ∈ s₁.gifts)
    (hl : label s₁ (h, gid, i, q, ek) = some (k, gid, q)) (hnew : b.1.again (k, gid, q) (h, gid, i, q, ek) = none) :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restL s₁ n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((kem (.enc (k, gid, q) (h, gid, i, q, ek)) >>= fun c' => match c' with
        | some c' => up (restL s₁ n gid i q m k c') | none => pure (none, s₁)).serve (downL true c) (t, b)) B Post := by
  obtain ⟨x, hx, hek⟩ := g₁.ek hl
  have hkeys : (k, gid, q) ∈ b.1.keys := by
    rw [g₁.keys]; obtain ⟨y, hy, a, b', -, e⟩ := label_some hl
    have := (g₁.shown y hy).1; rw [a, b'] at this; rw [e]; exact this
  have hcap := g₁.count_lt hd hl hnew
  have hB0 : B (.inr (.inr ((k, gid, q), (h, gid, i, q, ek)))) = none := by
    by_contra hn
    obtain ⟨e, he, e1, e2⟩ := g₁.coinMade _ _ hn
    unfold Lasting.Book.again at hnew
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hnew
    exact hnew e he (by simp [e1, e2])
  have hA0 : A (.inl (coinCell (h, gid, i, q, ek))) = none := by
    obtain ⟨l', e, h'⟩ := g₁.coin _ hd; rw [hl] at e; cases e; rw [h', hB0]; rfl
  rw [side_bind_serve, kem_bind_serve, downL_enc_new c _ _ t b hnew ⟨hkeys, hcap⟩]
  refine LC.readR hx ?_
  refine (LC.fresh (z := (Sum.inl (coinCell (h, gid, i, q, ek)) : Z3 T))
    (z' := (Sum.inr (Sum.inr ((k, gid, q), (h, gid, i, q, ek))) : Z5 T)) (f := Prod.fst) hA0 hB0 (by exact law_coin _ _)
    (I := fun v A₂ mm B₂ => v = mm.1 ∧ A₂ = update A (.inl (coinCell (h, gid, i, q, ek))) (some v) ∧
      B₂ = update B (.inr (.inr ((k, gid, q), (h, gid, i, q, ek)))) (some mm)) fun mm => ⟨rfl, by convert rfl, by convert rfl⟩).bind
    fun v A₂ mm B₂ ⟨e1, e2, e3⟩ => ?_
  subst e1 e2 e3
  rw [show G.W.kem.enc ek mm.1 = G.W.kem.enc (G.W.kem.gen x).1 mm.1 by rw [hek]]
  refine couple_rest c s₁ n gid i q m k _ t _ _ _ (g₁.enc hd hl hnew hx mm) fun o => ?_
  rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag o
theorem couple_give_old {s₁ : Over G} (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g₁ : Good s₁ b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hd : (h, gid, i, q, ek) ∈ s₁.gifts)
    (hl : label s₁ (h, gid, i, q, ek) = some (k, gid, q)) {y' : G.W.kem.CT × Key}
    (hy : b.1.again (k, gid, q) (h, gid, i, q, ek) = some y') :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restL s₁ n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((kem (.enc (k, gid, q) (h, gid, i, q, ek)) >>= fun c' => match c' with
        | some c' => up (restL s₁ n gid i q m k c') | none => pure (none, s₁)).serve (downL true c) (t, b)) B Post := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hp := List.find?_some he
  simp only [decide_eq_true_eq] at hp
  obtain ⟨-, -, x, mm, hx, hm, henc⟩ := g₁.made e (List.mem_of_find?_eq_some he)
  rw [hp.1] at hx; rw [hp.1, hp.2] at hm
  obtain ⟨x', hx', hek⟩ := g₁.ek hl
  rw [hx] at hx'; cases hx'
  have hA : A (.inl (coinCell (h, gid, i, q, ek))) = some mm.1 := by
    obtain ⟨l', e', h'⟩ := g₁.coin _ hd; rw [hl] at e'; cases e'; rw [h', hm]; rfl
  rw [side_bind_serve, kem_bind_serve, downL_enc_again c true _ _ t b hy]
  refine LC.readL hA ?_
  have hek' : (G.W.kem.gen x).1 = ek := hek
  rw [show G.W.kem.enc ek mm.1 = e.2.2 by rw [← hek', henc]]
  exact couple_rest c s₁ n gid i q m k _ t b A B g₁ ag
theorem couple_give (n : ℕ) (q : Party G) (ek : G.W.kem.EK) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T))
    (B : Tab (V5 T)) (hl : s.lost = false) (g : Good s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    Couple c (.give n q ek) ((s, t), A) (((s, t), b), B) := by
  refine couple_special c t b A B hl ?_
  unfold act lastAct; dsimp only
  cases hsn : s.signers[n]? with
  | none => exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
  | some sg =>
    obtain ⟨n', h, gid, i⟩ := sg
    have hsg : (n', h, gid, i) ∈ s.signers := List.mem_iff_getElem?.2 ⟨n, hsn⟩
    obtain ⟨hi, hgid⟩ := g.signers _ hsg
    dsimp only
    split_ifs with hq
    · cases hg : addGift s.gifts (h, gid, i, q, ek) <;>
        cases hy : s.shown.reverse.find? (fun y => (y.1, y.2.1, y.2.2.1) = (gid, q, ek)) <;> dsimp only
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · rename_i gl y
        have hlab : label s (h, gid, i, q, ek) = some (y.2.2.2, gid, q) := by unfold label; dsimp only; rw [hy]; rfl
        have g₁ := g.gift hg hgid hi hq (by rw [hlab]; simp)
        have hd₁ : (h, gid, i, q, ek) ∈ gl := by
          obtain ⟨e, -⟩ := addGift_some hg; rw [e]; split_ifs <;> simp_all
        rw [give_eq, lastGive_eq, if_pos hq]
        split_ifs with hv
        · cases hag : b.1.again (y.2.2.2, gid, q) (h, gid, i, q, ek) with
          | none => exact couple_give_new c n' h gid i q ek _ _ t b A B g₁ ag hd₁ hlab hag
          | some y' => exact couple_give_old c n' h gid i q ek _ _ t b A B g₁ ag hd₁ hlab hag
        · exact .pure ⟨rfl, rfl, ag, fun _ => g₁⟩
    · rw [give_eq, lastGive_eq, if_neg hq]
      split_ifs with hv
      · exact couple_give_corrupt c s n' h gid i q ek 0 0 t b A B g ag hq
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
