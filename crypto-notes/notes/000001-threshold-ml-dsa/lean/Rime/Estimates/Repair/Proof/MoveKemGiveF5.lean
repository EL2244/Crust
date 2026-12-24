import Rime.Estimates.Repair.Proof.MoveKemGiveF4
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem couple_give_newF {s₁ : Over G} (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g₁ : GoodF s₁ b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hq : Honest q) (hm : s₁.gifts[m]? = some (h, gid, i, q, ek))
    (hl : label s₁ (h, gid, i, q, ek) = some (k, gid, q)) (hnew : b.1.again (k, gid, q) (h, gid, i, q, ek) = none)
    (hsent : s₁.sent.find? (·.m = m) = none) :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restF s₁ n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((kem (.enc (k, gid, q) (h, gid, i, q, ek)) >>= fun c' => match c' with
        | some c' => up (restL s₁ n gid i q m k c') | none => pure (none, s₁)).serve (downL false c) (t, b)) B PostF := by
  have hd : (h, gid, i, q, ek) ∈ s₁.gifts := List.mem_of_getElem? hm
  have hs : ∀ o ∈ s₁.sent, o.m ≠ m := fun o ho e => by
    rw [List.find?_eq_none] at hsent; exact hsent o ho (by simpa using e)
  obtain ⟨x, hx, hek⟩ := g₁.ek hl
  have hek' : (G.W.kem.gen x).1 = ek := hek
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
  have hK0 : A (.inl (Spot.key m)) = none := g₁.keyFresh m hs
  have er : ∀ v : Key, (restF s₁ n gid i q m k (G.W.kem.enc ek v)).serve down t =
      (call (Sum.inl (Spot.key m)) : Prog (Z3 T) (V3 T) Key) >>= fun w =>
        (restL s₁ n gid i q m k ((G.W.kem.enc ek v).1, w)).serve down t := fun v => by
    rw [restF_serve s₁ n gid i q m k _ t (by rw [sentOf_new hsent]) (by rw [sentOf_new hsent]) (by rw [sentOf_new hsent]),
      sentOf_new hsent]
  rw [side_bind_serve, kem_bind_serveF, downL_enc_newF c _ _ t b hnew ⟨hkeys, hcap⟩]
  simp only [er]
  refine LC.readR hx ?_
  refine LC.fresh2 (z₁ := (Sum.inl (coinCell (h, gid, i, q, ek)) : Z3 T)) (z₂ := (Sum.inl (Spot.key m) : Z3 T))
    (z' := (Sum.inr (Sum.inr ((k, gid, q), (h, gid, i, q, ek))) : Z5 T)) (f₁ := Prod.fst) (f₂ := Prod.snd) (by simp [coinCell])
    hA0 hK0 hB0 (by exact law_pair _ _ m) fun mm => ?_
  rw [show G.W.kem.enc ek mm.1 = G.W.kem.enc (G.W.kem.gen x).1 mm.1 by rw [hek']]
  have hsa : sentAfter s₁ n gid i q m k (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1 =
      { s₁ with sent := s₁.sent ++ [⟨m, k, gid, i, q, (G.W.kem.enc (G.W.kem.gen x).1 mm.1).1, n⟩] } := by
    unfold sentAfter; rw [if_pos ⟨hq, by simp [hsent]⟩, sentOf_new hsent]
  refine couple_restF c s₁ n gid i q m k _ t _ _ _ (by rw [hsa]; convert g₁.encF (n := n) hm hl hnew hs hx mm) fun o => ?_
  simpa [Function.update_apply] using ag o
omit M in
theorem forall₂_findF {γ δ : Type} {R : γ → δ → Prop} {p : γ → Bool} {p' : δ → Bool} {l₁ : List γ} {l₂ : List δ}
    (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, a ∈ l₁ → b ∈ l₂ → R a b → p a = p' b) {a : γ} {b : δ}
    (ha : l₁.find? p = some a) (hb : l₂.find? p' = some b) : R a b := by
  induction h with
  | nil => simp at ha
  | @cons a₀ b₀ l₁ l₂ r _ ih =>
    have e := hp a₀ b₀ (List.mem_cons_self ..) (List.mem_cons_self ..) r
    cases h₀ : p a₀
    · rw [List.find?_cons_of_neg (by simp [h₀])] at ha
      rw [List.find?_cons_of_neg (by simp [← e, h₀])] at hb
      exact ih (fun a b ha hb => hp a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)) ha hb
    · rw [List.find?_cons_of_pos (by simp [h₀])] at ha
      rw [List.find?_cons_of_pos (by simp [← e, h₀])] at hb
      cases ha; cases hb; exact r
omit M in
theorem nodup_getElem?_inj {γ : Type} {l : List γ} (h : l.Nodup) {i j : ℕ} {x : γ} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  obtain ⟨hi', e1⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', e2⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff h).1 (e1.trans e2.symm)
theorem couple_give_oldF {s₁ : Over G} (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g₁ : GoodF s₁ b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hm : s₁.gifts[m]? = some (h, gid, i, q, ek))
    (hl : label s₁ (h, gid, i, q, ek) = some (k, gid, q)) {o : Sent G} (ho : s₁.sent.find? (·.m = m) = some o)
    {y' : G.W.kem.CT × Key} (hy : b.1.again (k, gid, q) (h, gid, i, q, ek) = some y') :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restF s₁ n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((kem (.enc (k, gid, q) (h, gid, i, q, ek)) >>= fun c' => match c' with
        | some c' => up (restL s₁ n gid i q m k c') | none => pure (none, s₁)).serve (downL false c) (t, b)) B PostF := by
  have hd : (h, gid, i, q, ek) ∈ s₁.gifts := List.mem_of_getElem? hm
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hp := List.find?_some he
  simp only [decide_eq_true_eq] at hp
  obtain ⟨-, -, x, mm, hx, hmm, hct, hkey⟩ := g₁.made e (List.mem_of_find?_eq_some he)
  rw [hp.1] at hx; rw [hp.1, hp.2] at hmm
  obtain ⟨x', hx', hek⟩ := g₁.ek hl
  rw [hx] at hx'; cases hx'
  have hek' : (G.W.kem.gen x).1 = ek := hek
  have hA : A (.inl (coinCell (h, gid, i, q, ek))) = some mm.1 := by
    obtain ⟨l', e', h'⟩ := g₁.coin _ hd; rw [hl] at e'; cases e'; rw [h', hmm]; rfl
  have R : e.1 = (o.k, o.gid, o.q) ∧ s₁.gifts[o.m]? = some e.2.1 ∧ e.2.1.2.2.1 = o.i ∧ e.2.2.1 = o.ct ∧
      A (.inl (.key o.m)) = some e.2.2.2 := by
    refine forall₂_findF g₁.sent (fun o' e' ho' he' r => ?_) ho he
    obtain ⟨r1, r2, -⟩ := r
    simp only [decide_eq_decide]
    constructor
    · intro em
      have e2 : e'.2.1 = (h, gid, i, q, ek) := by rw [em, hm] at r2; exact (Option.some.inj r2).symm
      obtain ⟨-, l2, -⟩ := g₁.made e' he'
      rw [e2, hl] at l2
      exact ⟨(Option.some.inj l2).symm, e2⟩
    · intro hh
      rw [hh.2] at r2
      exact nodup_getElem?_inj g₁.giftsNodup r2 hm
  obtain ⟨r1, -, -, r4, r5⟩ := R
  rw [hp.1] at r1
  simp only [Prod.mk.injEq] at r1
  obtain ⟨-, rg, rq⟩ := r1
  have so : sentOf s₁ n gid i q m k (G.W.kem.enc ek mm.1).1 = o := by unfold sentOf; rw [ho]; rfl
  rw [side_bind_serve, kem_bind_serveF, downL_enc_again c false _ _ t b hy]
  refine LC.readL hA ?_
  rw [restF_serve s₁ n gid i q m k _ t (by rw [so, rg]) (by rw [so, rq]) (by rw [so, ← r4, ← hct, hek']), so]
  refine LC.readL r5 ?_
  rw [show ((G.W.kem.enc ek mm.1).1, e.2.2.2) = e.2.2 by rw [← hek', hct]]
  exact couple_restF c s₁ n gid i q m k _ t b A B (by rw [sentAfter_old s₁ n gid i q m k _ ho]; exact g₁) ag
end Rime.Estimates.Repair.Moves.Kem
