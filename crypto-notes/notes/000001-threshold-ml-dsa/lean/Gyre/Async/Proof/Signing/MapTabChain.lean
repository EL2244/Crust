import Gyre.Async.Statement.Sumcheck.Coordinates
noncomputable section
namespace Gyre.Async.Whole
open Gyre.Async.Whole.Chain
variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem masksFor_sub_mem (S : Subalgebra K A) {m : ℕ} {rnd zeta : List A → A} (hr : ∀ v, rnd v ∈ S)
    (hz : ∀ v, zeta v ∈ S) (hi : ∀ v, Ring.inverse (1 - zeta v) ∈ S) {xb yb xb' yb' : ℕ → A} (hx : ∀ t, xb t ∈ S)
    (hy : ∀ t, yb t ∈ S) (hx' : ∀ t, xb' t ∈ S) (hy' : ∀ t, yb' t ∈ S) (v : List A) {F0 G0 : A} (hF : F0 ∈ S)
    (hG : G0 ∈ S) (n : ℕ) :
    masksFor m rnd zeta xb' yb' v F0 G0 n - masksFor m rnd zeta xb yb v F0 G0 n ∈ S := by
  have hc : ∀ b, chal (m := m) rnd v b ∈ S := fun _ => hr _
  have one {z : ℕ → A} (hz' : ∀ t, z t ∈ S) {Z : A} (hZ : Z ∈ S) :
      Ring.inverse (1 - zeta v) * (Z - zeta v * extendAt m z (chal rnd v)) ∈ S :=
    mul_mem (hi v) (sub_mem hZ (mul_mem (hz v) (extendAt_mem S hz' hc)))
  unfold masksFor
  split_ifs
  · rw [sub_sub_sub_cancel_right]
    exact sub_mem (trueMasked_mem S hc hx' hy' (one hx' hF) (one hy' hG) _)
      (trueMasked_mem S hc hx hy (one hx hF) (one hy hG) _)
  · exact sub_mem (one hx' hF) (one hx hF)
  · exact sub_mem (one hy' hG) (one hy hG)

theorem chain_keep (S : Subalgebra K A) (h : A) (m : ℕ) {rnd zeta : List A → A} (xw yw : ℕ → AForm K A ι)
    (S0 : AForm K A ι) (mk : ℕ → ι) (hζ : ∀ v, IsUnit (1 - zeta v)) (hr : ∀ v, rnd v ∈ S) (hz : ∀ v, zeta v ∈ S)
    (hi : ∀ v, Ring.inverse (1 - zeta v) ∈ S)
    (rd : ι → Prop) (hb : ∀ y y' : ι → A, (∀ w, rd w → y w = y' w) → ∀ t, evL y (xw t) = evL y' (xw t) ∧ evL y (yw t) = evL y' (yw t))
    (x d : ι → A) (hx : ∀ t, evL x (xw t) ∈ S ∧ evL x (yw t) ∈ S)
    (hx' : ∀ t, evL (x + d) (xw t) ∈ S ∧ evL (x + d) (yw t) ∈ S) (v : List A) (F : ℕ → A) (hF : ∀ e < 2, F e ∈ S) :
    ∃ δ : ℕ → A, (∀ n, δ n ∈ S) ∧ ∀ y d' : ι → A, (∀ w, rd w → y w = x w) →
      chainMasked m rnd xw yw mk y = v → (∀ e < 2, (chainForm h m rnd zeta xw yw S0 mk v e).ev y = F e) →
      (∀ w, rd w → d' w = d w) → (∀ n < 2 * m + 4, d' (mk n) = δ n) →
      chainMasked m rnd xw yw mk (y + d') = v ∧ ∀ e < 2, (chainForm h m rnd zeta xw yw S0 mk v e).lin d' = 0 := by
  refine ⟨fun n => masksFor m rnd zeta (fun t => evL (x + d) (xw t)) (fun t => evL (x + d) (yw t)) v (F 0) (F 1) n -
    masksFor m rnd zeta (fun t => evL x (xw t)) (fun t => evL x (yw t)) v (F 0) (F 1) n, fun n =>
    masksFor_sub_mem S hr hz hi (fun t => (hx t).1) (fun t => (hx t).2) (fun t => (hx' t).1) (fun t => (hx' t).2) v
      (hF 0 (by omega)) (hF 1 (by omega)) n, fun y d' hy hm he hd hδ => ?_⟩
  have e1 := hb y x hy
  have e2 := hb (y + d') (x + d) fun w hw => by simp only [Pi.add_apply, hy w hw, hd w hw]
  obtain ⟨hlen, hk⟩ := (shows_iff h m rnd zeta xw yw S0 mk hζ y v (F 0) (F 1)).1 ⟨hm, he 0 (by omega), he 1 (by omega)⟩
  obtain ⟨b1, b2, b3⟩ := (shows_iff h m rnd zeta xw yw S0 mk hζ (y + d') v (F 0) (F 1)).2 ⟨hlen, fun n hn => by
    simp only [Pi.add_apply, hk n hn, hδ n hn, fun t => (e1 t).1, fun t => (e1 t).2, fun t => (e2 t).1, fun t => (e2 t).2]
    ring⟩
  refine ⟨b1, fun e hlt => ?_⟩
  have hev : (chainForm h m rnd zeta xw yw S0 mk v e).ev (y + d') = (chainForm h m rnd zeta xw yw S0 mk v e).ev y := by
    rw [he e hlt]
    interval_cases e
    exacts [b2, b3]
  simpa [Form.ev] using hev

theorem chainMasked_congr (m : ℕ) (rnd : List A → A) (xw yw : ℕ → AForm K A ι) (mk : ℕ → ι) {x y : ι → A}
    (ht : ∀ t, evL x (xw t) = evL y (xw t) ∧ evL x (yw t) = evL y (yw t)) (hk : ∀ n < 2 * m + 4, x (mk n) = y (mk n)) :
    chainMasked m rnd xw yw mk x = chainMasked m rnd xw yw mk y := by
  have key : ∀ (tm : (Fin m → A) → ℕ → A) (n : ℕ), n ≤ 2 * m + 4 →
      hMasked rnd tm (fun k => x (mk k)) n = hMasked rnd tm (fun k => y (mk k)) n := by
    intro tm n hn
    induction n with
    | zero => rfl
    | succ n ih => rw [hMasked, hMasked, ih (by omega), hk n (by omega)]
  simp only [chainMasked, (ht _).1, (ht _).2]
  rw [hk _ (by omega), hk (2 * m + 3) (by omega), key _ _ (by omega)]

theorem chainForm_mem (S : Subalgebra K A) (h : A) (m : ℕ) {rnd zeta : List A → A} (xw yw : ℕ → AForm K A ι)
    (S0 : AForm K A ι) (mk : ℕ → ι) (hr : ∀ v, rnd v ∈ S) (hz : ∀ v, zeta v ∈ S) {x : ι → A}
    (hx : ∀ t, evL x (xw t) ∈ S ∧ evL x (yw t) ∈ S) (hk : ∀ n < 2 * m + 4, x (mk n) ∈ S) (v : List A) :
    ∀ e < 2, (chainForm h m rnd zeta xw yw S0 mk v e).ev x ∈ S := by
  intro e he
  have hc : ∀ b, chal (m := m) rnd v b ∈ S := fun _ => hr _
  rw [chainForm_ev]
  interval_cases e
  · exact add_mem (hk _ (by omega)) (mul_mem (hz v) (sub_mem (extendAt_mem S (fun t => (hx t).1) hc) (hk _ (by omega))))
  · exact add_mem (hk _ (by omega)) (mul_mem (hz v) (sub_mem (extendAt_mem S (fun t => (hx t).2) hc) (hk _ (by omega))))

section Coord
open Gyre.Async.Luck.Deal
variable {P : Type} [DecidableEq A] {N : ℕ} (c : Ctx K A P) (π : Fin N → A →ₐ[K] A) (s : Sid P A) (i : ℕ)

theorem coord_cases (t : ℕ) : let p := tripleAt (coordClaims c π s i []) t
    (p.1 = 0 ∧ p.2.1 = 0) ∨ ∃ k < s.chunks, ∃ q, ∀ x : Val → A, evL x p.1 = π q (x (.opn k)) ∧ evL x p.2.1 = π q (x (.opn k) - 1) := by
  intro p
  simp only [p, tripleAt, List.getD_eq_getElem?_getD]
  cases hp : (coordClaims c π s i [])[t]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some p =>
    have hm := List.mem_of_getElem? hp
    simp only [coordClaims, if_true, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, eachCoord] at hm
    have z (q) : coordF (π q) (0 : AForm K A Val) = 0 := by simp [coordF]
    rcases hm with ⟨k, hk, q, -, rfl⟩ | ⟨k, -, ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩⟩
    · refine .inr ⟨k, hk, q, fun x => ?_⟩
      simp only [Option.getD_some, onCoord, evL_coordF, map_sub, evL_proj, evL_const, and_self]
    · exact .inl ⟨z q, z q⟩
    · exact .inl ⟨z q, z q⟩
end Coord
end Gyre.Async.Whole
