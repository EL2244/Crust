import Fips204.ReadsOn.Proof.Games
import Common.Tools.Calls
/-! Forms of the step for the ways in which games state their chance, and counts of the calls of a run. -/
noncomputable section
namespace ReadsOn
open Common Common.Hop Classical
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {c : Z → Bool}

/-- For a chance stated in an environment of random oracles. -/
theorem within_random (H : HashAt ν) {p : Prog Z V Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls H.isH p n) (h : (Env.random ν).Pr p ≤ x) :
    Within H p (x + n / 2 ^ 425) := fun p' e => ((lifts _ _ _ H p n hc).1 p' e).trans (add_le_add h le_rfl)
/-- For a chance stated by lazy. -/
theorem within_lazy (H : HashAt ν) {p : Prog Z V Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls H.isH p n)
    (h : (lazy ν p (fun _ => none) True).toReal ≤ x) : Within H p (x + n / 2 ^ 425) :=
  within_random H hc (by rwa [Env.Pr, Env.law_random])
/-- For a chance stated by Pr. -/
theorem within_pr {p : P Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls (fun _ => true) p n) (h : Pr p ≤ x) : Within alone p (x + n / 2 ^ 425) :=
  within_random alone hc ((World.rom_pr p).trans_le h)
theorem Within.mono {S : Set Out} {H : HashAt ν S} {p : Prog Z V Prop} {x y : ℝ} (h : Within H p x) (e : x ≤ y) : Within H p y := fun p' u => (h p' u).trans e
theorem WithinGames.mono {S : Set Out} {Γ : Game I R α} {H : HashAt Γ.ν S} {o} {A : I → Prog Q R α} {x y : ℝ} (h : WithinGames Γ H o A x) (e : x ≤ y) :
    WithinGames Γ H o A y := fun F => (h F).trans e
/-- For a game, against any adversary with gains v. -/
theorem within_gains {Γ : Game I R α} (H : HashAt Γ.ν) {o} {A : I → Prog Q R α} {v : Gains} {k n : ℕ} {x : ℝ}
    (hP : Γ.Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A) (hn : Γ.Own o (onSide H.isH) A n) (h : Γ.chance A ≤ x) :
    WithinGames Γ H o A (x + max 0 (v.search k n (1 / 2 ^ 425))) := (liftsGames _ _ _ _ Γ H o A v k n hP hv hn).mono (add_le_add h le_rfl)
/-- For a game, against a classical adversary with q oracle calls. -/
theorem within_counted {Γ : Game I R α} (H : HashAt Γ.ν) {o} {A : I → Prog Q R α} {q k n : ℕ} {x : ℝ}
    (hP : Γ.Profile o (fun _ => false) fun _ => k) (hq : ∀ i, Law.Calls o (A i) q) (hn : Γ.Own o (onSide H.isH) A n) (h : Γ.chance A ≤ x) :
    WithinGames Γ H o A (x + (k * q + n : ℕ) / 2 ^ 425) :=
  (within_gains H hP ((meets _ _ _ _ o).1 A q hq) hn h).mono (add_le_add le_rfl (max_le (by positivity)
    (le_of_eq (by simp [Gains.counted, div_eq_mul_inv]))))

theorem counted_one (q n : ℕ) : max 0 ((Gains.counted q).search 1 n (1 / 2 ^ 425)) = (q + n : ℕ) / 2 ^ 425 :=
  (max_eq_right (by simp only [Gains.counted]; positivity)).trans (by simp [Gains.counted, div_eq_mul_inv])

theorem spends_room {p : Prog Z V α} {P : α → Prop} {n : ℕ} (h : Law.Spends c p n fun a _ => P a) (t : ℕ) :
    Law.Spends c p (n + t) fun a r => P a ∧ t ≤ r := by
  induction p generalizing n with
  | ret a => exact ⟨h, Nat.le_add_left ..⟩
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Nat.sub_add_comm h.1 ▸ ih r (h.2 r)⟩
theorem spends_then {p : Prog Z V α} {f : α → Prog Z V β} {P P'} {n : ℕ} (h : Law.Spends c p n P)
    (hf : ∀ a m, P a m → Law.Spends c (f a) m P') : Law.Spends c (p.bind f) n P' := by
  induction p generalizing n with
  | ret a => exact hf a n h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_weaken {p : Prog Z V α} {P P' : α → ℕ → Prop} {n : ℕ} (h : Law.Spends c p n P) (e : ∀ a m, P a m → P' a m) : Law.Spends c p n P' := by
  induction p generalizing n with
  | ret a => exact e a n h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_more {p : Prog Z V α} {P : α → Prop} {t n n' : ℕ} (h : Law.Spends c p n fun a r => P a ∧ t ≤ r) (e : n ≤ n') :
    Law.Spends c p n' fun a r => P a ∧ t ≤ r := by
  induction p generalizing n n' with
  | ret a => exact ⟨h.1, h.2.trans e⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) e
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
/-- Fewer marks need no more calls. -/
theorem calls_less {c' : Z → Bool} (e : ∀ z, c z → c' z) {p : Prog Z V α} {n : ℕ} (h : Law.Calls c' p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have l : (c x).toNat ≤ (c' x).toNat := by have := e x; revert this; cases c x <;> cases c' x <;> simp
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left l _)⟩
theorem calls_any {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := calls_less (fun _ _ => rfl) h
theorem spends_any {p : Prog Z V α} {P : α → Prop} {n : ℕ} (h : Law.Spends (fun _ => true) p n fun a _ => P a) :
    Law.Spends c p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    refine ⟨(Bool.toNat_le _).trans h.1, fun r => ?_⟩
    have := spends_more (t := 0) (spends_weaken (ih r (h.2 r)) fun _ _ e => ⟨e, Nat.zero_le _⟩) (Nat.sub_le_sub_left (Bool.toNat_le (c x)) n)
    exact spends_weaken this fun _ _ e => e.1
/-- Counts of code on a game's oracles, as code of the game. -/
theorem spends_lowered {p : Prog Z V α} {P} {n : ℕ} (h : Law.Spends c p n P) : Law.Spends (onSide c) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lowered {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- An adversary with q calls that o marks and m others, under a host that makes k calls for the first and w for the second kind on states that meet Inv. -/
theorem spends_serve {o : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop} {k w : ℕ}
    (hh : ∀ x s, Inv s → Law.Spends c (h x s) (if o x then k else w) fun y _ => Inv y.2) {A : Prog Q R α} {q m : ℕ}
    (hq : Law.Calls o A q) (hm : Law.Calls (!o ·) A m) {s} (hs : Inv s) (t : ℕ) :
    Law.Spends c (A.serve h s) (k * q + w * m + t) fun y r => Inv y.2 ∧ t ≤ r := by
  induction A generalizing q m s with
  | ret a => exact ⟨hs, Nat.le_add_left ..⟩
  | draw p f ih => exact fun b hb => ih b (hq b hb) (hm b hb) hs
  | ask x f ih =>
    have e : k * q + w * m + t = (if o x then k else w) + (k * (q - (o x).toNat) + w * (m - (!o x).toNat) + t) := by
      have h1 := hq.1; have h2 := hm.1
      cases hx : o x <;> simp only [hx] at h1 h2 ⊢
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2; simp; ring
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1; simp; ring
    rw [e]
    exact spends_then (spends_room (hh x s hs) _) fun y r hy => spends_more (ih y.1 (hq.2 _) (hm.2 _) hy.1) hy.2
/-- The same with a last step of at most t calls. -/
theorem calls_serve {o : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop} {k w : ℕ}
    (hh : ∀ x s, Inv s → Law.Spends c (h x s) (if o x then k else w) fun y _ => Inv y.2) {A : Prog Q R α} {q m : ℕ}
    (hq : Law.Calls o A q) (hm : Law.Calls (!o ·) A m) {s} (hs : Inv s) {t : ℕ} {f : α × σ → Prog Z V β}
    (hf : ∀ y, Inv y.2 → Law.Calls c (f y) t) : Law.Calls c (A.serve h s >>= f) (k * q + w * m + t) :=
  Law.calls_bind.2 (spends_weaken (spends_serve hh hq hm hs t) fun y _ hy => Law.calls_mono (hf y hy.1) hy.2)
/-- With no condition on states. -/
theorem calls_serve' {o : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {k w : ℕ}
    (hh : ∀ x s, Law.Calls c (h x s) (if o x then k else w)) {A : Prog Q R α} {q m : ℕ}
    (hq : Law.Calls o A q) (hm : Law.Calls (!o ·) A m) (s) {t : ℕ} {f : α × σ → Prog Z V β}
    (hf : ∀ y, Law.Calls c (f y) t) : Law.Calls c (A.serve h s >>= f) (k * q + w * m + t) :=
  calls_serve (Inv := fun _ => True) (fun x s _ => spends_of (hh x s) (leaves_true _)) hq hm trivial fun y _ => hf y
end ReadsOn
