import Faest.QProof.HopChalDefs
import Faest.QProof.Ev
import Faest.QProof.Hybrid
/-! General lemmas for `hop_chal`. -/
namespace Faest
open Prog hiding pure bind
namespace HC
variable {m d : Nat} {α β : Type}

theorem val_agree {T : Query → Bool} {p : Prog (RO m) α} (h : p.AtMost T 0) {H H' : Fn m}
    (e : ∀ q, T q = false → H q = H' q) : val H p = val H' p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0 (h 0)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 h
    have hq : T q = false := by cases hT : T q; rfl; exact absurd (h1 hT) (by omega)
    simp only [val, e q hq]
    exact ih _ (by simpa [hq] using h2 _)

theorem wr_nil (H : Fn m) : wr [] H = H := rfl
theorem wr_cons (x a) (w : Cache m) (H : Fn m) : wr ((x, a) :: w) H = upd (wr w H) x a := by
  funext q
  by_cases h : q = x
  · subst h; simp [wr, ovr]
  · simp only [wr, ovr, lookup_cons_ne h, upd_ne _ _ h]
theorem wr_append (w w' : Cache m) (H : Fn m) : wr (w ++ w') H = wr w (wr w' H) := by
  induction w with
  | nil => rfl
  | cons e w ih => obtain ⟨x, a⟩ := e; rw [List.cons_append, wr_cons, wr_cons, ih]

theorem mix_upd {LT x} (hx : x ∈ LT) (B H : Fn m) (a) : mix LT B (upd H x a) = upd (mix LT B H) x a := by
  funext q
  by_cases h : q = x
  · subst h; simp [mix, hx]
  · simp only [mix, upd_ne _ _ h]
theorem mix_off {T : Query → Bool} {LT} (hT : ∀ x ∈ LT, T x = true) (B H : Fn m) (q) (h : T q = false) :
    mix LT B H q = B q := by
  unfold mix; rw [ite_eq_right]; intro e; rw [hT q e] at h; cases h

theorem stepGen {Ω : Type} [Enum Ω] {LT : List Query} (hn : LT.Nodup) {t : Nat} {φ : PState m d}
    (hφ : DegS LT t φ) (X : Ω → List Query) (hX : ∀ ω, ∀ x ∈ X ω, x ∈ LT) {p r : Rat} (hp0 : 0 ≤ p)
    (hp : ∀ x ∈ LT, avg (fun ω => ind (x ∈ X ω)) ≤ p) (hr : p * t ≤ r * r)
    (F0 F1 : Ω → Fn m → QState d → Rat) (h0 : ∀ ω H, QF (F0 ω H)) (h1 : ∀ ω H, QF (F1 ω H))
    (heq : ∀ ω (φ' : PState m d), Free (· ∈ X ω) φ' →
      (E0 LT fun H => F0 ω H (φ' H)) = E0 LT fun H => F1 ω H (φ' H)) :
    Tri (avg fun ω => E0 LT fun H => F0 ω H (φ H)) (avg fun ω => E0 LT fun H => F1 ω H (φ H))
      (2 * r) (NN LT φ) := by
  have key : ∀ ω, Tri (E0 LT fun H => F0 ω H (φ H)) (E0 LT fun H => F1 ω H (φ H)) (1 + 1)
      (E0 LT fun H => qnorm (qsub (φ H) (PiS (X ω) φ H))) := fun ω => by
    have a : Tri (E0 LT fun H => F0 ω H (φ H)) (E0 LT fun H => F0 ω H (PiS (X ω) φ H)) 1 _ :=
      Tri.Es fun H => (h0 ω H).close (φ H) (PiS (X ω) φ H)
    have b : Tri (E0 LT fun H => F1 ω H (PiS (X ω) φ H)) (E0 LT fun H => F1 ω H (φ H)) 1
        (E0 LT fun H => qnorm (qsub (φ H) (PiS (X ω) φ H))) :=
      Tri.Es fun H => qnorm_qsub_comm _ _ ▸ (h1 ω H).close (PiS (X ω) φ H) (φ H)
    rw [heq ω (PiS (X ω) φ) fun H H' e => funext fun w => free_Es_self _ _ H H' e] at a
    exact a.trans b (by decide) (by decide) (Es_nonneg fun _ => qnorm_nonneg _)
  refine (Tri.avg key).scale ?_
  have i := inf_avg hn hφ X hX hp0 hp
  have n : 0 ≤ NN LT φ := Es_nonneg fun _ => qnorm_nonneg _
  have := Rat.mul_le_mul_of_nonneg_right hr n
  grind

/-- Reading a point that the state does not depend on. -/
theorem read_fresh {LT x} (hx : x ∈ LT) (B : Fn m) {φ : PState m d} (hφ : ∀ H a, φ (upd H x a) = φ H)
    (G : BitVec m → Fn m → QState d → Rat) :
    (E0 LT fun H => G (mix LT B H x) (mix LT B H) (φ H)) =
      E0 LT fun H => avg fun a => G a (upd (mix LT B H) x a) (φ H) := by
  unfold E0
  rw [Es_resample hx]
  simp only [mix_upd hx, hφ, upd_same]

variable {C : Ctx}

theorem readUntil_atMost (T : Query → Bool) (pt : Nat → Query) : ∀ fuel ctr,
    (∀ j, ctr ≤ j → j < ctr + fuel → T (pt j) = false) → (C.readUntil pt fuel ctr).AtMost T 0
  | 0, _, _ => trivial
  | fuel + 1, ctr, h => by
    rw [Ctx.readUntil]
    refine AtMost.bind (n := 0) (m := 0) ?_ fun a => ?_
    · have := atMost_ask (S := C.O) (p := T) (pt ctr)
      rwa [h ctr (Nat.le_refl _) (by omega)] at this
    · split
      · trivial
      · exact (readUntil_atMost T pt fuel (ctr + 1) fun j a b => h j (by omega) (by omega)).map _

theorem readUntil_atMost' (T : Query → Bool) (pt : Nat → Query) : ∀ fuel ctr,
    (C.readUntil pt fuel ctr).AtMost T fuel
  | 0, _ => trivial
  | fuel + 1, ctr => by
    rw [Ctx.readUntil, Nat.add_comm fuel 1]
    refine AtMost.bind ((atMost_ask (S := C.O) (p := T) (pt ctr)).mono (by split <;> omega)) fun a => ?_
    split
    · trivial
    · exact (readUntil_atMost' T pt fuel (ctr + 1)).map _

theorem sampleUntil_atMost {S : Sig} (T : S.Q → Bool) : ∀ fuel, (C.sampleUntil (S := S) fuel).AtMost T 0
  | 0 => trivial
  | fuel + 1 => by
    rw [Ctx.sampleUntil]
    refine AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun a => ?_
    split
    · trivial
    · exact (sampleUntil_atMost T fuel).map _

theorem grind_fresh {LT} (B : Fn C.P.M) (pt : Nat → Query) {φ : PState C.P.M d} : ∀ (fuel ctr : Nat)
    (G : List C.Ans → Fn C.P.M → QState d → Rat),
    (∀ j, ctr ≤ j → j < ctr + fuel → pt j ∈ LT ∧ (∀ H a, φ (upd H (pt j) a) = φ H) ∧
      ∀ i, j < i → i < ctr + fuel → pt i ≠ pt j) →
    (E0 LT fun H => (C.readUntil pt fuel ctr).ev (mix LT B H) fun l => G l (mix LT B H) (φ H)) =
      E0 LT fun H => (C.sampleUntil fuel).ev B fun l => G l (wr (C.wl pt ctr l) (mix LT B H)) (φ H)
  | 0, _, _, _ => rfl
  | fuel + 1, ctr, G, h => by
    obtain ⟨h1, h2, h3⟩ := h ctr (Nat.le_refl _) (by omega)
    have hz := readUntil_atMost (C := C) (fun q => decide (q = pt ctr)) pt fuel (ctr + 1)
      fun j a b => by simpa using h3 j (by omega) (by omega)
    have e1 := read_fresh h1 B h2 fun a H ψ => if C.admissible (a.setWidth _) then G [a] H ψ else
      (C.readUntil pt fuel (ctr + 1)).ev H fun l => G (a :: l) H ψ
    have ih := fun a => grind_fresh B pt fuel (ctr + 1) (fun l H ψ => G (a :: l) (upd H (pt ctr) a) ψ)
      fun j a b => have := h j (by omega) (by omega); ⟨this.1, this.2.1, fun i c d => this.2.2 i c (by omega)⟩
    have l1 : ∀ H : Fn C.P.M, ∀ f, (C.readUntil pt (fuel + 1) ctr).ev H f =
        if C.admissible ((H (pt ctr)).setWidth _) then f [H (pt ctr)] else
          (C.readUntil pt fuel (ctr + 1)).ev H fun l => f (H (pt ctr) :: l) := fun H f => by
      rw [Ctx.readUntil, ev_bind, ev_ask]; split
      · rfl
      · rw [ev_bind]; rfl
    have l2 : ∀ f, (C.sampleUntil (S := C.O) (fuel + 1)).ev B f = avg fun a : C.Ans =>
        if C.admissible (a.setWidth _) then f [a] else
          (C.sampleUntil (S := C.O) fuel).ev B fun l => f (a :: l) := fun f => by
      rw [Ctx.sampleUntil, ev_bind, ev_bits]
      refine avg_congr fun a => ?_
      split
      · rfl
      · rw [ev_bind]; rfl
    simp only [l1, l2]
    rw [e1]
    unfold E0 at ih ⊢
    rw [Es_avg, Es_avg]
    refine avg_congr fun a => ?_
    by_cases ha : C.admissible (a.setWidth _) = true
    · simp only [ite_eq_left ha]; refine Es_congr fun H => ?_
      simp only [Ctx.wl, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, wr_cons, wr_nil]
    · simp only [ite_eq_right ha]
      refine Eq.trans (Es_congr fun H => ?_) ((ih a).trans (Es_congr fun H => ?_))
      · exact ev_agree hz (fun q hq => upd_ne _ _ (by simpa using hq)) _
      · simp only [Ctx.wl, List.zipIdx_cons, List.map_cons, wr_cons]

end HC
end Faest
