import Faest.QProof.BBBV
import Faest.QProof.Ev
/-! Semi-classical puncturing, and the query weight as the success of `pick`. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α β σ : Type}

theorem V_bind {H : Fn C.P.M} {sg : Sg σ} (p : QProg C.WSig C.P.M d α) (f : α → QProg C.WSig C.P.M d β)
    (s ψ) (K : β → σ → QState d → Rat) :
    V H sg (p.bind f) s ψ K = V H sg p s ψ fun a s ψ => V H sg (f a) s ψ K := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i s ψ
  | query q k ih => simp only [QProg.bind, V, ih]
  | gate U _ k ih => exact ih s _
  | measure b k ih => simp only [QProg.bind, V, ih]
  | qquery x put hk k ih => exact ih s _

def Kb : Bool → σ → QState d → Rat := fun b _ ψ => b2r b * qnorm ψ
theorem Kb_ok : KOK (Kb : Bool → σ → QState d → Rat) := fun b _ ψ =>
  have h := QF.mul (d := d) (b2r_range b).1 (b2r_range b).2
  ⟨h.nonneg ψ, h.le ψ⟩
def Kf : Option α → σ → QState d → Rat := fun a => Kb a.isNone
theorem Kf_ok : KOK (Kf : Option α → σ → QState d → Rat) := fun a => Kb_ok a.isNone

abbrev Hit (sel : C.Key → Bool) (q : Query) : Prop := C.hitsKey sel q = true
theorem Hit.tag {sel : C.Key → Bool} {q} (h : Hit sel q) : q.tag = .H3 := by
  simp only [Hit, hitsKey, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem onS_cut (sel : C.Key → Bool) (x : Fin d → Query) (ψ : QState d) :
    onS (Hit sel) x ψ = qnorm (cut (fun w => C.hitsKey sel (x w)) true ψ) := by
  rw [qn_eq]; refine lsum_congr fun w _ => ?_
  unfold cut
  by_cases h : C.hitsKey sel (x w) = true
  · rw [ind_true (p := Hit sel (x w)) h]; simp [h]
  · rw [ind_false (p := Hit sel (x w)) h]; simp [h]

theorem tri_cs1 {a b e m M : Rat} {n : Nat} (h : Tri a b 1 m) (k : Tri b e 1 (n * M)) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (he : 0 ≤ e) : Tri a e 1 ((n + 1 : Nat) * (m + M)) :=
  (tri_cs (m := m / 4) (M := M / 4) (n := n) (h.scale (by grind)) (k.scale (by grind)) (by grind) (by grind) he).scale
    (by grind)

theorem sc {H G : Fn C.P.M} {sel : C.Key → Bool} (hS : ∀ q, ¬ Hit sel q → H q = G q) (o : Stp σ)
    {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s)) {K' : Option α → σ → QState d → Rat} (ok : KOK K')
    (e : ∀ a s ψ, K a s ψ ≤ K' (some a) s ψ)
    (p : QProg C.WSig C.P.M d α) (n : Nat) (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) n) (s ψ) :
    Tri (V H (dsg o) p s ψ K) (V G (dsg o) (C.punct sel p) s ψ K') 1 (n * V G (dsg o) (C.punct sel p) s ψ Kf) := by
  have vG := fun p s ψ => V_range (C := C) (H := G) (dsg_ok o) ok p s ψ
  have vF := fun p s ψ => V_range (C := C) (d := d) (α := Option α) (H := G) (dsg_ok o) Kf_ok p s ψ
  have vH := fun p s ψ => V_range (C := C) (H := H) (dsg_ok o) (qf_ok hK) p s ψ
  have up : ∀ {a b x y : Rat} {j n : Nat}, Tri a b 1 (j * x) → j ≤ n → 0 ≤ x → x ≤ y → Tri a b 1 (n * y) :=
    fun h hj hx hy => h.mono Rat.le_refl Rat.le_refl ⟨by decide, Rat.le_refl⟩
      ⟨Rat.mul_nonneg Rat.natCast_nonneg hx, mul_le_mul' (Rat.natCast_le_natCast.2 hj) hy hx Rat.natCast_nonneg⟩
  induction p generalizing s ψ n with
  | pure a => exact Tri.of_le' (e a s ψ) (ok _ _ _).1 (Rat.mul_nonneg Rat.natCast_nonneg (Kf_ok _ _ _).1)
  | unif j k ih =>
    have := Tri.avg fun i => ih i n (hp i) s ψ
    rwa [avg_mul_left] at this
  | query q k ih =>
    cases q with
    | sign msg =>
      have hp' : ∀ r, (k r).AtMost (WQ.isRO .H3) (·.tag = .H3) n := by simpa [QProg.AtMost, WQ.isRO] using hp
      simp only [punct, V, ans, dsg]
      cases o msg s with
      | none => exact Tri.of_le' Rat.le_refl Rat.le_refl (by simp)
      | some r => exact ih _ n (hp' _) _ ψ
    | ro x =>
      have hp' : ∃ j, j ≤ n ∧ (Hit sel x → 1 ≤ n) ∧ ∀ r, (k r).AtMost (WQ.isRO .H3) (·.tag = .H3) j := by
        by_cases h : WQ.isRO .H3 (.ro x) = true
        · have hp := (ite_eq_left h).mp hp
          exact ⟨n - 1, by omega, fun _ => hp.1, hp.2⟩
        · have hp := (ite_eq_right h).mp hp
          exact ⟨n, Nat.le_refl _, fun s => absurd (by simpa [WQ.isRO] using s.tag) h, hp⟩
      obtain ⟨j, hj, h1, hk⟩ := hp'
      by_cases sx : Hit sel x
      · have a1 := (vH (.query (.ro x) k) s ψ).2
        have a3 : (1 : Rat) ≤ n := by exact_mod_cast h1 sx
        rw [punct, ite_eq_left sx]
        have a4 := Rat.mul_le_mul_of_nonneg_right a3 (qn_nonneg ψ)
        have a2 := (ok none s ψ).1
        have := qn_nonneg ψ
        have ef : V G (dsg o) (.pure none : QProg C.WSig C.P.M d (Option α)) s ψ Kf = qnorm ψ := by
          simp [V, Kf, Kb, b2r]
        rw [ef]
        exact Tri.of_le (by simp only [V] at *; grind) a2 (by grind)
      · rw [punct, ite_eq_right sx]
        simp only [V, ans, hS x sx]
        exact up (ih _ j (hk _) s ψ) hj (vF ..).1 Rat.le_refl
  | gate U _ k ih => exact ih n hp s _
  | measure b k ih =>
    have := (ih true n (hp _) s (cut b true ψ)).add (ih false n (hp _) s (cut b false ψ))
    rwa [← Rat.mul_add] at this
  | qquery x put hk k ih =>
    simp only [punct, V, ite_true, Bool.false_eq_true, ite_false]
    simp only [QProg.AtMost] at hp
    generalize hb : (fun w => C.hitsKey sel (x w)) = b
    have bw : ∀ w, b w = C.hitsKey sel (x w) := fun w => by rw [← hb]
    have eF : (fun w => cut b false ψ (put (H (x w)) w)) = fun w => cut b false ψ (put (G (x w)) w) := funext fun w => by
      by_cases h : Hit sel (x w)
      · have h' : C.hitsKey sel (x w) = true := h
        simp [cut, bw, (hk _ w).1, h']
      · rw [hS _ h]
    have kf : Kf (none : Option α) s (cut b true ψ) = qnorm (cut b true ψ) := by simp [Kf, Kb, b2r]
    have k0 := (ok none s (cut b true ψ)).1
    have m0 := (vF (C.punct sel k) s fun w => cut b false ψ (put (G (x w)) w)).1
    have g0 := (vG (C.punct sel k) s fun w => cut b false ψ (put (G (x w)) w)).1
    have o0 := qn_nonneg (cut b true ψ)
    rw [kf]
    split at hp
    · have i := ih (n - 1) hp.2 s fun w => cut b false ψ (put (G (x w)) w)
      have t1 := V_tri (H := H) o hK k s (fun w => cut b false ψ (put (H (x w)) w))
        (fun w => cut b true ψ (put (H (x w)) w))
      rw [show qadd (fun w => cut b false ψ (put (H (x w)) w)) (fun w => cut b true ψ (put (H (x w)) w))
        = fun w => ψ (put (H (x w)) w) from funext fun w => by
          simp only [qadd, cut]; cases b (put (H (x w)) w) <;> simp] at t1
      have t2 : Tri _ _ 1 (qnorm (cut b true ψ)) := t1.scale (by
        have := (vH k s fun w => cut b true ψ (put (H (x w)) w)).2
        rw [qn_put hk] at this; grind)
      rw [eF] at t2
      have := tri_cs1 t2 i o0 m0 g0
      rw [show n - 1 + 1 = n by omega] at this
      exact this.right (by grind)
    · rename_i h
      have e' : cut b false ψ = ψ := funext fun w => by
        have : b w = false := by
          cases c : b w
          · rfl
          · exact absurd (List.any_eq_true.2 ⟨w, List.mem_finRange w, by
              simpa using Hit.tag (sel := sel) (by rw [Hit, ← bw, c])⟩) h
        simp [cut, this]
      rw [e'] at eF m0 g0 ⊢
      rw [eF]
      exact (up (ih n hp s _) (Nat.le_refl _) m0 (by grind)).right (by grind)

theorem Ms_avg2 {Ω : Type} [Enum Ω] [Nonempty Ω] {G : Fn C.P.M} {S : Ω → Query → Prop} {S' : Query → Prop} {ε : Rat}
    (hS : ∀ q, avg (fun ω => ind (S ω q)) ≤ ε * ind (S' q)) (o : Stp σ)
    (p : QProg C.WSig C.P.M d α) (s ψ) : avg (fun ω => Ms G (S ω) o p s ψ) ≤ ε * Ms G S' o p s ψ := by
  induction p generalizing s ψ with
  | pure a => simp [Ms]
  | unif j k ih => simp only [Ms]; rw [avg_comm, ← avg_mul_left]; exact avg_mono fun i => ih i s ψ
  | query q k ih =>
    simp only [Ms, avg_add, avg_mul_right]
    cases q with
    | sign msg =>
      simp only [hit, ind_false not_false, avg_const, ans, dsg, Rat.zero_mul, Rat.zero_add]
      cases o msg s with
      | none => simp
      | some r => exact ih _ _ ψ
    | ro x =>
      simp only [ans, hit]
      have := ih (G x) s ψ
      have := Rat.mul_le_mul_of_nonneg_right (hS x) (qn_nonneg ψ)
      grind
  | gate U h k ih => exact ih s _
  | measure b k ih =>
    simp only [Ms, avg_add]
    have := ih true s (cut b true ψ); have := ih false s (cut b false ψ)
    grind
  | qquery x put hk k ih =>
    simp only [Ms, avg_add]
    have i := ih s fun w => ψ (put (G (x w)) w)
    have : avg (fun ω => onS (S ω) x ψ) ≤ ε * onS S' x ψ := by
      simp only [onS]
      rw [avg_lsum, ← lsum_mul_left]
      exact lsum_mono fun w _ => by
        rw [avg_mul_right, ← Rat.mul_assoc ε]; exact Rat.mul_le_mul_of_nonneg_right (hS _) (sq_pos _)
    grind

theorem lsum_range_succ (j : Nat) (f : Nat → Rat) :
    lsum (List.range (j + 1)) f = f 0 + lsum (List.range j) fun i => f (i + 1) := by
  rw [List.range_succ_eq_map, lsum_cons, lsum_map]

theorem Ms_pick {G : Fn C.P.M} {sel : C.Key → Bool} (o : Stp σ) (p : QProg C.WSig C.P.M d α) (n : Nat)
    (hp : p.AtMost (WQ.isRO .H3) (·.tag = .H3) n) (s ψ) :
    Ms G (Hit sel) o p s ψ ≤ lsum (List.range n) fun i => V G (dsg o) (C.pick sel p i) s ψ Kb := by
  induction p generalizing s ψ n with
  | pure a => exact lsum_nonneg fun _ _ => (Kb_ok _ _ _).1
  | unif j k ih => simp only [Ms, pick, V]; rw [← avg_lsum]; exact avg_mono fun i => ih i n (hp i) s ψ
  | query q k ih =>
    cases q with
    | sign msg =>
      have hp' : ∀ r, (k r).AtMost (WQ.isRO .H3) (·.tag = .H3) n := by simpa [QProg.AtMost, WQ.isRO] using hp
      simp only [Ms, pick, V, hit, ind_false not_false, ans, dsg, Rat.zero_mul, Rat.zero_add]
      cases o msg s with
      | none => simp [lsum_zero]
      | some r => exact ih _ n (hp' _) _ ψ
    | ro x =>
      by_cases h : x.tag = .H3
      · have hp := (ite_eq_left (by simpa [WQ.isRO] using h)).mp hp
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        rw [lsum_range_succ]
        simp only [Ms, pick, ite_eq_left h, ite_true, Nat.add_one_ne_zero, ite_false, V, ans, hit, Nat.add_sub_cancel]
        have := ih (G x) j (hp.2 _) s ψ
        have e : Kb (C.hitsKey sel x) s ψ = ind (Hit sel x) * qnorm ψ := by rw [Kb, b2r_eq]
        grind
      · have hp := (ite_eq_right (by simpa [WQ.isRO] using h)).mp hp
        simp only [Ms, pick, ite_eq_right h, V, ans, hit]
        rw [ind_false fun s : Hit sel x => h s.tag]
        have := ih (G x) n (hp _) s ψ
        grind
  | gate U h k ih => exact ih n hp s _
  | measure b k ih =>
    simp only [Ms, pick, V, lsum_add]
    have := ih true n (hp _) s (cut b true ψ); have := ih false n (hp _) s (cut b false ψ)
    grind
  | qquery x put hk k ih =>
    simp only [QProg.AtMost] at hp
    split at hp
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [lsum_range_succ]
      simp only [Ms, pick, ite_eq_left h, ite_true, Nat.add_one_ne_zero, ite_false, V, Nat.add_sub_cancel]
      have := ih j hp.2 s fun w => ψ (put (G (x w)) w)
      rw [onS_cut]
      simp only [Kb, b2r, ite_true, Bool.false_eq_true, ite_false]
      grind
    · rename_i h
      simp only [Ms, pick, ite_eq_right h, V]
      have := ih n hp s fun w => ψ (put (G (x w)) w)
      have z : onS (Hit sel) x ψ = 0 := by
        simp only [onS]
        rw [lsum_congr (g := fun _ => 0) fun w _ => ?_, lsum_zero]
        rw [ind_false fun s : Hit sel (x w) => h (List.any_eq_true.2 ⟨w, List.mem_finRange w, by simpa using s.tag⟩),
          Rat.zero_mul]
      grind

end Faest.H3
