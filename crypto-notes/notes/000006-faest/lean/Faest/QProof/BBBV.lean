import Faest.QProof.BBBV0
import Faest.QProof.QAtMost
/-! The hybrid argument for two oracles that differ on a set. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α σ τ : Type}

theorem tri_lim {b e : Rat} (h : Tri b e 2 0) (he : 0 ≤ e) : b ≤ e := by
  apply Classical.byContradiction; intro hn
  have hlt : e < b := Rat.not_le.1 hn
  have p : 0 < (b - e) / (e + 1) := div_pos' (by grind) (by grind)
  have := h ((b - e) / (e + 1)) p
  have e1 : (b - e) / (e + 1) * (e + 1) = b - e := Rat.div_mul_cancel (by grind)
  generalize (b - e) / (e + 1) = t at *
  simp only [Rat.mul_zero] at this
  grind

theorem tri_cs {a b e m M : Rat} {n : Nat} (h : Tri a b 2 m) (k : Tri b e 2 (n * M)) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (he : 0 ≤ e) : Tri a e 2 ((n + 1 : Nat) * (m + M)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : b ≤ e := tri_lim (by simpa using k) he
    exact h.mono Rat.le_refl this ⟨by decide, Rat.le_refl⟩ ⟨hm, by simp; grind⟩
  intro t ht
  have hN : (0 : Rat) < n := Rat.natCast_pos.2 hn
  have c : ((n + 1 : Nat) : Rat) = n + 1 := by push_cast; rfl
  rw [c]
  generalize (n : Rat) = N at *
  have tN := Rat.mul_pos hN ht
  have hD : 0 < N * (t + 1) + 1 := by grind
  have p1 : 0 < t / (N * (t + 1) + 1) := div_pos' ht hD
  have p2 : 0 < N * t / (N + 1) := div_pos' tN (by grind)
  have h1 := h _ p1
  have h2 := Rat.mul_le_mul_of_nonneg_left (k _ p2) (show 0 ≤ 1 + t / (N * (t + 1) + 1) by grind)
  have n1 : t ≠ 0 := by grind
  have n2 : N ≠ 0 := by grind
  have n3 : N + 1 ≠ 0 := by grind
  have n4 : N * (t + 1) + 1 ≠ 0 := by grind
  have e1 : (1 + t / (N * (t + 1) + 1)) * (1 + N * t / (N + 1)) = 1 + t := by grind
  have e2 : 1 + 1 / (t / (N * (t + 1) + 1)) = (1 + 1 / t) * (N + 1) := by grind
  have e3 : (1 + t / (N * (t + 1) + 1)) * (1 + 1 / (N * t / (N + 1))) * N = (1 + 1 / t) * (N + 1) := by grind
  rw [e2] at h1
  generalize 1 + t / (N * (t + 1) + 1) = A at *
  generalize 1 + N * t / (N + 1) = B at *
  generalize 1 + 1 / (N * t / (N + 1)) = D at *
  generalize 1 + 1 / t = E at *
  have : A * (B * e + D * (2 * 2 * (N * M))) = (1 + t) * e + E * (N + 1) * (4 * M) := by rw [← e1, ← e3]; grind
  grind

theorem put_diff {m : Nat} {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) {H G : Fn m} {S : Query → Prop}
    (hS : ∀ q, ¬ S q → H q = G q) (ψ : QState d) :
    qnorm (qsub (fun w => ψ (put (H (x w)) w)) fun w => ψ (put (G (x w)) w)) ≤ 4 * onS S x ψ := by
  have a (H : Fn m) : lsum (List.finRange d) (fun w => ind (S (x w)) * (ψ (put (H (x w)) w) * ψ (put (H (x w)) w)))
      = onS S x ψ := by
    have := lsum_invol (fun w => put (H (x w)) w) (put_invol hk H) fun w => ind (S (x w)) * (ψ w * ψ w)
    simpa only [(hk _ _).1, onS] using this
  have : 4 * onS S x ψ = 2 * onS S x ψ + 2 * onS S x ψ := by grind
  rw [this]
  conv => rhs; lhs; rw [← a H]
  conv => rhs; rhs; rw [← a G]
  rw [qn_eq, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  refine lsum_mono fun w _ => ?_
  simp only [qsub]
  by_cases s : S (x w)
  · rw [ind_true s]
    have := sq_pos (ψ (put (H (x w)) w) + ψ (put (G (x w)) w)); grind
  · rw [ind_false s, hS _ s]; grind

theorem qf_ok {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s)) : KOK K :=
  fun a s ψ => ⟨(hK a s).nonneg ψ, (hK a s).le ψ⟩

theorem bbbv {H G : Fn C.P.M} {S : Query → Prop} {t : Tag} (hS : ∀ q, ¬ S q → H q = G q)
    (ht : ∀ q, S q → q.tag = t) (o : Stp σ) {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s))
    (p : QProg C.WSig C.P.M d α) (n : Nat) (hp : p.AtMost (WQ.isRO t) (·.tag = t) n) (s ψ) :
    Tri (V H (dsg o) p s ψ K) (V G (dsg o) p s ψ K) 2 (n * Ms G S o p s ψ) := by
  have vG := fun p s ψ => V_range (C := C) (H := G) (dsg_ok o) (qf_ok hK) p s ψ
  have vH := fun p s ψ => V_range (C := C) (H := H) (dsg_ok o) (qf_ok hK) p s ψ
  have up : ∀ {a b x y : Rat} {j n : Nat}, Tri a b 2 (j * x) → j ≤ n → 0 ≤ x → x ≤ y → Tri a b 2 (n * y) :=
    fun h hj hx hy => h.mono Rat.le_refl Rat.le_refl ⟨by decide, Rat.le_refl⟩
      ⟨Rat.mul_nonneg Rat.natCast_nonneg hx, mul_le_mul' (Rat.natCast_le_natCast.2 hj) hy hx Rat.natCast_nonneg⟩
  induction p generalizing s ψ n with
  | pure a => exact Tri.of_le (by simp [V, Ms]) ((hK a s).nonneg ψ) (by simp [Ms])
  | unif j k ih =>
    have := Tri.avg fun i => ih i n (hp i) s ψ
    rwa [avg_mul_left] at this
  | query q k ih =>
    have nn := Rat.mul_nonneg (ind_nonneg (hit S q)) (qn_nonneg ψ)
    cases q with
    | sign msg =>
      have hp' : ∀ r, (k r).AtMost (WQ.isRO t) (·.tag = t) n := by simpa [QProg.AtMost, WQ.isRO] using hp
      simp only [V, Ms, ans, dsg]
      cases o msg s with
      | none =>
        exact Tri.of_le (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) nn; simp only [Option.elim]; grind)
          Rat.le_refl (Rat.mul_nonneg Rat.natCast_nonneg (by simp only [Option.elim]; grind))
      | some r => exact up (ih _ n (hp' _) _ ψ) (Nat.le_refl _) (Ms_nonneg ..) (by simp only [Option.elim]; grind)
    | ro x =>
      have hp' : ∃ j, j ≤ n ∧ (S x → 1 ≤ n) ∧ ∀ r, (k r).AtMost (WQ.isRO t) (·.tag = t) j := by
        by_cases h : WQ.isRO t (.ro x) = true
        · have hp := (ite_eq_left h).mp hp
          exact ⟨n - 1, by omega, fun _ => hp.1, hp.2⟩
        · have hp := (ite_eq_right h).mp hp; exact ⟨n, Nat.le_refl _, fun s => absurd (by simpa [WQ.isRO] using ht x s) h, hp⟩
      obtain ⟨j, hj, h1, hk⟩ := hp'
      simp only [V, Ms, ans]
      have m0 := Ms_nonneg (H := G) (S := S) (o := o) (k (G x)) s ψ
      by_cases sx : S x
      · have a1 := (vH (k (H x)) s ψ).2
        have a2 := (vG (k (G x)) s ψ).1
        have a3 : (1 : Rat) ≤ n := by exact_mod_cast h1 sx
        rw [show ind (hit S (.ro x)) = 1 from ind_true sx]
        have a4 := mul_le_mul' a3 (show qnorm ψ ≤ 1 * qnorm ψ + Ms G S o (k (G x)) s ψ by grind) (qn_nonneg ψ) (by grind)
        have := qn_nonneg ψ
        exact Tri.of_le (by grind) a2 (by grind)
      · rw [hS x sx]
        exact up (ih _ j (hk _) s ψ) hj m0 (by grind)
  | gate U _ k ih => exact ih n hp s _
  | measure b k ih =>
    have := (ih true n (hp _) s (cut b true ψ)).add (ih false n (hp _) s (cut b false ψ))
    rwa [← Rat.mul_add] at this
  | qquery x put hk k ih =>
    simp only [V, Ms]
    simp only [QProg.AtMost] at hp
    have m0 := Ms_nonneg (H := G) (S := S) (o := o) k s fun w => ψ (put (G (x w)) w)
    have o0 := onS_nonneg S x ψ
    split at hp
    · have i := ih (n - 1) hp.2 s fun w => ψ (put (G (x w)) w)
      have t1 := V_tri (H := H) o hK k s (fun w => ψ (put (G (x w)) w))
        (qsub (fun w => ψ (put (H (x w)) w)) fun w => ψ (put (G (x w)) w))
      rw [show qadd (fun w => ψ (put (G (x w)) w)) (qsub (fun w => ψ (put (H (x w)) w)) fun w => ψ (put (G (x w)) w))
        = fun w => ψ (put (H (x w)) w) from funext fun w => by simp only [qadd, qsub]; grind] at t1
      have t2 : Tri _ _ 2 (onS S x ψ) := t1.scale (by
        have := Rat.le_trans (vH k s _).2 (put_diff hk hS ψ); grind)
      have := tri_cs t2 i o0 m0 (vG ..).1
      rwa [show n - 1 + 1 = n by omega] at this
    · rename_i h
      have e : (fun w => ψ (put (H (x w)) w)) = fun w => ψ (put (G (x w)) w) := funext fun w => by
        rw [hS _ fun s => h (List.any_eq_true.2 ⟨w, List.mem_finRange w, by simpa using ht _ s⟩)]
      rw [e]
      exact up (ih n hp s _) (Nat.le_refl _) m0 (by grind)

/-- A random set, independent of the run, has small weight. -/
theorem Ms_avg {Ω : Type} [Enum Ω] [Nonempty Ω] {G : Fn C.P.M} {S : Ω → Query → Prop} {t : Tag} {ε : Rat} (h0 : 0 ≤ ε)
    (hS : ∀ q, avg (fun ω => ind (S ω q)) ≤ ε) (ht : ∀ ω q, S ω q → q.tag = t) (o : Stp σ)
    (p : QProg C.WSig C.P.M d α) (n : Nat) (hp : p.AtMost (WQ.isRO t) (·.tag = t) n) (s ψ) :
    avg (fun ω => Ms G (S ω) o p s ψ) ≤ n * ε * qnorm ψ := by
  have up : ∀ {n : Nat} {x y : Rat}, x ≤ y → n * ε * x ≤ n * ε * y := fun h =>
    Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg Rat.natCast_nonneg h0)
  have pred : ∀ {n : Nat} (x : Rat), 1 ≤ n → ε * x + (n - 1 : Nat) * ε * x = n * ε * x := fun {n} x h => by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; grind
  induction p generalizing s ψ n with
  | pure a => simp only [Ms, avg_const]; exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg h0) (qn_nonneg _)
  | unif j k ih => simp only [Ms]; rw [avg_comm]; exact avg_le fun i => ih i n (hp i) s ψ
  | query q k ih =>
    simp only [Ms, avg_add, avg_mul_right]
    cases q with
    | sign msg =>
      have hp' : ∀ r, (k r).AtMost (WQ.isRO t) (·.tag = t) n := by simpa [QProg.AtMost, WQ.isRO] using hp
      simp only [hit, ind_false not_false, avg_const, ans, dsg, Rat.zero_mul, Rat.zero_add]
      cases o msg s with
      | none => simp only [Option.elim, avg_const]; exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg h0) (qn_nonneg _)
      | some r => exact ih _ n (hp' _) _ ψ
    | ro x =>
      simp only [ans, hit]
      by_cases h : WQ.isRO t (.ro x) = true
      · have hp := (ite_eq_left h).mp hp
        have := ih (G x) _ (hp.2 _) s ψ
        have := Rat.mul_le_mul_of_nonneg_right (hS x) (qn_nonneg ψ)
        have := pred (qnorm ψ) hp.1
        grind
      · have hp := (ite_eq_right h).mp hp
        rw [avg_congr (g := fun _ => 0) fun ω => ind_false fun s => h (by simpa [WQ.isRO] using ht ω x s), avg_zero]
        have := ih (G x) _ (hp _) s ψ
        grind
  | gate U h k ih => exact Rat.le_trans (ih n hp s _) (up (h ψ))
  | measure b k ih =>
    simp only [Ms, avg_add]
    have := ih true n (hp _) s (cut b true ψ); have := ih false n (hp _) s (cut b false ψ)
    rw [← qn_cut b ψ]; grind
  | qquery x put hk k ih =>
    simp only [Ms, avg_add]
    simp only [QProg.AtMost] at hp
    split at hp
    · have i := ih _ hp.2 s fun w => ψ (put (G (x w)) w)
      rw [qn_put hk] at i
      have : avg (fun ω => onS (S ω) x ψ) ≤ ε * qnorm ψ := by
        simp only [onS]
        rw [avg_lsum, qn_eq, ← lsum_mul_left]
        exact lsum_mono fun w _ => by rw [avg_mul_right]; exact Rat.mul_le_mul_of_nonneg_right (hS _) (sq_pos _)
      have := pred (qnorm ψ) hp.1
      grind
    · rename_i h
      have i := ih _ hp s fun w => ψ (put (G (x w)) w)
      rw [qn_put hk] at i
      have : avg (fun ω => onS (S ω) x ψ) = 0 := by
        rw [avg_congr (g := fun _ => 0) fun ω => ?_, avg_zero]
        simp only [onS]
        rw [lsum_congr (g := fun _ => 0) fun w _ => ?_, lsum_zero]
        rw [ind_false fun s => h (List.any_eq_true.2 ⟨w, List.mem_finRange w, by simpa using ht _ _ s⟩), Rat.zero_mul]
      grind

end Faest.H3
