import Faest.QProof.IcmBase
/-! Hybrid arguments over the cipher calls. -/
namespace Faest.QI
open Prog hiding pure bind
open H3
variable {S : Sig} {κ n m d : Nat} {α σ Ω : Type} {H : Fn m} {h : Handler S Sig.empty σ}

/-- At each point the answers differ with probability at most `ε`. -/
def Rare (μ : Prog Sig.empty Ω) (G : Ω → Orc σ κ n) (G0 : Orc σ κ n) (ε : Rat) : Prop :=
  ∀ s c, μ.expect (fun ω => ind (G ω s c ≠ G0 s c)) ≤ ε

theorem calls_unif {j} {k : Fin (j + 1) → CP S κ n m d α} {q c} : QProg.Calls (.unif j k) q c ↔ ∀ i, (k i).Calls q c :=
  ⟨fun e i => ⟨e.1 i, e.2 i⟩, fun e => ⟨fun i => (e i).1, fun i => (e i).2⟩⟩
theorem calls_measure {b} {k : Bool → CP S κ n m d α} {q c} : QProg.Calls (.measure b k) q c ↔ ∀ i, (k i).Calls q c :=
  ⟨fun e i => ⟨e.1 i, e.2 i⟩, fun e => ⟨fun i => (e i).1, fun i => (e i).2⟩⟩
theorem calls_ask {x : S.Q} {k : S.R x → CP S κ n m d α} {q c} :
    QProg.Calls (.query (.ask x) k : CP S κ n m d α) q c ↔ ∀ i, (k i).Calls q c := by
  simp only [QProg.Calls, QProg.AtMost, Bool.false_eq_true, ite_false, forall_and]
theorem calls_call {x} {k : BitVec n → CP S κ n m d α} {q c} :
    QProg.Calls (.query (.call x) k : CP S κ n m d α) q c ↔ 1 ≤ c ∧ ∀ i, (k i).Calls q (c - 1) := by
  simp only [QProg.Calls, QProg.AtMost, Bool.false_eq_true, ite_false, ite_true, forall_and]
  exact ⟨fun e => ⟨e.2.1, e.1, e.2.2⟩, fun e => ⟨e.2.1, e.1, e.2.2⟩⟩
theorem calls_super {x} {k : Unit → CP S κ n m d α} {q c} :
    QProg.Calls (.query (.super x) k : CP S κ n m d α) q c ↔ 1 ≤ q ∧ (k ()).Calls (q - 1) c := by
  simp only [QProg.Calls, QProg.AtMost, Bool.false_eq_true, ite_false, ite_true]
  exact ⟨fun e => ⟨e.1.1, e.1.2 (), e.2 ()⟩, fun e => ⟨⟨e.1, fun _ => e.2.1⟩, fun _ => e.2.2⟩⟩
theorem calls_qquery {x put hk} {k : CP S κ n m d α} {q c} : QProg.Calls (.qquery x put hk k) q c ↔ k.Calls q c := by
  simp only [QProg.Calls, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false]

noncomputable def onD (D : CipherQ κ n → Prop) (u : SuperQ κ n d) (ψ : QState d) : Rat :=
  lsum (List.finRange d) fun w => ind (D (u.c w)) * (ψ w * ψ w)

theorem onD_nonneg (D) (u : SuperQ κ n d) (ψ) : 0 ≤ onD D u ψ :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (sq_pos _)

theorem sup_diff (u : SuperQ κ n d) (g g' : CipherQ κ n → BitVec n) (ψ : QState d) :
    qnorm (qsub (sup u g ψ) (sup u g' ψ)) ≤ 4 * onD (fun c => g c ≠ g' c) u ψ := by
  have a (f : CipherQ κ n → BitVec n) : lsum (List.finRange d)
      (fun w => ind (g (u.c w) ≠ g' (u.c w)) * (sup u f ψ w * sup u f ψ w)) = onD (fun c => g c ≠ g' c) u ψ := by
    have := H3.lsum_invol (fun w => u.put (f (u.c w)) w) (fun w => by rw [(u.keeps _ w).1, (u.keeps _ w).2])
      fun w => ind (g (u.c w) ≠ g' (u.c w)) * (ψ w * ψ w)
    simpa only [(u.keeps _ _).1, onD, sup] using this
  rw [show ∀ x : Rat, 4 * x = 2 * x + 2 * x from fun x => by grind]
  conv => rhs; lhs; rw [← a g]
  conv => rhs; rhs; rw [← a g']
  rw [qn_eq, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  refine lsum_mono fun w _ => ?_
  simp only [qsub]
  by_cases s : g (u.c w) = g' (u.c w)
  · rw [ind_false (fun e => e s), show sup u g ψ w = sup u g' ψ w by simp only [sup, s]]; grind
  · rw [ind_true s]
    have := sq_pos (sup u g ψ w + sup u g' ψ w); grind

/-- Total weight on `D` of the calls in the run with `G`: `a` for each classical call and `b` for each in superposition. -/
noncomputable def touch (H : Fn m) (h : Handler S Sig.empty σ) (G : Orc σ κ n) (D : σ → CipherQ κ n → Prop) (a b : Rat) :
    CP S κ n m d α → σ → QState d → Rat
  | .pure _, _, _ => 0
  | .unif _ k, s, ψ => avg fun i => touch H h G D a b (k i) s ψ
  | .query (.ask q) k, s, ψ => (h q s).expect fun r => touch H h G D a b (k r.1) r.2 ψ
  | .query (.call c) k, s, ψ => a * (ind (D s c) * qnorm ψ) + touch H h G D a b (k (G s c)) s ψ
  | .query (.super u) k, s, ψ => b * onD (D s) u ψ + touch H h G D a b (k ()) s (sup u (G s) ψ)
  | .gate U _ k, s, ψ => touch H h G D a b k s (applyGate U ψ)
  | .measure f k, s, ψ => touch H h G D a b (k true) s (cut f true ψ) + touch H h G D a b (k false) s (cut f false ψ)
  | .qquery x put _ k, s, ψ => touch H h G D a b k s fun w => ψ (put (H (x w)) w)

theorem touch_nonneg {G : Orc σ κ n} {D a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (B : CP S κ n m d α) (s ψ) :
    0 ≤ touch H h G D a b B s ψ := by
  induction B generalizing s ψ with
  | pure => exact Rat.le_refl
  | unif j k ih => exact avg_nonneg fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ask q => exact expect_nonneg _ fun r => ih _ _ _
    | call c => exact Rat.add_nonneg (Rat.mul_nonneg ha (Rat.mul_nonneg (ind_nonneg _) (qn_nonneg _))) (ih _ _ _)
    | super u => exact Rat.add_nonneg (Rat.mul_nonneg hb (onD_nonneg ..)) (ih _ _ _)
  | gate _ _ _ ih => exact ih _ _
  | measure _ _ ih => exact Rat.add_nonneg (ih _ _ _) (ih _ _ _)
  | qquery _ _ _ _ ih => exact ih _ _

theorem bbbvC {G G0 : Orc σ κ n} {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s)) {B : CP S κ n m d α} {q c}
    (hB : B.Calls q c) (s ψ) :
    Tri (runC H h G G B s ψ K) (runC H h G0 G0 B s ψ K + touch H h G0 (fun s c => G s c ≠ G0 s c) 1 0 B s ψ) 2
      (q * touch H h G0 (fun s c => G s c ≠ G0 s c) 0 1 B s ψ) := by
  have o1 : (0 : Rat) ≤ 1 := by decide
  have t1 := fun (B : CP S κ n m d α) s ψ =>
    touch_nonneg (H := H) (h := h) (G := G0) (D := fun s c => G s c ≠ G0 s c) o1 Rat.le_refl B s ψ
  have t2 := fun (B : CP S κ n m d α) s ψ =>
    touch_nonneg (H := H) (h := h) (G := G0) (D := fun s c => G s c ≠ G0 s c) Rat.le_refl o1 B s ψ
  have v (G : Orc σ κ n) (B : CP S κ n m d α) (s) := runC_QF (H := H) (h := h) (Gc := G) (Gq := G) hK B s
  induction B generalizing s ψ q c with
  | pure a => exact Tri.of_le (by simp [runC, touch]) (by simpa [runC, touch] using (hK a s).nonneg ψ) (by simp [touch])
  | unif j k ih =>
    have := Tri.avg fun i => ih i (calls_unif.1 hB i) s ψ
    rwa [avg_mul_left, avg_add] at this
  | query x k ih =>
    cases x with
    | ask x =>
      have := Tri.expect (h x s) fun r => ih r.1 (calls_ask.1 hB _) r.2 ψ
      rwa [expect_mul_left, expect_add] at this
    | call x =>
      simp only [runC, touch]
      by_cases e : G s x = G0 s x
      · have := ih (G0 s x) ((calls_call.1 hB).2 _) s ψ
        rw [e, ind_false (fun e => e rfl)]
        simpa only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add] using this
      · rw [ind_true e]
        have a1 := (v G (k (G s x)) s).le ψ
        have a2 := (v G0 (k (G0 s x)) s).nonneg ψ
        have a3 := t1 (k (G0 s x)) s ψ
        have a4 := t2 (k (G0 s x)) s ψ
        exact Tri.of_le' (by grind) (by have := qn_nonneg ψ; grind) (Rat.mul_nonneg Rat.natCast_nonneg (by grind))
    | super u =>
      simp only [runC, touch, Rat.zero_mul, Rat.zero_add, Rat.one_mul]
      have hp := calls_super.1 hB
      have i := ih () hp.2 s (sup u (G0 s) ψ)
      have a := (v G (k ()) s).tri (sup u (G0 s) ψ) (qsub (sup u (G s) ψ) (sup u (G0 s) ψ))
      rw [show qadd (sup u (G0 s) ψ) (qsub (sup u (G s) ψ) (sup u (G0 s) ψ)) = sup u (G s) ψ from
        funext fun w => by simp only [qadd, qsub]; grind] at a
      have a' : Tri _ _ 2 (onD (fun c => G s c ≠ G0 s c) u ψ) := a.scale (by
        have := Rat.le_trans ((v G (k ()) s).le _) (sup_diff u (G s) (G0 s) ψ); grind)
      have := tri_cs a' i (onD_nonneg ..) (t2 ..) (Rat.add_nonneg ((v G0 _ s).nonneg _) (t1 ..))
      rwa [show q - 1 + 1 = q by omega] at this
  | gate U _ k ih => exact ih hB s _
  | measure b k ih =>
    have := (ih true (calls_measure.1 hB _) s (cut b true ψ)).add (ih false (calls_measure.1 hB _) s (cut b false ψ))
    rw [← Rat.mul_add] at this
    refine this.right (Std.le_of_eq ?_)
    simp only [runC, touch]; grind
  | qquery x put hk k ih => exact ih (calls_qquery.1 hB) s _

theorem Rare.nonneg {μ : Prog Sig.empty Ω} {G : Ω → Orc σ κ n} {G0 ε} (hG : Rare μ G G0 ε) (s : σ) : 0 ≤ ε :=
  Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) (hG s ⟨true, 0, 0⟩)

theorem expect_onD {μ : Prog Sig.empty Ω} {D : Ω → CipherQ κ n → Prop} {ε} (hD : ∀ c, μ.expect (fun ω => ind (D ω c)) ≤ ε)
    (u : SuperQ κ n d) (ψ) : μ.expect (fun ω => onD (D ω) u ψ) ≤ ε * qnorm ψ := by
  simp only [onD]
  rw [expect_lsum, qn_eq, ← lsum_mul_left]
  refine lsum_mono fun w _ => ?_
  simp only [Rat.mul_comm _ (ψ w * ψ w), expect_mul_left]
  exact Rat.mul_le_mul_of_nonneg_left (hD _) (sq_pos _)

/-- A random set, independent of the run, has small weight. -/
theorem expect_touch {μ : Prog Sig.empty Ω} {D : Ω → σ → CipherQ κ n → Prop} {G : Orc σ κ n} {ε a b : Rat} (h0 : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : ∀ s c, μ.expect (fun ω => ind (D ω s c)) ≤ ε) {B : CP S κ n m d α} {q c : Nat}
    (hB : B.Calls q c) (s ψ) : μ.expect (fun ω => touch H h G (D ω) a b B s ψ) ≤ (a * c + b * q) * ε * qnorm ψ := by
  have nn (q c : Nat) : 0 ≤ (a * c + b * q) * ε :=
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg ha Rat.natCast_nonneg) (Rat.mul_nonneg hb Rat.natCast_nonneg)) h0
  have pred {j : Nat} (e : 1 ≤ j) : ((j - 1 : Nat) : Rat) = j - 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; grind
  induction B generalizing s ψ q c with
  | pure a => simp only [touch, expect_const]; exact Rat.mul_nonneg (nn ..) (qn_nonneg _)
  | unif j k ih => simp only [touch]; rw [expect_avg_comm]; exact avg_le fun i => ih i (calls_unif.1 hB i) s ψ
  | query x k ih =>
    cases x with
    | ask x => simp only [touch]; rw [expect_comm]; exact expect_le _ fun r => ih _ (calls_ask.1 hB _) _ ψ
    | call x =>
      have hp := calls_call.1 hB
      have i := ih (G s x) (hp.2 _) s ψ
      have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (hD s x) (qn_nonneg ψ)) ha
      simp only [touch, expect_add, expect_mul_left, Rat.mul_comm _ (qnorm ψ)]
      rw [pred hp.1] at i
      grind
    | super u =>
      have hp := calls_super.1 hB
      have i := ih () hp.2 s (sup u (G s) ψ)
      have := Rat.mul_le_mul_of_nonneg_left (expect_onD (hD s) u ψ) hb
      simp only [touch, expect_add, expect_mul_left]
      rw [pred hp.1, qn_sup] at i
      grind
  | gate U hU k ih => exact Rat.le_trans (ih hB s _) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (nn ..))
  | measure f k ih =>
    simp only [touch, expect_add]
    have := ih true (calls_measure.1 hB _) s (cut f true ψ); have := ih false (calls_measure.1 hB _) s (cut f false ψ)
    rw [← qn_cut f ψ]; grind
  | qquery x put hk k ih =>
    have i := ih (calls_qquery.1 hB) s fun w => ψ (put (H (x w)) w)
    rwa [qn_put hk] at i

theorem mixed {μ : Prog Sig.empty Ω} {G : Ω → Orc σ κ n} {G0 ε} (hG : Rare μ G G0 ε)
    {K : Ω → α → σ → QState d → Rat} (hK : ∀ ω a s, QF (K ω a s)) {B : CP S κ n m d α} {q c} (hB : B.Calls q c) (s ψ) :
    Tri (μ.expect fun ω => runC H h (G ω) (G ω) B s ψ (K ω))
      (μ.expect (fun ω => runC H h G0 G0 B s ψ (K ω)) + c * ε * qnorm ψ) (2 * q) (ε * qnorm ψ) := by
  have o1 : (0 : Rat) ≤ 1 := by decide
  have t := Tri.expect μ fun ω => bbbvC (H := H) (h := h) (G := G ω) (G0 := G0) (hK ω) hB s ψ
  rw [expect_add, expect_mul_left] at t
  have a := expect_touch (H := H) (h := h) (G := G0) (hG.nonneg s) o1 Rat.le_refl hG hB s ψ
  have b := Rat.mul_le_mul_of_nonneg_left (expect_touch (H := H) (h := h) (G := G0) (hG.nonneg s) Rat.le_refl o1 hG hB s ψ)
    (Rat.natCast_nonneg (a := q))
  exact (t.right (by grind)).scale (by grind)

end Faest.QI
