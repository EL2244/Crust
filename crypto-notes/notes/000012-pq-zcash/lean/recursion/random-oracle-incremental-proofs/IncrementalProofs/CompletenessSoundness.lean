import IncrementalProofs.ProvePasses
import IncrementalProofs.ArbitraryDomainOracle
/-! Completeness and classical soundness, with the count v of V's points, from the split lemma. -/
open Classical MeasureTheory
set_option linter.deprecated false
namespace IncrementalProofs
section
variable {D β : Type} {Ω : D → Type}
/-- g(O) is computed with ≤ v queries -/
def Comp (g : (∀ y, Ω y) → β) (v : ℕ) : Prop := ∃ A : Alg D Ω β, A.Depth v ∧ ∀ O, A.run O = g O
/-- some v-query algorithm asks every point in P(O) -/
def Cov (v : ℕ) (P : (∀ y, Ω y) → D → Prop) : Prop :=
  ∃ A : Alg D Ω Unit, A.Depth v ∧ ∀ O y, P O y → y ∈ A.trace O
theorem Alg.run_bind {α} (O : ∀ y, Ω y) (g : α → Alg D Ω β) :
    ∀ A : Alg D Ω α, (A.bind g).run O = (g (A.run O)).run O
  | .ret _ => rfl
  | .ask y k => run_bind O g (k (O y))
theorem Comp.map {γ} {g : (∀ y, Ω y) → β} {v} (h : Comp g v) (f : β → γ) : Comp (fun O => f (g O)) v := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A.bind fun b => .ret (f b), Alg.Depth.bind (g := fun b => .ret (f b)) (v := 0) (fun _ => trivial) h1,
    fun O => by rw [Alg.run_bind, h2]; rfl⟩
theorem Cov.mono {v v' P P'} (h : Cov (D := D) (Ω := Ω) v P) (hv : v ≤ v') (hp : ∀ O y, P' O y → P O y) :
    Cov v' P' := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1.mono hv, fun O y h => h2 O y (hp O y h)⟩
theorem Cov.none {v} {P : (∀ y, Ω y) → D → Prop} (h : ∀ O y, ¬ P O y) : Cov v P :=
  ⟨.ret (), trivial, fun O y x => absurd x (h O y)⟩
theorem Cov.dep {g : (∀ y, Ω y) → β} {a v} {P : β → (∀ y, Ω y) → D → Prop} (h : Comp g a)
    (hp : ∀ b, Cov v (P b)) : Cov (a+v) (fun O => P (g O) O) := by
  obtain ⟨A, h1, h2⟩ := h
  choose B h3 h4 using hp
  refine ⟨A.bind B, Alg.Depth.bind h3 h1, fun O y h => ?_⟩
  rw [Alg.trace_bind, h2]; exact List.mem_append_right _ (h4 _ _ _ h)
theorem Cov.or {a v} {P Q : (∀ y, Ω y) → D → Prop} (h : Cov a P) (h' : Cov v Q) :
    Cov (a+v) (fun O y => P O y ∨ Q O y) := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨B, h3, h4⟩ := h'
  refine ⟨A.bind fun _ => B, Alg.Depth.bind (fun _ => h3) h1, fun O y h => ?_⟩
  rw [Alg.trace_bind]; exact List.mem_append.2 (h.imp (h2 _ _) (h4 _ _))
theorem Cov.ex {v} {P : ℕ → (∀ y, Ω y) → D → Prop} : ∀ n, (∀ i < n, Cov v (P i)) →
    Cov (n * v) (fun O y => ∃ i < n, P i O y)
  | 0, _ => Cov.none (by simp)
  | n+1, h => ((Cov.ex n fun i hi => h i (by omega)).or (h n (by omega))).mono (by rw [add_mul]; omega)
      (by rintro O y ⟨i, hi, hp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact Or.inl ⟨i, h, hp⟩
          · exact Or.inr hp)
theorem Cov.cond {v} {c : Prop} {P : (∀ y, Ω y) → D → Prop} (h : c → Cov v P) :
    Cov v (fun O y => c ∧ P O y) := by
  by_cases hc : c
  · exact (h hc).mono le_rfl fun _ _ x => x.2
  · exact Cov.none fun _ _ x => hc x.1
theorem Cov.reads {In Rec : Type} {ch : (∀ y, Ω y) → List Rec → In} {a v n} {l : List Rec}
    {P : In → Rec → (∀ y, Ω y) → D → Prop} (hl : l.length ≤ n) (hc : ∀ l, Comp (fun O => ch O l) a)
    (hp : ∀ x r, Cov v (P x r)) :
    Cov (n * (a+v)) (fun O y => ∃ x r, Reads (ch O) l x r ∧ P x r O y) := by
  refine (Cov.ex (v := a+v) (P := fun i O y => ∃ h : i < l.length, P (ch O (l.take i)) l[i] O y)
    l.length fun i hi => ?_).mono (Nat.mul_le_mul_right _ hl) ?_
  · exact (Cov.dep (hc (l.take i)) fun x => hp x l[i]).mono le_rfl fun _ _ h => h.2
  · rintro O y ⟨_, _, ⟨i, h, rfl, rfl⟩, hp⟩; exact ⟨i, h, h, hp⟩

namespace Prot
variable {A Qy : Type}
/-- at most κ coins on every path -/
def CoinLe : Prot A Qy → ℕ → Prop
  | acc, _ => True
  | rej, _ => True
  | msg _ k, κ => ∀ m, CoinLe (k m) κ
  | @coin _ _ _ _ _ _, 0 => False
  | @coin _ _ _ _ _ k, κ+1 => ∀ c, CoinLe (k c) κ
theorem walk_comp {Ys : Type} (cb : Qy → Ys → A) (e : Qy) : ∀ (p : Prot A Qy) (en : p.fr.Node → D)
    (dec : ∀ n, Ω (en n) → p.fr.Coin n) κ ys, p.CoinLe κ →
    Comp (fun O => walk cb e p (fun n => dec n (O (en n))) ys) κ
  | acc, _, _, _, _, _ => ⟨.ret _, trivial, fun _ => rfl⟩
  | rej, _, _, _, _, _ => ⟨.ret _, trivial, fun _ => rfl⟩
  | msg _ _, _, _, _, [], _ => ⟨.ret _, trivial, fun _ => rfl⟩
  | msg Q k, en, dec, κ, y :: ys, h =>
      (walk_comp cb e (k (cb Q y)) (fun n => en ⟨_, n⟩) (fun n => dec ⟨_, n⟩) κ ys (h _)).map
        (fun w => (cb Q y :: w.1, w.2))
  | @coin _ _ _ _ _ _, _, _, 0, _, h => h.elim
  | @coin _ _ _ _ _ k, en, dec, κ+1, ys, h => by
      have := fun c => walk_comp cb e (k c) (fun n => en (some ⟨c, n⟩)) (fun n => dec (some ⟨c, n⟩))
        κ ys (h c)
      choose B h1 h2 using this
      exact ⟨.ask (en none) fun w => B (dec none w), fun _ => h1 _, fun O => h2 _ O⟩
theorem ver_cov : ∀ (p : Prot A Qy) (en : p.fr.Node → D) (dec : ∀ n, Ω (en n) → p.fr.Coin n) κ π,
    p.CoinLe κ → Cov κ (fun O y => ∃ τ, p.fr.Cons (fun n => dec n (O (en n))) τ ∧ p.msgs τ = π ∧
      y ∈ (p.fr.pts τ).map en)
  | acc, _, _, _, _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h⟩; cases h)
  | rej, _, _, _, _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h⟩; cases h)
  | msg _ _, _, _, _, [], _ => Cov.none (by rintro _ _ ⟨⟨_, _⟩, _, h, _⟩; cases h)
  | msg Q k, en, dec, κ, m :: π, h =>
      (ver_cov (k m) (fun n => en ⟨_, n⟩) (fun n => dec ⟨_, n⟩) κ π (h _)).mono le_rfl (by
        rintro O y ⟨⟨m', τ⟩, h1, h2, h3⟩
        obtain ⟨rfl, h4⟩ := List.cons.inj h2
        obtain ⟨_, h5, rfl⟩ := List.mem_map.1 h3
        obtain ⟨n, h6, rfl⟩ := List.mem_map.1 h5
        exact ⟨τ, h1, h4, List.mem_map.2 ⟨n, h6, rfl⟩⟩)
  | @coin _ _ _ _ _ _, _, _, 0, _, h => h.elim
  | @coin _ _ _ _ _ k, en, dec, κ+1, π, h => by
      have := fun c => ver_cov (k c) (fun n => en (some ⟨c, n⟩)) (fun n => dec (some ⟨c, n⟩))
        κ π (h c)
      choose B h1 h2 using this
      refine ⟨.ask (en none) fun w => B (dec none w), fun _ => h1 _, ?_⟩
      rintro O y ⟨⟨c, τ⟩, ⟨rfl, h3⟩, h4, h5⟩
      obtain ⟨_, h6, rfl⟩ := List.mem_map.1 h5
      rcases List.mem_cons.1 h6 with rfl | h6
      · exact List.mem_cons_self
      · obtain ⟨n, h7, rfl⟩ := List.mem_map.1 h6
        exact List.mem_cons_of_mem _ (h2 _ O _ ⟨τ, h3, h4, List.mem_map.2 ⟨n, h7, rfl⟩⟩)
end Prot
end

namespace Stk
variable {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ} (S : Stk Fi Cf Z Qy A D Ω ε)
/-- the points asked to verify record r -/
def Pt (φ : Fi) (J k : ℕ) (x : Cf × Qy) (r : Rec Cf A) (O : ∀ y, Ω y) (y : D) : Prop :=
  ∃ j, k = j+1 ∧ ∃ τ, S.fs.Acc O ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩ τ ∧ (S.prot _).msgs τ = r.2.2 ∧
    y ∈ S.fs.points _ τ
variable {S} {l κ R : ℕ}
theorem pt_cov (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ) {φ J k} (hk : k ≤ J) (hJ : J < l)
    (x r) : Cov κ (S.Pt φ J k x r) := by
  rcases k with _ | j
  · exact Cov.none (by rintro _ _ ⟨_, h, _⟩; cases h)
  · refine (Prot.ver_cov (S.prot ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩) (fun n => S.enc ⟨_, n⟩) (S.dec _) κ
      r.2.2 (hκ _ hk hJ)).mono le_rfl ?_
    rintro O y ⟨_, h, τ, h1, h2, h3⟩
    cases h
    exact ⟨τ, h1.1, h2, h3⟩
theorem child_comp (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ) {φ J j} (hk : j < J)
    (hJ : J < l) (x rs) : Comp (fun O => (S.job O φ J).child j x rs) κ :=
  (Prot.walk_comp (S.comb J j) S.emp (S.prot (S.stm φ J j x rs)) (fun n => S.enc ⟨_, n⟩) (S.dec _) κ
    ((List.range (rs.length / S.L - 1)).map fun v => S.ys rs (v+1)) (hκ _ hk hJ)).map
    (fun w => (if rs.length % S.L = 0 then x.1 else lc x.1 rs, S.split J j (rs.length % S.L)
      (if rs.length / S.L = 0 then x.2 else w.2)))
theorem jr_cov (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ) {φ J n} (hJ : J < l) :
    ∀ j x st, j ≤ J → (∀ rs ∈ st, List.length rs ≤ n) → Cov (j * ((2*n+1) * κ))
      (fun O y => ∃ k x' r, (S.job O φ J).JR j x st k x' r ∧ S.Pt φ J k x' r O y)
  | 0, _, _, _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h, _⟩; cases h)
  | _+1, _, [], _, _ => Cov.none (by rintro _ _ ⟨_, _, _, h, _⟩; cases h)
  | j+1, x, rs :: st, hj, hn => by
      refine ((Cov.reads (hn rs List.mem_cons_self) (child_comp hκ (φ := φ) hj hJ x)
        (pt_cov hκ (φ := φ) (k := j) (by omega) hJ)).or
        (Cov.dep (child_comp hκ (φ := φ) hj hJ x rs) fun x' => jr_cov hκ (φ := φ) hJ j x' st (by omega)
          fun a h => hn a (List.mem_cons_of_mem _ h))).mono (le_of_eq (by ring)) ?_
      rintro O y ⟨k, x', r, ⟨rfl, h⟩ | h, hp⟩
      · exact Or.inl ⟨x', r, h, hp⟩
      · exact Or.inr ⟨k, x', r, h, hp⟩
theorem shape_len (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) {O φ J} (hJ : J < l) : ∀ j N st, j ≤ J →
    N < (S.job O φ J).W j → (S.job O φ J).Shape j N st → ∀ rs ∈ st, rs.length ≤ (R+1) * S.L
  | 0, _, _, _, _, h => by cases h; simp
  | _+1, _, [], _, _, h => h.elim
  | j+1, N, rs :: st, hj, hN, ⟨h1, h2⟩ => by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · have : N / (S.job O φ J).W j < (S.R J j + 1) * S.L :=
          (Nat.div_lt_iff_lt_mul (Job.W_pos _ j)).2 hN
        have := Nat.mul_le_mul_right S.L (Nat.succ_le_succ (hR J j hj hJ))
        simp only [Nat.succ_eq_add_one] at this; omega
      · exact shape_len hR hJ j _ st (by omega) (Nat.mod_lt _ (Job.W_pos _ j)) h2 a ha
theorem above_O (O O' φ z0 tl) : ∀ d j, (S.sch O φ).above z0 tl j d = (S.sch O' φ).above z0 tl j d
  | 0, _ => rfl
  | d+1, j => by rw [Sch.above, Sch.above, above_O O O' φ z0 tl d]; rfl

/-- v = O(l^2 L R κ) -/
def vB (l L R κ : ℕ) : ℕ := l * ((2 * L + l * (2 * ((R+1) * L) + 1) + 1) * κ)

theorem rd_cov [∀ y, Nonempty (Ω y)] (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ)
    (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) (φ z0 t i σ) (ht : t < S.L ^ l) :
    Cov (vB l S.L R κ) (fun O y => (S.sch O φ).Shape t i σ ∧
      ∃ J k x r, (S.sch O φ).Rd z0 t σ J k x r ∧ S.Pt φ J k x r O y) := by
  let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
  have hlt : ∀ J, S.L ^ J ≤ t → J < l := fun J h =>
    (Nat.pow_lt_pow_iff_right (by have := S.hL; omega)).1 (h.trans_lt ht)
  refine (Cov.ex (v := (2 * S.L + l * (2 * ((R+1) * S.L) + 1) + 1) * κ)
    (P := fun J O y => ((σ.tiles J).length ≤ 2 * S.L ∧ ∃ x r, Reads (fun rs =>
        ((S.sch O0 φ).lastc ((S.sch O0 φ).cfg z0 t σ.tiles (J+1)) rs, S.emp)) (σ.tiles J) x r ∧
        S.Pt φ J J x r O y) ∨
      ((∀ st, σ.jobs J = .inl st → ∀ rs ∈ st, rs.length ≤ (R+1) * S.L) ∧ ∃ k x r,
        (S.job O φ J).JRS J ((S.sch O0 φ).cfg z0 t σ.tiles J, S.emp) (σ.jobs J) k x r ∧
        S.Pt φ J k x r O y)) l fun J hJ => ?_).mono le_rfl ?_
  · refine (Cov.or (a := 2 * S.L * (0 + κ)) (v := l * ((2 * ((R+1) * S.L) + 1) * κ) + κ)
      (Cov.cond fun h => Cov.reads h (fun _ => ⟨.ret _, trivial, fun _ => rfl⟩)
        (pt_cov hκ le_rfl hJ)) (Cov.cond fun h => ?_)).mono (le_of_eq (by ring)) fun _ _ => id
    cases e : σ.jobs J with
    | inl st => exact (jr_cov hκ hJ J _ st le_rfl (h st e)).mono
                  ((Nat.mul_le_mul_right _ hJ.le).trans (Nat.le_add_right _ _)) fun _ _ => id
    | inr r =>
      refine (pt_cov hκ (φ := φ) le_rfl hJ ((S.sch O0 φ).cfg z0 t σ.tiles J, S.emp) r).mono
        (Nat.le_add_left _ _) ?_
      rintro O y ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩; exact h
  · rintro O y ⟨hs, J, k, x, r, ⟨rfl, h⟩ | ⟨ha, h⟩, hp⟩
    · have h1 := (hs k).1
      refine ⟨k, ?_, Or.inl ⟨h1 ▸ (S.sch O φ).count_le t i k, x, r, ?_, hp⟩⟩
      · obtain ⟨j, rfl, _⟩ := hp
        obtain ⟨n, hn, _⟩ := h
        apply hlt
        by_contra hc
        rw [Sch.hi, if_neg (by omega), Nat.div_eq_of_lt (show t < (S.sch O φ).L ^ (j+1) from not_le.1 hc)] at h1
        omega
      · rw [Sch.cfg, above_O O O0] at h; exact h
    · refine ⟨J, hlt J ha.2, Or.inr ⟨fun st e => ?_, k, x, r, ?_, hp⟩⟩
      · have := (hs J).2.1 ha
        rw [e] at this
        exact shape_len hR (hlt J ha.2) J _ st le_rfl this.1 this.2
      · rw [Sch.cfg, above_O O O0] at h; exact h

variable (S)
/-- completeness: for EVERY O, F, z0, z, t, Pi -/
theorem ivc_complete (O : ∀ y, Ω y) (φ : Fi) (z0 : Z) : (S.sch O φ).V z0 z0 0 (.st Sch.empty) ∧
    ∀ z t π, (S.sch O φ).V z0 z t π → (S.sch O φ).V z0 (S.f φ z) (t+1) ((S.sch O φ).U z0 t π) :=
  ⟨Sch.V_zero _ z0, fun z t => (S.sch O φ).ivc_complete z0 z t⟩

/-- soundness, classical: a q-query algorithm outputs an accepted (F,z0,z,t,Pi), t < L^l, with
(z,Pi) ≠ (F^t z0, Pi_t) with probability ≤ (q+v) ε -/
theorem ivc_unique [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
  [∀ y, DiscreteMeasurableSpace (Ω y)] (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ) (hR : ∀ J j, j < J → J < l → S.R J j ≤ R)
    (q : ℕ) (Adv : Alg D Ω (Fi × Z × Z × ℕ × Pf (Rec Cf A))) (hA : Adv.Depth q) :
    (rom D Ω).real {O | ∃ φ z0 z t π, Adv.run O = (φ, z0, z, t, π) ∧ t < S.L ^ l ∧
      (S.sch O φ).V z0 z t π ∧ (z, π) ≠ ((S.f φ)^[t] z0, (S.sch O φ).Pi z0 t)}
      ≤ (q + vB l S.L R κ : ℕ) * ε := by
  have hc : ∀ o : Fi × Z × Z × ℕ × Pf (Rec Cf A), Cov (vB l S.L R κ) (fun O y => o.2.2.2.1 < S.L ^ l ∧
      (S.sch O o.1).V o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 ∧ ∃ J k x r,
      (S.sch O o.1).VRd o.2.1 o.2.2.2.1 o.2.2.2.2 J k x r ∧ S.Pt o.1 J k x r O y) := by
    rintro ⟨φ, z0, z, t, σ | ⟨t', i, σ⟩⟩ <;> refine Cov.cond fun ht => ?_
    · exact (rd_cov hκ hR φ z0 t 0 σ ht).mono le_rfl fun O y h => ⟨h.1.1.1, h.2⟩
    · exact (Cov.cond fun h : t' < t => rd_cov hκ hR φ z0 t' i σ (h.trans ht)).mono le_rfl
        fun O y h => ⟨h.1.1, h.1.2.2.1.1, h.2⟩
  obtain ⟨B, hB, hB'⟩ := Cov.dep ⟨Adv, hA, fun _ => rfl⟩ hc
  refine (measureReal_mono ?_).trans (hit_rom h0 S.fs.BadPt (S.fs.badPt_le h0) B _ hB)
  rintro O ⟨φ, z0, z, t, π, e, ht, hv, hn⟩
  obtain ⟨J, k, x, r, g1, g2, g3, g4⟩ := Sch.ivc_unique_core (S.hon O φ) π hv hn
  obtain ⟨j, rfl, τ, g5, g6⟩ := S.break_of h1 g2 g3 g4
  obtain ⟨y, g7, g8⟩ := S.fs.break_hit g5
  refine ⟨y, hB' O y ?_, g8⟩
  simp only [e]
  exact ⟨ht, hv, J, _, x, r, g1, j, rfl, τ, g5.1, g6, g7⟩
end Stk
#print axioms Stk.ivc_complete
#print axioms Stk.ivc_unique
end IncrementalProofs
