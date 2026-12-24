import IncrementalProofs.Updater
/-! When V asks v points, V's verdict (waivers included) is computed by a query tree. -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs
section
variable {D β γ : Type} {Ω : D → Type}
theorem Comp.const (b : β) (v) : Comp (fun _ : ∀ y, Ω y => b) v := ⟨.ret b, trivial, fun _ => rfl⟩
theorem Comp.of {g g' : (∀ y, Ω y) → β} {v v'} (h : Comp g v) (hv : v ≤ v') (e : ∀ O, g O = g' O) :
    Comp g' v' := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1.mono hv, fun O => (h2 O).trans (e O)⟩
theorem Comp.bind {g : (∀ y, Ω y) → β} {f : β → (∀ y, Ω y) → γ} {a v} (h : Comp g a)
    (hf : ∀ b, Comp (f b) v) : Comp (fun O => f (g O) O) (a+v) := by
  obtain ⟨A, h1, h2⟩ := h
  choose B h3 h4 using hf
  exact ⟨A.bind B, Alg.Depth.bind h3 h1, fun O => by rw [Alg.run_bind, h2, h4]⟩
theorem Comp.and {P Q : (∀ y, Ω y) → Prop} {a v} (h : Comp P a) (h' : Comp Q v) :
    Comp (fun O => P O ∧ Q O) (a+v) := h.bind fun b => h'.map (b ∧ ·)
theorem Comp.cond {c : Prop} {P : (∀ y, Ω y) → Prop} {v} (h : c → Comp P v) :
    Comp (fun O => c ∧ P O) v := by
  by_cases hc : c
  · exact (h hc).map (c ∧ ·)
  · exact (Comp.const False v).of le_rfl fun _ => by simp [hc]
theorem Comp.all {P : ℕ → (∀ y, Ω y) → Prop} {v} : ∀ n, (∀ i < n, Comp (P i) v) →
    Comp (fun O => ∀ i < n, P i O) (n * v)
  | 0, _ => (Comp.const True _).of le_rfl fun _ => by simp
  | n+1, h => ((Comp.all n fun i hi => h i (by omega)).and (h n (by omega))).of
      (by rw [add_mul]; omega) fun _ => propext Nat.forall_lt_succ_right.symm
theorem Comp.reads {In Rec : Type} {ch : (∀ y, Ω y) → List Rec → In} {a v n} {l : List Rec}
    {P : In → Rec → (∀ y, Ω y) → Prop} (hl : l.length ≤ n) (hc : ∀ l, Comp (fun O => ch O l) a)
    (hp : ∀ x r, Comp (P x r) v) : Comp (fun O => ∀ x r, Reads (ch O) l x r → P x r O) (n * (a+v)) := by
  refine (Comp.all (v := a+v) (P := fun i O => ∀ h : i < l.length, P (ch O (l.take i)) l[i] O)
    l.length fun i hi => ?_).of (Nat.mul_le_mul_right _ hl) fun O => propext ⟨?_, ?_⟩
  · exact ((hc (l.take i)).bind fun x => hp x l[i]).of le_rfl fun _ => by simp [hi]
  · rintro h _ _ ⟨i, hi, rfl, rfl⟩; exact h i hi hi
  · intro h i _ hi; exact h _ _ ⟨i, hi, rfl, rfl⟩
theorem Prot.ver_comp {A Qy} : ∀ (p : Prot A Qy) (en : p.fr.Node → D) (dec : ∀ n, Ω (en n) → p.fr.Coin n)
    κ π, p.CoinLe κ → Comp (fun O : ∀ y, Ω y => ∃ τ, (p.fr.Cons (fun n => dec n (O (en n))) τ ∧
      p.fr.res τ = some ()) ∧ p.msgs τ = π) κ
  | .acc, _, _, _, π, _ => (Comp.const ([] = π) _).of le_rfl fun _ =>
      propext ⟨fun h => ⟨(), ⟨trivial, rfl⟩, h⟩, fun ⟨_, _, h⟩ => h⟩
  | .rej, _, _, _, _, _ => (Comp.const False _).of le_rfl fun _ =>
      propext ⟨False.elim, by rintro ⟨_, ⟨_, h⟩, _⟩; cases h⟩
  | .msg _ _, _, _, _, [], _ => (Comp.const False _).of le_rfl fun _ =>
      propext ⟨False.elim, by rintro ⟨⟨_, _⟩, _, h⟩; cases h⟩
  | .msg Q k, en, dec, κ, m :: π, h =>
      (ver_comp (k m) (fun n => en ⟨_, n⟩) (fun n => dec ⟨_, n⟩) κ π (h _)).of le_rfl fun O => propext
        ⟨fun ⟨τ, h1, h2⟩ => ⟨⟨m, τ⟩, h1, congrArg (m :: ·) h2⟩, by
          rintro ⟨⟨m', τ⟩, h1, h2⟩
          obtain ⟨rfl, h4⟩ := List.cons.inj h2
          exact ⟨τ, h1, h4⟩⟩
  | @Prot.coin _ _ _ _ _ _, _, _, 0, _, h => h.elim
  | @Prot.coin _ _ _ _ _ k, en, dec, κ+1, π, h => by
      have := fun c => ver_comp (k c) (fun n => en (some ⟨c, n⟩)) (fun n => dec (some ⟨c, n⟩)) κ π (h c)
      choose B h1 h2 using this
      refine ⟨.ask (en none) fun w => B (dec none w), fun _ => h1 _, fun O => (h2 _ O).trans (propext
        ⟨fun ⟨τ, ⟨a, b⟩, c⟩ => ⟨⟨_, τ⟩, ⟨⟨rfl, a⟩, b⟩, c⟩, ?_⟩)⟩
      rintro ⟨⟨c, τ⟩, ⟨⟨rfl, a⟩, b⟩, c'⟩
      exact ⟨τ, ⟨a, b⟩, c'⟩
end
namespace Stk
variable {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ}
  {S : Stk Fi Cf Z Qy A D Ω ε} {l κ R : ℕ}
theorem W_O (O O' φ J) (j) : (S.job O φ J).W j = (S.job O' φ J).W j := by rw [W_eq, W_eq]
theorem shape_O (O O' φ J) : ∀ j N st, (S.job O φ J).Shape j N st = (S.job O' φ J).Shape j N st
  | 0, _, _ => rfl
  | _+1, _, [] => rfl
  | j+1, _, _ :: _ => by rw [Job.Shape, Job.Shape, shape_O O O' φ J j, W_O O O']
theorem Shape_O (O O' φ t i σ) : (S.sch O φ).Shape t i σ = (S.sch O' φ).Shape t i σ := by
  have : ∀ J N s, (S.job O φ J).ShapeS J N s = (S.job O' φ J).ShapeS J N s := by
    rintro J N (s | s) <;> simp only [Job.ShapeS, W_O O O', shape_O O O']
  refine forall_congr fun j => ?_
  exact congrArg (fun x => _ ∧ (_ → x) ∧ _) (this j _ _)
variable (hκ : ∀ X, X.j < X.J → X.J < l → (S.prot X).CoinLe κ)
include hκ
theorem acc_comp {φ J k} (hk : k ≤ J) (hJ : J < l) (x r) :
    Comp (fun O => (S.job O φ J).acc k x r) κ := by
  rcases k with _ | j
  · exact Comp.const (r = _) _
  · exact Prot.ver_comp (S.prot ⟨φ, J, j, x.1, x.2, r.1, r.2.1⟩) (fun n => S.enc ⟨_, n⟩) (S.dec _) κ
      r.2.2 (hκ _ hk hJ)
theorem jr_comp {φ J n} (hJ : J < l) : ∀ j x st, j ≤ J → (∀ rs ∈ st, List.length rs ≤ n) →
    Comp (fun O => ∀ k x' r, (S.job O φ J).JR j x st k x' r → (S.job O φ J).acc k x' r)
      (j * ((2*n+1) * κ))
  | 0, _, _, _, _ => (Comp.const True _).of le_rfl fun _ => by simp [Job.JR]
  | _+1, _, [], _, _ => (Comp.const True _).of le_rfl fun _ => by simp [Job.JR]
  | j+1, x, rs :: st, hj, hn => by
      refine ((Comp.reads (hn rs List.mem_cons_self) (child_comp hκ (φ := φ) hj hJ x)
        (acc_comp hκ (φ := φ) (k := j) (by omega) hJ)).and
        ((child_comp hκ (φ := φ) hj hJ x rs).bind fun x' => jr_comp (φ := φ) hJ j x' st (by omega)
          fun a h => hn a (List.mem_cons_of_mem _ h))).of (le_of_eq (by ring)) fun O => propext ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ k x' r (⟨rfl, h⟩ | h)
        · exact a _ _ h
        · exact b _ _ _ h
      · exact fun h => ⟨fun _ _ g => h _ _ _ (Or.inl ⟨rfl, g⟩), fun _ _ _ g => h _ _ _ (Or.inr g)⟩
theorem step_comp {φ J} (hJ : J < l) : ∀ j x st, j ≤ J →
    Comp (fun O => (S.job O φ J).step j x st) (j * (2 * κ))
  | 0, x, _, _ => ⟨.ret (.inr (S.F φ x.1, S.ans φ J 0 x.1 x.2, [])), trivial, fun _ => rfl⟩
  | _+1, _, [], _ => ⟨.ret _, trivial, fun _ => rfl⟩
  | j+1, x, rs :: st, hj => by
      refine (((child_comp hκ (φ := φ) hj hJ x rs).bind fun x' => step_comp (φ := φ) hJ j x' st
        (by omega)).bind (v := κ) (f := fun s O => match s with
          | .inl rest' => .inl (rs :: rest')
          | .inr r => if (rs ++ [r]).length = (S.R J j + 1) * S.L then
              (.inr ((S.job O φ J).asm j x (rs ++ [r])) : Job.St _)
            else .inl ((rs ++ [r]) :: Job.init j)) ?_).of (le_of_eq (by ring)) fun O => ?_
      · rintro (s | r)
        · exact Comp.const _ _
        · exact (Prot.walk_comp (S.comb J j) S.emp (S.prot (S.stm φ J j x (rs ++ [r])))
            (fun n => S.enc ⟨_, n⟩) (S.dec _) κ _ (hκ _ hj hJ)).map fun w =>
            if (rs ++ [r]).length = (S.R J j + 1) * S.L then (.inr (_, _, w.1) : Job.St _)
            else .inl ((rs ++ [r]) :: Job.init j)
      · rw [Job.step]; split <;> simp only [*] <;> rfl
variable [∀ y, Nonempty (Ω y)]
theorem next_comp (φ z0 t σ) (ht : t < S.L ^ l) : ∀ i,
    Comp (fun O => (S.sch O φ).Next z0 t i σ) (l * (2 * κ)) := by
  let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
  have hc : ∀ O j, (S.sch O φ).cfg z0 t σ.tiles j = (S.sch O0 φ).cfg z0 t σ.tiles j :=
    fun O j => above_O O O0 φ z0 _ _ _
  rintro (_ | i)
  · exact (Comp.const ((S.sch O0 φ).Next z0 t 0 σ) _).of le_rfl fun O => by
      simp only [Sch.Next, hc O]; rfl
  · cases e : ((S.sch O0 φ).mid t)[i]? with
    | none => exact (Comp.const ((S.sch O0 φ).move t σ) _).of le_rfl fun O => by
                rw [Sch.Next, show ((S.sch O φ).mid t)[i]? = none from e]; rfl
    | some j =>
      have ha : (S.sch O0 φ).act t j := by
        by_contra ha
        have := List.count_pos_iff.2 (List.mem_of_getElem? e)
        rw [Sch.count_mid, if_neg ha] at this; omega
      have hj : j < l := (Nat.pow_lt_pow_iff_right (a := S.L) S.hL).1 (ha.2.trans_lt ht)
      have : Comp (fun O => (S.job O φ j).stepS j ((S.sch O0 φ).cfg z0 t σ.tiles j, S.emp) (σ.jobs j))
          (j * (2 * κ)) := by
        cases σ.jobs j with
        | inl st => exact step_comp hκ hj j _ st le_rfl
        | inr r => exact Comp.const _ _
      exact (this.map fun s => (⟨σ.tiles, Function.update σ.jobs j s⟩ : MS _)).of
        (Nat.mul_le_mul_right _ hj.le) fun O => by
          rw [Sch.Next, show ((S.sch O φ).mid t)[i]? = some j from e]; simp only [hc O]; rfl
variable (hR : ∀ J j, j < J → J < l → S.R J j ≤ R) (hl : 0 < l)
include hR hl
theorem v0_comp (φ z0 t i σ) (ht : t < S.L ^ l) :
    Comp (fun O => (S.sch O φ).V0 z0 t i σ) (vB l S.L R κ) := by
  let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
  have hc : ∀ O j, (S.sch O φ).cfg z0 t σ.tiles j = (S.sch O0 φ).cfg z0 t σ.tiles j :=
    fun O j => above_O O O0 φ z0 _ _ _
  refine (Comp.cond (c := (S.sch O0 φ).Shape t i σ) fun hs => ?_).of le_rfl fun O => by
    rw [Sch.V0, Shape_O O O0]
  refine (Comp.all (v := (2 * S.L + l * (2 * ((R+1) * S.L) + 1) + 1) * κ)
    (P := fun J O => (∀ x r, Reads (fun rs => ((S.sch O0 φ).lastc ((S.sch O0 φ).cfg z0 t σ.tiles (J+1)) rs,
        S.emp)) (σ.tiles J) x r → (S.job O φ J).acc J x r) ∧ ((S.sch O0 φ).act t J → ∀ k x r,
        (S.job O φ J).JRS J ((S.sch O0 φ).cfg z0 t σ.tiles J, S.emp) (σ.jobs J) k x r →
        (S.job O φ J).acc k x r)) l fun J hJ => ?_).of le_rfl fun O => propext ⟨?_, ?_⟩
  · rw [show (2 * S.L + l * (2 * ((R+1) * S.L) + 1) + 1) * κ =
      2 * S.L * (0 + κ) + (l * ((2 * ((R+1) * S.L) + 1) * κ) + κ) by ring]
    refine Comp.and (Comp.reads ((hs J).1 ▸ (S.sch O0 φ).count_le t i J) (fun _ => Comp.const _ _)
        (acc_comp hκ le_rfl hJ)) ?_
    by_cases ha : (S.sch O0 φ).act t J
    · have := (hs J).2.1 ha
      cases e : σ.jobs J with
      | inl st =>
        rw [e] at this
        exact (jr_comp hκ hJ J _ st le_rfl (shape_len hR hJ J _ st le_rfl this.1 this.2)).of
          ((Nat.mul_le_mul_right _ hJ.le).trans (Nat.le_add_right _ _)) fun _ =>
          propext ⟨fun h _ => h, fun h => h ha⟩
      | inr r => exact (acc_comp hκ (φ := φ) le_rfl hJ ((S.sch O0 φ).cfg z0 t σ.tiles J, S.emp) r).of
                  (Nat.le_add_left _ _) fun _ => propext ⟨by rintro h _ _ _ _ ⟨rfl, rfl, rfl⟩; exact h,
                    fun h => h ha _ _ _ ⟨rfl, rfl, rfl⟩⟩
    · exact (Comp.const True _).of le_rfl fun _ => by simp [ha]
  · intro h J k x r g
    by_cases hJ : J < l
    · rcases g with ⟨rfl, g⟩ | ⟨ha, g⟩ <;> rw [hc O] at g
      · exact (h _ hJ).1 _ _ g
      · exact (h _ hJ).2 ha _ _ _ g
    · have := (S.records_le hR hl ht hs).1 J (by omega)
      rcases g with ⟨rfl, n, g, _⟩ | ⟨ha, _⟩
      · simp [this.1] at g
      · exact absurd ((Nat.pow_lt_pow_iff_right (a := S.L) S.hL).1 (ha.2.trans_lt ht)) hJ
  · intro h J _
    rw [← hc O, ← hc O]
    exact ⟨fun _ _ g => h _ _ _ _ (Or.inl ⟨rfl, g⟩), fun ha _ _ _ g => h _ _ _ _ (Or.inr ⟨ha, g⟩)⟩
theorem v_comp (φ z0 z t) (ht : t < S.L ^ l) : ∀ π,
    Comp (fun O => (S.sch O φ).V z0 z t π) (2 * vB l S.L R κ + l * (2 * κ))
  | .st σ => ((v0_comp hκ hR hl φ z0 t 0 σ ht).map (· ∧ z = S.out φ
      ((S.sch (fun _ => Classical.arbitrary _) φ).cfg z0 t σ.tiles 0))).of (by omega) fun O => by
        rw [Sch.cfg, above_O _ O]; rfl
  | .waiver t' i σ => by
      let O0 : ∀ y, Ω y := fun _ => Classical.arbitrary _
      refine Comp.cond fun h => Comp.cond (c := i ≤ ((S.sch O0 φ).mid t').length + 1) fun _ => ?_
      have : ((S.sch O0 φ).nxt t' i).1 < S.L ^ l := by unfold Sch.nxt; split <;> dsimp only <;> omega
      exact ((v0_comp hκ hR hl φ z0 t' i σ (h.trans ht)).and ((next_comp hκ φ z0 t' σ (h.trans ht) i).bind
        fun σ' => (v0_comp hκ hR hl φ z0 _ ((S.sch O0 φ).nxt t' i).2 σ' this).map Not)).of (by omega)
        fun _ => rfl
end Stk
theorem Par.v_count {P : Par} {n s} [NeZero s] (E : P.Enc n s) {l} (hl : 0 < l) (C z0 z t π)
    (ht : t < (2 ^ P.lam) ^ l) : Comp (fun O => ((Par.stk E).sch O C).V z0 z t π)
      (2 * Stk.vB l (2 ^ P.lam) (parR P.k P.lam l l) (2 * parR P.k P.lam l l) +
        l * (2 * (2 * parR P.k P.lam l l))) :=
  Stk.v_comp (Par.coins E l) (fun _ j h h' => parR_mono P.k P.lam (j := j+1) h'.le (by omega)) hl
    C z0 z t ht π
#print axioms Par.v_count
end IncrementalProofs
