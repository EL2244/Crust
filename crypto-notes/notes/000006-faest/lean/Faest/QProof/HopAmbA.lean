import Faest.QProof.Es
import Faest.QProof.Rec
import Faest.QProof.QCount
/-! General lemmas for the ambiguity hop. -/
namespace Faest
namespace Amb
open Prog
variable {m d : Nat} {α β σ : Type} {S : Sig}

theorem ev_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f : β → Rat) :
    (p.bind g).ev H f = p.ev H fun a => (g a).ev H f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr ih
  | query q k ih => exact ih _

theorem ev_mono (H : Fn m) (p : Prog (RO m) α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) : p.ev H f ≤ p.ev H g := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact avg_mono ih
  | query q k ih => exact ih _

theorem ev_le (H : Fn m) (p : Prog (RO m) α) {f : α → Rat} {c : Rat} (h : ∀ a, f a ≤ c) : p.ev H f ≤ c := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact avg_le ih
  | query q k ih => exact ih _

theorem ev_le_on (H : Fn m) {p : Prog (RO m) α} {P : α → Prop} (hp : All P p) {f g : α → Rat}
    (h : ∀ a, P a → f a ≤ g a) : p.ev H f ≤ p.ev H g := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => exact avg_mono fun i => ih i (hp i)
  | query q k ih => exact ih _ (hp _)

theorem ev_affine (H : Fn m) (p : Prog (RO m) α) (f : α → Rat) (c x : Rat) :
    p.ev H (fun a => (f a + c) * x) = (p.ev H f + c) * x := by
  induction p with
  | pure a => rfl
  | unif n k ih =>
    show avg (fun i => (k i).ev H _) = (avg (fun i => (k i).ev H f) + c) * x
    rw [avg_congr ih, avg_mul_right, avg_add, avg_const]
  | query q k ih => exact ih _

theorem ev_bits (H : Fn m) (n : Nat) (f : BitVec n → Rat) : (bits n : Prog (RO m) _).ev H f = avg f := by
  have := expect_bits n f
  rw [← this, bits, bits, expect_unif]; rfl

theorem ev_lift (H : Fn m) (ov : Query → Option (BitVec m)) {g : Query → Prog (RO m) (BitVec m)}
    (hg : ∀ q, g q = (ov q).elim (ask (S := RO m) q) .pure) (p : Prog (RO m) α) (f : α → Rat) :
    (p.lift (S := RO m) g).ev H f = p.ev (ovr ov H) f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr ih
  | query q k ih =>
    rw [lift_query, ev_bind, hg]
    show _ = (k (ovr ov H q)).ev _ f
    unfold ovr at *
    cases ov q <;> exact ih _

theorem runK_bind (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (ψ : QState d)
    (K : β → QState d → Rat) : (p.bind g).runK H ψ K = p.runK H ψ fun a χ => (g a).runK H χ K := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i ψ
  | query q k ih => exact ih _ ψ
  | gate U h k ih => exact ih _
  | measure b k ih => simp only [QProg.bind, QProg.runK, ih]
  | qquery x put h k ih => exact ih _

theorem runK_ofProg (H : Fn m) (p : Prog (RO m) α) (ψ : QState d) (K : α → QState d → Rat) :
    (QProg.ofProg p : QProg (RO m) m d α).runK H ψ K = p.ev H fun a => K a ψ := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr ih
  | query q k ih => exact ih _

theorem runK_mono (H : Fn m) (p : QProg (RO m) m d α) (ψ : QState d) {K K' : α → QState d → Rat}
    (h : ∀ a χ, K a χ ≤ K' a χ) : p.runK H ψ K ≤ p.runK H ψ K' := by
  induction p generalizing ψ with
  | pure a => exact h a ψ
  | unif n k ih => exact avg_mono fun i => ih i ψ
  | query q k ih => exact ih _ ψ
  | gate U _ k ih => exact ih _
  | measure b k ih =>
    have := ih true (cut b true ψ); have := ih false (cut b false ψ); simp only [QProg.runK]; grind
  | qquery x put _ k ih => exact ih _

theorem runK_add (H : Fn m) (p : QProg (RO m) m d α) (ψ : QState d) (K K' : α → QState d → Rat) :
    p.runK H ψ (fun a χ => K a χ + K' a χ) = p.runK H ψ K + p.runK H ψ K' := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [QProg.runK, ih, avg_add]
  | query q k ih => exact ih _ ψ
  | gate U _ k ih => exact ih _
  | measure b k ih => simp only [QProg.runK, ih]; grind
  | qquery x put _ k ih => exact ih _

theorem qnorm_eq (ψ : QState d) : qnorm ψ = lsum (List.finRange d) fun w => ψ w * ψ w := sumFin_eq ..

theorem mul_self_nn (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -x := by grind
    have := Rat.mul_nonneg this this; grind

theorem qnorm_nn (ψ : QState d) : 0 ≤ qnorm ψ := by
  rw [qnorm_eq]; exact lsum_nonneg fun _ _ => mul_self_nn _

theorem qnorm_cut (b : Fin d → Bool) (ψ : QState d) :
    qnorm (cut b true ψ) + qnorm (cut b false ψ) = qnorm ψ := by
  simp only [qnorm_eq, ← lsum_add]
  refine lsum_congr fun w _ => ?_
  unfold cut; cases b w <;> simp

theorem qnorm_put {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (y : Query → BitVec m) (ψ : QState d) :
    qnorm (fun w => ψ (put (y (x w)) w)) = qnorm ψ := by
  have hi : ∀ a b, put (y (x a)) a = put (y (x b)) b → a = b := fun a b e => by
    have h1 : x a = x b := by rw [← (hk (y (x a)) a).1, e, (hk _ b).1]
    rw [← (hk (y (x a)) a).2, e, h1, (hk _ b).2]
  simp only [qnorm_eq]
  rw [← lsum_map (List.finRange d) (fun w => put (y (x w)) w) fun w => ψ w * ψ w]
  exact lsum_perm ((perm_elems (nodup_map_of_inj (List.nodup_finRange d) hi) fun a => by
    obtain ⟨b, e⟩ := surj_of_inj hi a
    exact List.mem_map.2 ⟨b, List.mem_finRange _, e⟩)) _

theorem qnorm_init : qnorm (qinit d) ≤ 1 := by
  rw [qnorm_eq]
  cases d with
  | zero => simp; decide
  | succ d =>
    rw [lsum_congr (g := fun w => ind (w = 0)) fun w _ => by
      unfold qinit; by_cases h : w = 0
      · subst h; simp [ind_true]
      · have : w.val ≠ 0 := fun e => h (Fin.ext e)
        simp [ind_false h, this], lsum_ind_eq_of_nodup (List.nodup_finRange _)]
    exact ind_le_one _

/-- A potential on the handler's state that grows by at most `ρ` per counted query. -/
theorem runK_potential (H : Fn m) {h : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)} {ov} {p : S.Q → Bool}
    {I : σ → Prop} {Φ : σ → Rat} {ρ : Rat} (hρ : 0 ≤ ρ) (hΦ : ∀ s, 0 ≤ Φ s)
    (hI : ∀ q s, I s → All (fun r => I r.2) (h q s))
    (hs : ∀ q s, I s → (h q s).ev H (fun r => Φ r.2) ≤ Φ s + if p q then ρ else 0)
    (A : QProg S m d α) {n : Nat} (hA : A.AtMost p (fun _ => false) n) (s : σ) (hs0 : I s) (ψ : QState d) :
    (A.simulate h ov s).runK H ψ (fun r χ => Φ r.2 * qnorm χ) ≤ (Φ s + n * ρ) * qnorm ψ := by
  have nn : ∀ (s) (n : Nat), 0 ≤ Φ s + n * ρ := fun s n =>
    Rat.add_nonneg (hΦ s) (Rat.mul_nonneg Rat.natCast_nonneg hρ)
  induction A generalizing n s ψ with
  | pure a =>
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nn _)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hρ; show Φ s ≤ _; grind
  | unif j k ih => exact avg_le fun i => ih i (hA i) s hs0 ψ
  | query q k ih =>
    rw [QProg.atMost_query] at hA
    simp only [QProg.simulate, runK_bind, runK_ofProg]
    refine Rat.le_trans (ev_le_on H (hI q s hs0) fun r hr => ih r.1 (hA.2 r.1) r.2 hr ψ) ?_
    rw [ev_affine H (h q s) (fun r => Φ r.2)]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nn _)
    have := hs q s hs0
    by_cases e : p q
    · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hA.1 e; omega⟩
      simp only [e, ite_true, Nat.add_sub_cancel] at this ⊢
      push_cast; grind
    · simp only [e] at this ⊢; grind
  | gate U hU k ih =>
    exact Rat.le_trans (ih hA s hs0 _) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (nn s n))
  | measure b k ih =>
    have h1 := ih true (hA true) s hs0 (cut b true ψ)
    have h2 := ih false (hA false) s hs0 (cut b false ψ)
    simp only [QProg.simulate, QProg.runK]
    rw [← qnorm_cut b ψ]; grind
  | qquery x put hk k ih =>
    rw [QProg.atMost_qquery, QProg.touches_false] at hA
    refine Rat.le_trans (ih hA.2 s hs0 _) ?_
    rw [qnorm_put hk (fun z => (ov s z).getD (H z)) ψ]; exact Rat.le_refl

theorem runK_sim_mono (H : Fn m) {h : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)} {ov} {I : σ → Prop}
    (hI : ∀ q s, I s → All (fun r => I r.2) (h q s)) {K K' : α × σ → QState d → Rat}
    (hK : ∀ r χ, I r.2 → K r χ ≤ K' r χ) (A : QProg S m d α) (s : σ) (h0 : I s) (ψ : QState d) :
    (A.simulate h ov s).runK H ψ K ≤ (A.simulate h ov s).runK H ψ K' := by
  induction A generalizing s ψ with
  | pure a => exact hK _ _ h0
  | unif j k ih => exact avg_mono fun i => ih i s h0 ψ
  | query q k ih =>
    simp only [QProg.simulate, runK_bind, runK_ofProg]
    exact ev_le_on H (hI q s h0) fun r hr => ih r.1 r.2 hr ψ
  | gate U hU k ih => exact ih s h0 _
  | measure b k ih =>
    have h1 := ih true s h0 (cut b true ψ)
    have h2 := ih false s h0 (cut b false ψ)
    simp only [QProg.simulate, QProg.runK]; grind
  | qquery x put hk k ih => exact ih s h0 _

/-! ### Flags -/
def flag (b : Bool) (p : Prog (RO m) α) : Prog (FRO m) α := p.lift fun q => ask (S := FRO m) (q, b)

theorem flag_erase (b : Bool) (p : Prog (RO m) α) :
    (flag b p).lift (fun q : (FRO m).Q => ask (S := RO m) q.1) = p := by
  unfold flag; rw [lift_lift]; simp only; exact lift_id p

theorem lift_qbind {S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (p : QProg S m d α) (f : α → QProg S m d β)
    (hb : ∀ {γ δ ε : Type} (a : QProg S' m d γ) (u : γ → QProg S' m d δ) (v : δ → QProg S' m d ε),
      (a.bind u).bind v = a.bind fun x => (u x).bind v) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  induction p <;> simp only [QProg.bind, QProg.lift, *]

theorem qbind_assoc {γ : Type} (a : QProg S m d α) (u : α → QProg S m d β) (v : β → QProg S m d γ) :
    (a.bind u).bind v = a.bind fun x => (u x).bind v := by
  induction a <;> simp only [QProg.bind, *]

theorem ofProg_bind (p : Prog S α) (f : α → Prog S β) :
    (QProg.ofProg (p.bind f) : QProg S m d β) = (QProg.ofProg p).bind fun a => QProg.ofProg (f a) := by
  induction p <;> simp only [Prog.bind, QProg.ofProg, QProg.bind, *]

theorem lift_ofProg {S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    (QProg.ofProg p : QProg S m d α).lift g = QProg.ofProg (p.lift g) := by
  induction p <;> simp only [Prog.lift, QProg.ofProg, QProg.lift, ofProg_bind, *]

theorem lift_qsimulate {S' S'' : Sig} (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov)
    (g : (q : S'.Q) → Prog S'' (S'.R q)) (A : QProg S m d α) (s : σ) :
    (A.simulate h ov s).lift g = A.simulate (fun q s => (h q s).lift g) ov s := by
  induction A generalizing s <;>
    simp only [QProg.simulate, QProg.lift, lift_qbind _ _ _ qbind_assoc, lift_ofProg, *]

/-- `Q` at every leaf, with the asked points that satisfy `z`. -/
def Tr (z : Query → Bool) : Prog (RO m) α → List Query → (α → List Query → Prop) → Prop
  | .pure a, l, Q => Q a l
  | .unif _ k, l, Q => ∀ i, Tr z (k i) l Q
  | .query q k, l, Q => ∀ r, Tr z (k r) (if z q then q :: l else l) Q

variable {z : Query → Bool}
theorem tr_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) (l Q) :
    Tr z (p.bind g) l Q ↔ Tr z p l fun a l' => Tr z (g a) l' Q := by
  induction p generalizing l with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' fun i => ih i l
  | query q k ih => exact forall_congr' fun i => ih i _

theorem tr_zero {p : Prog (RO m) α} (h : p.AtMost z 0) {l} {Q : α → List Query → Prop}
    (hQ : All (fun a => Q a l) p) : Tr z p l Q := by
  induction p with
  | pure a => exact hQ
  | unif n k ih => exact fun i => ih i (h i) (hQ i)
  | query q k ih =>
    rw [atMost_query] at h
    have e : z q = false := by cases e : z q; rfl; have := h.1 e; omega
    intro r; simp only [e] at h ⊢; exact ih r (h.2 r) (hQ r)

theorem tr_zero_bind {p : Prog (RO m) α} (h : p.AtMost z 0) {g : α → Prog (RO m) β} {l Q}
    (hQ : ∀ a, Tr z (g a) l Q) : Tr z (p.bind g) l Q :=
  (tr_bind ..).2 (tr_zero h (all_of_forall hQ _))

theorem Tr.mono {p : Prog (RO m) α} {l} {Q Q' : α → List Query → Prop} (h : Tr z p l Q)
    (hq : ∀ a l, Q a l → Q' a l) : Tr z p l Q' := by
  induction p generalizing l with
  | pure a => exact hq _ _ h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun i => ih i (h i)

theorem tr_lift (ov : Query → Option (BitVec m)) {g : Query → Prog (RO m) (BitVec m)}
    (hg : ∀ q, g q = (ov q).elim (ask (S := RO m) q) .pure) {p : Prog (RO m) α} {l l'}
    {Q : α → List Query → Prop} (h : Tr z p l Q) (hl : ∀ x ∈ l', x ∈ l) :
    Tr z (p.lift (S := RO m) g) l' fun a l1 => ∃ l2, (∀ x ∈ l1, x ∈ l2) ∧ Q a l2 := by
  induction p generalizing l l' with
  | pure a => exact ⟨l, hl, h⟩
  | unif n k ih => exact fun i => ih i (h i) hl
  | query q k ih =>
    rw [lift_query, tr_bind, hg]
    cases ov q with
    | some a => exact ih a (h a) fun x hx => by split <;> simp [hl x hx]
    | none =>
      intro r
      refine ih r (h r) fun x => ?_
      split
      · simp only [List.mem_cons]; exact Or.imp_right (hl x)
      · exact hl x

theorem allLogF_free (H : Fn m) {p : Prog (RO m) α} {l} {Q : α → List Query → Prop} (h : Tr z p l Q)
    {c ign} (hi : ∀ x ∈ ign, z x → x ∈ l) :
    (QProg.ofProg (flag true p) : QProg (FRO m) m d α).AllLogF H c ign
      fun a _ i => ∃ l', Q a l' ∧ ∀ x ∈ i, z x → x ∈ l' := by
  induction p generalizing l ign with
  | pure a => exact ⟨l, h, hi⟩
  | unif n k ih => exact fun i => ih i (h i) hi
  | query q k ih =>
    refine ih _ (h (H q)) fun x hx e => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [e]
    · have := hi x hx e; split <;> simp [this]

theorem allLogF_counted (H : Fn m) {p : Prog (RO m) α} {P : α → Prop} (h : All P p) {c ign} :
    (QProg.ofProg (flag false p) : QProg (FRO m) m d α).AllLogF H c ign fun a _ i => P a ∧ i = ign := by
  induction p generalizing c with
  | pure a => exact ⟨h, rfl⟩
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h (H q))

theorem allLogF_simulate (H : Fn m) {h : (q : S.Q) → σ → Prog (FRO m) (S.R q × σ)} {ov}
    {I : σ → List Query → Prop}
    (hI : ∀ q s c i, I s i → (QProg.ofProg (h q s) : QProg (FRO m) m d _).AllLogF H c i fun r _ i' => I r.2 i')
    (A : QProg S m d α) (s c i) (h0 : I s i) : (A.simulate h ov s).AllLogF H c i fun r _ i' => I r.2 i' := by
  induction A generalizing s c i with
  | pure a => exact h0
  | unif n k ih => exact fun j => ih j s c i h0
  | query q k ih => exact (QProg.allLogF_bind ..).2 ((hI q s c i h0).mono fun r c' i' h' => ih _ _ _ _ h')
  | gate U _ k ih => exact ih s c i h0
  | measure b k ih => exact fun j => ih j s c i h0
  | qquery x put _ k ih => exact ih s c i h0

end Amb
end Faest
