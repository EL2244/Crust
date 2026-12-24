import Faest.QProof.Tri
import Faest.Proof.ProbAtMost
/-! Classical programs under a fixed oracle; squared norms. -/
namespace Faest
variable {m d : Nat} {α β γ σ : Type} {S : Sig}
namespace Prog

@[simp] theorem ev_pure (H : Fn m) (a : α) (f) : ev H (.pure a) f = f a := rfl
theorem ev_unif (H : Fn m) (n) (k : Fin (n + 1) → Prog (RO m) α) (f) :
    ev H (.unif n k) f = avg fun i => ev H (k i) f := rfl
theorem ev_query (H : Fn m) (q : Query) (k : BitVec m → Prog (RO m) α) (f) :
    ev H (.query q k : Prog (RO m) α) f = ev H (k (H q)) f := rfl
@[simp] theorem ev_ask (H : Fn m) (q : Query) (f) : ev H (ask (S := RO m) q) f = f (H q) := rfl
theorem ev_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f) :
    ev H (p.bind g) f = ev H p fun a => ev H (g a) f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [unif_bind, ev_unif, ih]
  | query q k ih => exact ih _

/-- The program with the oracle plugged in. -/
def plug (H : Fn m) (p : Prog (RO m) α) : Prog Sig.empty α := p.lift (S := RO m) fun q => .pure (H q)
theorem ev_eq_expect (H : Fn m) (p : Prog (RO m) α) (f) : ev H p f = (plug H p).expect f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [ev_unif, ih, plug, lift_unif, expect_unif]
  | query q k ih => exact ih _

/-- `P` holds on all outputs that are reachable under `H`. -/
def AllH (H : Fn m) (P : α → Prop) : Prog (RO m) α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, AllH H P (k i)
  | .query q k => AllH H P (k (H q))
theorem All.allH {P : α → Prop} {p : Prog (RO m) α} (h : All P p) (H) : AllH H P p := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h _)
theorem AllH.mono {H : Fn m} {P Q : α → Prop} {p : Prog (RO m) α} (h : AllH H P p) (k : ∀ a, P a → Q a) :
    AllH H Q p := by
  induction p with
  | pure a => exact k a h
  | unif n _ ih => exact fun i => ih i (h i)
  | query q _ ih => exact ih _ h
theorem ev_mono_H {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (hp : AllH H P p) {f g : α → Rat}
    (h : ∀ a, P a → f a ≤ g a) : ev H p f ≤ ev H p g := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => exact avg_mono fun i => ih i (hp i)
  | query q k ih => exact ih _ hp
theorem ev_congr_H {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (hp : AllH H P p) {f g : α → Rat}
    (h : ∀ a, P a → f a = g a) : ev H p f = ev H p g :=
  Rat.le_antisymm (ev_mono_H hp fun a k => h a k ▸ Rat.le_refl) (ev_mono_H hp fun a k => h a k ▸ Rat.le_refl)
theorem ev_mono_on {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (hp : All P p) {f g : α → Rat}
    (h : ∀ a, P a → f a ≤ g a) : ev H p f ≤ ev H p g := ev_mono_H (hp.allH H) h
theorem ev_congr_on {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (hp : All P p) {f g : α → Rat}
    (h : ∀ a, P a → f a = g a) : ev H p f = ev H p g := ev_congr_H (hp.allH H) h
theorem ev_mono (H : Fn m) (p : Prog (RO m) α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) : ev H p f ≤ ev H p g :=
  ev_mono_on (all_of_forall (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
@[simp] theorem ev_const (H : Fn m) (p : Prog (RO m) α) (c : Rat) : ev H p (fun _ => c) = c := by
  simp [ev_eq_expect]
theorem ev_add (H : Fn m) (p : Prog (RO m) α) (f g) : ev H p (fun a => f a + g a) = ev H p f + ev H p g := by
  simp only [ev_eq_expect, expect_add]
theorem ev_mul_left (H : Fn m) (p : Prog (RO m) α) (c : Rat) (f) : ev H p (fun a => c * f a) = c * ev H p f := by
  simp only [ev_eq_expect, expect_mul_left]
theorem ev_mul_right (H : Fn m) (p : Prog (RO m) α) (c : Rat) (f) : ev H p (fun a => f a * c) = ev H p f * c := by
  simp only [Rat.mul_comm _ c, ev_mul_left]
theorem ev_le (H : Fn m) (p : Prog (RO m) α) {f} {c : Rat} (h : ∀ a, f a ≤ c) : ev H p f ≤ c := by
  rw [ev_eq_expect]; exact expect_le _ h
theorem ev_nonneg (H : Fn m) (p : Prog (RO m) α) {f} (h : ∀ a, 0 ≤ f a) : 0 ≤ ev H p f := by
  rw [ev_eq_expect]; exact expect_nonneg _ h
theorem ev_avg [Enum β] (H : Fn m) (p : Prog (RO m) α) (f : α → β → Rat) :
    ev H p (fun a => avg (f a)) = avg fun b => ev H p fun a => f a b := by
  simp only [ev_eq_expect]; exact expect_avg_comm _ _
theorem ev_lsum (H : Fn m) (p : Prog (RO m) α) (l : List β) (f : α → β → Rat) :
    ev H p (fun a => lsum l (f a)) = lsum l fun b => ev H p fun a => f a b := by
  simp only [ev_eq_expect]; exact expect_lsum _ _ _
theorem ev_comm (H H' : Fn m) (p : Prog (RO m) α) (p' : Prog (RO m) β) (f : α → β → Rat) :
    (ev H p fun a => ev H' p' fun b => f a b) = ev H' p' fun b => ev H p fun a => f a b := by
  simp only [ev_eq_expect]; exact expect_comm _ _ _
theorem ev_tri (H : Fn m) (p : Prog (RO m) α) {f g h : α → Rat} {c} (k : ∀ a, Tri (f a) (g a) c (h a)) :
    Tri (ev H p f) (ev H p g) c (ev H p h) := by
  simp only [ev_eq_expect]; exact Tri.expect _ k
theorem ev_bits (H : Fn m) (n) (f : BitVec n → Rat) : ev H (bits n) f = avg f := by
  rw [ev_eq_expect]; exact expect_bits n f
/-- `p` is uniform on `α` under every oracle. -/
def EUnif [Enum α] (p : Prog (RO m) α) : Prop := ∀ H f, ev H p f = avg f
theorem eUnif_bits (n) : EUnif (m := m) (bits n) := fun H => ev_bits H n
theorem EUnif.vec [Enum α] {p : Prog (RO m) α} (h : EUnif p) (k : Nat) : EUnif (vec p k) := by
  induction k with
  | zero => intro H f; simp [Prog.vec, avg_vec_zero]
  | succ k ih => intro H f; simp only [Prog.vec, ev_bind, ev_pure, h _]; rw [ih, avg_vec_succ]
theorem eUnif_gf (n) : EUnif (m := m) ((bits n).bind fun x => .pure (⟨x⟩ : GF n)) := fun H f => by
  simp only [ev_bind, ev_pure, ev_bits]; exact Reg.gf_mk f
theorem ev_vec_bits (H : Fn m) (n k) (f : Vector (BitVec n) k → Rat) : ev H (vec (bits n) k) f = avg f :=
  (eUnif_bits n).vec k H f
/-- A list of deterministic steps. -/
theorem ev_mapList {H : Fn m} {g : α → Prog (RO m) β} {v : α → β} {l : List α}
    (h : ∀ a ∈ l, ∀ f, ev H (g a) f = f (v a)) (f) : ev H (mapList g l) f = f (l.map v) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [mapList, ev_bind, ev_pure, h a (by simp)]
    rw [ih fun b hb => h b (by simp [hb])]; rfl
/-- The value of a program without coins. -/
def val (H : Fn m) : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => val H (k 0)
  | .query q k => val H (k (H q))
theorem ev_noCoin {p : Prog (RO m) α} (h : NoCoin p) (H f) : ev H p f = f (val H p) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact h.elim
  | query q k ih => exact ih _ (h _)
theorem val_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) :
    val H (p.bind g) = val H (g (val H p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih _
  | query q k ih => exact ih _
/-- Translating queries by programs that return `H'`. -/
theorem ev_lift {H H' : Fn m} {g : (q : Query) → Prog (RO m) (BitVec m)}
    (h : ∀ q f, ev H (g q) f = f (H' q)) (p : Prog (RO m) α) (f) :
    ev H (p.lift (S := RO m) g) f = ev H' p f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, ev_unif, ih]
  | query q k ih => rw [lift_query, ev_bind, h, ih]; rfl
/-- A program that does not ask points in `V` does not read them. -/
theorem ev_agree {V : Query → Bool} {p : Prog (RO m) α} (hp : p.AtMost V 0) {H H' : Fn m}
    (h : ∀ q, V q = false → H q = H' q) (f) : ev H p f = ev H' p f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (hp i)
  | query q k ih =>
    cases e : V q with
    | true => simp [AtMost, e] at hp
    | false => simp only [AtMost, e] at hp; rw [ev_query, ev_query, h q e]; exact ih _ (hp _)
theorem ev_coins {p : Prog (RO m) α} (hp : p.AtMost (fun _ => true) 0) (H H' : Fn m) (f) :
    ev H p f = ev H' p f := ev_agree hp (fun _ e => by simp at e) f
/-- All points that the program can ask lie in `L`. -/
def Within (L : List Query) : Prog (RO m) α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Within L (k i)
  | .query q k => q ∈ L ∧ ∀ r, Within L (k r)
theorem Within.bind {L} {p : Prog (RO m) α} {g : α → Prog (RO m) β} (h : Within L p)
    (k : ∀ a, Within L (g a)) : Within L (p.bind g) := by
  induction p with
  | pure a => exact k a
  | unif n _ ih => exact fun i => ih i (h i)
  | query q _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Prog

theorem Ctx.ev_hash (C : Ctx) (H : Fn C.P.M) (t i n f) :
    Prog.ev H (C.hash t i n) f = f ((H ⟨t, i⟩).setWidth n) := rfl
theorem Ctx.ev_qrun (C : Ctx) (H : Fn C.P.M) (ov : Ctx.QSt C → Query → Option C.Ans) (st) (p : Prog C.O α) (f) :
    Prog.ev H (C.qrun (Prog.ask (S := C.O)) ov st p) f = Prog.ev (ovr (ov st) H) p f :=
  Prog.ev_lift (fun q f => by unfold ovr; cases ov st q <;> rfl) p f
theorem ovr_none (H : Fn m) : ovr (fun _ => none) H = H := rfl

theorem qnorm_eq (ψ : QState d) : qnorm ψ = lsum (List.finRange d) fun w => ψ w * ψ w := Prog.sumFin_eq _ _
theorem applyGate_eq (U) (ψ : QState d) (i) :
    applyGate U ψ i = lsum (List.finRange d) fun w => U i w * ψ w := Prog.sumFin_eq _ _
theorem qnorm_nonneg (ψ : QState d) : 0 ≤ qnorm ψ := by
  rw [qnorm_eq]; exact lsum_nonneg fun _ _ => sq_pos _
theorem qnorm_cut (b) (ψ : QState d) : qnorm (cut b true ψ) + qnorm (cut b false ψ) = qnorm ψ := by
  simp only [qnorm_eq, ← lsum_add]
  exact lsum_congr fun w _ => by unfold cut; cases b w <;> simp
theorem lsum_invol {σ : Fin d → Fin d} (h : ∀ w, σ (σ w) = w) (f : Fin d → Rat) :
    lsum (List.finRange d) (fun w => f (σ w)) = lsum (List.finRange d) f := by
  rw [← lsum_map]
  refine lsum_perm (perm_elems (nodup_map_of_inj (List.nodup_finRange d) fun a b e => ?_) fun a => ?_) f
  · rw [← h a, e, h]
  · exact List.mem_map.2 ⟨σ a, List.mem_finRange _, h a⟩
/-- The permutation of a superposition query is an involution. -/
theorem put_invol {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (H : Fn m) (w) :
    put (H (x (put (H (x w)) w))) (put (H (x w)) w) = w := by rw [(hk _ _).1, (hk _ _).2]
theorem qnorm_put {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (H : Fn m) (ψ : QState d) :
    qnorm (fun w => ψ (put (H (x w)) w)) = qnorm ψ := by
  simp only [qnorm_eq]
  exact lsum_invol (σ := fun w => put (H (x w)) w) (put_invol hk H) fun w => ψ w * ψ w
theorem qnorm_init_le (d : Nat) : qnorm (qinit d) ≤ 1 := by
  rw [qnorm_eq]
  cases d with
  | zero => simp; decide
  | succ d =>
    rw [lsum_congr (g := fun w => ind (w = 0)) fun w _ => by
      by_cases e : w = 0
      · subst e; simp [qinit, ind_true]
      · have : w.val ≠ 0 := fun k => e (Fin.ext k)
        simp [qinit, this, ind_false e], lsum_ind_eq_of_nodup (List.nodup_finRange _)]
    exact ind_le_one _
theorem qnorm_zero : qnorm (fun _ : Fin d => 0) = 0 := by simp [qnorm_eq, lsum_zero]
theorem qnorm_smul (c : Rat) (ψ : QState d) : qnorm (fun w => c * ψ w) = c * c * qnorm ψ := by
  simp only [qnorm_eq, ← lsum_mul_left]; exact lsum_congr fun _ _ => by grind
theorem qnorm_tri (ψ χ : QState d) : Tri (qnorm (qadd ψ χ)) (qnorm ψ) 1 (qnorm χ) := by
  simp only [qnorm_eq]
  refine Tri.lsum fun w _ => ?_
  have := Tri.sq (ψ w) (χ w)
  simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, qadd] using this
theorem applyGate_add (U) (ψ χ : QState d) : applyGate U (qadd ψ χ) = qadd (applyGate U ψ) (applyGate U χ) := by
  funext i; simp only [qadd, applyGate_eq, ← lsum_add]; exact lsum_congr fun _ _ => by grind
theorem applyGate_smul (U) (c : Rat) (ψ : QState d) :
    applyGate U (fun w => c * ψ w) = fun i => c * applyGate U ψ i := by
  funext i; simp only [applyGate_eq, ← lsum_mul_left]; exact lsum_congr fun _ _ => by grind
theorem applyGate_neg (U) (ψ : QState d) : applyGate U (fun w => - ψ w) = fun i => - applyGate U ψ i := by
  have := applyGate_smul U (-1) ψ
  simpa only [Rat.neg_mul, Rat.one_mul] using this
theorem cut_add (b v) (ψ χ : QState d) : cut b v (qadd ψ χ) = qadd (cut b v ψ) (cut b v χ) := by
  funext w; unfold cut qadd; by_cases h : b w = v <;> simp [h]
theorem cut_smul (b v) (c : Rat) (ψ : QState d) : cut b v (fun w => c * ψ w) = fun w => c * cut b v ψ w := by
  funext w; unfold cut; split <;> simp
theorem cut_neg (b v) (ψ : QState d) : cut b v (fun w => - ψ w) = fun w => - cut b v ψ w := by
  funext w; unfold cut; split <;> simp
theorem qadd_qsub (ψ χ : QState d) : qadd χ (qsub ψ χ) = ψ := by funext w; unfold qadd qsub; grind

theorem QF.mul {c : Rat} (h0 : 0 ≤ c) (h1 : c ≤ 1) : QF fun ψ : QState d => c * qnorm ψ where
  nonneg ψ := Rat.mul_nonneg h0 (qnorm_nonneg ψ)
  le ψ := by have := Rat.mul_le_mul_of_nonneg_right h1 (qnorm_nonneg ψ); grind
  tri ψ χ := (qnorm_tri ψ χ).mul_left h0
  neg ψ := by simp only [qnorm_eq]; congr 1; exact lsum_congr fun _ _ => by grind
/-- Continuity: changing the state costs the norm of the change. -/
theorem QF.close {K : QState d → Rat} (h : QF K) (ψ χ : QState d) :
    Tri (K ψ) (K χ) 1 (qnorm (qsub ψ χ)) := by
  have := h.tri χ (qsub ψ χ)
  rw [qadd_qsub] at this
  exact this.of_one (by have := h.le (qsub ψ χ); grind)
theorem qnorm_qsub_comm (ψ χ : QState d) : qnorm (qsub ψ χ) = qnorm (qsub χ ψ) := by
  simp only [qnorm_eq, qsub]; exact lsum_congr fun _ _ => by grind
theorem QF.avg [Enum β] [Nonempty β] {K : β → QState d → Rat} (h : ∀ b, QF (K b)) :
    QF fun ψ => avg fun b => K b ψ where
  nonneg ψ := avg_nonneg fun b => (h b).nonneg ψ
  le ψ := avg_le fun b => (h b).le ψ
  tri ψ χ := Tri.avg fun b => (h b).tri ψ χ
  neg ψ := avg_congr fun b => (h b).neg ψ
theorem QF.ev (H : Fn m) (p : Prog (RO m) α) {K : α → QState d → Rat} (h : ∀ a, QF (K a)) :
    QF fun ψ => p.ev H fun a => K a ψ where
  nonneg ψ := Prog.ev_nonneg _ _ fun b => (h b).nonneg ψ
  le ψ := Prog.ev_le _ _ fun b => (h b).le ψ
  tri ψ χ := Prog.ev_tri _ _ fun b => (h b).tri ψ χ
  neg ψ := by simp only [(h _).neg ψ]
theorem b2r_range (b : Bool) : 0 ≤ b2r b ∧ b2r b ≤ 1 := by cases b <;> simp [b2r] <;> decide
theorem b2r_eq (b : Bool) : b2r b = ind (b = true) := ind_bool b

end Faest
