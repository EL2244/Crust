import Model.AW.Safe
import Model.AW.Stmt
import Model.PW.Text
/-! The walk through the strings of eta. -/
namespace E2E.AW
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab key10 Hit Rare keyO partAt textOf xorY usePts
set_option exponentiation.threshold 600
variable {N : Nat} {α β : Type}
abbrev Lg (N : Nat) := List (Lt N → Ob2)

/-- Safe, with a condition at the end, for programs that ask nothing of funL. -/
def Walk (P : α → Lg N → Nat → Prop) : EP N α → Lg N → Nat → Prop
  | .ret a, L, M => P a L M
  | .ask (.inl _) _, _, _ => False
  | .ask (.inr q) k, L, M => Rare (unifT (Lt N)) L q.1.1 (q.1.2 * (1 / 2 ^ 339)) ∧ q.1.2 ≤ M ∧ ∀ a, Walk P (k (.inr a)) (q.2 :: L) (M - q.1.2)
  | .coin d k, L, M => ∀ b, d.Supp b → Walk P (k b) L M
theorem Walk.bind {P : α → Lg N → Nat → Prop} {Q : β → Lg N → Nat → Prop} {T : EP N α} {f : α → EP N β} (e : ∀ a L M, P a L M → Walk Q (f a) L M) :
    ∀ {L M}, Walk P T L M → Walk Q (T.bind f) L M := by
  induction T with
  | ret a => exact e a _ _
  | ask q k ih => cases q with
    | inl q => exact fun h => h
    | inr q => exact fun h => ⟨h.1, h.2.1, fun a => ih _ (h.2.2 a)⟩
  | coin d k ih => exact fun h b hb => ih b (h b hb)
structure Inv (s : SE) (L : Lg N) : Prop where
  g : Good N s
  k : Kept s L
  c : ∀ e ∈ s.shut, Closed s e.1
theorem Inv.see {s : SE} {L : Lg N} (h : Inv s L) {o} (e : ∀ t t', Same s t t' → o t' = o t) : Inv s (o :: L) :=
  ⟨h.g, fun x m => (List.mem_cons.1 m).elim (· ▸ e) (h.k x), h.c⟩
/-- The table has grown by at most c points, at the weight c |shut|. -/
def Grew (s : SE) (M c : Nat) (s' : SE) (L : Lg N) (M' : Nat) : Prop :=
  Inv s' L ∧ s' = { s with tb := s'.tb } ∧ s'.tb.length ≤ s.tb.length + c ∧ M ≤ M' + c * s.shut.length
theorem walk_own {s : SE} {L : Lg N} {M} (h : Inv s L) (m : s.shut.length ≤ M) (x) : Walk (fun r => Grew s M 1 r.2) (own s x) L M := by
  refine ⟨(rare_own h.g h.k h.c x).imp (fun _ z => decide_eq_true (@of_decide_eq_true _ (propDecidable _) z)) Rat.le_refl, m, fun _ r hr => ?_⟩
  have i := h.see (o := fun _ => ([], [])) fun _ _ _ => rfl
  refine ⟨⟨⟨i.g.rd, i.g.dat⟩, i.k, i.c⟩, rfl, ?_, by dsimp only; omega⟩
  unfold lazy at hr; split at hr
  · rw [supp_pure hr]; exact Nat.le_succ _
  · obtain ⟨y, -, rfl⟩ := supp_map hr; exact Nat.le_refl _
theorem walk_all : ∀ (l : List Bytes) {s : SE} {L : Lg N} {M}, Inv s L → l.length * s.shut.length ≤ M →
    Walk (fun r => Grew s M l.length r.2) (ownAll l s) L M
  | [], _, _, _, h, _ => ⟨h, rfl, Nat.le_refl _, Nat.le_add_right _ _⟩
  | x :: l, s, L, M, h, m => by
    rw [List.length_cons, Nat.succ_mul] at m
    refine Walk.bind (fun r L' M' ⟨a, b, c, d⟩ => ?_) (walk_own h (by omega) x)
    have e : r.2.shut = s.shut := by rw [b]
    refine Walk.bind (fun z L'' M'' ⟨a', b', c', d'⟩ => ⟨a', by rw [b', b], by simp only [List.length_cons]; omega, ?_⟩)
      (walk_all l a (by rw [e]; omega))
    rw [e] at d'; rw [List.length_cons, Nat.succ_mul]; omega
theorem walk_read {s : SE} {L : Lg N} {M} (h : Inv s L) {o} (e : ∀ t t', Same s t t' → o t' = o t) {P : α → Lg N → Nat → Prop} {f}
    (c : ∀ v L', Inv s L' → Walk P (f v) L' M) : Walk P (read o f) L M :=
  ⟨(rare_none _ _ Rat.le_refl).imp (fun _ z => (@of_decide_eq_true _ (propDecidable _) z).elim) (le_of_eq' (Rat.zero_mul _).symm), Nat.zero_le _,
    fun _ => c _ _ (h.see fun t t' q => congrArg (·, []) (e t t' q))⟩
theorem walk_str {s : SE} {L : Lg N} {M} (h : Inv s L) {b r I y i u} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y)
    (hi : i ∈ r.B.H ∧ i ∉ s.C r.m) (hu : u < 8) (m : 268 * s.shut.length ≤ M) (m' : look s.shut (b, I, i, u) = none → s.tb.length + s.shut.length ≤ M) :
    Walk (fun z L' M' => Grew s M 268 z.2 L' M' ∨ Inv z.2 L' ∧ look s.shut (b, I, i, u) = none ∧ M ≤ M' + (s.tb.length + s.shut.length) ∧
      ∃ c, z.2 = { s with shut := ((b, I, i, u), c) :: s.shut }) (str s r y (b, I, i, u)) L M := by
  unfold str; dsimp only; split
  · next o =>
    refine walk_read h (fun t t' q => ((q b r h1).2 I y h2 i hi.1).2.1 u hu o) fun k L1 a => walk_read a
      (fun t t' q => ((q b r h1).2 I y h2 i hi.1).1 _ (by omega)) fun v L2 a => ?_
    generalize e : List.take _ _ = l
    have : l.length ≤ 268 := by rw [← e, List.length_take, use_len]; split <;> omega
    have w := Nat.mul_le_mul_right s.shut.length this
    exact Walk.bind (fun z L' M' ⟨p, q, c, d⟩ => .inl ⟨p, q, by dsimp only; omega, by omega⟩) (walk_all l a (by omega))
  · next o =>
    split
    · exact .inl ⟨h, rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · next e =>
      have c : Closed s (b, I, i, u) := ⟨r, y, h1, h2, hi, hu, o⟩
      refine ⟨(rare_new h.g h.k h.c c e).imp (fun _ z => decide_eq_true (@of_decide_eq_true _ (propDecidable _) z)) Rat.le_refl, m' e, fun _ x _ => ?_⟩
      have j := h.see (o := fun _ => ([], [])) fun _ _ _ => rfl
      exact .inr ⟨⟨⟨j.g.rd, j.g.dat⟩, j.k, fun z q => (List.mem_cons.1 q).elim (fun w => by subst w; exact c) (j.c z)⟩, e, by have := m' e; dsimp only; omega, x, rfl⟩
theorem walk_chk {s : SE} {L : Lg N} {M} (h : Inv s L) {b r I y i j} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y)
    (hi : i ∈ r.B.H ∧ i ∉ s.C r.m) (hj : j < 3) (lt : ∀ c ∈ s.C r.m, c.val < 128) (m : 128 ≤ M) (ys) :
    Walk (fun z L' M' => z.2 = s ∧ Inv s L' ∧ M ≤ M' + 128) (late s r b y i (.chk I j ys)) L M := by
  have mp : ∀ x ∈ (r.V.partySlot r.B i).peers.zipIdx, x.1 ∈ (r.V.partySlot r.B i).peers := fun x q => List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 q)
  refine ⟨(Rare.any _ (l := (r.V.partySlot r.B i).peers.zipIdx) (x := 1 / 2 ^ 339)
    (h := fun x t => (x.1 ∉ s.C r.m ∧ sOf y.js j / 3 = j ∧ (slot11 ys x.2).headD 0 ≠ y.x j x.1) ∧ TermOk (s.prv t b i) (phNo I) j x.1 (slot11 ys x.2))
    fun x q => ?_).imp (fun _ z => by simpa only [decide_eq_true_eq] using z) (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.2 (by have := peers_le (h.g.rd b r h1).2.1 hi.1; rw [List.length_zipIdx]; dsimp only; omega)) e0), m,
    fun _ => ⟨rfl, h.see fun t t' q => congrArg (·, []) (List.map_congr_left fun x w => ite_congr (propext (and_congr_right fun o =>
      ((q b r h1).2 I y h2 i hi.1).2.2 j hj x.1 (mp x w) _ (by grind))) (fun _ => rfl) fun _ => rfl), by dsimp only; omega⟩⟩
  by_cases o : x.1 ∉ s.C r.m ∧ sOf y.js j / 3 = j ∧ (slot11 ys x.2).headD 0 ≠ y.x j x.1
  · exact (rare_chk h.g h1 h2 hi hj (mp x q) lt o h.k).imp (fun _ z => decide_eq_true (@of_decide_eq_true _ (propDecidable _) z).2) Rat.le_refl
  · exact (rare_none _ _ e0).imp (fun _ z => absurd (@of_decide_eq_true _ (propDecidable _) z).1 o) Rat.le_refl

end E2E.AW
