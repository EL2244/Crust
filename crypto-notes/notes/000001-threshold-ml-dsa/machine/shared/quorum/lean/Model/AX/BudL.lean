import Model.AK.BoxX
/-! The calls of the layer of labels. A tag in cold has been paid for by its sum. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK
variable {K : Kem1} {α β : Type}

/-- T stays within n, and p holds of the result and of what is left. -/
def Left {Q A : Type} (c : Q → Nat) (p : α → Nat → Prop) : Prog Q A α → Nat → Prop
  | .ret x, n => p x n
  | .ask q k, n => c q ≤ n ∧ ∀ a, Left c p (k a) (n - c q)
  | .coin _ k, n => ∀ b, Left c p (k b) n
theorem Left.bind {Q A : Type} {c : Q → Nat} {p : α → Nat → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n : Nat} (h : Left c p T n)
    (hf : ∀ x m, p x m → Budget c (f x) m) : Budget c (T.bind f) n := by
  induction T generalizing n with
  | ret x => exact hf x n h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b _ => ih b (h b)
theorem Left.then {Q A : Type} {c : Q → Nat} {p : α → Nat → Prop} {p' : β → Nat → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n : Nat}
    (h : Left c p T n) (hf : ∀ x m, p x m → Left c p' (f x) m) : Left c p' (T.bind f) n := by
  induction T generalizing n with
  | ret x => exact hf x n h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem budget_less {Q A : Type} {c c' : Q → Nat} (le : ∀ q, c' q ≤ c q) {T : Prog Q A α} {n : Nat} (h : Budget c T n) : Budget c' T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (le q) h.1, fun a => (ih a (h.2 a)).mono (by have := le q; omega)⟩
  | coin d k ih => exact fun b x => ih b (h b x)
theorem budget_map {Q A : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (f : α → β) (h : Budget c T n) : Budget c (T.map f) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b x => ih b (h b x)
theorem split_len {γ : Type} (l : List γ) (a b : γ → Bool) (h : ∀ x, a x = true → b x = true → False) :
    (l.filter a).length + (l.filter b).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := h x
    cases e : a x <;> cases e' : b x <;> simp [e, e'] at this ⊢ <;> omega
theorem kinds_len (l : List Await) :
    (l.filter (·.w = some false)).length + (l.filter (·.w = some true)).length + (l.filter (·.w = none)).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => rcases e : x.w with _ | _ | _ <;> simp [e] at ih ⊢ <;> omega
theorem due_len (s : LSt K) : s.due.length + (s.cold.filter fun e => !s.hot e.x.2).length ≤ s.cold.length := by
  have a := split_len s.cold (fun e => s.hot e.x.2) (fun e => !s.hot e.x.2) fun x u v => by rw [u] at v; cases v
  unfold LSt.due
  simp only [List.partition_eq_filter_filter, List.length_append]
  generalize (s.cold.filter fun e => s.hot e.x.2) = z at a ⊢
  generalize (fun e : Await => e.l.all fun y => !s.shut y.2) = f
  have b := split_len z f (not ∘ f) fun x u v => by simp [u] at v
  have d := kinds_len (z.filter (not ∘ f))
  omega

section
variable {c : BQX K → Nat} {p : α → Nat → Prop} {n : Nat}
theorem left_fail : Left c p (Prog.fail : XP K α) n := fun b => b.elim
theorem left_ite {t : Prop} {i : Decidable t} {a b : XP K α} (ha : Left c p a n) (hb : Left c p b n) : Left c p (@ite _ t i a b) n := by
  split <;> assumption
theorem left_low {q} {f : BA K → XP K α} (h : c q ≤ n) (hf : ∀ a, Left c p (f a) (n - c q)) : Left c p (AK.low q f) n :=
  ⟨h, fun a => by cases a <;> first | exact hf _ | exact left_fail⟩
theorem left_lowH {q} {f : Nat → XP K α} (h : c q ≤ n) (hf : ∀ a, Left c p (f a) (n - c q)) : Left c p (lowH q f) n :=
  left_low h fun a => by cases a <;> first | exact hf _ | exact left_fail
theorem left_lowB {q} {f : Big → XP K α} (h : c (.q q) ≤ n) (hf : ∀ a, Left c p (f a) (n - c (.q q))) : Left c p (lowB q f) n :=
  left_low h fun a => by cases a <;> first | exact hf _ | exact left_fail
theorem left_free {q} {f : BAX K → XP K α} (h : c q = 0) (hf : ∀ a, Left c p (f a) n) : Left c p (.ask q f) n :=
  ⟨h ▸ Nat.zero_le _, fun a => by rw [h]; exact hf a⟩
theorem left_named {s : LSt K} {f : List (KN K) → XP K α} (h : c .trees = 0) (hf : ∀ l, Left c p (f l) n) : Left c p (named s f) n :=
  left_free h fun a => by cases a <;> first | exact hf _ | exact left_fail
theorem left_own {s : LSt K} {j} {f : LSt K → Big → XP K α} (hf : ∀ t b, t.cold = s.cold → Left c p (f t b) n) : Left c p (own s j f) n :=
  fun _ => hf _ _ rfl
theorem left_half {s : LSt K} {u d} {f : LSt K → Bytes → XP K α} (hf : ∀ t b, t.cold = s.cold → Left c p (f t b) n) :
    Left c p (halfL s u d f) n := left_ite (hf _ _ rfl) (left_own fun _ _ e => hf _ _ e)
theorem left_ownAll (l) {s : LSt K} {f : LSt K → Bytes → XP K α} (hf : ∀ t b, t.cold = s.cold → Left c p (f t b) n) :
    Left c p (ownAll l s f) n := by
  induction l generalizing s f with
  | nil => exact hf _ _ rfl
  | cons j l ih => exact left_own fun t _ e => ih fun t' _ e' => hf _ _ (e'.trans e)
theorem left_label (l) {s : LSt K} {f : LSt K → XP K α} (hf : ∀ t, t.cold = s.cold → Left c p (f t) n) : Left c p (labelL l s f) n := by
  induction l generalizing s with
  | nil => exact hf _ rfl
  | cons j l ih => exact left_ite (left_ownAll _ fun t _ e => ih fun t' e' => hf _ (e'.trans e)) (ih hf)
theorem left_corruption0 (s : LSt K) (q : Party) (h1 : c (.key q) = 0) (h2 : c .log = 0) (h3 : c .trees = 0) :
    Left c (fun r m => r.2.cold = s.cold ∧ m = n) (corruption0 s q) n := by
  refine left_free h1 fun a => left_free h2 fun b => left_named h3 fun l => ?_
  cases a <;> cases b <;> first | exact left_fail | skip
  exact left_label _ fun t e => ⟨e, rfl⟩
theorem left_send {u : Nat} (h : ∀ a d, c (.q (.eval a d)) = u) (l) {f : XP K α} (le : u * l.length ≤ n) (hf : Left c p f (n - u * l.length)) :
    Left c p (sendL l f) n := by
  induction l generalizing n with
  | nil => exact hf
  | cons e l ih =>
    have z : c (.q e.call) = u := h _ _
    rw [List.length_cons, Nat.mul_succ] at le hf
    refine left_lowB (by omega) fun _ => ih (by omega) ?_
    rw [z, show n - u - u * l.length = n - (u * l.length + u) by omega]; exact hf
end

/-- The costs below are cq and u, the costs above m. -/
structure Pays (cq : BQ K → Nat) (u : Nat) (m : BQA K → Nat) : Prop where
  eval : ∀ a d, cq (.eval a d) = u
  derive : ∀ a d, cq (.derive a d) = u
  ro : ∀ d, cq (.ro d) = u
  adv : ∀ d, 2 * u ≤ m (.adv d)
  q : ∀ x, cq x ≤ m (.q x)
  encTo : ∀ sv tk i j e, u ≤ m (.q (.encTo sv tk i j e))
  pair : ∀ a b i j cx lo hi, u ≤ m (.q (.pair a b i j cx lo hi))
  vkey : ∀ th i w l, cq (.vkey th i w l) + u * l.length ≤ m (.q (.vkey th i w l))
variable {cq : BQ K → Nat} {u : Nat} {m : BQA K → Nat}
theorem left_boxL (H : Pays cq u m) (s : LSt K) (q : BQA K) (k n : Nat) (le : k + u * s.cold.length + m q ≤ n) :
    Left (BQX.cost cq u) (fun r n => k + u * r.2.cold.length ≤ n) (boxL s q) n := by
  have pad : ∀ (t : LSt K) (b : Big) n, t.cold = s.cold → k + u * s.cold.length + u ≤ n →
      Left (BQX.cost cq u) (fun (r : BAA K × LSt K) n => k + u * r.2.cold.length ≤ n) (lowH .pad fun h => .ret (BAA.adv b h, t)) n :=
    fun t b n e z => left_lowH (show u ≤ n by omega) fun _ => show k + u * t.cold.length ≤ n - u by rw [e]; omega
  have ro : ∀ d, k + u * s.cold.length + 2 * u ≤ n → Left (BQX.cost cq u) (fun (r : BAA K × LSt K) n => k + u * r.2.cold.length ≤ n)
      (lowB (.ro d) fun b => lowH .pad fun h => .ret (BAA.adv b h, s)) n := fun d z =>
    left_lowB (show cq _ ≤ n by rw [H.ro]; omega) fun b => pad s b _ rfl (show _ ≤ n - cq _ by rw [H.ro]; omega)
  cases q with
  | adv d =>
    have a := H.adv d
    cases d with
    | pub d => exact ro _ (by omega)
    | key v d =>
      simp only [boxL]
      split
      · refine left_named rfl fun l => left_ite ?_ (left_ite ?_ ?_)
        · refine left_lowH (show cq _ ≤ n by rw [H.derive]; omega) fun h => left_low (show u ≤ n - cq _ by rw [H.derive]; omega) fun y => ?_
          cases y <;> first | exact left_fail | skip
          exact left_own fun t _ e => show k + u * t.cold.length ≤ n - cq _ - u by rw [H.derive, e]; omega
        · exact left_lowB (show cq _ ≤ n by rw [H.eval]; omega) fun b => pad s b _ rfl (show _ ≤ n - cq _ by rw [H.eval]; omega)
        · split <;> exact left_own fun t _ e => pad t _ _ e (by omega)
      · exact left_ite (left_own fun t _ e => pad t _ _ e (by omega)) (ro _ (by omega))
  | corruption p =>
    refine (left_corruption0 s p rfl rfl rfl).then fun r n' ⟨e, z⟩ => ?_
    have d := Nat.mul_le_mul_left u (due_len r.2)
    rw [Nat.mul_add, show r.2.cold.length = s.cold.length from congrArg _ e] at d
    exact left_send H.eval _ (by omega) (show k + u * (r.2.cold.filter fun e => !r.2.hot e.x.2).length ≤ _ by omega)
  | q x =>
    have a := H.q x
    have one : Left (BQX.cost cq u) (fun (r : BAA K × LSt K) n => k + u * r.2.cold.length ≤ n) (AK.low (.q x) fun a => .ret (.a a, s)) n :=
      left_low (show cq x ≤ n by omega) fun _ => show k + u * s.cold.length ≤ n - cq x by omega
    cases x with
    | tell h => show k + u * s.cold.length ≤ n; omega
    | enc sv tk i j p =>
      simp only [boxL]
      refine left_named rfl fun l => left_low (show cq _ ≤ n by omega) fun y => left_free rfl fun b => left_free rfl fun g => ?_
      cases y <;> cases b <;> cases g <;> first | exact left_fail | skip
      show k + u * (LSt.cold _).length ≤ n - cq _
      dsimp only
      split <;> (dsimp only; omega)
    | encTo sv tk i j e =>
      have b := H.encTo sv tk i j e
      simp only [boxL]
      refine left_named rfl fun l => left_own fun t _ z => left_low (show u ≤ n by omega) fun y => ?_
      cases y <;> first | exact left_fail | skip
      show k + u * t.cold.length ≤ n - u
      rw [z]; omega
    | dec p ct =>
      refine left_lowH (show cq _ ≤ n by omega) fun h => left_free rfl fun b => ?_
      dsimp only
      split
      · show k + u * s.cold.length ≤ n - cq _; omega
      · show k + u * s.cold.length ≤ n - cq _; omega
      · exact left_fail
    | pair x y i j cx lo hi =>
      have b := H.pair x y i j cx lo hi
      simp only [boxL]
      split
      · have z : ∀ (t : Prop) (_ : Decidable t) h, BQX.cost cq u (if t then .q (.pair x y i j cx lo hi) else .dup h) ≤
            m (.q (.pair x y i j cx lo hi)) := fun _ _ _ => by split <;> assumption
        refine left_lowH (Nat.le_trans (z _ _ _) (by omega)) fun _ => ?_
        exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (z _ _ _) _) le)
      · refine left_half fun t _ e => left_half fun t' _ e' => ?_
        have z : t'.cold.length = s.cold.length := congrArg _ (e'.trans e)
        refine left_ite (left_lowH (show cq _ ≤ n by omega) fun _ => show k + u * t'.cold.length ≤ n - cq _ by rw [z]; omega) ?_
        split
        · exact left_named rfl fun _ => left_lowH (show u ≤ n by omega) fun _ => show k + u * t'.cold.length ≤ n - u by rw [z]; omega
        · exact left_lowH (show u ≤ n by omega) fun _ => show k + u * t'.cold.length ≤ n - u by rw [z]; omega
    | vkey th i w l =>
      have b := H.vkey th i w l
      have d := Nat.mul_le_mul_left u (split_len l (fun x => s.hot x.2) (fun x => s.shut x.2) fun x y z => by
        simp [LSt.shut, y] at z)
      rw [Nat.mul_add] at d
      refine left_low (show cq _ ≤ n by omega) fun _ => left_send H.eval _ ?_ ?_
      · rw [List.length_map]; show _ ≤ n - cq _; omega
      · show k + u * (s.cold ++ _).length ≤ n - cq _ - _
        rw [List.length_append, List.length_map, List.length_map, Nat.mul_add]; omega
    | _ => exact one
theorem via_boxL (H : Pays cq u m) {T : AP K α} {k : Nat} (h : Budget m T k) (s : LSt K) :
    Budget (BQX.cost cq u) (T.via boxL s) (k + u * s.cold.length) := by
  induction T generalizing k s with
  | ret x => trivial
  | coin d f ih => exact fun b x => ih b (h b x) s
  | ask q f ih =>
    exact (left_boxL H s q (k - m q) _ (by have := h.1; omega)).bind fun r n z => (ih r.1 (h.2 r.1) r.2).mono z
theorem budget_twice {Q A : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) : Budget (fun q => 2 * c q) T (2 * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.mul_le_mul_left 2 h.1, fun a => (ih a (h.2 a)).mono (by have := h.1; dsimp only; omega)⟩
  | coin d k ih => exact fun b x => ih b (h b x)
theorem pays_call : Pays (K := K) BQ.isCall 1 fun q => 2 * BQA.cost BQ.isCall 1 q :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => Nat.le_refl _, fun x => show x.isCall ≤ 2 * x.isCall by omega,
    fun _ _ _ _ _ => show 1 ≤ 2 * 1 by omega, fun _ _ _ _ _ _ _ => show 1 ≤ 2 * 2 by omega,
    fun _ _ _ l => show l.length + 1 + 1 * l.length ≤ 2 * (l.length + 1) by omega⟩
theorem pays_check : Pays (K := K) BQ.isCheck 0 (BQA.cost BQ.isCheck 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.zero_le _,
    fun _ _ _ _ _ _ _ => Nat.zero_le _, fun _ _ _ l => show 0 + 0 * l.length ≤ 0 by omega⟩
theorem onL_call {T : AP K Bool} {n : Nat} (h : T.Budget (BQA.cost BQ.isCall 1) n) : (onL T).Budget (BQX.cost BQ.isCall 1) (2 * n) :=
  budget_map _ (via_boxL pays_call (budget_twice h) {})
theorem onL_own {T : AP K Bool} {n : Nat} (h : T.Budget (BQA.cost BQ.isCall 1) n) : (onL T).Budget (BQX.cost BQ.isOwn 1) (2 * n) :=
  budget_less (fun q => by
    cases q <;> first | exact Nat.le_refl _ | skip
    rename_i x; cases x <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (onL_call h)
theorem onL_check {T : AP K Bool} {n : Nat} (h : T.Budget (BQA.cost BQ.isCheck 0) n) : (onL T).Budget (BQX.cost BQ.isCheck 0) n :=
  budget_map _ (via_boxL pays_check h {})

end E2E.AX
