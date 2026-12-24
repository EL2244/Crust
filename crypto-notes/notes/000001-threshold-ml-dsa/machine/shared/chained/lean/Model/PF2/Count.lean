import Model.PF2.CountGood
namespace E2E.PF2
open MM Fields Classical Skel Skel.Prog

theorem bud_le {Q A α : Type} {c c' : Q → Nat} (hc : ∀ q, c q ≤ c' q) {T : Prog Q A α} {n : Nat} (h : Budget c' T n) : Budget c T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (hc q) h.1, fun a => (ih a (h.2 a)).mono (by have := hc q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem bud_map {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (g : α → β) :
    Budget c (T.map g) n := h.bind (m := 0) fun _ => trivial
theorem bud_ask {Q A α : Type} {c : Q → Nat} {q : Q} {k : A → Prog Q A α} {a n : Nat} (hq : c q ≤ a) (h : ∀ r, Budget c (k r) n) :
    Budget c (.ask q k) (a + n) := ⟨by omega, fun r => (h r).mono (by omega)⟩
theorem askH_bud (x : Bytes) : Budget (fun _ => 1) (askH x) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem askAll_bud : ∀ l : List Bytes, Budget (fun _ => 1) (askAll l) l.length
  | [] => trivial
  | x :: l => ((askH_bud x).bind fun _ => bud_map (askAll_bud l) _).mono (by simp only [List.length_cons]; omega)
theorem mu_bud (k : Key) (M : Bytes) : Budget (fun _ => 1) (muProg k M) 2 := (askH_bud _).bind (m := 1) fun _ => askH_bud _
theorem picks_bud (E : Env) (A : Mat) (μ : Y) (l : List ((Nat → Fq) × Y)) : Budget (fun _ => 1) (picks E A μ l) (32 * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine (((askAll_bud _).mono (m := 32) ?_).bind fun o => bud_map ih _).mono (by simp only [List.length_cons]; omega)
    simp only [pickPts, List.length_map, best32, List.length_take]; omega
theorem finish_bud (E : Env) (k : FKey) (kr : KSt) (o : Sg) (msgs : List Bytes) : Budget (fun _ => 1) (finish E k kr o msgs) 3 := by
  unfold finish; split
  · split
    · trivial
    · unfold verifyProg; split
      · trivial
      · exact (mu_bud ..).bind (m := 1) fun _ => bud_map (askH_bud _) _
  · trivial
theorem nonces_le {K b : Nat} {I ts : List Nat} {phs ret} (h : PsiOk K b I ts phs ret) : (nonces I).length ≤ 3 := by
  have := h.1.2.2.1
  simp only [nonces, List.length_map, List.length_dropLast]; omega

/-- A cost of a for each call of H and of t for each test. -/
structure CostP (c : Bytes ⊕ PQ Ix2 (List FP) → Nat) (a t : Nat) : Prop where
  h : ∀ x, c (.inl x) ≤ a
  encResp : ∀ i, c (.inr (.encResp i)) ≤ 0
  opn : ∀ i, c (.inr (.opn i)) ≤ 0
  test : ∀ i x, c (.inr (.test i x)) ≤ t
def cost3 (a t : Nat) : Q2 → Nat | .hash _ => a | .psi .. => a * 98 | .key .. => t | _ => 0
section
variable {c : Bytes ⊕ PQ Ix2 (List FP) → Nat} {a t : Nat} (C : CostP c a t)
include C
theorem liftP_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget c (liftP T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    simp only [liftP]
    refine Budget.mono (n := a + a * m) (bud_ask (C.h x) fun r => ?_) (by rw [Nat.mul_succ]; omega)
    cases r with
    | inl y => exact ih y (h.2 y)
    | inr _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem openP_bud {α : Type} {i : Ix2} {k : List FP → List Y → PP α} {n : Nat} (h : ∀ x l, Budget c (k x l) n) :
    Budget c (openP i k) n := by
  refine Budget.mono (n := 0 + n) (bud_ask (C.opn i) fun r => ?_) (by omega)
  split
  · exact h _ _
  · exact budget_fail _ _
theorem openAll_bud (b p j : Nat) (l : List Id) : Budget c (openAll b p j l) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact openP_bud C fun _ _ => bud_map ih _
theorem fun3_bud (E : Env) (k : FKey) (n : Nat) (s : S3) (q : Q2) : Budget c (fun3 E k n s q) (cost3 a t q) := by
  cases q with
  | hash x => exact (bud_map (liftP_bud C (askH_bud x)) _).mono (by simp [cost3])
  | kg q => exact fun _ _ => trivial
  | sample f K H xk =>
    simp only [fun3]; split
    · exact budget_fail _ _
    · exact fun _ _ => trivial
  | psi b I M kn ts =>
    simp only [fun3]; split
    · split
      · exact budget_fail _ _
      · rename_i ok
        have l4 := nonces_le (Classical.not_not.1 ok)
        refine openP_bud C fun ψ ds er _ => bud_map (liftP_bud C ?_) _
        refine ((mu_bud ..).bind (m := 96) fun μ => (picks_bud ..).mono ?_).mono (by omega)
        simp only [List.length_zip, List.length_map]; omega
    · exact budget_fail _ _
  | test b I =>
    simp only [fun3]; split
    · split
      · trivial
      · exact budget_fail _ _
    · exact budget_fail _ _
  | chalIx b I g =>
    simp only [fun3]; split
    · split
      · split
        · exact budget_fail _ _
        · refine Budget.bind (n := 0) (m := 0) ?_ fun _ _ _ => trivial
          split
          · exact openAll_bud C ..
          · trivial
      · exact budget_fail _ _
    · exact budget_fail _ _
  | encResp b I i j =>
    simp only [fun3]; split
    · split
      · split
        · exact budget_fail _ _
        · split
          · trivial
          · refine bud_ask (n := 0) (C.encResp _) fun r => ?_
            split
            · trivial
            · exact budget_fail _ _
      · exact budget_fail _ _
    · exact budget_fail _ _
  | key b I i j y =>
    simp only [fun3]; split
    · split
      · split
        · exact budget_fail _ _
        · split
          · trivial
          · refine bud_ask (n := 0) (C.test _ _) fun r => ?_
            split
            · trivial
            · exact budget_fail _ _
      · exact budget_fail _ _
    · exact budget_fail _ _
theorem prog3_bud (E : Env) (k : FKey) (n : Nat) {A : Adv2} {N : Nat} (h : Budget (cost3 a t) A N) :
    Budget c (prog3 E k n A) (N + a * 3) :=
  (Budget.via (fun3_bud C E k n) h _).bind fun _ => liftP_bud C (finish_bud ..)
end

/-- A cost of a for each call of H and of o for each call of Sample. -/
structure CostW (c : Lighter.CallS → Nat) (a o : Nat) : Prop where
  h : ∀ x, c (.base (.hash x)) ≤ a
  smp : ∀ r f x z, c (.base (.sample r f x z)) ≤ o
  key : c (.base .key) ≤ 0
  conv : ∀ V, c (.base (.convert V)) ≤ 0
  phase : ∀ μ l, c (.phase μ l) ≤ 0
  test : ∀ p, c (.test p) ≤ 0
  rel : ∀ p, c (.release p) ≤ 0
def costW (a o : Nat) : Q2 → Nat | .hash _ => a | .psi .. => a * 2 | .sample .. => o | _ => 0
section
variable {c : Lighter.CallS → Nat} {a o : Nat} (C : CostW c a o)
include C
theorem upH_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget c (upH T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    simp only [upH]
    refine Budget.mono (n := a + a * m) (bud_ask (C.h x) fun r => ?_) (by rw [Nat.mul_succ]; omega)
    split
    · exact ih _ (h.2 _)
    · exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem try_bud (p : Nat) : Budget c (tryPhase p) 0 := by
  refine bud_ask (a := 0) (n := 0) (C.test _) fun r => ?_
  split
  · refine bud_ask (a := 0) (n := 0) (C.rel _) fun r => ?_
    split
    · trivial
    · exact budget_fail _ _
  · trivial
theorem funW_bud (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) : Budget c (funW A ρ t n s q) (costW a o q) := by
  cases q with
  | hash x =>
    simp only [funW]; split
    · trivial
    · exact (bud_map (upH_bud C (askH_bud x)) _).mono (by simp [costW])
  | kg q =>
    cases q with
    | first =>
      simp only [funW]; split
      · exact budget_fail _ _
      · refine bud_ask (a := 0) (n := 0) C.key fun r => ?_
        split
        · trivial
        · exact budget_fail _ _
    | shift e =>
      simp only [funW]; split
      · trivial
      · exact budget_fail _ _
    | tie V =>
      simp only [funW]; split
      · exact budget_fail _ _
      · refine bud_ask (a := 0) (n := 0) (C.conv _) fun r => ?_
        split
        · trivial
        · exact budget_fail _ _
  | sample f K H xk =>
    simp only [funW]; split
    · exact budget_fail _ _
    · intro sh _
      refine bud_ask (n := 0) (C.smp ..) fun r => ?_
      split
      · trivial
      · exact budget_fail _ _
  | psi b I M kn ts =>
    simp only [funW]; split
    · split
      · exact budget_fail _ _
      · refine Budget.bind (m := 0) (upH_bud C (mu_bud ..)) fun μ => bud_ask (a := 0) (n := 0) (C.phase ..) fun r => ?_
        split
        · exact Budget.bind (n := 0) (m := 0) (try_bud C _) fun _ _ _ _ _ => trivial
        · exact budget_fail _ _
    · exact budget_fail _ _
  | test b I =>
    simp only [funW]
    repeat' split
    all_goals first | trivial | exact budget_fail _ _
  | chalIx b I g =>
    simp only [funW]
    split
    · split
      · split
        · exact budget_fail _ _
        · exact fun _ _ _ _ => trivial
      · exact budget_fail _ _
    · exact budget_fail _ _
  | encResp b I i j =>
    simp only [funW]
    split
    · split
      · split
        · exact budget_fail _ _
        · split
          · exact budget_ret _ _ _
          · split
            · exact budget_ret _ _ _
            · intro _ _; exact budget_ret _ _ _
      · exact budget_fail _ _
    · exact budget_fail _ _
  | key b I i j y =>
    simp only [funW]
    repeat' split
    all_goals first | trivial | exact budget_fail _ _
theorem finW_bud (E : Env) (ρ : Rho) (t : List Fq) (kr : KSt) (x : Sg) : Budget c (finW E ρ t kr x) (a * 2) := by
  unfold finW; split
  · dsimp only; split
    · exact bud_map (upH_bud C (mu_bud ..)) _
    · exact budget_fail _ _
  · exact budget_fail _ _
theorem advW_bud (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) {A : Adv2} {N : Nat} (h : Budget (costW a o) A N) :
    Budget c (advW E ρ t n A) (N + a * 2) :=
  (Budget.via (funW_bud C _ ρ t n) h _).bind fun _ => finW_bud C ..
end
theorem costHash : CostW Lighter.CallS.isHash 1 0 :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _⟩
theorem costSample : CostW Lighter.CallS.isSample 0 1 :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _⟩

/-- The program pays c out of n, and φ of its result is left. -/
def Pay {Q A α : Type} (c : Q → Nat) (φ : α → Nat) : Prog Q A α → Nat → Prop
  | .ret x, n => φ x ≤ n
  | .ask q k, n => c q ≤ n ∧ ∀ a, Pay c φ (k a) (n - c q)
  | .coin d k, n => ∀ b, d.Supp b → Pay c φ (k b) n
section
variable {Q A Q' A' α β τ : Type} {c : Q → Nat}
theorem pay_bind {φ : α → Nat} {T : Prog Q A α} {f : α → Prog Q A β} {n : Nat} (h : Pay c φ T n)
    (hf : ∀ x m, φ x ≤ m → Budget c (f x) m) : Budget c (T.bind f) n := by
  induction T generalizing n with
  | ret x => exact hf x n h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem pay_bind' {φ : α → Nat} {ψ : β → Nat} {T : Prog Q A α} {f : α → Prog Q A β} {n : Nat} (h : Pay c φ T n)
    (hf : ∀ x m, φ x ≤ m → Pay c ψ (f x) m) : Pay c ψ (T.bind f) n := by
  induction T generalizing n with
  | ret x => exact hf x n h
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem pay_via {φ : τ → Nat} {impl : τ → Q' → Prog Q A (A' × τ)} (h : ∀ s q m, φ s ≤ m → Pay c (fun r => φ r.2) (impl s q) m)
    (T : Prog Q' A' α) (s : τ) (m : Nat) (hm : φ s ≤ m) : Pay c (fun r => φ r.2) (T.via impl s) m := by
  induction T generalizing s m with
  | ret x => exact hm
  | ask q k ih => exact pay_bind' (h s q m hm) fun r m' hr => ih r.1 r.2 m' hr
  | coin d k ih => exact fun b _ => ih b s m hm
/-- All results satisfy p. -/
def Results (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, Results p (k a)
  | .coin d k => ∀ b, d.Supp b → Results p (k b)
theorem pay_free {φ : α → Nat} {T : Prog Q A α} {m : Nat} (h : Budget c T 0) (e : Results (fun x => φ x ≤ m) T) : Pay c φ T m := by
  induction T with
  | ret x => exact e
  | ask q k ih =>
    have z : c q = 0 := Nat.le_zero.1 h.1
    exact ⟨by omega, fun a => by rw [z]; exact ih a (by have := h.2 a; rwa [z] at this) (e a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) (e b hb)
theorem ends_fail (p : α → Prop) : Results p (Prog.fail : Prog Q A α) := fun b _ => b.elim
theorem ends_bind {p : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : ∀ x, Results p (f x)) : Results p (T.bind f) := by
  induction T with
  | ret x => exact h x
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
theorem pay_fail (φ : α → Nat) (m : Nat) : Pay c φ (Prog.fail : Prog Q A α) m := fun b _ => b.elim
end
theorem funW_keeps (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) (hq : ∀ f K H xk, q ≠ .sample f K H xk) :
    Results (fun r => r.2.1.bats = s.1.bats) (funW A ρ t n s q) := by
  cases q with
  | sample f K H xk => exact absurd rfl (hq f K H xk)
  | hash x =>
    simp only [funW]; split
    · rfl
    · exact ends_bind fun _ => rfl
  | kg q =>
    cases q <;> simp only [funW] <;> split <;> first | exact ends_fail _ | rfl | (intro r; dsimp only; split <;> first | rfl | exact ends_fail _)
  | psi b I M kn ts =>
    simp only [funW]; split
    · split
      · exact ends_fail _
      · refine ends_bind fun μ r => ?_
        dsimp only
        split
        · exact ends_bind fun _ _ _ _ _ => rfl
        · exact ends_fail _
    · exact ends_fail _
  | test b I =>
    simp only [funW]
    repeat' split
    all_goals first | rfl | exact ends_fail _
  | chalIx b I g =>
    simp only [funW]
    repeat' split
    all_goals first | exact ends_fail _ | exact fun _ _ _ _ => rfl
  | encResp b I i j =>
    simp only [funW]
    split
    · split
      · split
        · exact ends_fail _
        · split
          · exact Eq.refl _
          · split
            · exact Eq.refl _
            · intro _ _; exact Eq.refl _
      · exact ends_fail _
    · exact ends_fail _
  | key b I i j y =>
    simp only [funW]
    repeat' split
    all_goals first | rfl | exact ends_fail _
theorem ends_mono {Q A α : Type} {p p' : α → Prop} (h : ∀ x, p x → p' x) {T : Prog Q A α} (e : Results p T) : Results p' T := by
  induction T with
  | ret x => exact h x e
  | ask q k ih => exact fun a => ih a (e a)
  | coin d k ih => exact fun b hb => ih b (e b hb)
def left (n : Nat) (s : SW) : Nat := (n - ((s.1.bats.map (·.K)).map (· / 4)).sum) / 8
theorem funW_pay (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) (m : Nat) (hm : left n s ≤ m) :
    Pay Lighter.CallS.isSample (fun r => left n r.2) (funW A ρ t n s q) m := by
  by_cases hq : ∀ f K H xk, q ≠ .sample f K H xk
  · refine pay_free ((funW_bud costSample A ρ t n s q).mono ?_) (ends_mono (fun r e => ?_) (funW_keeps A ρ t n s q hq))
    · cases q <;> first | exact Nat.le_refl _ | exact absurd rfl (hq _ _ _ _)
    · unfold left at *; rw [e]; exact hm
  · cases q with
    | sample f K H xk =>
      simp only [funW]; split
      · exact pay_fail _ _
      · rename_i ok
        obtain ⟨-, -, rfl, -, -, -, cap⟩ := Classical.not_not.1 ok
        unfold left at hm
        intro sh _
        refine ⟨by show 1 ≤ m; omega, fun r => ?_⟩
        dsimp only
        split
        · show left n _ ≤ m - 1
          simp only [left, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · exact pay_fail _ _
    | _ => exact absurd (fun _ _ _ _ => nofun) hq
theorem advW_smp (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) (A : Adv2) : Budget Lighter.CallS.isSample (advW E ρ t n A) (n / 8) :=
  pay_bind (pay_via (φ := left n) (funW_pay _ ρ t n) A sW0 (n / 8) (Nat.le_refl _)) fun _ _ _ => (finW_bud costSample ..).mono (by omega)

theorem count : StCount := fun E k n A qH qM hH hM => by
  refine ⟨prog3_bud (a := 1) (t := 0) ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
      E k n (bud_le (fun q => by cases q <;> simp [cost3, Q2.isHash, Q2.isMsg]) (hH.add (hM.scale 98))),
    prog3_bud (a := 0) (t := 1) ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
      E k n (bud_le (fun q => by cases q <;> simp [cost3, Q2.isMsg]) hM), fun ρ t =>
    ⟨advW_bud costHash E ρ t n (bud_le (fun q => by cases q <;> simp [costW, Q2.isHash, Q2.isMsg]) (hH.add (hM.scale 2))), advW_smp E ρ t n A⟩⟩

end E2E.PF2
