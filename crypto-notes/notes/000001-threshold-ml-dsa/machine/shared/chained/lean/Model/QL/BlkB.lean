import Model.QL.BlkA
import Model.PF2.Count
/-! Counts of calls. -/
namespace E2E.QM.Bq
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2 E2E.PF2.Bk
open Lighter (CallS AnsS StS Vq)
attribute [local irreducible] unifT draws keyLaw

def cS (a b : Nat) : CallS → Nat | .base (.hash _) => a | .phase _ l => b * l.length | _ => 0
def cQ (a b : Nat) : Q2 → Nat | .hash _ => a | .psi .. => a * 2 + b * 3 | _ => 0
variable {a b : Nat}
theorem upH_cS {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget (cS a b) (upH T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x c ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    rw [upH]
    refine ⟨show a ≤ a * (n + 1) by rw [Nat.mul_succ]; omega, fun y => ?_⟩
    dsimp only
    split
    · exact (ih _ (h.2 _)).mono (show a * (n + 1 - 1) ≤ a * (n + 1) - a by rw [Nat.add_sub_cancel, Nat.mul_succ]; omega)
    · exact budget_fail _ _
  | coin d c ih => exact fun x hx => ih x (h x hx)
theorem try_cS (p : Nat) : Budget (cS a b) (tryPhase p) 0 := by unfold tryPhase; bud
theorem funW_cS (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) : Budget (cS a b) (funW A ρ t n s q) (cQ a b q) := by
  cases q with
  | hash x =>
    simp only [funW]; split
    · trivial
    · exact bud_map' ((upH_cS (ask_bud x)).mono (Nat.le_of_eq (Nat.mul_one a))) _
  | kg q => cases q <;> simp only [funW] <;> bud
  | sample f K H xk => simp only [funW]; bud
  | psi c I M kn ts =>
    simp only [funW]; split
    · split
      · exact budget_fail _ _
      · rename_i hk
        have l := nonces_le (Classical.not_not.1 hk)
        refine (upH_cS (Bk.mu_bud _ M)).bind fun μ => b_ask (show b * _ ≤ b * 3 from Nat.mul_le_mul_left _ (by rw [List.length_map]; exact l)) fun x => ?_
        try dsimp only
        split
        · refine (try_cS _).bind (m := 0) fun _ => ?_
          bud
        · exact budget_fail _ _
    · exact budget_fail _ _
  | test b I => simp only [funW]; bud
  | chalIx b I g => simp only [funW]; bud
  | encResp b I i j => simp only [funW]; bud
  | key b I i j y => simp only [funW]; bud
theorem finW_cS (E : Env) (ρ : Rho) (t : List Fq) (kr : KSt) (o : Sg) : Budget (cS a b) (finW E ρ t kr o) (a * 2) := by
  simp only [finW]
  repeat' first | with_reducible exact budget_fail _ _ | with_reducible exact bud_map' (upH_cS (Bk.mu_bud _ _)) _ | split
def cR (u v : Nat) : Bytes ⊕ RQ → Nat | .inl _ => u | .inr _ => v
variable {u v : Nat}
theorem upR_cR {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget (cR u v) (upR T) (u * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x c ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    rw [upR]
    refine ⟨show u ≤ u * (n + 1) by rw [Nat.mul_succ]; omega, fun y => ?_⟩
    dsimp only
    split
    · exact (ih _ (h.2 _)).mono (show u * (n + 1 - 1) ≤ u * (n + 1) - u by rw [Nat.add_sub_cancel, Nat.mul_succ]; omega)
    · exact budget_fail _ _
  | coin d c ih => exact fun x hx => ih x (h x hx)
section
variable (sb : Lighter.Ball) (A : Mat) (k : Lighter.Key)
theorem pts_len (μ : Y) (w : Vq) (d : Y) : (KL.pointsAt A μ w d).length ≤ 32 := by
  unfold Lighter.Layer.pointsAt Lighter.Layer.points
  rw [List.length_map]; exact (LF.KL_fit.2 _ _).1
theorem choose_cR (μ : Y) (ws : List Vq) : Budget (cR u v) (chooseR sb A μ ws) ((v + u * 32) * ws.length) := by
  induction ws with
  | nil => trivial
  | cons w l ih =>
    refine ⟨show v ≤ (v + u * 32) * (l.length + 1) by rw [Nat.mul_succ]; omega, fun x => ?_⟩
    dsimp only
    split
    · rename_i d
      have e := Nat.mul_le_mul_left u (pts_len A μ w d)
      exact ((upR_cR (Lighter.Layer.hashAll_budget _)).bind fun _ => bud_map' ih _).mono
        (show u * (KL.pointsAt A μ w d).length + (v + u * 32) * l.length ≤ (v + u * 32) * (l.length + 1) - v by rw [Nat.mul_succ (v + u * 32)]; omega)
    · exact budget_fail _ _
theorem implF_cR (σ : StS) (q : CallS) : Budget (cR u v) (implF sb A k σ q) (cS u (v + u * 32) q) := by
  cases q with
  | base c =>
    cases c with
    | hash x => exact bud_map' ((upR_cR (ask_bud x)).mono (Nat.le_of_eq (Nat.mul_one u))) _
    | _ => exact fun _ _ => trivial
  | phase μ l =>
    simp only [implF]
    split
    · split
      · refine bud_map' ((choose_cR sb A μ _).mono (Nat.mul_le_mul_left _ ?_)) _
        rw [List.length_map, List.length_zip]; exact Nat.min_le_left ..
      · trivial
    · trivial
  | test p => exact fun _ _ => trivial
  | release p => exact fun _ _ => trivial
theorem payF_cR (t : Vq) (x : Lighter.Sol) (us : List Y) : Budget (cR u v) (payF sb A t x us) (u * 1) := by
  unfold payF
  split
  · trivial
  · exact upR_cR (bud_map' (ask_bud _) _)
theorem real_bud (s : Unit) (q : Bytes ⊕ RQ) : Budget (fun _ => 1) ((reOf A).real (Y := Y) s q) (cR 1 0 q) := by
  cases q with
  | inl x => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inr q => exact fun _ _ => trivial
theorem implH_bud (σ : StS) (q : CallS) : Budget (fun _ => 1) (implH sb A k σ q) (cS 1 32 q) :=
  bud_map' (Budget.via (real_bud A) (implF_cR (u := 1) (v := 0) sb A k σ q) ()) _
end
variable {R : HReg} {T : QF R} {q m : Nat}
theorem game_cR (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) {cq N : Nat} (h : T.Budget (cQ u (v + u * 32)) cq N) :
    (gameRQ E k w n T).Budget (cR u v) cq (N + u * 2 + u * 1) :=
  (QP.Budget.via _ (implF_cR _ _ _) ((QP.Budget.via _ (funW_cS _ _ _ n) h _).bind fun _ => .ofProg (finW_cS ..)) _).bind
    fun _ => .ofProg (payF_cR ..)
theorem game_bud (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (h : Bud T q m) :
    (gameRQ E k w n T).Budget Re.isH 1 (q + 98 * m + 3) ∧ (gameRQ E k w n T).Budget Re.isD 0 (3 * m) := by
  have a1 : T.Budget (cQ 1 (0 + 1 * 32)) 1 (q + 98 * m) :=
    Budget_le (fun x => by cases x <;> simp [cQ, Q2.isHash, Q2.isMsg]) (Nat.le_refl _) (h.1.add (h.2.scale 98))
  have a2 : T.Budget (cQ 0 (1 + 0 * 32)) 0 (3 * m) :=
    Budget_le (fun x => by cases x <;> simp [cQ, Q2.isMsg]) (Nat.le_refl _) (h.2.scale 3)
  exact ⟨Budget_le (fun x => by cases x <;> exact Nat.le_refl _) (Nat.le_refl _) (game_cR E k w n a1),
    Budget_le (fun x => by cases x <;> exact Nat.le_refl _) (Nat.le_refl _) (game_cR E k w n a2)⟩
/-- A program with results in p, then an algorithm. -/
theorem ends_bud {Q A α β : Type} {c : Q → Nat} {cq : Nat} {p : α → Prop} {P : Prog Q A α} {f : α → QP R Q A β} {n m : Nat}
    (h : Budget c P n) (e : AllRes p P) (hf : ∀ x, p x → (f x).Budget c cq m) : ((QP.ofProg P).bind f).Budget c cq (n + m) := by
  induction P generalizing n with
  | ret x => exact (hf x e).mono (Nat.le_add_left ..)
  | ask x k ih => exact ⟨Nat.le_trans h.1 (Nat.le_add_right ..), fun y => (ih y (h.2 y) (e y)).mono (by have := h.1; omega)⟩
  | coin d k ih => exact fun y hy => ih y (h y hy) (e y hy)
/-- The end costs φ of the state and g, and a step adds at most c' q to φ. -/
theorem via_pay {Q A Q' A' α β τ : Type} {c : Q' → Nat} {c₁ c' : Q → Nat} {cq g : Nat} {impl : τ → Q → Prog Q' A' (A × τ)} (ov : τ → Table Bytes Y)
    {φ : τ → Nat} {fin : α × τ → QP R Q' A' β} (hi : ∀ s q, Budget c (impl s q) (c₁ q) ∧ AllRes (fun r => φ r.2 ≤ φ s + c' q) (impl s q))
    (hf : ∀ r, (fin r).Budget c cq (φ r.2 + g)) (Z : QP R Q A α) (N : Nat) (h : Z.Budget (fun q => c₁ q + c' q) cq N) (s : τ) :
    ((Z.via impl ov s).bind fin).Budget c cq (N + φ s + g) := by
  induction Z generalizing N s with
  | ret x => exact (hf (x, s)).mono (by dsimp only; omega)
  | ask q k ih =>
    have l : c₁ q + c' q ≤ N := h.1
    simp only [QP.via, QP.bind_assoc]
    exact (ends_bud (m := N - (c₁ q + c' q) + φ s + c' q + g) (hi s q).1 (hi s q).2 fun r hr =>
      (ih r.1 (N - (c₁ q + c' q)) (h.2 r.1) r.2).mono (by have : φ r.2 ≤ φ s + c' q := hr; omega)).mono (by omega)
  | coin d k ih => exact fun b hb => ih b N (h b hb) s
  | meas I k ih => exact fun o => ih o N (h o) s
  | qry u k ih => exact ⟨Nat.le_trans h.1 (by omega), (ih _ h.2 s).mono (by have := h.1; omega)⟩
end E2E.QM.Bq
