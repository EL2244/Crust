import Model.QL.Defs
import Model.PF2.Count
import Model.LF.LinkB
/-! Calls of outer. -/
namespace E2E.QM.Out
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS StS Vq)

def cO (c : CallS → Nat) : Bytes ⊕ CallS → Nat | .inl _ => 0 | .inr q => c q
def cP : CallS → Nat | .phase _ l => 32 * l.length | _ => 0
variable {c : CallS → Nat}
theorem own_bud (τ : Table Bytes Y) (q : Bytes ⊕ CallS) : Budget c (own τ q) (cO c q) := by
  cases q with
  | inl x => exact fun _ _ => trivial
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩
theorem askF_bud {α : Type} {q : CallS} {g : AnsS → OP α} {a n : Nat} (hq : c q ≤ a) (h : ∀ b, Budget (cO c) (g b) n) :
    Budget (cO c) (askF q g) (a + n) := bud_ask hq fun r => by
  cases r with
  | inl _ => exact budget_fail _ _
  | inr b => exact h b
theorem askO_bud {α : Type} {x : Bytes} {g : Y → OP α} (h : ∀ b, Budget (cO c) (g b) 0) : Budget (cO c) (askO x g) 0 :=
  bud_ask (a := 0) (n := 0) (Nat.le_refl 0) fun r => by
  cases r with
  | inl y => exact h y
  | inr _ => exact budget_fail _ _
theorem readF_bud {u : Nat} (hu : ∀ x, c (.base (.hash x)) ≤ u) (l : List Bytes) : Budget (cO c) (readF l) (u * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine Budget.mono (n := u + u * l.length) (askF_bud (hu x) fun a => ?_) (by rw [List.length_cons, Nat.mul_succ]; omega)
    split
    · exact bud_map ih _
    · exact budget_fail _ _
theorem pts_len (A : Mat) (μ : Y) {β : Type} (W : β → Vq) (D : β → Y) (l : List β) :
    (l.flatMap fun p => KL.pointsAt A μ (W p) (D p)).length ≤ 32 * l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons p l ih =>
    have : (KL.pointsAt A μ (W p) (D p)).length ≤ 32 := by
      unfold Lighter.Layer.pointsAt Lighter.Layer.points
      rw [List.length_map]; exact (LF.KL_fit.2 _ _).1
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- c costs u for H, nothing for a phase, and at most c' else. -/
theorem wrapO_bud {c' : CallS → Nat} {u : Nat} (hu : ∀ x, c (.base (.hash x)) ≤ u) (h1 : ∀ μ l, c (.phase μ l) = 0 ∧ u * (32 * l.length) ≤ c' (.phase μ l))
    (h2 : ∀ q, (∀ x, q ≠ .base (.hash x)) → c q ≤ c' q) (A : Mat) (s : WO) (q : CallS) : Budget (cO c) (wrapO A s q) (c' q) := by
  have o : ∀ q, (∀ x, q ≠ .base (.hash x)) → Budget (cO c) (askF q fun a => (.ret (a, s) : OP (AnsS × WO))) (c' q) := fun q h =>
    askF_bud (n := 0) (h2 q h) fun _ => trivial
  cases q with
  | base b =>
    cases b with
    | hash x =>
      simp only [wrapO]; split
      · trivial
      · exact Budget.mono (n := 0) (askO_bud fun _ => trivial) (Nat.zero_le _)
    | sample row f xa void =>
      refine askF_bud (n := 0) (h2 _ fun _ e => nomatch e) fun a => ?_
      split <;> trivial
    | _ => exact o _ fun _ e => nomatch e
  | phase μ l =>
    refine Budget.mono (n := 0 + u * (32 * l.length)) (askF_bud (Nat.le_of_eq (h1 μ l).1) fun a => ?_) (by have := (h1 μ l).2; omega)
    split
    · refine bud_map ((readF_bud hu _).mono (Nat.mul_le_mul_left _ (Nat.le_trans (pts_len ..) (Nat.mul_le_mul_left _ ?_)))) _
      rw [List.length_zip]; exact Nat.min_le_left ..
    · trivial
  | _ => exact o _ fun _ e => nomatch e
theorem finO_bud (sb A t x s) : Budget (cO c) (finO sb A t x s) 0 := by
  unfold finO
  dsimp only
  split
  · trivial
  · exact askO_bud fun _ => trivial
theorem outer_bud {c' : CallS → Nat} (hw : ∀ A s q, Budget (cO c) (wrapO A s q) (c' q)) {E ρ t n A N} (h : Budget c' (advW E ρ t n A) N) :
    Budget c (outer E ρ t n A) N :=
  bud_map (Budget.via own_bud ((Budget.via (hw _) h _).bind (m := 0) fun _ => finO_bud ..) _) _
theorem upH_zero {α : Type} (T : Prog Bytes Y α) : Budget cP (upH T) 0 := by
  induction T with
  | ret x => trivial
  | ask x g ih =>
    simp only [upH]
    refine ⟨Nat.le_refl 0, fun a => ?_⟩
    dsimp only
    split
    · exact ih _
    · exact budget_fail _ _
  | coin d g ih => exact fun x _ => ih x
theorem b_ret {Q B α : Type} {c : Q → Nat} {x : α} {n : Nat} : Budget c (.ret x : Prog Q B α) n := trivial
theorem b_coin {Q B α β : Type} {c : Q → Nat} {d : Dist β} {g : β → Prog Q B α} {n : Nat} (h : ∀ b, Budget c (g b) n) :
    Budget c (.coin d g) n := fun b _ => h b
theorem b_ask {Q B α : Type} {c : Q → Nat} {q : Q} {g : B → Prog Q B α} {n : Nat} (h0 : c q ≤ n) (h : ∀ a, Budget c (g a) 0) :
    Budget c (.ask q g) n := ⟨h0, fun a => (h a).mono (Nat.zero_le _)⟩
macro "obud" : tactic => `(tactic| repeat' first | with_reducible exact b_ret | with_reducible exact budget_fail _ _ | (with_reducible refine b_coin fun _ => ?_) |
  ((with_reducible refine b_ask ?_ fun _ => ?_); exact Nat.zero_le _) | split | dsimp only)
theorem try_zero (p : Nat) : Budget cP (tryPhase p) 0 := by unfold tryPhase; obud
theorem funW_cP (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) (q : Q2) : Budget cP (funW A ρ t n s q) (96 * q.isMsg) := by
  cases q with
  | hash x =>
    simp only [funW]; split
    · trivial
    · exact bud_map (upH_zero _) _
  | kg q => cases q <;> simp only [funW] <;> obud
  | sample f K H xk => simp only [funW]; obud
  | psi b I M kn ts =>
    simp only [funW]; split
    · split
      · exact budget_fail _ _
      · rename_i h
        have l := nonces_le (Classical.not_not.1 h)
        refine Budget.mono (n := 0 + 96) ((upH_zero _).bind fun μ => b_ask ?_ fun a => ?_) (Nat.le_refl 96)
        · show 32 * (List.map _ _).length ≤ 96
          rw [List.length_map]; omega
        · try dsimp only
          split
          · refine (try_zero _).bind (m := 0) fun _ => ?_
            obud
          · exact budget_fail _ _
    · exact budget_fail _ _
  | test b I => simp only [funW]; obud
  | chalIx b I g => simp only [funW]; obud
  | encResp b I i j => simp only [funW]; obud
  | key b I i j y => simp only [funW]; obud
theorem advW_cP (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) {A : Adv2} {m : Nat} (b : Budget Q2.isMsg A m) : Budget cP (advW E ρ t n A) (96 * m) := by
  refine (Budget.via (funW_cP _ ρ t n) (b.scale 96) _).bind (m := 0) fun r => ?_
  simp only [finW]
  repeat' first | with_reducible exact budget_fail _ _ | with_reducible exact bud_map (upH_zero _) _ | split
theorem bud : StOutBud := fun E ρ t n _ A b =>
  ⟨outer_bud (wrapO_bud (u := 1) (fun _ => Nat.le_refl 1) (fun _ _ => ⟨rfl, Nat.le_of_eq (Nat.one_mul _)⟩) fun q h => by
      cases q with
      | base a => cases a <;> first | exact Nat.le_refl 0 | exact absurd rfl (h _)
      | _ => exact Nat.zero_le _) (advW_cP E ρ t n b),
   outer_bud (wrapO_bud (u := 0) (fun _ => Nat.le_refl 0) (fun _ _ => ⟨rfl, Nat.le_of_eq (Nat.zero_mul _)⟩) fun _ _ => Nat.le_refl _)
      (advW_smp E ρ t n A)⟩
end E2E.QM.Out
