import Model.Stmt
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT

theorem bud_ite {Q A α : Type} {c : Q → Nat} {p : Prop} [Decidable p] {a b : Prog Q A α} {n : Nat}
    (ha : p → Budget c a n) (hb : ¬ p → Budget c b n) : Budget c (if p then a else b) n := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
theorem bud_map {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (g : α → β) :
    Budget c (T.map g) n := h.bind (m := 0) fun _ => trivial

theorem askH_bud (x : Bytes) : Budget (fun _ => 1) (askH x) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem muProg_bud (k : Key) (M : Bytes) : Budget (fun _ => 1) (muProg k M) 2 := (askH_bud _).bind fun _ => askH_bud _
theorem askAll_bud (l : List Bytes) : Budget (fun _ => 1) (askAll l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ((askH_bud x).bind fun _ => bud_map ih _).mono (by simp only [List.length_cons]; omega)
theorem pick_bud (A : Mat) (μ : Y) (wt : Nat → Nat → Int) : Budget (fun _ => 1) (askAll (pickPts A μ wt)) 32 :=
  (askAll_bud _).mono (by simp only [pickPts, best32, List.length_map, List.length_take]; omega)
theorem encRespProg_bud (x : List FP) (z : List Fq) : Budget (fun _ => 1) (encRespProg x z) 61 :=
  bud_map ((askAll_bud _).mono (by simp [tab])) _
theorem signZero_bud (E : Env) (k : Key) (x : Nat → Int) (msgs : List Bytes) :
    Budget (fun _ => 1) (signZero E k x msgs) 3 := (muProg_bud _ _).bind fun _ => bud_map (askH_bud _) _

def cf (a b : Nat) : Q2 → Nat
  | .hash _ => a
  | _ => b
theorem cf_hash : cf 1 0 = Q2.isHash := by funext q; cases q <;> rfl
theorem cf_msg : cf 0 1 = Q2.isMsg := by funext q; cases q <;> rfl

section
variable {a b : Nat} {α : Type}
theorem liftH_bud {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) :
    Budget (cf a b) (liftH2 T : FP' α) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    have h1 : 1 ≤ n := h.1
    simp only [liftH2]
    refine ⟨Nat.le_mul_of_pos_right a h1, fun r => ?_⟩
    cases r with
    | y y => exact (ih y (h.2 y)).mono (by show a * (n - 1) ≤ a * n - a; rw [Nat.mul_sub, Nat.mul_one]; omega)
    | _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem askK_bud {q : KQ} {k : KA → FP' α} (h : ∀ x, Budget (cf a b) (k x) 0) : Budget (cf a b) (askK q k) b :=
  ⟨Nat.le_refl _, fun r => by
    dsimp only
    split
    · exact (h _).mono (Nat.zero_le _)
    · exact budget_fail _ _⟩
theorem askP_bud {q : Q2} (hq : cf a b q = b) {k : List FP → FP' α} (h : ∀ x, Budget (cf a b) (k x) 0) : Budget (cf a b) (askP q k) b :=
  ⟨by omega, fun r => by
    dsimp only
    split
    · exact (h _).mono (Nat.zero_le _)
    · exact budget_fail _ _⟩
theorem simAct_bud (j : Nat) (s : SSt) (n : Nat) (x : RunIn) : Budget (cf a b) (simAct j s n x) b := by
  unfold simAct
  split
  · exact budget_fail _ _
  · refine bud_ite (fun _ _ _ => trivial) fun _ => ?_
    split
    · refine bud_ite (fun _ => bud_ite (fun _ => askK_bud fun ka => ?_) fun _ _ _ => trivial) fun _ => ?_
      · cases ka with
        | masked y sd => exact fun _ _ => trivial
        | _ => exact budget_fail _ _
      refine bud_ite (fun _ => ⟨Nat.le_refl _, fun r => ?_⟩) fun _ _ _ => trivial
      dsimp only
      split
      · exact fun _ _ => trivial
      · exact budget_fail _ _
    · exact fun _ _ => trivial
theorem hidden_bud (E : Env) (s : SSt) (R : Par) (cs : List Common) (n : Nat) (w : What) :
    Budget (cf a b) (hidden E s R cs n w) b := by
  cases w with
  | tee V =>
    simp only [hidden]
    split
    · trivial
    · refine askK_bud fun r => ?_
      cases r with
      | ints d => trivial
      | _ => exact budget_fail _ _
  | tz ρ d =>
    simp only [hidden]
    split
    · trivial
    · refine askK_bud fun r => ?_
      cases r with
      | t d => trivial
      | _ => exact budget_fail _ _
  | psi I M =>
    simp only [hidden]
    split
    · trivial
    · exact askP_bud rfl fun _ => trivial
  | v st I L => exact askP_bud rfl fun _ => trivial
  | gate => exact budget_fail _ _
  | key => exact budget_fail _ _
  | _ => trivial
theorem entry_bud (E : Env) (s : SSt) (R : Par) (cs : List Common) (n : Nat) (i : Id) (v : Vec) (w : What) :
    Budget (cf a b) (entry E s R cs n i v w) b := by
  cases w with
  | gate I lam pos m L =>
    simp only [entry]
    split
    · trivial
    · refine ⟨Nat.le_refl _, fun r => ?_⟩
      dsimp only
      split
      · trivial
      · exact budget_fail _ _
  | key I j x =>
    refine ⟨Nat.le_refl _, fun r => ?_⟩
    dsimp only
    split
    · trivial
    · exact budget_fail _ _
  | _ => exact bud_map (hidden_bud ..) _
end

def cv (a b g : Nat) : VQ → Nat
  | .hash _ => a
  | .encResp .. => a * 61 + b
  | .guess .. => g
  | .new _ => 0
  | .store .. => 0
  | .forge .. => 0
  | _ => b

theorem sim_bud (a b : Nat) (E : Env) (j : Nat) (s : SSt) (q : VQ) :
    Budget (cf a b) (sim E j s q) (cv a b (a * 3) q) := by
  unfold sim
  refine bud_ite (fun _ => budget_fail _ _) fun _ => ?_
  cases q with
  | hash x => exact (bud_map (liftH_bud (askH_bud x)) _).mono (by show a * 1 ≤ a; omega)
  | new R => exact bud_ite (fun _ _ _ => trivial) fun _ => budget_fail _ _
  | join n i l k src => exact simAct_bud ..
  | reply n i x => exact simAct_bud ..
  | fin n i => exact simAct_bud ..
  | peek n i l k => exact simAct_bud ..
  | form n i w =>
    simp only []
    split
    · exact bud_ite (fun _ => entry_bud ..) fun _ => trivial
    · trivial
  | encResp n i I l c =>
    refine bud_ite (fun _ => ⟨by show b ≤ a * 61 + b; omega, fun r => ?_⟩) fun _ =>
      (bud_map (liftH_bud (encRespProg_bud ..)) _).mono (by show a * 61 ≤ a * 61 + b; omega)
    dsimp only
    split
    · trivial
    · exact budget_fail _ _
  | store n i p k d => trivial
  | forge n k M σ => trivial
  | guess n p g =>
    simp only []
    split
    · exact bud_map (liftH_bud (signZero_bud ..)) _
    · exact budget_fail _ _

theorem simAdv_bud (a b : Nat) (E : Env) (j : Nat) {α : Type} {T : Prog VQ VA α} {n : Nat}
    (h : Budget (cv a b (a * 3)) T n) : Budget (cf a b) (simAdv E j T) n :=
  (Budget.via (sim_bud a b E j) h _).bind (m := 0) fun r => by
    split
    · trivial
    · exact budget_fail _ _

end E2E.PG
