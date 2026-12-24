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
theorem encRespProg_bud (g : Nat) (x : List FP) (z : List Fq) : Budget (fun _ => 1) (encRespProg g x z) 61 :=
  bud_map ((askAll_bud _).mono (by simp [tab])) _
theorem packP_len : ∀ l : List FP, (packP l).length = 9 * (l.length / 2) + 5 * (l.length % 2)
  | [] => rfl
  | [_] => by simp [packP, tab]
  | _ :: _ :: l => by
    have := packP_len l
    simp only [packP, tab, List.length_append, List.length_map, List.length_range, List.length_cons, this]; omega
theorem tens_len {α β : Type} (l : List α) (g : α → Nat → β) : (l.flatMap fun a => tab 10 (g a)).length = 10 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]; simp [tab]
theorem partAt_len (G : PartySlot) (o : Sec) (p j : Nat) (x : FP) :
    (partAt G o p j x).length = 11 + 10 * (G.peers.length + (G.peers.length - G.f) + (G.peers.length - 2 * G.f)) := by
  have t : ∀ g : Nat → FP, (tab 10 g).length = 10 := fun g => by simp [tab]
  simp only [partAt, rests, List.length_append, List.length_cons, tens_len, t, List.length_drop]; omega
/-- The calls of H for a string under a key. -/
def shutLen : Shut → Nat | .encResp .. => 61 | .part G .. => (177 + 135 * G.W.length) / 64
theorem shut_bud (o key : Sec) (I : List Nat) (x : Shut) : Budget (fun _ => 1) (shut o key I x) (shutLen x) := by
  cases x with
  | encResp g c => exact encRespProg_bud ..
  | part G L j =>
    refine bud_map ((askAll_bud _).mono ?_) _
    have : G.peers.length ≤ G.W.length := List.length_filter_le ..
    simp only [tab, List.length_map, List.length_range, List.length_append, List.length_replicate, packP_len, partOf, partAt_len, shutLen]
    omega
theorem signZero_bud (E : Env) (k : Key) (x : Nat → Int) (msgs : List Bytes) :
    Budget (fun _ => 1) (signZero E k x msgs) 3 := (muProg_bud _ _).bind fun _ => bud_map (askH_bud _) _

def cf (a b : Nat) : QH → Nat
  | .hash _ => a
  | .job _ _ (.part ..) => a * 268 + b
  | .job _ _ (.encResp ..) => a * 268 + b
  | _ => b
theorem cf_hash : cf 1 0 = QH.isHash := by funext q; rcases q with _ | _ | _ | _ | ⟨_, _, w⟩ <;> first | rfl | (cases w <;> rfl)
theorem cf_msg : cf 0 1 = QH.isMsg := by funext q; rcases q with _ | _ | _ | _ | ⟨_, _, w⟩ <;> first | rfl | (cases w <;> rfl)

section
variable {a b : Nat} {α : Type}
theorem liftH_bud {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) :
    Budget (cf a b) (liftHH T : FP' α) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    have h1 : 1 ≤ n := h.1
    simp only [liftHH]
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
theorem hidden_bud (s : SSt) (n : Nat) (w : What) : Budget (cf a b) (hidden s n w) b := by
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
  | seed => trivial
  | load => trivial
  | _ => exact budget_fail _ _
theorem entry_bud (E : Env) (s : SSt) (R : Par) (cs : List Common) (n : Nat) (i : Id) (v : Vec) (w : What) :
    Budget (cf a b) (entry E s R cs n i v w) (b + b) := by
  have go : ∀ m, b ≤ m → Budget (cf a b) (.ask (.job (s.blk n) i w.job) fun x => match x with
      | .vec z => .ret (.vec z, { s with rdy := n :: s.rdy, msgs := match w with | .psi _ M => M :: s.msgs | _ => s.msgs })
      | _ => Prog.fail : FP' (VA × SSt)) m := fun m hm => ⟨by cases w <;> exact hm, fun r => by
    cases r with
    | vec z => trivial
    | _ => exact budget_fail _ _⟩
  unfold entry
  exact bud_ite (fun _ => (bud_map (hidden_bud ..) _).mono (by omega)) fun _ => bud_ite (fun _ => go _ (by omega)) fun _ =>
    ⟨show b ≤ b + b by omega, fun _ => go _ (show b ≤ b + b - b by omega)⟩
end

def cv (a b g : Nat) : VQ → Nat
  | .hash _ => a
  | .encResp _ _ _ x => a * max 268 (shutLen x) + b
  | .form .. => b + b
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
  | encResp n i I x =>
    refine bud_ite (fun _ => ⟨?_, fun r => ?_⟩) fun _ => (bud_map (liftH_bud (shut_bud ..)) _).mono
      (Nat.le_trans (Nat.mul_le_mul_left a (Nat.le_max_right 268 _)) (Nat.le_add_right ..))
    · cases x <;> exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_max_left 268 _)) b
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
