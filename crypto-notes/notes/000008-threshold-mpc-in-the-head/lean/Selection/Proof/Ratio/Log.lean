import Selection.Proof.Ratio.Main
import Faest.Proof.ProbAtMost
/-! The log of a program, and the parts of the probability of a clash. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {α β : Type}

section
variable {O : Sig} (C : CipherIn O κ n) (f : (q : O.Q) → O.R q)

theorem loggedFrom_eq (p : Prog O α) (Q) : loggedFrom C p Q = (C.logged p).bind fun r => .pure (r.1, r.2 ++ Q) := by
  suffices ∀ Q', loggedFrom C p (Q' ++ Q) = (loggedFrom C p Q').bind fun r => .pure (r.1, r.2 ++ Q) from this []
  induction p with
  | pure a => exact fun _ => rfl
  | unif n k ih => exact fun Q' => congrArg (Prog.unif n) (funext fun i => ih i Q')
  | query q k ih =>
    refine fun Q' => congrArg (Prog.query q) (funext fun a => ?_)
    have := ih a (entry C q a ++ Q')
    rwa [List.append_assoc] at this

theorem logged_pure (a : α) : C.logged (.pure a) = .pure (a, []) := rfl

theorem logged_bind (p : Prog O α) (k : α → Prog O β) :
    C.logged (p.bind k) = (C.logged p).bind fun r => (C.logged (k r.1)).bind fun r' => .pure (r'.1, r'.2 ++ r.2) := by
  rw [logged_eq, loggedFrom_bind]; simp only [loggedFrom_eq C (k _)]; rfl

theorem logged_ask (q) : C.logged (ask q) = .query q fun a => .pure (a, entry C q a) := by
  simp [logged_eq, loggedFrom]

theorem logged_coinsOnly (p : P0 α) : C.logged (coinsOnly p) = (coinsOnly p).bind fun a => .pure (a, []) :=
  loggedFrom_coinsOnly C p []

theorem expect_logged (p : Prog O α) (g : α → Rat) :
    (withFns f (C.logged p)).expect (fun r => g r.1) = (withFns f p).expect g := expect_loggedFrom C f p [] g

theorem all_logged {P : α → Prop} {p : Prog O α} (h : All P (withFns f p)) :
    All (fun r => P r.1) (withFns f (C.logged p)) := by
  rw [logged_eq]; generalize [] = Q
  induction p generalizing Q with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) Q
  | query q k ih => exact ih _ h _

/-- A bound on the calls of a class bounds the entries of the log in a matching class. -/
theorem all_logged_count {P : O.Q → Bool} {P' : Call κ n → Bool}
    (hP : ∀ q c y, C.asks q = some c → P' (c.call y) → P q) {p : Prog O α} {m : Nat} (h : p.AtMost P m) :
    All (fun r => r.2.countP P' ≤ m) (C.logged p) := by
  suffices ∀ Q, All (fun r => r.2.countP P' ≤ m + Q.countP P') (loggedFrom C p Q) from this []
  induction p generalizing m with
  | pure a => exact fun Q => Nat.le_add_left ..
  | unif n k ih => exact fun Q i => ih i (h i) Q
  | query q k ih =>
    intro Q a
    have ⟨h1, h2⟩ := atMost_query.1 h
    refine (ih a (h2 a) (entry C q a ++ Q)).mono fun r hr => Nat.le_trans hr ?_
    rw [List.countP_append]
    cases hq : C.asks q with
    | none => simp only [entry, hq]; split <;> simp <;> omega
    | some c =>
      have := hP q c (C.block q a) hq
      simp only [entry, hq, Option.map_some, Option.toList_some, List.countP_singleton]
      grind

/-- The mean of a sum over the log. -/
def cost (ε : Call κ n → Rat) (p : Prog O α) : Rat := (withFns f (C.logged p)).expect fun r => lsum r.2 ε

variable (ε : Call κ n → Rat)

theorem cost_pure (a : α) : cost C f ε (.pure a) = 0 := rfl

theorem cost_bind (p : Prog O α) (k : α → Prog O β) :
    cost C f ε (p.bind k) = cost C f ε p + (withFns f p).expect fun a => cost C f ε (k a) := by
  simp only [cost, logged_bind, withFns_bind, expect_bind, withFns_pure, expect_pure, lsum_append, expect_add,
    expect_const]
  rw [Rat.add_comm, expect_logged C f p fun a => (withFns f (C.logged (k a))).expect fun r => lsum r.2 ε]

theorem cost_coinsOnly (p : P0 α) : cost C f ε (coinsOnly p) = 0 := by
  simp [cost, logged_coinsOnly, expect_bind]

theorem cost_bits (m : Nat) : cost C f ε (bits m) = 0 := cost_coinsOnly C f ε (bits m)

end

/-! Clashes -/

def Meets (H Q : List (Call κ n)) : Prop := ∃ c ∈ H, ∃ c' ∈ Q, c.clash c' = true

theorem clashes_iff {H Q : List (Call κ n)} :
    clashes H Q = true ↔ ¬H.Pairwise (fun c c' => ¬c.clash c' = true) ∨ Meets H Q := by
  induction H with
  | nil => simp [clashes, Meets]
  | cons c H ih => simp only [clashes, Bool.or_eq_true, ih, Meets]; simp; grind

theorem clashes_nil_iff {H : List (Call κ n)} :
    clashes H [] = true ↔ ¬H.Pairwise (fun c c' => ¬c.clash c' = true) := by simp [clashes_iff, Meets]

theorem clashes_flatten {Hs : List (List (Call κ n))} :
    clashes Hs.flatten [] = true ↔ (∃ H ∈ Hs, clashes H [] = true) ∨ ¬Hs.Pairwise fun H H' => ¬Meets H H' := by
  simp only [clashes_nil_iff, List.pairwise_flatten, Meets]; simp; grind

variable {S : Scheme} (T : Transcripts S κ n) (C : CipherIn S.O κ n) (E : Cipher κ n)

abbrev idealRun (qp : Nat) (D : S.Distinguisher) : P0 ((S.PK × S.Key × List T.Seen) × List (Call κ n)) :=
  withFns (C.fns E) (C.logged (T.idealWorld qp D))

/-- The challenge of a session. -/
def challengeAt : P0 (Option S.Ch) := (vec (bits S.h) S.c).bind fun R => withFns (C.fns E) (S.sel R)

def seenAt : P0 T.Seen := (challengeAt C E).bind T.seen

def hiddenAt (pk : S.PK) (w : S.Key) (v : T.Seen) : P0 (List (Call κ n)) :=
  (T.further v).bind fun b => .pure (T.hidden pk w v b)

/-- The law of the key pair and the sessions in the ideal world. -/
theorem expect_idealRun (qp D) (g : S.PK → S.Key → List T.Seen → Rat) :
    (idealRun T C E qp D).expect (fun r => g r.1.1 r.1.2.1 r.1.2.2) =
      (withFns (C.fns E) S.gen).expect fun k => (vec (seenAt T C E) qp).expect fun vs => g k.1 k.2 vs.toList := by
  rw [expect_logged C _ _ fun r : S.PK × S.Key × List T.Seen => g r.1 r.2.1 r.2.2]
  simp only [Transcripts.idealWorld, bind_eq, pure_eq, withFns_bind, expect_bind, withFns_pure, expect_pure,
    expect_const, withFns_vec]
  congr 1; funext k
  exact vec_law Prod.snd (fun G => by simp [seenAt, challengeAt, Transcripts.idealSession, expect_bind]) qp (g k.1 k.2)

theorem expect_allHidden_snoc (pk w vs v) (g : List (Call κ n) → Rat) : (T.allHidden pk w (vs ++ [v])).expect g =
    (T.allHidden pk w vs).expect fun H => (hiddenAt T pk w v).expect fun H' => g (H ++ H') := by
  induction vs generalizing g with
  | nil => simp [expect_allHidden_cons, expect_allHidden_nil, hiddenAt, expect_bind]
  | cons u vs ih => simp [expect_allHidden_cons, ih]

theorem expect_vec_allHidden (pk w) (p : P0 T.Seen) (qp : Nat) (g : List (Call κ n) → Rat) :
    (vec p qp).expect (fun vs => (T.allHidden pk w vs.toList).expect g) =
      (vec (p.bind (hiddenAt T pk w)) qp).expect fun Hs => g Hs.toList.flatten := by
  induction qp generalizing g with
  | zero => simp [vec, expect_allHidden_nil]
  | succ m ih =>
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, expect_allHidden_snoc, List.flatten_concat]
    rw [← ih fun H => p.expect fun v => (hiddenAt T pk w v).expect fun H' => g (H ++ H')]
    congr 1; funext vs
    exact expect_comm ..

/-- Clashes among hidden calls. -/
noncomputable def innerProb (qp : Nat) : Rat := (withFns (C.fns E) S.gen).expect fun k =>
  pr (vec ((seenAt T C E).bind (hiddenAt T k.1 k.2)) qp) fun Hs => clashes Hs.toList.flatten [] = true

/-- Clashes with the log. -/
noncomputable def logProb (qp : Nat) (D : S.Distinguisher) : Rat := (idealRun T C E qp D).expect fun r =>
  pr (T.allHidden r.1.1 r.1.2.1 r.1.2.2) (Meets · r.2)

theorem clashProb_le (qp D) : T.clashProb C E qp D ≤ innerProb T C E qp + logProb T C E qp D := by
  have : innerProb T C E qp = (idealRun T C E qp D).expect fun r =>
      pr (T.allHidden r.1.1 r.1.2.1 r.1.2.2) (clashes · [] = true) := by
    rw [expect_idealRun T C E qp D fun pk w vs => pr (T.allHidden pk w vs) (clashes · [] = true)]
    simp only [pr_eq, expect_vec_allHidden, innerProb]
  rw [this, logProb, ← expect_add]
  simp only [Transcripts.clashProb, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, pr_eq, ← expect_add]
  refine expect_mono _ fun r => expect_mono _ fun H => Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
  simp only [clashes_nil_iff]
  exact clashes_iff.1

theorem pr_allHidden_meets (pk w vs) (Q : List (Call κ n)) : pr (T.allHidden pk w vs) (Meets · Q) ≤
    lsum Q fun c => lsum vs fun v => pr (T.further v) fun b => Meets (T.hidden pk w v b) [c] := by
  rw [lsum_comm]
  induction vs with
  | nil => rw [pr_eq, expect_allHidden_nil, ind_false (by simp [Meets])]; exact Rat.le_refl
  | cons v vs ih =>
    simp only [pr_eq, lsum, expect_allHidden_cons, ← expect_lsum] at ih ⊢
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 ih)
    rw [← expect_const (T.further v) ((T.allHidden pk w vs).expect _), ← expect_add]
    refine expect_mono _ fun b => ?_
    rw [← expect_const (T.allHidden pk w vs) (lsum _ _), ← expect_add]
    refine expect_mono _ fun H => Rat.le_trans ?_ (Rat.add_le_add_right.2 (ind_exists_le _ _))
    refine Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
    simp only [Meets]; simp; grind

end Selection.Ratio
