import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Common.Dist
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Common.Hops.Game
import Common.Threshold
import Common.Channels.Statement.Board
import Ml87.Glaze.MoulinUnaided.Statement.Engine
import Ml87.Glaze.Moulin.Engine.Program
import Ml87.Glaze.Common.Tools.Norm
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Engine.Reductions
import Common.Hops.Statement.Boxes
import Common.Laws
import Shared.Gauss.Lemmas.RimeDefs
import Ml87.Glaze.Common.Smoothing.Proof.Defs
import Shared.Gauss.Lemmas.GadgetFresh
import Moulin.Model.Renyi.Conclusion
import Moulin.Model.Window.Gate
import Quantum.Statement.Model
import Common.Hops.Statement.Reduction
import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
import Ml87.Glaze.Common.Channels.Statement
import Ml87.Glaze.Common.Channels.Statement.Digest
import Ml87.Glaze.MoulinUnaided.Statement.EngineCompiled
import Ml87.Glaze.MoulinUnaided.Proof.Joined.Counts
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `MoulinUnaided.Proof.EngineWire.JoinCalls`, cut to what is used here, with no constant changed.
/-! # The calls of the channel code, of the compiler and of the reduction -/
noncomputable section
namespace MoulinUnaided.EngineWire.Join
open Common Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type}

theorem calls_mapM {Q : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} (h : ∀ a, (f a).Calls o 0) (l : List α) :
    (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind_le (fun _ => ih.bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
/-- Marks calls of the later game by `b`, and steps, passes and openings by `t`. -/
def mark (b : F.Q → Bool) (t : Bool) : Op F ⊕ Prim Γ → Bool
  | .inl (.base x) => b x | .inl (.step ..) | .inl (.pass ..) | .inr (.toss (.reveal ..)) => t | _ => false
def weight (b : F.Q → Bool) (t : Bool) : Move F Γ → ℕ
  | .base x => (b x).toNat | .reply .. => 2 * t.toNat | .pass .. => t.toNat | _ => 0
variable {b : F.Q → Bool} {t : Bool}
theorem calls_op (x : Op F) {n} (h : (mark (Γ := Γ) b t (.inl x)).toNat ≤ n) : (op x : Code F Γ _).Calls (mark b t) n := ⟨h, fun _ => trivial⟩
theorem calls_prim (x : Prim Γ) {n} (h : (mark (F := F) b t (.inr x)).toNat ≤ n) : (prim x : Code F Γ _).Calls (mark b t) n :=
  ⟨h, fun _ => trivial⟩
theorem calls_tested (i e d x tags) : (tested i e d x tags : Code F Γ _).Calls (mark b t) 0 := by
  unfold tested
  exact Prog.Calls.map (calls_mapM (fun j => by exact calls_prim _ le_rfl) _)
theorem calls_hear (i d r sum tags e) : (hear i d r sum tags e : Code F Γ _).Calls (mark b t) 0 := by
  cases e with
  | none => trivial
  | some e =>
    refine (calls_tested i e d _ _).bind_le (b := 0) (fun ok => .ite (.ite ?_ ?_) trivial) le_rfl
    · refine (calls_prim _ le_rfl).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((calls_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((calls_prim _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem calls_emit (i) (d : Digest G) (m : Said G) : (emit i d m : Code F Γ _).Calls (mark b t) t.toNat := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  have last {k : List Moulin.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (mark b t) 0) : Prog.Calls (mark b t)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (calls_mapM (fun j => by exact calls_prim _ le_rfl) _) hk le_rfl
  refine .ite ((calls_prim _ (n := t.toNat) le_rfl).map.bind_le (b := 0) (fun x => ?_) le_rfl) (Prog.Calls.mono ?_ (Nat.zero_le _))
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
set_option maxRecDepth 4000 in
theorem calls_wire (L W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (mark b t) (weight b t x) := by
  cases x with
  | base x => exact (calls_op _ le_rfl).map
  | G x => exact (calls_prim _ le_rfl).map
  | key n i j k => exact (calls_prim _ le_rfl).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ le_rfl) (b := 0) (fun l => ?_) le_rfl
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((calls_op _ le_rfl).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (calls_op _ le_rfl) (b := 0) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (calls_prim _ le_rfl).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := 2 * t.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((calls_hear ..).bind_le (b := 2 * t.toNat) (fun y => ?_) (Nat.zero_add _).le) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ (n := t.toNat) le_rfl).bind_le (b := t.toNat) (fun m => ?_) (two_mul _).ge
    cases m with
    | none => trivial
    | some m => exact (calls_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (a := 0) (calls_op _ le_rfl) (b := t.toNat) (fun l => ?_) (Nat.zero_add _).le
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((calls_tested ..).bind_le (b := t.toNat) (fun _ => .ite (calls_op _ le_rfl).map trivial) (Nat.zero_add _).le) trivial
/-- The same marks on the moves of the network. -/
def netMark (b : F.Q → Bool) (t : Bool) : Moulin.Engine.Move F → Bool
  | .base x => b x | .reply .. | .coin .. | .pass .. => t | _ => false
theorem calls_move (x : Moulin.Engine.Move F) {n} (h : (netMark b t x).toNat ≤ n) : (move x).Calls (netMark b t) n := ⟨h, fun _ => trivial⟩
set_option maxRecDepth 4000 in
theorem calls_compiling (L : Limits) (S) (x : Op F ⊕ Prim Γ) (z) : (compiling L S x z).Calls (netMark b t) (1 * (mark b t x).toNat) := by
  rw [one_mul]
  rcases x with x | x <;> refine Prog.Calls.map ?_
  · cases x with
    | base x => exact (calls_move _ le_rfl).map
    | look => exact (calls_move _ le_rfl).map
    | pass c v => exact (calls_move _ le_rfl).map
    | start j t W => exact (calls_move .look le_rfl).bind_le (b := 0) (fun _ => (calls_move _ le_rfl).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl
    | step c r held v y =>
      refine (calls_move _ (n := t.toNat) le_rfl).bind_le (b := 0) (fun m => (calls_move .look le_rfl).bind_le (b := 0) (fun l => ?_) le_rfl) le_rfl
      beta_reduce
      generalize l[c]? = y
      rcases y with _ | ⟨i, d, e⟩ <;> trivial
  · cases x with
    | tag => exact .ite trivial (Prog.Calls.sample _ _).map
    | test => trivial
    | encrypt => exact .ite trivial (Prog.Calls.sample _ _).map
    | receive => trivial
    | key => trivial
    | toss x =>
      refine Prog.Calls.map ?_
      cases x with
      | reveal s i d =>
        obtain ⟨s, e⟩ := s
        rw [tossing]
        split
        · exact (calls_move _ (n := t.toNat) le_rfl).bind_le (b := 0) (fun _ => (calls_move .look le_rfl).bind_le (b := 0)
            (fun _ _ _ _ => trivial) le_rfl) le_rfl
        · exact Prog.Calls.sample _ _
      | _ => exact Prog.Calls.sample _ _
theorem serve_weight {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {k n : ℕ}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat))
    {p : Prog Q R β} (hp : Law.Calls c p n) (s : σ) : Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by rw [← mul_add, Nat.add_sub_cancel' hp.1])
end MoulinUnaided.EngineWire.Join
