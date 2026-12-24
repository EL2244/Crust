import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SanityTerms
import Potluck.Quantum.SanityTree
import Potluck.Tight.SignMain
/-! A forger that gives up leaves the reductions without advantage, however many signatures it asks for. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx Sign
variable {S S' : Sig} {m d : Nat} {α β σ : Type} {C : Ctx}

theorem always_mono {P Q : α → Prop} {p : QProg S m d α} (h : p.Always P) (e : ∀ a, P a → Q a) : p.Always Q := by
  induction p with
  | pure a => exact e _ h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h

theorem always_then {P : α → Prop} {Q : β → Prop} {p : QProg S m d α} {f : α → QProg S m d β} (h : p.Always P)
    (e : ∀ a, P a → (f a).Always Q) : (p.bind f).Always Q := Lift.always_bind (always_mono h e)

theorem always_under {P : α → Prop} {p : QProg S m d α} (h : p.Always P) (g : Prog.Handler S S' σ) (ov s) :
    (p.simulate g ov s).Always (P ·.1) := by
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) _
  | query q k ih => exact Lift.always_after fun r => ih _ (h _) _
  | gate U _ k ih => exact ih h _
  | measure b k ih => exact fun i => ih i (h i) _
  | qquery x put _ k ih => exact ih h _

theorem always_fst {P : α → Prop} {p : QProg S m d α} (h : p.Always P) (g : Prog.Handler S S' σ) (ov s) :
    ((p.simulate g ov s).bind (.pure ·.1)).Always P := always_then (always_under h g ov s) fun _ e => e

theorem watch_always {P} {pk} {p : QProg C.PreSig C.P.M d (Bits × Bits)} (h : p.Always P) (d0 : 0 < d)
    (c : p.AtMost (PreQ.isRO .H3) (fun _ => true) 0) (len) : (watch C pk p len).Always P := by
  induction p generalizing len with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) (c i) _
  | gate U _ k ih => exact ih h c _
  | measure b k ih => exact fun i => ih i (h i) (c i) _
  | qquery x put _ k ih =>
    have : (List.finRange d).any (fun _ => true) = true := List.any_eq_true.2 ⟨⟨0, d0⟩, List.mem_finRange _, rfl⟩
    simp [QProg.AtMost, this] at c
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 c
    have n : ¬ PreQ.isRO .H3 q = true := fun e => absurd (a e) (by decide)
    have z : keyOfCall C pk q = none := by
      cases q with
      | ro x => simp only [PreQ.isRO, decide_eq_true_eq] at n; simp [keyOfCall, hasKey, n]
      | _ => rfl
    rw [watch, z]
    exact fun r => ih r (h r) (by simpa only [ite_eq_right n] using b r) _

theorem always_inv {P : α → Prop} {I : σ → Prop} {p : QProg S m d α} (h : p.Always P) {g : Prog.Handler S S' σ} (ov)
    (hI : ∀ q s, I s → All (I ·.2) (g q s)) {s} (hs : I s) : (p.simulate g ov s).Always fun r => P r.1 ∧ I r.2 := by
  induction p generalizing s with
  | pure a => exact ⟨h, hs⟩
  | unif n k ih => exact fun i => ih i (h i) hs
  | query q k ih => exact always_then (Lift.always_ofProg (hI q s hs)) fun r e => ih _ (h _) e
  | gate U _ k ih => exact ih h hs
  | measure b k ih => exact fun i => ih i (h i) hs
  | qquery x put _ k ih => exact ih h hs

theorem all_lift {P : α → Prop} {p : Prog S α} (h : All P p) (g : (q : S.Q) → Prog S' (S.R q)) : All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact all_bind.2 (all_of_forall (fun r => ih r (h r)) _)

theorem wins_idle (strong pk) {r : (Bits × Bits) × Live C} (h : C.grindOk (Signature.read C.P r.1.2).ch3 = false) :
    All (· = false) (wins C strong pk r) := by
  refine All.bind (P := (· = false)) (all_lift ?_ _) fun a e => by simp [e]
  unfold Ctx.verifyBits' Signature.parse
  split
  · rfl
  · next σ e =>
    split at e <;> cases e
    simp only [Ctx.verify', bind_eq, pure_eq, h, Bool.not_false, ite_true]
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _)) _)

theorem play_idle {B : C.QPreForger} (h : Idle B) (strong pk ss) : (Quantum.play C strong B pk ss).Always (· = false) :=
  always_then (always_under (h pk) _ _ _) fun _ e => Lift.always_ofProg (wins_idle strong pk e)

/-- Simulated signatures pass the check of the grinding bits. -/
def Ground (s : Live C) : Prop := ∀ e ∈ s.signed, ∀ σ, e.2 = some σ → C.grindOk σ.ch3 = true

theorem oracles_ground (pk) (ts : List (Single.Token C × C.QRec)) (x) (s : Live C) (h : Ground s) :
    All (fun r => Ground r.2) (Quantum.oracles C pk (ts.map (fixed C ·.1)) x s) := by
  cases x with
  | ro x => exact all_bind.2 (all_of_forall (fun _ => h) _)
  | sign _ _ => exact h
  | pre => exact h
  | fin j msg =>
    rcases fin_cases pk (ts.map (fixed C ·.1)) j msg s with e | ⟨x, hx, -, e⟩ <;> rw [e]
    · exact h
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    refine all_bind.2 (all_of_forall (fun mu e he σ hσ => ?_) _)
    rcases List.mem_cons.1 he with rfl | he
    · simp only [Single.sigOf] at hσ
      split at hσ <;> cases hσ
      next a => exact (Bool.and_eq_true_iff.1 a).1
    · exact h e he σ hσ

theorem spr_idle (hP : ParamsOK C.P) {B : C.QPreForger} (h : Idle B) (n) : C.advQSPR (Quantum.sprAdv C B n) = 0 := by
  have : (Quantum.sprAdv C B n).Always (·.2.1 = (0, 0)) := Lift.always_after fun _ => Lift.always_after fun _ =>
    Lift.always_after fun ts => always_lift (S := C.O) (always_then (always_inv (h _) _ (oracles_ground _ ts.toList) (s := {}) nofun)
      fun r e => by
        simp only [bind_eq, pure_eq, QProg.ofProg_bind]
        refine Lift.always_after fun x => ?_
        rw [List.findSome?_eq_none_iff.2 fun y hy => ?_]
        · rfl
        · cases hσ : y.2 with
          | none => rfl
          | some σ =>
            refine ite_eq_right fun q => ?_
            have := e.2 y hy σ hσ
            rw [show σ.ch3 = (Signature.read C.P r.1.2).ch3 from (congrArg Signature.ch3 q :), e.1] at this
            cases this) _
  refine always_zero (always_then (always_under this _ _ _) fun ⟨⟨t, j, k⟩, _⟩ e => ?_)
  cases e
  simp only [bind_eq, pure_eq, QProg.ofProg_bind]
  exact Lift.always_after fun _ => by simp [QProg.Always, Ctx.secondPreimage, hidden_zero hP]

theorem zero_of {x y η : Rat} (h : x = 0) (e : 0 ≤ η) (y0 : 0 ≤ y) : max 0 (x - (1 + η) * y) = 0 := by
  have := Rat.mul_nonneg e y0; grind

theorem harmless (hP : ParamsOK C.P) {strong} {B : C.QPreForger} (h : Idle B) (n) : Harmless C strong B n := by
  have t : (treeAdv C strong B n).Always (· = false) :=
    Lift.always_after fun kp => Lift.always_after fun ts => always_lift (S := C.O) (play_idle h _ _ _) _
  have p : ∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong B n) l) J) = 0 := fun l J =>
    zero_of (always_zero (Lift.always_after fun k => always_lift (always_fst (always_lift t _) _ _ _) _)) Rat.le_refl (probQROM_nonneg _)
  have k : C.advQPrg (1 / 2 ^ 10) (pkAdv C strong B n) = 0 :=
    zero_of (always_zero (Lift.always_after fun kp _ => Lift.always_after fun _ => Lift.always_after fun _ =>
      Lift.always_after fun _ => always_fst (play_idle h _ _ _) _ _ _)) (by decide +kernel) (probQROM_nonneg _)
  have i : C.advQInj (injAdv C strong B n) = 0 := by
    have : (injAdv C strong B n).Always (·.2.2 = []) := always_lift (Lift.always_after fun _ => Lift.always_after fun _ =>
      Lift.always_after fun _ => always_lift (S := C.O) (always_then (always_under (h _) _ _ _) fun r e => by
        simp only [bind_eq, pure_eq, QProg.ofProg_bind]
        exact always_then (Lift.always_ofProg (wins_idle _ _ e)) fun w hw => Lift.always_after fun _ => by cases hw; rfl) _) _
    refine always_zero (always_then this fun ⟨a, b, l⟩ e => ?_)
    cases e
    simp only [bind_eq, pure_eq, QProg.ofProg_bind]
    exact Lift.always_after fun _ => by simp [QProg.Always]
  refine ⟨by simp [keyTerms, k, i, spr_idle hP h, Rat.add_zero], fun E hE => ?_, p⟩
  simp only [treeTerms, p, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact zero_of (always_zero (always_lift t _)) (by decide +kernel) (probQROM_nonneg _)
  · simp [Final.sumTo_eq, lsum_zero]

theorem idle_without {A : C.QPreForger} (h : Idle A) (qp) : Idle (withoutSign C qp A) :=
  fun pk => Lift.always_after fun _ => always_fst (h pk) _ _ _
theorem idle_remembered {A : C.QPreForger} (h : Idle A) : Idle (remembered C A) := fun pk => always_fst (h pk) _ _ _
theorem idle_randomised {A : C.QPreForger} (h : Idle A) : Idle (randomised C A) := fun pk => always_lift (h pk) _

theorem idleReductions : IdleReductions := fun s T b hT _ A _ n h =>
  have hP := (faest_OK s T b hT).params
  ⟨harmless hP (idle_without (idle_remembered (idle_randomised h)) _) n, fun d0 c => harmless hP (idle_without (A := watched _ (remembered _ A))
    (fun pk => watch_always (idle_remembered h pk) d0 (remembered_count pk (c pk)) _) _) n⟩

theorem asks_none {P : C.PreQ → Bool} {P'} (h : ∀ m ρ, P (.sign m ρ) = false) (n q) : (asks C n).AtMost P P' q := by
  induction n with
  | zero => trivial
  | succ n ih => exact QProg.atMost_query.2 ⟨by simp [h], fun _ => by simpa [h] using ih⟩

theorem asks_count (n j) : (asks C n).AtMost PreQ.isSign (fun _ => false) j ↔ n ≤ j := by
  induction n generalizing j with
  | zero => simp [asks, QProg.AtMost]
  | succ n ih =>
    rw [asks, QProg.atMost_query]
    simp only [PreQ.isSign, ite_true, ih, true_implies]
    exact ⟨fun h => by have := h.2 none; omega, fun h => ⟨by omega, fun _ => by omega⟩⟩

theorem asks_once (msg : Bits) (n) : (asks C n).AtMost (isSignOf C msg) (fun _ => false) (if msg.length < n then 1 else 0) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine QProg.atMost_query.2 ⟨fun e => ?_, fun _ => ?_⟩
    · have : msg.length = n := by simp only [isSignOf, beq_iff_eq] at e; simp [← e]
      simp [this]
    · split
      · next e =>
        have : msg.length = n := by simp only [isSignOf, beq_iff_eq] at e; simp [← e]
        simpa [this] using ih
      · exact ih.mono (by split <;> split <;> omega)

theorem asks_idle (h : C.grindOk (-1) = false) (n) :
    (asks C n).Always (fun r => C.grindOk (Signature.read C.P r.2).ch3 = false) ∧ (asks C n).Unitary := by
  induction n with
  | zero => exact ⟨by simp only [asks, QProg.Always, Signature.read_toBits, h], trivial⟩
  | succ n ih => exact ⟨fun _ => ih.1, fun _ => ih.2⟩

theorem signWitness : SignWitness := fun s T b hT hW strong n hn q N => by
  have g : (faest s T b).grindOk (-1) = false := by
    show ((-1 : BitVec s.params.lam).extractLsb' s.params.nD s.params.w == 0) = false
    clear hT hW T; cases s <;> decide
  have hA : (faest s T b).QPreBounded (busy _ n) q n 0 := fun _ =>
    ⟨fun _ => asks_none (fun _ _ => rfl) _ _, (asks_count _ _).2 (Nat.le_refl _), asks_none (fun _ _ => rfl) _ _⟩
  have r := Tight.signResources s T b strong hT hW _ q n 0 hA (by omega)
  have c := (hides_zero s T b strong hT hW (A := guess _) (q := 0) (fun _ => ⟨fun _ => trivial, trivial, trivial⟩) 0).2.1
  obtain ⟨h1, h2⟩ := idleReductions s T b hT strong (busy _ n) 0 n fun _ => (asks_idle g n).1
  have h2 := h2 Nat.one_pos fun _ => asks_none (fun _ _ => rfl) _ _
  have z : ∀ {x : Rat} {p}, x = 0 → x ≤ generic (faest s T b) N p := fun e => e ▸ generic_nonneg ..
  refine ⟨hA, fun _ => asks_none (fun _ _ => rfl) _ _, fun _ msg => (asks_once msg n).mono (by split <;> omega),
    fun _ => (asks_idle g n).2, fun n0 => ⟨fun h => ?_, fun h => ?_⟩, fun K => ⟨⟨c, fun f l _ B hB => ?_⟩, c, fun f l _ B hB => ?_⟩,
    fun hl => ⟨⟨⟨z h1.1, hl⟩, z (h1.2.1 _ (.head _))⟩, ⟨⟨z h1.1, hl⟩, fun _ _ => z (h1.2.2 _ _)⟩,
      ⟨⟨z h2.1, hl⟩, z (h2.2.1 _ (.head _))⟩, ⟨z h2.1, hl⟩, fun _ _ => z (h2.2.2 _ _)⟩⟩
  · have := (asks_count _ _).1 (h ⟨0, 0⟩).2.1; omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact absurd ((QProg.atMost_query.1 (h ⟨0, 0⟩ (List.replicate j false))).1 (by simp [isSignOf])) (by decide)
  · rw [tree_zero (r _ (.head _) f l B hB).1 Rat.le_refl]; exact Rat.le_refl
  · rw [tree_zero (r _ (.tail _ (.head _)) f l B hB).1 Rat.le_refl]; exact Rat.le_refl

end Faest.Quantum.Sanity
