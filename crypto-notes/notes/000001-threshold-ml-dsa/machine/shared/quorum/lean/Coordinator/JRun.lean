import Coordinator.JDef
import Coordinator.Iface
import Moulin.JSim
/-! Results under a fixed oracle, entries of the coordinator, and budgets of moves. -/
namespace Threshold.Moulin.Out
open Skel Skel.Prog Skel.Dist E2E E2E.RO Spec Classical Orc Lang
variable {X A α β τ : Type} {O : X → A} {p : α → Prop} {T : Prog X A α}

theorem Always.mono {q : α → Prop} (h : Always O p T) (k : ∀ a, p a → q a) : Always O q T := by
  induction T with
  | ret a => exact k a h
  | ask x f ih => exact ih _ h
  | coin d f ih => exact fun b => ih b (h b)
theorem Always.triv : Always O (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask x f ih => exact ih _
  | coin d f ih => exact ih
theorem Always.and {q : α → Prop} (h : Always O p T) (k : Always O q T) : Always O (fun a => p a ∧ q a) T := by
  induction T with
  | ret a => exact ⟨h, k⟩
  | ask x f ih => exact ih _ h k
  | coin d f ih => exact fun b => ih b (h b) (k b)
theorem Always.bind {q : β → Prop} {f : α → Prog X A β} (h : Always O (fun a => Always O q (f a)) T) : Always O q (T.bind f) := by
  induction T with
  | ret a => exact h
  | ask x f ih => exact ih _ h
  | coin d f ih => exact fun b => ih b (h b)
theorem Always.map {q : β → Prop} {f : α → β} (h : Always O (fun a => q (f a)) T) : Always O q (T.map f) := Always.bind h
theorem Always.of_gives {a : α} (g : Gives O T a) (h : p a) : Always O p T := by
  induction T with
  | ret b => cases g; exact h
  | ask x f ih => exact ih _ g
  | coin d f ih => exact g.elim
theorem Always.via {C B σ : Type} {st : σ → C → Prog X A (B × σ)} {I : σ → Prop} (h : ∀ s c, I s → Always O (fun r => I r.2) (st s c))
    (P : Prog C B α) : ∀ s, I s → Always O (fun r => I r.2) (P.via st s) := by
  induction P with
  | ret a => exact fun _ i => i
  | ask c k ih => exact fun s i => Always.bind ((h s c i).mono fun r j => ih r.1 r.2 j)
  | coin d k ih => exact fun s i b => ih b s i
theorem Always.E_le {g : α → Rat} {c : Rat} (h : Always O (fun a => g a ≤ c) T) (h0 : 0 ≤ c) : (Orc.under O T).E g ≤ c := by
  induction T with
  | ret a => rw [under_ret]; exact h
  | ask x f ih => rw [under_ask]; exact ih _ h
  | coin d f ih => rw [under_coin]; exact E_le_const _ h0 fun b _ => ih b (h b)
theorem Always.onto {X' A' : Type} {O' : X' → A'} {f : X → Prog X' A' A} (hf : ∀ x, Gives O' (f x) (O x)) (h : Always O p T) :
    Always O' p (onto f T) := by
  induction T with
  | ret a => exact h
  | ask x k ih => exact Always.bind (Always.of_gives (hf x) (ih _ h))
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_bind {a : α} (g : Gives O T a) (f : α → Prog X A β) : asks O (T.bind f) = asks O T ++ asks O (f a) := by
  induction T with
  | ret b => cases g; rfl
  | ask x k ih => exact congrArg (x :: ·) (ih _ g)
  | coin d f ih => exact g.elim
/-- The points l are asked; the rest reads their answers. -/
noncomputable def thenG (l : List Pt) (k : (Pt → Big) → PP Unit) (Ω₀ : Pt → Big := fun _ => (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)) : PP Unit :=
  match l with
  | [] => k Ω₀
  | x :: l => .ask x fun b => thenG l k (E2E.upd Ω₀ x b)
theorem asks_then (Ω : Pt → Big) (l : List Pt) (k) (Ω₀) : ∃ Ω', (∀ x, x ∈ l ∨ Ω₀ x = Ω x → Ω' x = Ω x) ∧
    asks Ω (thenG l k Ω₀) = l ++ asks Ω (k Ω') := by
  induction l generalizing Ω₀ with
  | nil => exact ⟨Ω₀, fun x h => h.resolve_left nofun, rfl⟩
  | cons y l ih =>
    obtain ⟨Ω', a, b⟩ := ih (E2E.upd Ω₀ y (Ω y))
    refine ⟨Ω', fun x h => a x ?_, congrArg (y :: ·) b⟩
    by_cases e : x = y
    · exact .inr (by simp [E2E.upd, e])
    · exact h.imp (fun m => (List.mem_cons.1 m).resolve_left e) fun z => by simp [E2E.upd, e, z]
theorem budget_then {n : Nat} (l : List Pt) {k} (h : ∀ Ω, (k Ω).Budget (fun _ => 1) n) (Ω₀) : (thenG l k Ω₀).Budget (fun _ => 1) (l.length + n) := by
  induction l generalizing Ω₀ with
  | nil => exact (h _).mono (by simp)
  | cons y l ih => exact ⟨by simp only [List.length_cons]; omega, fun b => (ih _).mono (by simp only [List.length_cons]; omega)⟩
theorem Clash.mono {Ω : Pt → Big} {l l' : List Pt} (h : Clash Ω l) (s : l ⊆ l') : Clash Ω l' :=
  let ⟨x, a, b⟩ := h; ⟨x, s a, b.imp_right fun ⟨y, c, d⟩ => ⟨y, s c, d⟩⟩

/-- The events of a call without fault and with one reply. -/
theorem events_of {O : Oracle} {q : Lang.Proc} {ins : List Bytes} {r r' : Bytes} (h1 : Ev.fault ∉ marks O q ins) (h2 : orderly (marks O q ins))
    (h3 : replies (marks O q ins) = [(r, r')]) : heard (trace O q ins) = r ∧ stored (trace O q ins) = stored (marks O q ins) ∧
      ¬ wrong (trace O q ins) := by
  unfold marks at *
  rw [replies_noLeak] at h3
  refine ⟨by rw [heard, h3]; rfl, (stored_noLeak _).symm, fun c => c.elim (fun c => ?_) fun c => c (orderly_noLeak h2)⟩
  rw [any_fault (fault_noLeak h1)] at c
  cases c
theorem run_gives {O : Oracle} {s : Stage τ} {q : Lang.Proc} {a b c d r : Bytes} {Q : Store → Prop}
    (h : Did s.phaseCoord (marks O q [s.phaseCoord.1, s.phaseCoord.2, a, b, c, d]) r Q) : ∃ z, Q z ∧ Gives O (s.run q a b c d) (r, { s with phaseCoord := z }) := by
  obtain ⟨e1, e2, e3⟩ := events_of h.1 h.2.1 h.2.2.1
  have g := (events_gives O q [s.phaseCoord.1, s.phaseCoord.2, a, b, c, d]).map
    fun l => (heard l, ({ s with phaseCoord := (stored l).getD s.phaseCoord, flag := s.flag || decide (wrong l) } : Stage τ))
  rw [e1, e2, decide_eq_false e3, Bool.or_false] at g
  exact ⟨_, h.2.2.2, g⟩
theorem run_budget {q : Lang.Proc} {n : Nat} (h : ∃ m, m < n ∧ q.cost = some m) (s : Stage τ) (a b c d : Bytes) :
    (s.run q a b c d).Budget (fun _ => 1) n :=
  let ⟨_, u, v⟩ := h; budget_map ((events_budget _ _ v).mono (Nat.le_of_lt u)) _
theorem budget_foldlM {σ ι : Type} {f : σ → ι → Orc σ} {n : Nat} (h : ∀ s i, (f s i).Budget (fun _ => 1) n) :
    ∀ (l : List ι) s, (l.foldlM f s).Budget (fun _ => 1) (n * l.length)
  | [], _ => trivial
  | i :: l, s => ((h s i).bind fun s => budget_foldlM h l s).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem move_budget {R : Coordinator} (hR : ∀ q ∈ [R.take, R.next, R.call], ∃ n, n < 2 ^ 24 ∧ q.cost = some n)
    {serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} (hs : ∀ x k a, (serve x k a).Budget (fun _ => 1) (2 ^ 31)) {w : Nat} (hw : w ≤ 128)
    (hon : Nat → Prop) (s : Stage τ) (m : Move) : (move R serve w hon s m).Budget (fun _ => 1) (m.isXof + 2 ^ 32 * m.isCall) := by
  have t : ∀ (s : Stage τ) a b, ((s.run R.take a b).map (·.2)).Budget (fun _ => 1) (2 ^ 24) := fun s a b =>
    budget_map (run_budget (hR _ (by simp)) ..) _
  cases m with
  | xof x => exact ⟨Nat.le_add_right .., fun _ => trivial⟩
  | hand k a =>
    refine budget_map ?_ _
    dsimp only
    split
    · exact (t ..).mono (by simp only [Move.isCall, Move.isXof]; omega)
    · trivial
  | take k =>
    refine budget_map ?_ _
    dsimp only
    split
    · split
      · exact ((hs ..).bind fun _ => t ..).mono (by simp only [Move.isCall, Move.isXof]; omega)
      · trivial
    · trivial
  | skip k =>
    refine budget_map ?_ _
    dsimp only
    split
    · exact (t ..).mono (by simp only [Move.isCall, Move.isXof]; omega)
    · trivial
  | drop k => trivial
  | next h =>
    refine budget_map (((run_budget (hR _ (by simp)) ..).bind fun _ => budget_foldlM (n := 2 ^ 24)
      (fun _ _ => budget_map (run_budget (hR _ (by simp)) ..) _) _ _).mono ?_) _
    simp only [Move.isCall, Move.isXof, List.length_range]
    omega
theorem play_budget {R : Coordinator} (hR : ∀ q ∈ [R.take, R.next, R.call], ∃ n, n < 2 ^ 24 ∧ q.cost = some n)
    {serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} (hs : ∀ x k a, (serve x k a).Budget (fun _ => 1) (2 ^ 31)) {w : Nat} (hw : w ≤ 128)
    (hon : Nat → Prop) {B : Player τ} {q n : Nat} (h1 : B.Budget Move.isXof q) (h2 : B.Budget Move.isCall n) (s : Stage τ) :
    (B.via (move R serve w hon) s).Budget (fun _ => 1) (q + 2 ^ 32 * n) :=
  Budget.via (move_budget hR hs hw hon) (h1.add (h2.scale _)) _
end Threshold.Moulin.Out
