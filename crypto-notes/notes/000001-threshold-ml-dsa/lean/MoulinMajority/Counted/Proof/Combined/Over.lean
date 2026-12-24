import MoulinMajority.Counted.Proof.Combined.Plan
import MoulinMajority.Counted.Proof.Coordinator.TopOver
import MoulinMajority.Counted.Proof.Forgery.Close
open Cost Cost.Circuit MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Combined.Close
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.Counted.Cheaters (callMark)
open MoulinMajority.Counted.Forgery (flat flat_call)
open MoulinMajority.Counted.Forgery.Close (keep seen run_keep)
open Cost.Circuit (toState)
open scoped ENNReal
variable {G : Setup} {α I' Q' α' Z : Type} {R' : Q' → Type} {V : Z → Type} {E : Library} {δ : ℝ≥0∞}

theorem fits_call {β φ} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} :
    Fits' E (ontoPort E (callPort (G := G) β φ) 64 e n) (callPort β φ) Forgery.Call.isOra callMark 64 where
  below x u hc := by
    refine ⟨code x, hc.1, hc, le_rfl, fun _ _ => id, ?_⟩
    have key (t : ℕ) (p : Val) (h : t < 16) : ∃ j ≤ 64, run E callMark (pair (num t) p) = pure (code (decide (8 < t ∧ t < 14)), j) := by
      change ∃ j ≤ 64, Prog.bind (if num ((t - 8) * (14 - t)) = num 0 then _ else _) _ = _
      have a : t.size ≤ 4 := Nat.size_le.2 h
      have c : (t - 8).size ≤ 3 := Nat.size_le.2 (by omega)
      have d : (14 - t).size ≤ 4 := Nat.size_le.2 (by omega)
      have b : ((t - 8).size + 1) * ((14 - t).size + 1) ≤ 4 * 5 := Nat.mul_le_mul (by omega) (by omega)
      by_cases l : 8 < t ∧ t < 14
      · rw [if_neg (by simp; omega), decide_eq_true l]
        exact ⟨_, by simp only [show Nat.size 8 = 4 by decide, show Nat.size 14 = 4 by decide, Val.nat, Val.snd, Val.fst, Nat.size_one]; omega, rfl⟩
      · rw [if_pos (by simp; omega), decide_eq_false l]
        exact ⟨_, by simp only [show Nat.size 8 = 4 by decide, show Nat.size 14 = 4 by decide, Val.nat, Val.snd, Val.fst, Nat.size_zero]; omega, rfl⟩
    cases x <;> exact key _ _ (by simp)
  own z u hc := ⟨_, hc⟩

variable [Data Q'] [∀ x, Data (R' x)]
  {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {pre : I' → I'}
  {ans : L.σ → (z : Forgery.Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) z.Reply} {e : L.Z → ℕ × Val} {n : (z : L.Z) → Val → L.V z}
  {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → _root_.Cost.Rep L.σ} {rα : _root_.Cost.Rep α} {rI rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'} {β b f start out m m' A B C' : ℕ}
  {c : ℕ → ℕ} {M : Reduction} {p v a : Code} {y : Prices} {view : Val → Val} {φ : Shape} {below : Bool}
theorem lower (C : Upper E δ β M L J S rα rI' rα' f start out 0) (hJ : Lands J (Port.low E R' (2 ^ 14) e n))
    (hp : ∀ i w, rI i w → Ev E w (pre i) rI' p m) (hv : ∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → Answers E y c b e n (ans s) a below φ (view t))
    (hτ : ∀ x : Forgery.Call G, x.isOra → Forgery.steps y c x.kind (code x).size + 6 ≤ A + B * (code x).size +
      C' * ((code x).size / 1088 + if 2 < x.kind then 2 ^ 17 else 0)) :
    Cert' E δ (wrapped M p v a) Forgery.Call.isOra (Forgery.flat L pre ans) (callPort β ⟨f + m' + 13, C', B, A⟩) (Port.low E R' (2 ^ 14) e n)
      (seen view S) hostKeys rα rI rα' (start + m + m' + 8) (fun _ => out + 6) fun _ => 0 where
  first i w hw := by
    obtain ⟨u, j, h1, h2, h3⟩ := (hp i w hw).out
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E p w) _) _)
    rw [h1, ← Sim.bind_ret ((Forgery.flat L pre ans).first i)]
    refine ((Sim.lands hJ (C.first (pre i) u h2)).right' _).bind ?_
    rintro u _ g ⟨z, ⟨g', l, h4, k, h5, h6⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv k _ _ h5
    change Sim _ _ _ _ (Prog.bind (run E (Close.keep v) z.1) _)
    rw [run_keep h8]
    exact .ret ⟨h4, k, ⟨_, h5, rfl⟩, by dsimp only; omega⟩
  ans z w s _ k hz hc := by
    rintro ⟨t, hS, rfl⟩
    cases Sum.inl.inj hc.1
    rw [flat_call L pre ans z hz]
    have := hτ z hz
    refine (congrArg (Sim 0 _ _ _) (run_toView' E a _ t _)).mpr ((((ha k s t hS).1 z hz).right' _).left _ ?_)
    rintro r _ g ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa only [callPort, hz, if_true] using h1, rfl, by simp only [callPort, hz, if_true]; omega⟩
  host z w s _ k hz hc := by
    rintro ⟨t, hS, rfl⟩
    cases Sum.inl.inj hc.1
    have go (u : ByteMove G) (hu : ¬ u.isOra) (l : (code u).size ≤ β) {r : _root_.Cost.Rep u.Reply} (hr : r = (realPort β ⟨f, 0, 0, 0⟩).reply u) :
        Sim δ (Port.low E R' (2 ^ 14) e n) (fun o (w : Val × ℕ) g => r o.1 w.1.fst ∧ ∃ k', seen view S k' o.2 w.1.snd ∧
          w.2 + g + k' ≤ f + m' + 13 + k) (L.host u s)
          (run E (.comp (Close.keep v) (.comp M.host toState)) (pair (code u) (pair t (view t)))) := by
      subst hr
      change Sim _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _)
      rw [run_state, ← Sim.bind_ret (L.host u s)]
      refine ((Sim.lands hJ (C.host u (code u) s t k hu ⟨rfl, hu, l⟩ hS)).right' _).bind ?_
      rintro o _ g ⟨r, ⟨g', l, h1, k', h2, h3⟩, rfl⟩
      obtain ⟨i', h7, h8⟩ := hv k' _ _ h2
      change Sim _ _ _ _ (Prog.bind (run E (Close.keep v) r.1) _)
      rw [run_keep h8]
      change _ ≤ f + k at h3
      exact .ret ⟨h1, k', ⟨_, h2, rfl⟩, by dsimp only; omega⟩
    have hg := hc.2 hz
    cases z with
    | committee ρ d => exact go (.committee ρ d) Bool.false_ne_true hg rfl
    | outside h ct u i j v w => exact go (.outside h ct u i j v w) Bool.false_ne_true hg rfl
    | start j d => exact go (.start j d) Bool.false_ne_true hg rfl
    | reply c u v => exact go (.reply c u v) Bool.false_ne_true hg rfl
    | abort c => exact go (.abort c) Bool.false_ne_true hg rfl
    | sign c d => exact go (.sign c d) Bool.false_ne_true hg rfl
    | hedge u j => exact go (.hedge u j) Bool.false_ne_true hg rfl
    | refused c o => exact go (.refused c o) Bool.false_ne_true hg rfl
    | _ => exact absurd rfl hz
  last u w s _ k hu := by
    rintro ⟨t, hS, rfl⟩
    refine (congrArg (Sim δ _ _ _) (run_state E M.last _ t _)).mpr ((Sim.lands hJ (C.last u w s t k hu hS)).right _ ?_)
    rintro r z g ⟨g', l, h1, h2⟩
    exact ⟨h1, by dsimp only at h2 ⊢; omega⟩

theorem lay_wrap {Λ : Lent} {a' g : ℕ} {p q u : Shape} {v : Val} {n : Need → ℕ}
    (h : ∃ x ∈ lay Λ a' g a (.node (.node p q) u), ∀ d, x.pre + (x.back d).1 ≤ n d) :
    ∃ x ∈ lay Λ a' g (Cheaters.wrap a) (.node (.node (.known (num 0)) (.node p q)) (.node (.known v) u)),
      ∀ d, x.pre + (x.back d).1 ≤ n d + 8 := by
  obtain ⟨x, hx, hn⟩ := h
  have hx : lay Λ a' g a (.node (.node p q) u) = some x := hx
  have e : ∃ z : Laid, lay Λ a' g (.pair (.comp .snd .fst) (.comp .snd .snd))
      (.node (.node (.known (num 0)) (.node p q)) (.node (.known v) u)) = some z ∧ z.out = .node (.node p q) u ∧ z.pre = 7 ∧
      ∀ d, (z.back d).1 = 0 := by
    refine ⟨_, rfl, rfl, rfl, fun d => ?_⟩
    dsimp only [Shape.part, Shape.left, Shape.right, Shape.both]
    repeat' split
    all_goals rfl
  obtain ⟨z, e1, e2, e3, e4⟩ := e
  refine ⟨⟨x.out, z.pre + x.pre + 1, fun d => match x.out.value, d with
    | some _, _ | _, .none => (0, .none) | _, _ => ((x.back d).1 + (z.back (x.back d).2).1, (z.back (x.back d).2).2)⟩, ?_, fun d => ?_⟩
  · change lay Λ a' g (.comp a _) _ = some _
    rw [lay, e1]; simp only [Option.bind_eq_bind, Option.bind_some, e2, hx]; rfl
  · have := hn d
    dsimp only
    split <;> simp only [e4] <;> omega
end MoulinMajority.Counted.Combined.Close
