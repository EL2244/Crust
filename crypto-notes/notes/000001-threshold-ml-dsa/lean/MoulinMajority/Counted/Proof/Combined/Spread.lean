import MoulinMajority.Counted.Proof.Combined.Plan
import MoulinMajority.Counted.Proof.Coordinator.TopSpread
import MoulinMajority.Counted.Proof.Forgery.PackStub
open Cost MoulinMajority.Counted.Forgery
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
namespace MoulinMajority.Counted.Combined
namespace Close
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Cheaters (restOf spreadHost sim_then sim_zero sim_one tail_le wiredPort realFee)
open MoulinMajority.Counted.Forgery.Route (spreadCode)
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {β : ℕ} {φ : Fees}

abbrev spreadAns : Code := .comp (.ite .fst (.ite (.comp .fst .snd) (.comp (spreadCode 19 512) (.comp .ask (.pair (.num 12) restOf)))
  (.comp .ask (.pair (.num 11) restOf))) (.comp .ask (.pair (ap .add (.num 9) (.comp .fst .snd)) restOf))) (.comp .snd .fst)
def spreader : Reduction := ⟨.pair .id (.num 0), spreadAns, spreadHost, .fst⟩
abbrev Below (E : Library) (β : ℕ) (φ : Fees) := atop E (callPort (G := G) β φ)
theorem ask_sim {v w : Val} {c : Code} {j : ℕ} (z : Forgery.Call G) (e : run E c v = pure (w, j)) (hw : w = code z)
    (ok : ¬ z.isOra → w.size ≤ β) : Sim δ (Below (G := G) E β φ) (fun r (y : Val × ℕ) g => (callPort β φ).reply z r y.1 ∧
      y.2 + g ≤ j + w.size + (callPort β φ).fee z + 72) (call (Sum.inl z)) (run E (.comp .ask c) v) := by
  simp only [run, e]
  exact .ask (u := .inl w) ⟨congrArg _ hw, hw ▸ ok⟩ fun r u hr => .ret ⟨hr, by simp only [ontoPort]; omega⟩
theorem pass_ora {p t : Val} {a b tag : ℕ} (z : Forgery.Call G) (hz : z.isOra) (hk : ¬ 2 < z.kind) (hw : pair (num tag) p = code z)
    (l : p.size ≤ big β) (ht : a = 0 ∧ b ≤ 1 ∧ tag = 9 + b ∨ a = 1 ∧ b = 0 ∧ tag = 11) :
    Sim 0 (Below (G := G) E β φ) (fun r (y : Val × ℕ) g => (callPort β φ).reply z r y.1 ∧ y.2 + g ≤
      φ.ora + (φ.sec + 2) * (big β + 8) + φ.show * ((big β + 8) / 1088) + 200)
      (call (Sum.inl z)) (run E spreadAns (pair (pair (num 0) (pair (num a) (pair (num b) p))) t)) := by
  have s : (pair (num tag) p).size ≤ big β + 8 := by
    have : tag.size ≤ 4 := Nat.size_le.2 (by omega)
    simp only [Val.size]; omega
  have := Nat.mul_le_mul_left φ.sec s
  have := Nat.mul_le_mul_left φ.show (Nat.div_le_div_right (c := 1088) s)
  have f : (callPort (G := G) β φ).fee z = φ.ora + φ.sec * (pair (num tag) p).size + φ.show * ((pair (num tag) p).size / 1088) := by
    rw [hw]; simp only [callPort, hz, hk, if_true, if_false, Nat.add_zero]
  rcases ht with ⟨rfl, hb, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have e : run E (.pair (ap .add (.num 9) (.comp .fst .snd)) restOf) (pair (num 0) (pair (num b) p)) =
        pure (pair (num (9 + b)) p, 5 + 3 + 1 + (Nat.size 9 + b.size + 1) + 1 + 3 + 1) := rfl
    have : b.size ≤ 1 := Nat.size_le.2 (by omega)
    refine sim_then (j := 3) rfl (sim_zero (j := 1) rfl ((ask_sim (δ := 0) (β := β) (φ := φ) z e hw fun h => absurd hz h).mono ?_))
    rintro r y g ⟨h1, h2⟩
    exact ⟨h1, by simp only [show Nat.size 9 = 4 by decide, Nat.add_mul] at *; omega⟩
  · have e : run E (.pair (.num 11) restOf) (pair (num 1) (pair (num 0) p)) = pure (pair (num 11) p, 9) := rfl
    refine sim_then (j := 3) rfl (sim_one (j := 1) rfl (sim_zero (j := 3) rfl
      ((ask_sim (δ := 0) (β := β) (φ := φ) z e hw fun h => absurd hz h).mono ?_)))
    rintro r y g ⟨h1, h2⟩
    exact ⟨h1, by simp only [Nat.add_mul] at *; omega⟩
theorem pass_move {t : Val} {k : ℕ} (z : Forgery.Call G) (hz : ¬ z.isOra) (l : (code z).size ≤ β) (s : Unit) :
    Sim δ (Below (G := G) E β φ) (fun r (y : Val × ℕ) g => (callPort β φ).reply z r.1 y.1.fst ∧ ∃ k', any r.2 y.1.snd ∧
      y.2 + g + k' ≤ φ.move + 2 * β + 200 + k) ((·, s) <$> call (Sum.inl z)) (run E spreadHost (pair (pair (num 2) (code z)) t)) := by
  have e (p : Val) : run E (.comp .snd .fst) (pair (pair (num 2) p) t) = pure (p, 3) := rfl
  have f : (callPort (G := G) β φ).fee z = φ.move := if_neg hz
  refine ((ask_sim (δ := δ) (β := β) (φ := φ) z (e _) rfl fun _ => l).maps (·, s) _).mono ?_
  rintro _ _ g ⟨r, y, ⟨h1, h2⟩, rfl, rfl⟩
  exact ⟨h1, k, trivial, by simp only; omega⟩
theorem spread_any {x : ℕ} (hx : x.size < 2 ^ 29) : Ev E (num x) (bytesOf (2 ^ 25) x : Stream) stream (spreadCode 19 512) (2 ^ 35) :=
  ((Route.spread_ev (a := 2 ^ 29) (by decide) (by decide) hx).as fun _ p => And.intro (p.1.trans (by decide +kernel))
    fun j hj => (p.2 j hj).trans (Route.code_read hj fun _ _ => rfl).symm).le (by decide +kernel)
theorem pass_stream {w y : Bytes} (hs : (code (ByteMove.fn (G := G) (.g w y))).size ≤ 2 ^ 14) :
    Sim 0 (Below (G := G) E β φ) (fun r (u : Val × ℕ) g => stream r u.1 ∧ u.2 + g + 20 ≤ φ.ora + 2 ^ 15 * φ.sec + (31 + 2 ^ 17) * φ.show + 2 ^ 36)
      ((bytesOf (2 ^ 25) <$> call (R := Call.Reply) (Call.g (G := G) w y)).via fun x => call (Sum.inl x))
      (run E (.comp (spreadCode 19 512) (.comp .ask (.pair (.num 12) restOf))) (pair (num 1) (pair (num 1) (pair (code w) (code y))))) := by
  have a : (pair (num 12) (pair (code w) (code y))).size ≤ 2 ^ 15 := by
    change (pair (num 1) (pair (num 1) (pair (code w) (code y)))).size ≤ _ at hs
    simp only [Val.size, show Nat.size 12 = 4 by decide, Nat.size_one] at *; omega
  have e (p : Val) : run E (.pair (.num 12) restOf) (pair (num 1) (pair (num 1) p)) = pure (pair (num 12) p, 9) := rfl
  have := Nat.mul_le_mul_left φ.sec a
  have := Nat.mul_le_mul_left φ.show (show (pair (num 12) (pair (code w) (code y))).size / 1088 + 2 ^ 17 ≤ 31 + 2 ^ 17 by omega)
  have f : (callPort (G := G) β φ).fee (.g w y) = φ.ora + φ.sec * (pair (num 12) (pair (code w) (code y))).size +
    φ.show * ((pair (num 12) (pair (code w) (code y))).size / 1088 + 2 ^ 17) := rfl
  rw [run]
  refine (ask_sim (δ := 0) (β := β) (φ := φ) (.g w y) (e _) rfl fun h => absurd rfl h).bind (k := fun r => .ret (bytesOf (2 ^ 25) r)) ?_
  rintro r u g ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := sized_num.1 h1
  obtain ⟨s, m, h5, h6, h7⟩ := (spread_any (E := E) (x := r) h4).out
  change Sim _ _ _ _ (Prog.bind (run E _ u.1) _)
  change u.2 + g ≤ 9 + (pair (num 12) (pair (code w) (code y))).size + _ + 72 at h2
  rw [h3, h5]
  exact .ret ⟨h6, by dsimp only; rw [Nat.mul_comm (31 + 2 ^ 17)]; omega⟩
end Close
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Cheaters in
theorem spread_cert {G : Setup} : SpreadCert (G := G) 2000 := by
  refine ⟨Close.spreader, by decide +kernel, fun E δ β φ u α r => ⟨fun i w hw => .ret ⟨hw, 0, trivial, by simp⟩, ?_, ?_,
    fun a w s t k hw _ => .ret ⟨hw, by simp only; omega⟩⟩⟩
  · rintro x v s t k hx ⟨_, e, ⟨rfl, hs⟩, -⟩ -
    cases e
    rcases x with (y | y | _) | (y | ⟨w, y⟩ | _) | _ | _ | _ | _ | _ | _ | _ | _
    any_goals cases hx
    · exact (Close.pass_ora (.h y) rfl (by simp [Forgery.Call.kind]) rfl (tail_le hs) (.inl ⟨rfl, by omega, rfl⟩)).left (·, s) fun r _ _ h =>
        ⟨⟨h.1.1, h.1.1.symm ▸ (Small.out (α := Out) r).trans (by norm_num)⟩, rfl, h.2⟩
    · exact (Close.pass_ora (.a y) rfl (by simp [Forgery.Call.kind]) rfl (tail_le hs) (.inl ⟨rfl, by omega, rfl⟩)).left (·, s) fun r _ _ h =>
        ⟨⟨h.1.1, h.1.1.symm ▸ (Small.out (α := Mat) r).trans (by decide +kernel)⟩, rfl, h.2⟩
    · exact False.elim hs
    · exact (Close.pass_ora (.hash y) rfl (by simp [Forgery.Call.kind]) rfl (tail_le hs) (.inr ⟨rfl, rfl, rfl⟩)).left (·, s) fun r _ _ h =>
        ⟨⟨h.1.1, h.1.1.symm ▸ (Small.out (α := Fin 64 → Fin 256) r).trans (by norm_num)⟩, rfl, h.2⟩
    · refine sim_then (j := 3) rfl (sim_one (j := 1) rfl (sim_one (j := 3) rfl ((Close.pass_stream hs).left (·, s) ?_)))
      rintro a y g ⟨h1, h2⟩
      exact ⟨h1, rfl, by simp only [wiredPort, port, realFee]; omega⟩
    · exact False.elim hs
  · rintro x v s t k hx ⟨_, e, ⟨rfl, hs⟩, -⟩ -
    cases e
    rcases x with _ | _ | ⟨a, b⟩ | ⟨a, b, c, d, e, f, g⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    any_goals exact absurd rfl hx
    exacts [Close.pass_move (.committee a b) Bool.false_ne_true hs s, Close.pass_move (.outside a b c d e f g) Bool.false_ne_true hs s,
      Close.pass_move (.start a b) Bool.false_ne_true hs s, Close.pass_move (.reply a b c) Bool.false_ne_true hs s,
      Close.pass_move (.abort a) Bool.false_ne_true hs s, Close.pass_move (.sign a b) Bool.false_ne_true hs s,
      Close.pass_move (.hedge a b) Bool.false_ne_true hs s, Close.pass_move (.refused a b) Bool.false_ne_true hs s]
end MoulinMajority.Counted.Combined
