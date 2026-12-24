import Gyre.Engine.Statement.Quantum
import Gyre.Engine.Proof.LuckShort
import Gyre.Engine.Proof.LuckLog
import Common.Hops.Proof.PassOwn
/-! # A step of a process makes few calls of oracles -/
noncomputable section
namespace Gyre.Engine.Luck
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Q σ α β : Type} {R : Q → Type} (H : Bytes → Out) (E : Rho → Mat)

theorem calls_foldlM_le {o : Q → Bool} {k : ℕ} (f : β → α → Prog Q R β) (h : ∀ b a, (f b a).Calls o k) (l : List α) (b : β) :
    (l.foldlM f b).Calls o (l.length * k) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (h b a).bind_le (fun _ => ih _) (by simp [Nat.succ_mul, add_comm])
theorem calls_mapM_le {o : Q → Bool} {k : ℕ} (f : α → Prog Q R β) (h : ∀ a, (f a).Calls o k) (l : List α) :
    (l.mapM f).Calls o (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind_le (fun _ => ih.bind_le (fun _ => .pure _ 0) le_rfl) (by simp [Nat.succ_mul, add_comm])
theorem calls_up (c : Prog Q R α) : (c.via fun a => call (R := Two R (Ask.Reply (p := p))) (.inl a)).Calls Sum.isRight 0 :=
  Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (o' := Sum.isRight)
    (fun a => Prog.Calls.call_zero (x := Sum.inl a) rfl _) (.none c 0)
theorem step_asks (hook : Hook p Q R σ) (ω : Coins p) (n x sid mv s z) :
    (step gyre H E hook ω n x sid mv s z).Calls Sum.isRight (perMove p) := by
  have one : 1 ≤ p.N := x.party.pos
  have w : p.N ≤ perMove p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have short := short_node H E ω s sid x.party x.view
  unfold step
  dsimp only
  generalize node gyre H E ω s sid x.party x.view = c at short
  split
  · trivial
  · trivial
  · exact .ite trivial (Prog.Calls.bind_le (a := p.N * 1) (b := 0) (.each fun _ => .call_one _) (fun _ => trivial) (by simpa))
  · refine .ite trivial ?_
    split
    · rw [show c.1 = _ from ‹c.1 = Plan.sum _ _›] at short
      refine .ite (.map (.mono (calls_mapM_le (k := p.N) _ (fun i => ?_) _) ?_)) trivial
      · split
        · refine .ite (.mono (calls_foldlM_le (k := 1) _ (fun _ _ => .map (.call_one _)) _ _) ?_) trivial
          rw [mul_one, length_toList]; exact (card_le_univ _).trans (by simp)
        · trivial
      · rw [List.length_range]; exact Nat.mul_le_mul_right _ (short.1.trans (Nat.le_succ _))
    · trivial
    · exact .map (.mono (.call_one _) (one.trans w))
    all_goals first | trivial | exact .ite (.map (.mono (calls_up _) (Nat.zero_le _))) trivial
theorem answer_asks (hook : Hook p Q R σ) (ω : Coins p) (mv s) (hm : ¬ hashes mv) :
    (answer gyre H E hook ω mv s).Calls Sum.isRight (perMove p) := by
  have w (i : Party p) : 1 ≤ perMove p := Nat.mul_pos (Nat.succ_pos _) i.pos
  unfold answer
  split
  · exact (hm rfl).elim
  · rename_i x _ _; exact .ite (.map (.mono (.call_one _) (w x.2.2.2.2.1))) trivial
  · trivial
  · split
    · trivial
    · rename_i x _ _ _ _ _ _
      exact .ite (Prog.Calls.bind_le (a := 1) (b := 0) (.call_one _) (fun _ => trivial) (w (Proc.party ‹_›))) trivial
    · generalize Proc.members _ = M
      cases M
      · trivial
      · exact step_asks ..
/-- Under a layer with no private oracle, both layers together make few calls of oracles. -/
theorem own_comp {J G : Type} {RG : G → Type} (g N : ℕ) (L' : Outer H E J RG β) (e : IsEmpty L'.Z)
    (A : Unit → Adversary p) {M : ℕ} (hM : Sends hashes A M) : ((onlineLayer (p := p) H E g N).comp L').Own hashes
      (Sum.elim (fun _ => false) fun _ => true) A (perMove p * (M + 2)) := by
  have right0 {γ : Type} (c : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := Ask.Reply (p := p)) c).Calls
      (Sum.elim (fun _ => false) fun _ => true) 0 := by
    induction c with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (e.false z).elim]
  have inner {γ : Type} {c} {m : ℕ} (h : Prog.Calls Sum.isRight c m) (s) : (Prog.serve (α := γ) (L'.inner (Ask.Reply (p := p))) c s).Calls
      (Sum.elim (fun _ => false) fun _ => true) (1 * m) :=
    Prog.Calls.serve (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) _ ⟨fun i => ?_, fun x s hx _ => ?_, fun a s _ => ?_⟩
  · exact Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (m := 0) (.map (.sample _ _)) _)) (Nat.zero_le _)).law
  · exact Law.calls_iff.1 (Prog.Calls.map ((inner (.map (answer_asks H E _ _ x _ hx)) _).mono (by simp))).law
  · exact ((inner (m := 0) (.pure _ _) _).bind_le (fun _ => right0 _) (Nat.zero_le _)).law
end Gyre.Engine.Luck
