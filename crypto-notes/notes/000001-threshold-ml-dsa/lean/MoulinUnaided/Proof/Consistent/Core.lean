import MoulinUnaided.Proof.Core.All
/-! # The core holds a false key only if a check fails or the simulator finds a key -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable (O : Table) (Q : Caps)

/-- The kept key is not the public key of `s`, or a ready batch does not hold `s`. -/
def Wrong (σ : Public × Secrets) : Prop := (∃ k, σ.1.key = some k ∧ k.2 ≠ high (image (O (.expandA k.1)) σ.2.s)) ∨
  ∃ sid old k pub d dw, σ.1.batch sid = some (old, k, pub, .ready d dw) ∧ (σ.2.batch sid).M.1 + d ≠ keyVec σ.2.s
def wrongValue (k : Rest) (σ : Public × Secrets) : ℝ≥0∞ := Hop.val (real O Q) (fun _ σ => if Wrong O σ then 1 else 0) k σ
theorem wrongValue_le (k : Rest) (σ) : wrongValue O Q k σ ≤ 1 := mean_le_one _ fun _ => by dsimp only; split_ifs <;> simp
theorem wrongValue_ask (x : Call) (k : x.Reply → Rest) (σ) :
    wrongValue O Q (.ask x k) σ = mean (real O Q x σ) fun r => wrongValue O Q (k r.1) r.2 := Hop.val_ask ..
theorem wrongValue_draw {β : Type} (d : PMF β) (k : β → Rest) (σ) :
    wrongValue O Q (.draw d k) σ = mean d fun b => wrongValue O Q (k b) σ := Hop.val_draw ..
variable {O Q}
theorem wrongValue_agree (k : Rest) : ∀ p u u', Agree p u u' → wrongValue O Q k (p, u) = wrongValue O Q k (p, u') := by
  induction k with
  | ret a =>
    intro p u u' h
    have : Wrong O (p, u) ↔ Wrong O (p, u') := or_congr (by simp only [h.s]) (exists₃_congr fun sid _ _ => exists₃_congr fun _ _ _ =>
      and_congr_right fun e => by simp only [h.s, (h.batch sid _ e).1])
    simp only [wrongValue, Hop.val_ret, this]
  | draw d k ih => intro p u u' h; simp only [wrongValue_draw, ih _ p u u' h]
  | ask x k ih =>
    intro p u u' h
    rw [wrongValue_ask, wrongValue_ask]
    exact (steps x O Q).2.2 p u u' h _ ⟨fun _ => wrongValue_le .., fun a => ih a⟩
/-- The signer's public key holds the high part of its `t`. -/
def Shaped (σ : IdealSigner.State) : Prop := ∀ x, σ.key = some x → x.1.t1 = high x.2
attribute [local irreducible] pick pickOn digest in
theorem shaped_stays (C : IdealSigner.Caps) (s : Pair) (x : IdealSigner.Call) (σ : IdealSigner.State) (h : Shaped σ) :
    Leaves (fun r => Shaped r.2) (IdealSigner.answer C s x σ) := by
  cases x <;> simp only [IdealSigner.answer]
  case oracle z => exact leaves_map _ fun _ => h
  case mask => split_ifs; exacts [leaves_seq _ fun _ => h, h]
  case seed => split; exacts [leaves_seq _ fun _ => h, h]
  case sums => split; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => h, h]
  case publish =>
    split
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure fun x e => ?_
      dsimp only at e; split_ifs at e; cases e; rfl
    · exact h
  case block => split_ifs; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => h, h]
  case commit =>
    split
    · split_ifs
      · refine leaves_seq _ fun _ => ?_
        refine leaves_seq _ fun _ => ?_
        exact leaves_pure h
      · exact h
    · exact h
  case test => refine leaves_pure ?_; split <;> exact h
  case release => refine leaves_pure ?_; split; exacts [by split_ifs <;> exact h, h]
theorem both_shaped {x : Call} {J : Joint} (h : Shaped J.box) {r} (hr : r ∈ (both O Q x J).support) : Shaped r.2.box := by
  obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact (srv_leaves O Q J.s (shaped_stays _ J.s) (leaves_true _) J.box h c hc).2
theorem not_wrong {J : Joint} (F : J.Facts O Q) (h : Shaped J.box) (χ ν) : ¬ Wrong O (J.p, J.plus O χ ν) := by
  rintro (⟨k, e, ne⟩ | ⟨sid, old, k, pub, d, dw, e, ne⟩)
  · exact ne (h _ (F.key k e))
  · exact ne (by rw [((F.batch _ _ _ _ _ e).2.2.2 _ _ rfl).1]; exact sub_add_cancel ..)
theorem wrong_le (k : Rest) : ∀ (J : Joint) (l : List ℕ), J.Facts O Q → Shaped J.box → Covers l J.p →
    mean (noise l) (fun ν => mean (unif F) fun χ => wrongValue O Q k (J.p, J.plus O χ ν)) ≤ idealValue O Q k J + budget Q J.p * unit := by
  induction k with
  | ret a =>
    intro J l F h _
    exact mean_le _ fun _ _ => mean_le _ fun _ _ => by simp only [wrongValue, Hop.val_ret, if_neg (not_wrong F h _ _), zero_le]
  | draw d k ih =>
    intro J l F h c
    simp only [wrongValue_draw, idealValue_draw]
    rw [← mean_add_const, mean_congr _ fun ν _ => mean_comm .., mean_comm]
    exact mean_mono _ fun b _ => ih b J l F h c
  | ask x k ih =>
    intro J l F h c
    have wide : mean (noise l) (fun ν => mean (unif Moulin.F) fun χ => wrongValue O Q (.ask x k) (J.p, J.plus O χ ν)) =
        mean (noise (x.sid :: l)) fun ν => mean (unif Moulin.F) fun χ => wrongValue O Q (.ask x k) (J.p, J.plus O χ ν) := by
      by_cases m : x.sid ∈ l
      · exact (noise_redraw m _).symm
      · rw [mean_noise_cons]
        refine congrArg _ (funext fun ν => ?_)
        simp only [← wrongValue_agree _ _ _ _ (agree_unused J _ ν (c _ m) _), mean_const]
    let G (r : x.Reply × Public × Secrets) := wrongValue O Q (k r.1) r.2
    have fair : Fair G := ⟨fun _ => wrongValue_le .., fun a => wrongValue_agree (k a)⟩
    rw [wide, mean_noise_cons, idealValue_ask]
    refine (mean_mono _ fun ν _ => (le_of_eq ?_).trans ((steps x O Q).1 J F ν G fair)).trans ?_
    · rw [mean_unif_prod (α := Moulin.F), mean_comm]; simp only [wrongValue_ask, G]
    rw [mean_add_const, mean_comm, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨F', pay⟩ := (steps x O Q).2.1 J F r hr
    by_cases fd : r.2.Found
    · simp only [after, if_pos fd, mean_const, found_value (fun y => (steps y O Q).2.1) _ _ F' fd]
      exact add_le_add le_rfl (mul_le_mul_left (le_add_self.trans pay) _)
    · have c' : Covers (x.sid :: l) r.2.p := fun i hi => by
        rw [List.mem_cons, not_or] at hi
        obtain ⟨a, b⟩ := (both_only hr).1.1 i hi.1
        exact ⟨a.trans (c i hi.2).1, b.trans (c i hi.2).2⟩
      have := ih r.1 r.2 _ F' (both_shaped h hr) c'
      rw [mean_noise_cons] at this
      simp only [after, if_neg fd]
      refine (add_le_add ((le_of_eq ?_).trans this) le_rfl).trans ?_
      · exact congrArg _ (funext fun ν => by rw [mean_unif_prod (α := Moulin.F), mean_comm])
      · rw [add_assoc, ← add_mul]; exact add_le_add le_rfl (mul_le_mul_left pay _)
/-- From the start, for a key `s`. -/
theorem wrong_start (k : Rest) {s : Pair} (hs : s ∈ Stock.key.support) :
    wrongValue O Q k (.init, ⟨s, default, default, 0⟩) ≤ idealValue O Q k (.init s) + budget Q .init * unit := by
  refine le_trans (le_of_eq ?_) (wrong_le k (.init s) [] (facts_init O Q hs) nofun fun _ _ => ⟨rfl, rfl⟩)
  have e (χ : F) : wrongValue O Q k ((Joint.init s).p, (Joint.init s).plus O χ 0) = wrongValue O Q k ((Joint.init s).p, ⟨s, default, default, 0⟩) :=
    wrongValue_agree k _ _ _ ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  simp only [noise, mean_pure, e, mean_const]
  rfl
end MoulinUnaided.Core
