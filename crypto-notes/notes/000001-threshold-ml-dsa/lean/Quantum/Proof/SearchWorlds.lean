import Quantum.Proof.SearchTree
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The counts and the two worlds of the player that a tree of Search makes -/
noncomputable section
namespace Quantum.Hiding.Seek
open Classical Function Common
open scoped ENNReal
variable {X Z α β : Type} {Y : X → Type} {V : Z → Type} {S : Regs}

theorem few_mono {Q : Type} {R : Q → Type} {stem : X → X} {p : Hide.Player R Y β} {l : List X} {j j' : ℕ}
    (h : Few stem p l j) (hj : j ≤ j') : Few stem p l j' := by
  induction p generalizing l j j' with
  | ret a => trivial
  | draw q k ih => simp [Few] at h
  | ask c k ih =>
    rcases c with x | p | p
    · simp [Few] at h
    · simp only [Few] at h ⊢
      split_ifs at h ⊢ with hp
      · exact fun r => ih r (h r) hj
      · exact ⟨h.1.trans_le hj, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hj 1)⟩
    · simp [Few] at h
theorem leaves_bind {Q : Type} {R : Q → Type} {γ : Type} {P : β → Prop} {P' : γ → Prop} {q : Prog Q R β}
    {f : β → Prog Q R γ} (hq : Leaves P q) (hf : ∀ b, P b → Leaves P' (f b)) : Leaves P' (q.bind f) := by
  induction q with
  | ret b => exact hf b hq
  | draw p k ih => exact fun b => ih b (hq b)
  | ask x k ih => exact fun v => ih v (hq v)

variable (g : (z : Z) → V z) (A : (x : X) → Set (Y x))
/-- A routine of at most j calls, none a look, gives a routine of asks with at most j points. -/
theorem few_served {j : ℕ} {f : Prog (Search.Call Z X) (Search.Call.Reply V Y) β}
    (hf : Law.Plain (fun c => !c matches .look _) f j) (s : Looks X Y) (l : List X) :
    Few id (Prod.fst <$> f.serve (hH g) s) l j := by
  induction f generalizing j l with
  | ret a => trivial
  | draw q k ih => exact hf.elim
  | ask c k ih =>
    obtain ⟨hc, hj, hk⟩ := hf
    rcases c with z | x | x
    · exact few_mono (ih (g z) (hk (g z)) l) (Nat.sub_le j 1)
    · show Few id (Prog.ask (Hide.Call.ask x) fun y => Prod.fst <$> (k y).serve (hH g) s) l j
      simp only [Few, id]
      split_ifs with hx
      · exact fun r => few_mono (ih r (hk r) l) (Nat.sub_le j 1)
      · exact ⟨hj, fun r => ih r (hk r) (x :: l)⟩
    · exact absurd hc (by simp)
/-- The tree of Hide keeps the counts of the tree of Search. -/
theorem caps_treeAt {J q d N : ℕ} {t : Tree S (Search.Call Z X) (Search.Call.Reply V Y) α} (s : Looks X Y)
    (ht : t.Caps (fun c => !c matches .other _) (Law.Plain (fun c => !c matches .look _) · J) q d N) :
    (t.serve (hH g) (fun _ l => .ret l) s).Caps (fun c => !c matches .send _) (Few id · [] J) q d N := by
  induction t generalizing s q d N with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s (ht b hb)
  | ask c k ih =>
    rcases c with z | x | x
    · exact ih (g z) s (by simpa using ht.2 (g z))
    · exact ⟨by simpa using ht.1, fun r => ih r s (ht.2 r)⟩
    · exact ⟨by simpa using ht.1, fun r => ih r _ (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i s (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => few_served g (ht.1 x) s [], ht.2.1, ht.2.2.1, ih s ht.2.2.2⟩

variable (μ : (x : X) → PMF (Y x)) (h : ∀ x, share μ A x < 1)
theorem via_map (f : α → β) (p : Prog X Y α) : via A (f <$> p) = f <$> via A p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (comp A x).bind (fun y => via A (f <$> k y)) = ((comp A x).bind fun y => via A (k y)).bind _
    rw [Law.bind_assoc]; exact congrArg _ (funext fun y => (ih y).trans (Law.map_eq _ _))
/-- World true reads through the cells what the program reads on the oracle. -/
theorem via_serve (D : Hide.Player NoMsg Y β) :
    D.serve ((host μ A h).answer true) () = (fun b => (b, ())) <$> via A (Prod.fst <$> D.serve pointH ()) := by
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih =>
    rcases c with e | x | x
    · exact e.elim
    all_goals
      show ((fun a => (a, ())) <$> comp A x).bind (fun r => (k r.1).serve _ r.2) =
        (fun b => (b, ())) <$> (comp A x).bind fun y => via A (Prod.fst <$> (k y).serve pointH ())
      rw [Law.map_bind, Law.map_eq, Law.bind_assoc]
      exact congrArg _ (funext fun y => (ih y).trans (Law.map_eq _ _))
theorem rel_empty : Rel A (fun _ => none : Tab Y) (fun _ => none) := fun _ => .inl ⟨rfl, rfl, rfl, rfl⟩
/-- In world true the player has the chance of its program on the oracle. -/
theorem chance_true_eq (D : Hide.Player NoMsg Y (Looks X Y)) :
    Hide.chance (host μ A h) true D (fun l _ => .ret (test A l)) =
      (lazy μ (test A <$> (Prod.fst <$> D.serve pointH ())) (fun _ => none) true).toReal := by
  unfold Hide.chance
  congr 1
  change lazy _ (D.serve ((host μ A h).answer true) () >>= fun r => Prog.ret (test A r.1)) _ true = _
  have e := congrArg (fun p => lazy (laws μ A h) (p >>= fun r => Prog.ret (test A r.1)) (fun _ => none) true) (via_serve A μ h D)
  refine e.trans ?_
  rw [← via_lazy μ A h _ _ _ (rel_empty A), via_map A (test A)]
  exact congrArg (fun p => lazy (laws μ A h) p (fun _ => none) true) (Law.map_bind _ _ _)
/-- In world false each look gets a value outside the rare set, so the test fails. -/
theorem chance_false_eq (p : Prog (Search.Call Z X) (Search.Call.Reply V Y) α) :
    Hide.chance (host μ A h) false ((p.serve (hH g) []).bind fun r => .ret r.2) (fun l _ => .ret (test A l)) = 0 := by
  unfold Hide.chance
  rw [ENNReal.toReal_eq_zero_iff]; left
  change lazy _ (((p.serve (hH g) []).bind fun r => Prog.ret r.2).serve ((host μ A h).answer false) () >>=
    fun r => Prog.ret (test A r.1)) _ true = 0
  refine lazy_true_zero _ ?_ _
  let I : Looks X Y → Prop := fun l => ∀ e ∈ l, e.2 ∉ A e.1
  have hh : ∀ c s, I s → Leaves (fun r => I r.2)
      (Prod.fst <$> (hH g c s).serve ((host μ A h).answer false) ()) := by
    intro c s hs
    rcases c with z | x | x
    · exact hs
    · exact fun v => hs
    · intro v e he
      rcases List.mem_cons.1 he with rfl | he
      · exact v.2
      · exact hs e he
  have base := leaves_serve hh p [] (by simp [I])
  have e1 := Law.serve_bind (h := fun x (s : Unit) => (host μ A h).answer false x s) (p.serve (hH g) []) (fun r => Prog.ret r.2) ()
  have e2 := serve_unit (hH g) (fun x (s : Unit) => (host μ A h).answer false x s) p []
  rw [e2] at e1
  have all : Leaves (fun r : Looks X Y × Unit => I r.1)
      (((p.serve (hH g) []).bind fun r => Prog.ret r.2).serve (fun x (s : Unit) => (host μ A h).answer false x s) ()) := by
    rw [e1]
    exact leaves_bind (P := fun r : (α × Looks X Y) × Unit => I r.1.2) (leaves_bind base fun r hr => hr) fun r hr => hr
  exact leaves_bind all fun r hr => List.any_eq_false.2 fun e he hd => hr e he (of_decide_eq_true hd)
end Quantum.Hiding.Seek
