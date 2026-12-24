import Gyre.Engine.Statement.Progress
import Gyre.Engine.Witness.Key
import Gyre.Engine.Proof.Hook
import Gyre.Engine.Proof.Oracle
import Gyre.Engine.Proof.PartsTwin
import Gyre.Engine.Proof.Padded
/-! # Programs under fixed oracles -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness
variable {Z α β : Type} {V : Z → Type}

/-- The result under the fixed answers g. A draw takes some value of its support. -/
def val (g : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw l k => val g (k l.support_nonempty.some)
  | .ask z k => val g (k (g z))
variable (g : (z : Z) → V z)
@[simp] theorem val_pure (a : α) : val g (pure a : Prog Z V α) = a := rfl
theorem val_bind (c : Prog Z V α) (f : α → Prog Z V β) : val g (c >>= f) = val g (f (val g c)) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact ih _
theorem val_map (f : α → β) (c : Prog Z V α) : val g (f <$> c) = f (val g c) := val_bind g c _
theorem val_call (z : Z) : val g (call z) = g z := rfl
theorem val_mapM (f : α → Prog Z V β) (l : List α) : val g (l.mapM f) = l.map fun a => val g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, val_bind, val_pure, ih, List.map_cons]
theorem val_each {n : ℕ} (f : Fin n → Prog Z V α) : val g (each n f) = fun i => val g (f i) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    unfold each
    simp only [val_bind, ih, val_pure]
    exact Fin.cons_self_tail fun i => val g (f i)
theorem fixed_val {c : Prog Z V α} (h : NoDraw c) : fixed g c = .pure (val g c) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem noDraw_bind {c : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw c) (h' : ∀ a, NoDraw (f a)) : NoDraw (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw l k ih => exact h.elim
  | ask z k ih => exact fun r => ih r (h r)
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun a => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_serve {X Y σ : Type} {h : X → σ → Prog Z V (Y × σ)} (hh : ∀ x s, NoDraw (h x s)) {c : Prog X (fun _ => Y) α}
    (hc : NoDraw c) (s : σ) : NoDraw (c.serve h s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact hc.elim
  | ask x k ih => exact noDraw_bind (hh x s) fun y => ih y.1 (hc _) y.2

/-- Each result under lazy oracles is the result under some fixed oracles. -/
theorem table_val {Z' : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') α}
    (h : NoDraw c) (T) : ∀ y ∈ (lawWith (tableHost ν) c T).support, (∀ z r, T z = some r → y.2 z = some r) ∧
      ∀ g : (x : Empty ⊕ Z') → Two (fun _ => Unit) V' x, (∀ z r, y.2 z = some r → g (.inr z) = r) → y.1 = val g c := by
  induction c generalizing T with
  | ret a => intro y hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | draw l k ih => exact h.elim
  | ask x k ih =>
    intro y hy
    obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨h1, h2⟩ := ih r.1 (h r.1) r.2 y hy
    rcases x with e | z
    · exact e.elim
    have key : (∀ z' r', T z' = some r' → r.2 z' = some r') ∧ r.2 z = some r.1 := by
      simp only [tableHost] at hr
      split at hr
      · rename_i v hv
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨fun _ _ h => h, hv⟩
      · rename_i hv
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨fun z' r' h' => ?_, by simp⟩
        by_cases e : z' = z
        · subst e; rw [hv] at h'; cases h'
        · simpa [Function.update_of_ne e] using h'
    refine ⟨fun z' r' h' => h1 _ _ (key.1 _ _ h'), fun g hg => ?_⟩
    rw [h2 g hg]
    show _ = val g (k (g (.inr z)))
    rw [hg z r.1 (h1 _ _ key.2)]
theorem aside_val {Z' : Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {c : Prog (Empty ⊕ Z') (Two (fun _ => Unit) V') α}
    (h : NoDraw c) : ∀ y ∈ (Env.closed.law (aside ν c)).support, ∃ g, y = val g c := by
  intro y hy
  rw [law_aside] at hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine ⟨fun | .inl e => e.elim | .inr z => (x.2 z).getD (ν z).support_nonempty.some, (table_val ν h _ x hx).2 _ fun z r e => ?_⟩
  simp [e]

variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)
theorem noDraw_host (ω : Coins p) (mv : Move p) (s : State p × Unit) : NoDraw (host H E ω mv s) := by
  have h := answer_same (hook := realHook) (hook' := realHook) (z := ()) (z' := ()) gyre H E ω mv s.1
  change Same _ _ _ _ (host H E ω mv s) _ at h
  generalize host H E ω mv s = a, answer gyre H E realHook ω mv (s.1, ()) = b at h
  induction h with
  | ret v s => trivial
  | ask x _ ih => exact ih
  | give => trivial

abbrev Oracle (p : Setup) := (x : Empty ⊕ Ask p) → Two (fun _ : Empty => Unit) Ask.Reply x
def padVal (g : Oracle p) (x : PadIn p) : Fq := g (.inr (.inr x))
def hashVal (g : Oracle p) (x : HashIn p) : Ext Fq := g (.inr (.inl x))
theorem val_pad (g : Oracle p) (x) : val g (padOf x) = padVal g x := rfl
theorem val_hash (g : Oracle p) (x) : val g (hashG x) = hashVal g x := rfl
/-- The signed pads of member j in the group G. -/
def pads (g : Oracle p) (sid : Sid p) (W : View p) (G : Finset (Party p)) (v : ℕ) (j : Party p) : Fq :=
  ∑ i ∈ G.erase j, signed j i (padVal g (sid, W, G, v, min i j, max i j))
theorem val_part (g : Oracle p) (sid : Sid p) (W G j v x) :
    val g (part sid W G j v x) = weight G j * x + pads g sid W G v j := by
  unfold part pads
  rw [← Finset.sum_map_toList]
  generalize weight G j * x = a
  induction (G.erase j).toList generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.foldlM_cons, val_bind, ih, val_map, List.map_cons, List.sum_cons]
    rw [val_pad]
    unfold signed
    split_ifs <;> ring
theorem pads_sum (g : Oracle p) (sid : Sid p) (W G v) : ∑ j ∈ G, pads g sid W G v j = 0 := by
  unfold pads
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx _ h => ?_) (fun x hx => ?_) fun _ _ => rfl
  · have hne : x.2 ≠ x.1 := (mem_erase.1 (mem_sigma.1 hx).2).1
    simp only [signed]
    rcases lt_or_gt_of_ne hne with h | h
    all_goals rw [min_comm x.1 x.2, max_comm x.1 x.2]; simp only [if_neg h.not_gt, if_pos h]; ring
  · exact (mem_erase.1 (mem_sigma.1 hx).2).1 (congrArg Sigma.fst h)
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    exact mem_sigma.2 ⟨(mem_erase.1 h2).2, mem_erase.2 ⟨(mem_erase.1 h2).1.symm, h1⟩⟩
theorem parts_sum (hN : p.N ≤ 128) (g : Oracle p) (sid : Sid p) (W G v) {P : Fq[X]} (h : P.natDegree < #G) :
    ∑ j ∈ G, val g (part sid W G j v (P.eval (point j))) = P.eval 0 := by
  simp only [val_part, sum_add_distrib, pads_sum, add_zero, sum_weight_eval hN G h]
theorem noDraw_part (sid : Sid p) (W G j v x) : NoDraw (part sid W G j v x : Act p Empty (fun _ => Unit) Fq) := by
  have : ∀ a b : Act p Empty (fun _ => Unit) Fq, Both a b → NoDraw a := fun a b h => by
    induction h with
    | ret => trivial
    | ask x _ ih => exact ih
  exact this _ _ (both_part sid W G j v x)
theorem adds : Adds := fun p sid W G v P g hp h y hy => by
  rw [fixed_val g (noDraw_each fun j => noDraw_part ..), PMF.mem_support_pure_iff, val_each] at hy
  subst hy
  exact parts_sum hp.1 g sid W G v h
end Gyre.Engine.Progress
