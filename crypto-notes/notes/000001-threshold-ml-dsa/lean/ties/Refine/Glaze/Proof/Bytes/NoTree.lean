import Refine.Glaze.Proof.Bytes.Base
/-! # Prover and verifier do not call the tree of the pool -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Γ : Game} {α β : Type}

/-- The program does not call tree. -/
def NoTree : Code₃ Γ α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, NoTree (k b)
  | .ask z k => (∀ l r, z ≠ .tree l r) ∧ ∀ v, NoTree (k v)
namespace NoTree
theorem agree {g g' : (z : Ora₃ Γ) → z.Ans} (e : ∀ z, (∀ l r, z ≠ .tree l r) → g z = g' z) {p : Code₃ Γ α} (h : NoTree p) :
    fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask z k ih => rw [Common.fixed, Common.fixed, e z h.1]; exact ih _ (h.2 _)
theorem pure (a : α) : NoTree (pure a : Code₃ Γ α) := trivial
theorem bind {p : Code₃ Γ α} {f : α → Code₃ Γ β} (h : NoTree p) (k : ∀ a, NoTree (f a)) : NoTree (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw q c ih => exact fun b => ih b (h b)
  | ask z c ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem map {p : Code₃ Γ α} (f : α → β) (h : NoTree p) : NoTree (f <$> p) := h.bind fun _ => trivial
theorem ora {z : Ora₃ Γ} (h : ∀ l r, z ≠ .tree l r) : NoTree (ora₃ z) := ⟨h, fun _ => trivial⟩
theorem each : ∀ (n : ℕ) (f : Fin n → Code₃ Γ α), (∀ j, NoTree (f j)) → NoTree (Common.each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (each n _ fun j => h j.succ).bind fun _ => trivial
theorem elim {o : Option α} {p : Code₃ Γ β} {f : α → Code₃ Γ β} (h : NoTree p) (k : ∀ a, NoTree (f a)) : NoTree (o.elim p f) := by
  cases o
  exacts [h, k _]
theorem fed {γ : Type} (v : ℕ → γ) {p : Code₃ Γ α} (h : NoTree p) (n : ℕ) : NoTree (feed v p n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q c ih =>
    rw [feed]; split
    · exact ih _ (h _) _
    · exact fun b => ih b (h b) n
  | ask z c ih => exact ⟨h.1, fun r => ih r (h.2 r) n⟩
theorem drawn (p : PMF α) : NoTree (sample p : Code₃ Γ α) := fun _ => trivial
attribute [local irreducible] NoTree
theorem grow : ∀ (d : ℕ) (x : ℕ → Common.Seed), NoTree (HashTree.grow (fun l r => ora₃ (Γ := Γ) (.node l r)) d x)
  | 0, _ => pure _
  | d + 1, _ => by
    rw [HashTree.grow]
    refine bind (grow d _) fun _ => bind (grow d _) fun _ => bind (ora ?_) fun _ => pure _
    nofun
theorem climb : ∀ (d p : ℕ) (x : Common.Seed) (s : List Common.Seed), NoTree (HashTree.climb (fun l r => ora₃ (Γ := Γ) (.node l r)) d p x s)
  | 0, _, _, _ => pure _
  | _ + 1, _, _, [] => pure _
  | d + 1, _, _, _ :: _ => by
    rw [HashTree.climb]
    refine bind (climb d _ _ _) fun _ => elim (pure _) fun _ => map _ ?_
    split <;> (refine ora ?_; nofun)
theorem work (t : Start Γ) (q v) : ∀ n m, NoTree (Glaze.Game.work t q v n m)
  | 0, _ => pure _
  | n + 1, _ => by
    rw [Glaze.Game.work]
    refine bind (ora ?_) fun _ => ?_
    · nofun
    · split
      exacts [pure _, work t q v n _]
theorem front (b : Name Γ) (l t) : NoTree (Glaze.Game.front b l t) := by
  unfold Glaze.Game.front
  refine bind (grow 13 _) fun _ => bind (ora ?_) fun _ => bind (ora ?_) fun _ => pure _
  all_goals nofun
theorem commit (x : Sealed) (b : Name Γ) : NoTree (x.commit b) := by
  unfold Sealed.commit
  refine bind (each 8192 _ fun _ => ora ?_) fun _ => front ..
  nofun
theorem prove (x : Sealed) (f) (b : Name Γ) (s leaf w) : NoTree (x.prove f b s leaf w) := by
  unfold Sealed.prove
  refine bind (ora ?_) fun _ => bind (ora ?_) fun _ => bind (drawn _) fun _ => bind (work _ _ _ _ _) fun _ => pure _
  all_goals nofun
theorem made (m : Glaze.Game.Made) (id i) (s : FullClaim Γ) (r) : NoTree (m.prove id i s r) := by
  unfold Glaze.Game.Made.prove
  dsimp only
  split
  · exact elim (pure _) fun _ => bind (prove ..) fun _ => pure _
  · exact pure _
theorem check (π : Proof) (b : Name Γ) (s d x) : NoTree (π.check b s d x) := by
  unfold Proof.check
  refine bind (ora ?_) fun _ => bind (ora ?_) fun _ => bind (ora ?_) fun _ => bind (ora ?_) fun _ => bind (ora ?_) fun _ =>
    bind (each _ _ fun _ => elim (pure _) fun _ => bind (ora ?_) fun _ => climb ..) fun _ => pure _
  all_goals nofun
end NoTree

end Refine.Glaze.Play
