import Refine.Pingo.Statement.Plays
import Refine.Pingo.Proof.Steps.Facts
/-! # What a program of the model can do under a table -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Common (Prog call sample each)
open Common.Threshold (onOracles)
namespace Pl
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Under the table g the program can give a. -/
def Can (g : (q : Q) → R q) (p : Prog Q R α) (a : α) : Prop := a ∈ (Common.fixed g p).support
variable {g : (q : Q) → R q}
theorem Can.ret (a : α) : Can g (pure a) a := (PMF.mem_support_pure_iff _ _).2 rfl
theorem Can.seq {p : Prog Q R α} {f : α → Prog Q R β} {a b} (h : Can g p a) (h' : Can g (f a) b) : Can g (p >>= f) b := by
  induction p with
  | ret x => cases (PMF.mem_support_pure_iff _ _).1 h; exact h'
  | draw q k ih =>
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, ih y e⟩
  | ask x k ih => exact ih _ h
theorem Can.on {p : Prog Q R α} (f : α → β) {a} (h : Can g p a) : Can g (f <$> p) (f a) := h.seq (Can.ret _)
theorem Can.ask (x : Q) : Can g (call x) (g x) := Can.ret (g := g) (g x)
theorem Can.draw {p : PMF α} {a} (h : a ∈ p.support) : Can g (sample p) a :=
  (PMF.mem_support_bind_iff ..).2 ⟨a, h, Can.ret a⟩
theorem Can.any (p : Prog Q R α) : ∃ a, Can g p a := (Common.fixed g p).support_nonempty
theorem Can.to {p : Prog Q R α} {a b} (h : Can g p a) (e : a = b) : Can g p b := e ▸ h
theorem Can.forEach : ∀ (n : ℕ) (f : Fin n → Prog Q R β) (r : Fin n → β), (∀ i, Can g (f i) (r i)) → Can g (each n f) r
  | 0, _, _, _ => (Can.ret _).to (funext fun i => i.elim0)
  | n + 1, _, r, h => (h 0).seq ((Can.forEach n _ (fun i => r i.succ) fun i => h i.succ).seq ((Can.ret _).to (Fin.cons_self_tail r)))
theorem Can.forAll {ι : Type} [Fintype ι] (f : ι → Prog Q R β) (r : ι → β) (h : ∀ i, Can g (f i) (r i)) : Can g (every f) r :=
  ((Can.forEach _ _ (fun n => r ((Fintype.equivFin ι).symm n)) fun _ => h _).on _).to (funext fun i => by simp)
theorem Can.thru {g' : (q : Q') → R' q} {h : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Can g' (h x) (g x)) {p : Prog Q R α} {a}
    (e : Can g p a) : Can g' (p.via h) a := by
  induction p with
  | ret x => exact e
  | draw q k ih =>
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, ih y e⟩
  | ask x k ih => exact (hg x).seq (ih _ e)
theorem Can.ofPure {p : Prog Q R α} {a} (h : Common.fixed g p = pure a) : Can g p a := by
  rw [Can, h]; exact (PMF.mem_support_pure_iff _ _).2 rfl

/-- Served by h from the state v, the program can give a and leave v'. -/
def Does (g : (q : Q') → R' q) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (v : σ) (a : α) (v' : σ) : Prop :=
  Can g (p.serve h v) (a, v')
variable {g' : (q : Q') → R' q} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem Does.ret (a : α) (v : σ) : Does g' h (pure a : Prog Q R α) v a v := Can.ret (g := g') (a, v)
theorem Does.to {p : Prog Q R α} {v a b v'} (e : Does g' h p v a v') (hb : a = b) : Does g' h p v b v' := hb ▸ e
theorem can_bind_iff {p : Prog Q R α} {f : α → Prog Q R β} {b} (e : Can g (p >>= f) b) : ∃ a, Can g p a ∧ Can g (f a) b := by
  induction p with
  | ret x => exact ⟨x, Can.ret x, e⟩
  | draw q k ih =>
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    obtain ⟨a, h1, h2⟩ := ih y e
    exact ⟨a, (PMF.mem_support_bind_iff ..).2 ⟨y, hy, h1⟩, h2⟩
  | ask x k ih => exact ih _ e
theorem Does.seq {p : Prog Q R α} {f : α → Prog Q R β} {v a v' b v''} (e : Does g' h p v a v') (e' : Does g' h (f a) v' b v'') :
    Does g' h (p >>= f) v b v'' := by
  induction p generalizing v with
  | ret x => cases (PMF.mem_support_pure_iff _ _).1 e; exact e'
  | draw q k ih =>
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, ih y e⟩
  | ask x k ih =>
    obtain ⟨r, h1, h2⟩ := can_bind_iff (p := h x v) e
    exact Can.seq (p := h x v) h1 (ih _ h2)
theorem Does.on {p : Prog Q R α} (f : α → β) {v a v'} (e : Does g' h p v a v') : Does g' h (f <$> p) v (f a) v' := e.seq (Does.ret (f a) v')
theorem Does.ask {x : Q} {v r v'} (e : Can g' (h x v) (r, v')) : Does g' h (call x) v r v' := Can.seq (p := h x v) e (Can.ret _)
theorem Does.any (p : Prog Q R α) (v : σ) : ∃ a v', Does g' h p v a v' := let ⟨a, e⟩ := Can.any (g := g') (p.serve h v); ⟨a.1, a.2, e⟩
/-- Actions in order, with a state that moves on. -/
theorem Does.steps (I : ℕ → σ → Prop) : ∀ (n s : ℕ) (f : Fin n → Prog Q R β) (r : Fin n → β) (v : σ), I s v →
    (∀ i v, I (s + i.val) v → ∃ v', Does g' h (f i) v (r i) v' ∧ I (s + i.val + 1) v') → ∃ v', Does g' h (each n f) v r v' ∧ I (s + n) v'
  | 0, _, _, r, v, h0, _ => ⟨v, (Does.ret _ _).to (funext fun i => i.elim0), h0⟩
  | n + 1, s, f, r, v, h0, hs => by
    obtain ⟨v1, e1, i1⟩ := hs 0 v h0
    obtain ⟨v2, e2, i2⟩ := Does.steps I n (s + 1) (fun i => f i.succ) (fun i => r i.succ) v1 i1 fun i v hv => by
      have := hs i.succ v (by simpa [Nat.add_assoc, Nat.add_comm 1] using hv)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    exact ⟨v2, e1.seq (e2.seq ((Does.ret _ _).to (Fin.cons_self_tail r))), by simpa [Nat.add_assoc, Nat.add_comm 1] using i2⟩
theorem Does.forAll {ι : Type} [Fintype ι] (f : ι → Prog Q R β) (r : ι → β) (v : σ) (e : ∀ i, Does g' h (f i) v (r i) v) :
    Does g' h (every f) v r v := by
  obtain ⟨v', e', rfl⟩ := Does.steps (g' := g') (h := h) (fun _ u => u = v) _ 0 (fun n => f ((Fintype.equivFin ι).symm n))
    (fun n => r ((Fintype.equivFin ι).symm n)) v rfl fun i u hu => ⟨v, by rw [hu]; exact e _, rfl⟩
  exact (e'.on _).to (funext fun i => by simp)
/-- One action for each number below n. -/
theorem Does.upTo (I : ℕ → σ → Prop) (n : Serial) (z : β) (f : Serial → Prog Q R β) (r : Serial → β) (v : σ) (h0 : I 0 v)
    (hz : ∀ k, n ≤ k → r k = z) (hs : ∀ k, k < n → ∀ v, I k.val v → ∃ v', Does g' h (f k) v (r k) v' ∧ I (k.val + 1) v') :
    ∃ v', Does g' h (below n z f) v r v' ∧ I n.val v' := by
  obtain ⟨v', e, i⟩ := Does.steps (g' := g') (h := h) I n.val 0 (fun k => f (k.castLE n.2.le)) (fun k => r (k.castLE n.2.le)) v h0
    fun k u hu => by simpa using hs (k.castLE n.2.le) k.2 u (by simpa using hu)
  refine ⟨v', (e.on _).to (funext fun k => ?_), by simpa using i⟩
  split
  · rfl
  · exact (hz k (not_lt.1 ‹_›)).symm
theorem Does.thru {Q₀ : Type} {R₀ : Q₀ → Type} {g₀ : (q : Q₀) → R₀ q} {k : (x : Q₀) → Prog Q R (R₀ x)} {v}
    (hk : ∀ x, Does g' h (k x) v (g₀ x) v) {p : Prog Q₀ R₀ α} {a} (e : Can g₀ p a) : Does g' h (p.via k) v a v := by
  induction p with
  | ret x => cases (PMF.mem_support_pure_iff _ _).1 e; exact Does.ret _ _
  | draw q f ih =>
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, ih y e⟩
  | ask x f ih => exact (hk x).seq (ih _ e)
end Pl

end Refine.Pingo
