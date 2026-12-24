import Refine.GlazeNamed.Witness.Carried.Gives
import Common.OracleGames.Proof.WholeTop
/-! # The proof depends on what the statement shows -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

theorem pure_same {α : Type} {a b : α} (e : (PMF.pure a : PMF α) = .pure b) : a = b :=
  (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
theorem feed_map {Q α β γ : Type} {A : Q → Type} (v : ℕ → γ) (h : α → β) (p : Prog Q A α) (n : ℕ) :
    feed v (p.bind fun a => .ret (h a)) n = (feed v p n).bind fun a => .ret (h a) := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih =>
    simp only [Prog.bind, feed]
    split
    · exact ih _ _
    · exact congrArg _ (funext fun b => ih b n)
  | ask x k ih => exact congrArg _ (funext fun r => ih r n)
/-- The proof in an opening, from what the statement shows. -/
def proofOf (b : Name Y.G) (s : Shown) (x : Leaf) (z : Sealed) (f : Front) (leaf : Glaze.Game.Opened) (r : ℤ) (c : Prop) :
    Code₃ Y.G (Option Proof) :=
  if h : c ∧ ∃ y, Solves (Y.G.row s.size) s (x.witness y) ∧ x.witness y (spot 2049) = r then
    (z.prove f b s leaf (x.witness h.2.choose)).bind fun π => .ret (some π) else .ret none
theorem bind_twice {Q α β γ : Type} {A : Q → Type} (P : Prog Q A α) (u : α → β) (w : β → γ) (w' : α → γ) (e : ∀ a, w (u a) = w' a) :
    (P.bind fun a => .ret (w' a)) = Prog.bind (P >>= fun a => pure (u a)) fun o => .ret (w o) := by
  obtain rfl : w' = fun a => w (u a) := (funext e).symm
  exact (Common.Prog.bind_assoc P (fun a => .ret (u a)) fun o => .ret (w o)).symm
theorem proofOf_eq {m : Glaze.Game.Made} {id i} {s : FullClaim Y.G} {z f r} (h : s.n < m.B.size)
    (e : m.block (s.n / m.B.K) = some (z, f)) :
    proofOf (id, i, s.n / m.B.K) s.shown (m.values s.n) z f (m.leaf s.n).1 r ((m.values s.n).Proves s r) =
      (m.prove id i s r).bind fun o => .ret (o.map (·.proof)) := by
  by_cases c : (m.values s.n).Proves s r ∧ ∃ y, Solves (Y.G.row s.size) s.shown ((m.values s.n).witness y) ∧ (m.values s.n).witness y (spot 2049) = r
  · refine (dif_pos c).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (dif_pos (And.intro h c)).symm))
    rw [e, Option.elim_some]
    exact bind_twice _ _ _ _ fun _ => rfl
  · have n : m.prove id i s r = pure none := dif_neg fun h => c h.2
    rw [n]
    exact dif_neg c
theorem prove_eq (g : Y.Tables) (v : ℕ → Fin (2 ^ 63)) {m : Glaze.Game.Made} {id i} {s : FullClaim Y.G} {z f r o}
    (h : s.n < m.B.size) (e : m.block (s.n / m.B.K) = some (z, f)) (p : fixed (argued g) (feed v (m.prove id i s r) 0) = .pure o) :
    fixed (argued g) (feed v (proofOf (id, i, s.n / m.B.K) s.shown (m.values s.n) z f (m.leaf s.n).1 r ((m.values s.n).Proves s r)) 0) =
      .pure (o.map (·.proof)) := by
  rw [proofOf_eq h e, feed_map, Common.fixed_bind', p, PMF.pure_bind]; rfl
theorem proves_same {x : Leaf} {s s' : FullClaim Y.G} (e : s.shown = s'.shown) (r) : x.Proves s r = x.Proves s' r := by
  simp only [FullClaim.shown, Prod.mk.injEq] at e
  obtain ⟨-, -, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e
  simp only [Leaf.Proves, Entry.Proves, Entry.InRange, Entry.top, Entry.shell, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The data and the premises of the law on prove. -/
structure Proving (Y : Setup) where
  (r : Root Y.G) (s : FullClaim Y.G) (seed seed' : B32) (m : Glaze.Game.Made) (f : Front) (radius : ℕ)
  o : Option Opening
def Proving.Holds (g : Y.Tables) (B : Order Y.G) (u : Proving Y) : Prop :=
  let b : Name Y.G := (u.r.1, u.r.2.1, u.s.n / B.K); let x := u.m.values u.s.n; let z := sealedAt g b u.seed x.1.κ
  b.2.2 < 2 ^ 16 ∧ u.s.size = B.row ∧ u.m.B.K = B.K ∧ u.s.n < u.m.B.size ∧ u.m.block b.2.2 = some (z, u.f) ∧
    fixed (argued g) (z.commit b) = .pure u.f ∧ (u.m.leaf u.s.n).1 = (fun c => x.entries c - held z.col c.1) ∧
    fixed (argued g) (feed (fun _ => g (.inl (.inr (.start u.seed' b (u.s.n % B.K))))) (u.m.prove u.r.1 u.r.2.1 u.s u.radius) 0) = .pure u.o

end Refine.Glaze.Play.Reader
