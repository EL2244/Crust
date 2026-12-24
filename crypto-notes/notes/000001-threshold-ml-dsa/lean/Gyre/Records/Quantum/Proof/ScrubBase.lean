import Gyre.Records.Quantum.Proof.Defs
import Gyre.Keyed.Quantum.Proof.ScrubNear
/-! # Honest code under one host, and the two kinds of moves -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (serve_swap)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The part of the tables that a run has drawn. -/
abbrev Known (p : Setup) (π : Primitives) := Tab (Z := Late.In (kinds p π) ⊕ Side p π) (Two Late.In.Out (Side.Out (p := p) (π := π)))
/-- The list after a read: a digest joins it. -/
def logOf : (x : In p π) → x.Out → Log p π → Log p π
  | .hash y, d, l => (y, d) :: l
  | _, _, l => l
section Code
variable (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
/-- The ideal service and the tables, with the book and the list, as one host on the tables. -/
def hostL : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Tabs p π (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr x, s => (fun v => (v, s.1, logOf x v s.2)) <$> look z ν True False inlaid m x
theorem inside_hostL (c : Code p π α) (l : Log p π) : inside z ν inlaid m (logged c l) =
    (fun y => ((y.1, y.2.2), y.2.1)) <$> c.serve (hostL z ν inlaid m) (m.book, l) := by
  unfold inside logged
  rw [serve_serve_pair]
  refine serve_swap _ _ (fun x l b => ?_) c l m.book
  rcases x with x | x
  · simp only [use, serve_map, serve_call, Functor.map_map, hostL]
  · cases x <;> simp only [ask, hash, serve_map, serve_call, Functor.map_map, hostL, logOf]
theorem lawWith_inside (c : Code p π α) (l : Log p π) (U : Known p π) :
    lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U =
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) c ((m.book, l), U)).map fun r => (((r.1, r.2.1.2), r.2.1.1), r.2.2) := by
  rw [inside_hostL, lawWith_map, lawWith_serve_eq, PMF.map_comp]; rfl
/-- A call that asks for an encapsulation outside the links. -/
def isWrap : Service p.N π ⊕ In p π → Bool | .inl (.wrap ..) => true | _ => false
/-- The service reads no table. Its list of encapsulations grows at such a call alone, and by one entry at most. -/
theorem path_service (x : Service p.N π) (b : Book p.N π) :
    Path (fun _ => False) (fun _ _ => True) (fun r => b.wraps ⊆ r.2.wraps ∧ r.2.wraps.length ≤ b.wraps.length + (isWrap (.inl x)).toNat)
      (service (Q := Late.In (kinds p π) ⊕ Side p π) (R := Two Late.In.Out Side.Out) p.C True True z x b) := by
  have same {n} : b.wraps ⊆ b.wraps ∧ b.wraps.length ≤ b.wraps.length + n := ⟨fun _ => id, Nat.le_add_right ..⟩
  cases x with
  | enrol i vk => unfold service serveWith; dsimp only; split <;> exact same
  | sign i m =>
    unfold service serveWith; dsimp only; split
    · exact same
    · exact (Path.closed _).map fun _ _ => same
  | wrap a ek =>
    unfold service serveWith; dsimp only; split
    · exact same
    split
    · exact same
    · exact (Path.closed _).map fun _ _ => ⟨List.subset_cons_self .., le_rfl⟩
  | decaps a c => unfold service serveWith; dsimp only; cases uniformKey True z a c <;> exact same
  | _ => exact same
end Code

variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The code of a dealing after its checks and draws. -/
def bodyOf (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (links : Party p → Option (π.kem.CT × Key))
    (k : (Party p → Key) × (Party p → Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := x.duty.rows M; let c := x.duty.who.com
  let s ← each p.N fun l => if (M l).isSome then spread r <$> ask (.stream (k.1 l) sid (x.num j) (x.num l)) else pure 0
  let q : Rows p (Poly p) := fun t => through c (listed M) j (s · t)
  let (w, d) ← parcels x sid M o links k fun l t => c.at (q t) l - s l t
  let h : Head p := ⟨d, values c (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
  let σ ← signOn enc j .header (.head sid (x.num j) (h.lines c))
  pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => c.at (q t) j } : Proc p π))
/-- The memory of a dealing, once its items are drawn. -/
def dealing (n : ℕ) (x : Proc p π) (M : Hellos p π) (m : Mem p π) (sid : Digest) (u : Party p → Rows p Fq) : Mem p π :=
  m.deals x sid M fun l t => x.duty.who.com.at (trim (x.duty.rows M) (dealt ω.1 x.duty.who.com n) t) l -
    gaps (x.duty.rows M) x.duty.who.com (listed M) x.party u l t
/-- A dealing after its checks. -/
def dealTail (n : ℕ) (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (m : Mem p π) (sid : Digest)
    (links : Party p → Option (π.kem.CT × Key)) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  keysAt x sid M >>= fun k => sample (unif (Party p → Rows p Fq)) >>= fun u =>
    (fun r => (r.1.1.1, { dealing ω n x M m sid u with book := r.2, state := { m.state with procs := m.state.procs.set n r.1.1.2 } }, r.1.2)) <$>
      inside z (nth ω.2) (g = 3) (dealing ω n x M m sid u) (logged (bodyOf enc x sid M o links k) l)
theorem dealAt_tail (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π) (l : Log p π) :
    dealAt g z ω enc n x M a o m l = inside z (nth ω.2) (g = 3) m (logged (checkList enc m.state.seeds x M a o) l) >>= fun r =>
      r.1.1.elim (pure ({}, { m with book := r.2 }, r.1.2)) fun y => dealTail g z ω enc n x M o { m with book := r.2 } y.1 y.2 r.1.2 := by
  unfold dealAt; dsimp only; congr 1; funext ⟨⟨res, l₁⟩, b⟩
  rcases res with _ | ⟨sid, links⟩ <;> rfl
theorem noted_eq (m : Mem p π) (mv : Move p π) : ∃ v, noted z Γ H E m mv = { m with gifts := v } := by
  unfold noted
  repeat' first | exact ⟨_, rfl⟩ | split
/-- The addresses that have disclosed, after a move. -/
def openedAfter (mv : Move p π) (m : Mem p π) (o : Sent p π) : List Address :=
  if mv matches .disclose .. ∧ o.keys ≠ [] then
    ((m.state.procs[mv.proc]?).bind fun x => x.batch.map (·.sid, x.num x.party)).toList ++ m.opened
  else m.opened
/-- The move is no dealing that runs. -/
def NoDeal (mv : Move p π) (t : State p π) : Prop := ∀ n M a o, mv = .deal n M a o → t.procs[n]? = none
variable [Inhabited π.kem.EK]
/-- The code of a move that is no dealing. -/
def otherCode (mv : Move p π) (m : Mem p π) : Code p π (Sent p π × State p π) :=
  if g.val < 2 then drive enc mat Γ H E z.public mv m.state else sieve Γ H E m mv >>= fun mv' => drive enc mat Γ H E z.public mv' m.state
def otherAt (mv : Move p π) (m : Mem p π) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  (fun y => (y.1.1.1, { m with state := y.1.1.2, book := y.2, opened := openedAfter mv m y.1.1.1 }, y.1.2)) <$>
    inside z (nth ω.2) (g = 3) m (logged (otherCode g z enc mat Γ H E mv m) l)
theorem moveAt_cases (mv : Move p π) (m : Mem p π) :
    (∃ n M a o x, mv = .deal n M a o ∧ m.state.procs[n]? = some x ∧
      ∀ g z ω l, moveAt g z ω enc mat Γ H E mv m l = dealAt g z ω enc n x M a o m l) ∨
    (NoDeal mv m.state ∧ ∀ g z ω l, moveAt g z ω enc mat Γ H E mv m l = otherAt g z ω enc mat Γ H E mv (noted z Γ H E m mv) l) := by
  by_cases h : ∃ n M a o x, mv = .deal n M a o ∧ m.state.procs[n]? = some x
  · obtain ⟨n, M, a, o, x, rfl, hx⟩ := h
    exact .inl ⟨n, M, a, o, x, rfl, hx, fun g z ω l => by unfold moveAt; simp only [Move.proc, hx]⟩
  · refine .inr ⟨fun n M a o e => ?_, fun g z ω l => ?_⟩
    · by_contra c
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 c
      exact h ⟨n, M, a, o, x, e, hx⟩
    · obtain ⟨v, hv⟩ := noted_eq z Γ H E m mv
      unfold moveAt
      split
      · next n M a o x e => exact (h ⟨n, M, a, o, x, rfl, e⟩).elim
      · rw [hv]; rfl
theorem host_read (y : In p π) (s : Mem p π × Log p π) :
    host g z ω enc mat Γ H E (.inl y) s = (·, s) <$> look z 0 False (g = 0) (g = 3) s.1 y := by
  cases y <;> rfl
/-- The game has stopped. -/
abbrev Stop (s : Mem p π × Log p π) : Prop := Clash s.2 ∨ Touch z s.1.book
theorem host_stop (mv : Move p π) {s : Mem p π × Log p π} (h : Stop z s) : host g z ω enc mat Γ H E (.inr mv) s = pure ({}, s) := if_pos h
/-- What the host keeps of a move. -/
def settle (m : Mem p π) (y : Sent p π × Mem p π × Log p π) : Sent p π × Mem p π × Log p π :=
  if Stop z y.2 then ({}, { m with book := y.2.1.book }, y.2.2) else y
theorem host_move (mv : Move p π) {s : Mem p π × Log p π} (h : ¬ Stop z s) :
    host g z ω enc mat Γ H E (.inr mv) s = settle z s.1 <$> moveAt g z ω enc mat Γ H E mv s.1 s.2 := if_neg h
theorem settle_book (m : Mem p π) (y) : (settle z m y).2.1.book = y.2.1.book ∧ (settle z m y).2.2 = y.2.2 := by
  unfold settle; split <;> exact ⟨rfl, rfl⟩
/-- A game that has stopped stays so. -/
theorem stop_stays (x : In p π ⊕ Move p π) (u : (Mem p π × Log p π) × Known p π) (h : Stop z u.1) :
    ∀ r ∈ (under (ro law₂) (host g z ω enc mat Γ H E) x u).support, r.2.1 = u.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | mv
  · rw [host_read] at hy
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy; rfl
  · rw [host_stop g z ω enc mat Γ H E mv h] at hy
    rw [mem_lawWith_pure.1 hy]
end Gyre.Records.Typed.Lifted.Scrub
