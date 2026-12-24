import Quantum.Proof.RangeDepthPlan
import Quantum.Proof.RangeGame
import Quantum.Proof.RangeAvg
import Quantum.Proof.BaseLaw
import Quantum.Proof.UnrollSkel
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # A tree on the calls of SmallRange as a tree of the usual model on finite cells -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Gaming
open Classical Common Finset
open scoped ENNReal
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

theorem table_serve (h : (x : Q) → Unit → Prog Q' R' (R x × Unit)) (g' : (x : Q') → R' x) (g : (x : Q) → R x)
    (e : ∀ x, lawWith (Range.table g') (h x ()) () = .pure ((g x, ()), ())) (p : Prog Q R α) :
    lawWith (Range.table g') ((p.serve h ()).bind fun r => .ret r.1) () = lawWith (Range.table g) p () := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih =>
    have := ih (g x)
    rw [lawWith_bind] at this ⊢
    show ((lawWith _ ((h x ()).bind _) ()).bind _) = (Range.table g x ()).bind _
    rw [lawWith_bind, e, PMF.pure_bind, this, Range.table, PMF.pure_bind]
theorem caps_one (h : (x : Q) → Unit → Prog Q' R' (R x × Unit)) (h1 : ∀ x, Law.Calls (fun _ => true) (h x ()) 1)
    {t : Tree S Q R α} {ok ok' q d n} (ht : t.Caps (fun _ => true) ok q d n)
    (hok : ∀ f, ok f → ok' (Prod.fst <$> f.serve h ())) :
    (t.serve h (fun a _ => .ret a) ()).Caps (fun _ => true) ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    exact caps_after.2 (Law.spends_of_calls (h1 x) ht.1 fun r m hm =>
      (ih r.1 (ht.2 r.1)).mono (fun _ e => e) le_rfl le_rfl (by simp at hm ⊢; omega))
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem plain_all {o : Q → Bool} {f : Prog Q R α} {j : ℕ} (h : Law.Plain o f j) : Law.Plain (fun _ => true) f j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩

variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P)
  (C : Finset X)
/-- The second parts for all stems of C. -/
abbrev All (Z : P → Type) := (p : C.image s) → Z p.1
/-- The host that calls the cell of a point and keeps the part of its stem. -/
def host (c : Probe X) (_ : Unit) : Prog C (fun _ => Y × All s C Z) ((Y × Z (s c.point)) × Unit) :=
  if h : c.point ∈ C then .ask ⟨c.point, h⟩ fun r => .ret ((r.1, r.2 (Range.stemIn s C ⟨c.point, h⟩)), ())
  else .ret (Classical.arbitrary _, ())
/-- The part of each cell's own stem. -/
def part (g : C → Y × All s C Z) (x : C) : Y × Z (s x) := ((g x).1, (g x).2 (Range.stemIn s C x))
theorem host_law (g : C → Y × All s C Z) (c : Probe X) :
    lawWith (Range.table g) (host s C c ()) () = .pure ((Range.answers s C (part s C g) c, ()), ()) := by
  unfold host Range.answers
  split
  · simp only [lawWith, Range.table, PMF.pure_bind]; rfl
  · rfl
theorem host_point : Law.Pointwise (fun _ => true) (fun _ => true) 1 (host (Y := Y) (Z := Z) s C) := fun c _ _ => by
  unfold host
  split
  · rename_i h
    exact ⟨.ask ⟨c.point, h⟩ fun r => .ret (r.1, r.2 (Range.stemIn s C ⟨c.point, h⟩)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ret (Classical.arbitrary _), trivial, rfl⟩
theorem host_calls (c : Probe X) : Law.Calls (fun _ => true) (host (Y := Y) (Z := Z) s C c ()) 1 := by
  unfold host
  split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
/-- Core, for a tree on the calls of SmallRange and any two address maps. -/
theorem near_cells (hC : Core) {A A' : Type} [Fintype A] [Fintype A'] (a : C → Y → A) (a' : C → Y → A') (ha : Addr a)
    (ha' : Addr a') (t : Tree S (Probe X) (fun c => Y × Z (s c.point)) (Option Bool)) (o : Probe X → Bool) (J q d N : ℕ) (ψ)
    (ht : t.Caps (fun _ => true) (Law.Plain o · J) q d N) (hψ : mass ψ = 1) :
    Near (Range.avg fun w : (C → Y) × (A → All s C Z) => (Range.value s C (t.shadow ψ) (part s C (answers a w))).toReal)
      (Range.avg fun w : (C → Y) × (A' → All s C Z) => (Range.value s C (t.shadow ψ) (part s C (answers a' w))).toReal)
      (deep (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0 := by
  let n := Fintype.card (Y × All s C Z)
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let enc : Y × All s C Z ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let t' := t.serve (host s C) (fun a _ => .ret a) ()
  have c' : t'.Caps (fun _ => true) (Law.Plain (fun _ => true) · J) q d N := caps_one _ (host_calls s C) ht fun f hf => by
    simpa using plain_served (host_point s C) (plain_all hf) ()
  obtain ⟨B, e, hB, cB, -, lB⟩ := unroll Unit C (Option Bool) (ZMod n) (fun _ => Y × All s C Z) ⟨S, ψ, fun _ => t'⟩
    (fun _ => true) (fun _ => true) J q d N (fun _ r => enc r) (fun _ _ => enc.injective) hψ fun _ => c'
  have key := hC C Y (All s C Z) A A' (Option Bool) a a' B.S (B.tree ()) _ _ _ N B.start (· = some true) ha ha' (cB ()) hB
  have same (g : C → Y × All s C Z) : mean (Range.table g) ((B.tree ()).shadow B.start) ()
      (fun y => if y.1 = some true then 1 else 0) = Range.value s C (t.shadow ψ) (part s C g) := by
    have l1 := lB () Unit (Range.table g) () fun x _ _ => ⟨g x, rfl⟩
    have l2 := (shadow_serve (h := host s C) (fun a _ => .ret a) ht (fun f _ => stays_unit f) ψ ()).lawWith_eq (Range.table g) ()
    unfold mean Range.value mean
    rw [show (B.tree ()).shadow B.start = B.shadow () from rfl, l1]
    rw [show Attacker.shadow ⟨S, ψ, fun _ => t'⟩ () = t'.shadow ψ from rfl, ← l2, table_serve _ g _ (host_law s C g)]
    refine tsum_congr fun y => congrArg _ ?_
    simp only [Range.won]; split <;> rfl
  unfold chance at key
  simp only [← same]
  push_cast at key
  convert key
end Quantum.Deep.Gaming
