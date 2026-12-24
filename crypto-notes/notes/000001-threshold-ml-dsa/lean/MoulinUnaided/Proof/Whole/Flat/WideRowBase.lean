import MoulinUnaided.Proof.Shared.RowCells
import MoulinUnaided.Proof.Whole.Committees.OneRowOwed
import MoulinUnaided.Proof.Whole.Flat.OneCore
import MoulinUnaided.Proof.Whole.Flat.OneHost
import MoulinUnaided.Proof.Whole.Flat.Share
import MoulinUnaided.Whole.Solvers
open Common.Hop Moulin.Proof.Unroll MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (marks)
open MoulinUnaided.Whole.DigestLayer.Handed.Rows (Steady)
open MoulinUnaided.Whole.CrsLayer (Values Unset)
open _root_.Common (Layer Nothing)
open Common.Hop (tools)
open Shared.Gauss.Top (Owed Credit)
open MoulinUnaided.Whole.Parts.Layouts.Wide (reads_of' spends_via some_result)
open MoulinUnaided.Whole.Parts.Solvers (Room inOra inCell inOut inStream)
open MoulinUnaided.Whole.Real.Answers (code_of code_refuses code_ora code_point code_string)
open MoulinUnaided.Whole.Parts.Sizes.Solvers (making work)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open Moulin.Proof.Unroll (Small small_all small_zero kept_of)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → Box.State G → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem some_state : Nonempty (digests l k last).σ :=
  (some_result (fun | .inl z => z.elim | .inr z => ⟨((digests l k last).ν z).support_nonempty.some⟩)
    ((digests l k last).first fun _ => [])).map (·.2)
theorem code_reads : ∃ ans, (code l k last).Reads (net l k last).free (fun _ => true) values ans (max · 1) := by
  refine reads_of' (L := code l k last) (some_state l k last).some fun d c e => ?_
  rcases c with _ | _ | y | _ <;> try cases e
  by_cases ok : Plain l k last (.free y)
  swap
  · exact ⟨.ret none, fun t _ => code_refuses l k last ok t, fun _ => trivial⟩
  rcases y with (((⟨y, hy⟩ | _ | _) | y) | _ | _ | _ | _ | _ | _) | p <;> try cases e
  · cases y <;> try cases e
    rename_i z
    rcases z with y | rho | ⟨d, ω⟩
    · exact ⟨.ask (.inl (.inl y)) fun r => .ret (some (some ((r, none), []), [])), fun t _ => code_ora l k last (.h y) ok t,
        fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
    · exact (ok _ rfl).elim
    · exact ⟨.ask (.inr (.inl (.tie d ω))) fun r => .ret (some (some ((r, none), []), [])),
        fun t _ => code_ora l k last (.tie d ω) ok t, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  · refine ⟨(d y).elim (.ask (.inr (.inr (.inr y))) fun r => .ret (some (some r, []))) fun r => .ret (some (some r, [])),
      fun t hs => (code_string l k last y t).trans ?_, fun _ => ?_⟩
    · rw [show values t = d from hs]; cases d y <;> rfl
    · cases d y
      exacts [⟨le_max_right .., fun _ => trivial⟩, trivial]
  · exact ⟨.ask (.inr (.inr (.inl p))) fun r => .ret (some r), fun t _ => code_point l k last p t,
      fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
theorem small_code : Moulin.Proof.Unroll.Small (code l k last) (net l k last).free (fun _ => true) (Room G) :=
  let ⟨_, r⟩ := code_reads l k last
  small_all (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 fun | .inl z => kept_of (inOra z) | .inr z => kept_of (inCell z)
theorem typed_calls (z) : Law.Calls (Sum.elim (fun _ => true) fun _ => true) (typed l k last z) (30 * 1) := by
  rcases z with (_ | rho | _) | _
  rotate_left
  · exact calls_each (n := 5) fun _ => calls_each (n := 1) fun _ => Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨show 1 ≤ 30 * 1 by decide, fun _ => trivial⟩
theorem small_keys (o₂ o₃) : (∀ c, Moulin.Proof.Unroll.Small (kem l k last c) (KemCode.marks Up.isOra) Sum.isRight (Room G)) ∧
    Moulin.Proof.Unroll.Small (table l k last) (KemCode.marks Up.isOra) o₂ (Room G) ∧ Moulin.Proof.Unroll.Small (pair l k last) (KemCode.marks Up.isOra) o₃ (Room G) :=
  let ⟨_, r⟩ := code_reads l k last
  ⟨fun c => Owes.small_toKem r (small_code l k last) inOut inStream c,
    Owes.small_upon r (small_code l k last) inOut inStream _, Owes.small_upon r (small_code l k last) inOut inStream _⟩
theorem small_linked : Moulin.Proof.Unroll.Small (linked l k last) (KemCode.marks Up.isOra) (fun _ => false) (Room G) :=
  let ⟨_, r⟩ := code_reads l k last
  Owes.small_upon r (small_code l k last) inOut inStream _
theorem leads_taking : ShapedAbove (registering (β := α) l k last) (mark l k last) (KemCode.marks Up.isOra) (fun _ => ())
    (fun _ => True) id 0 1 2 False :=
  let ⟨_, r⟩ := taking_reads (β := α) l k last
  ⟨_, _, r, taking_steps l k last _ 0 fun _ h => (congrArg Bool.toNat h).le,
    taking_steps l k last _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem small_taking : Moulin.Proof.Unroll.Small (registering (β := α) l k last) (mark l k last) (KemCode.marks Up.isOra) (Room G) :=
  Moulin.Proof.Unroll.small_zero ((leads_taking l k last).profile tools) rfl

variable {l k last}
set_option exponentiation.threshold 512 in
theorem refit_keeps (y t i π r) (z : (code l k last).σ) (h : Steady Bare z.2.lines) :
    Steady Bare ((seen l k last).refit y t i π (r, z)).2.2.lines ∧
      30 * Rows.sum paid ((seen l k last).refit y t i π (r, z)).2.2.lines ≤
        30 * Rows.sum paid z.2.lines := by
  refine (Rows.sight_keeps (family l k last).S (fun p x y t i π r z h => ?_) y t i π r z h).imp_right
    (Nat.mul_le_mul_left 30)
  rcases i with _ | i
  · refine ⟨h, le_of_eq ?_⟩
    show tally (shared _ _) = _
    unfold shared; split <;> rfl
  · simp only [DigestLayer.Seeded.sight]
    split <;> first | exact ⟨h, le_rfl⟩ | contradiction
variable (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t))
include hl
theorem open_atop {e W} (hw : 18468 ≤ W) (h : ∀ p a t, Law.Calls (Sum.elim (fun _ => false) fun _ => true) (e p a t)
      (W + Rows.sum paid t.lines)) :
    let L := DigestLayer.Handed.atop (family l k last).B k.A (ProtocolLayer.telling G) k.nb (family l k last).route (sole l k last) e
    ∃ ans, L.Reads (net l k last).free (fun _ => false) (fun t => (t.2.lines 0).2.1.2.2.2.2.1) ans (fun _ => 1) ∧
      Credit L (net l k last).free (Sum.elim (fun _ => false) fun _ => true) (Steady Bare ·.2.lines)
        (Rows.sum paid ·.2.lines) W 7 := by
  obtain ⟨a, b, c, -⟩ := Lines.world_counts l k.base last
  obtain ⟨_, r⟩ := sole_reads (l := l) (k := k) hl
  exact ⟨_, Rows.reads_atop (Λ := sole l k last) (data := (·.1.2.2.2.2.1)) ⟨r.host, r.weigh⟩,
    Rows.credit_atop (Λ := sole l k last) (Inv := Bare) (φ := paid) (w := 3078) (e := 1) a b c
      (d := Sum.elim (fun _ => false) fun _ => true) (fun _ => sole_credit hl) (fun _ => rfl) hw h⟩
theorem owed_hashed : Owed (hashed l k last) (free l k last) (fun _ => false) (fun t => (t.2.lines 0).2.1.2.2.2.2.1) Unset
    (fun _ => 1) 18468 7 :=
  let ⟨_, r, u⟩ := open_atop (l := l) (k := k) hl (e := fun p a t => (hashed l k last).last a (some p, t)) (W := 18468)
    le_rfl fun _ _ _ => trivial
  DigestLayer.OnKeys.owed_atop (Λ := sole l k last) (data := fun t => (t.lines 0).2.1.2.2.2.2.1) (Inv := (Steady Bare ·.lines))
    (φ := (Rows.sum paid ·.lines)) r u fun _ h => (h 0).1.2 (h 0).2
theorem code_credit : Credit (code l k last) (net l k last).free (Sum.elim (fun _ => true) fun _ => true)
    (Steady Bare ·.2.lines) (30 * Rows.sum paid ·.2.lines) (30 * 21546) (30 * 7) := by
  obtain ⟨-, -, u⟩ := open_atop (l := l) (k := k) hl (e := fun p a t => (digests l k last).last a (p, t))
    (W := 21546) (by omega) fun p a t =>
      Law.calls_mono (Rows.last_calls (Λ := sole l k last) (φ := paid) (l := 1024) (sole_last hl) false a (p, t)) (by dsimp only; omega)
  have up {β : Type} {g : Prog (Empty ⊕ (digests l k last).Z) (Common.Two Nothing (digests l k last).V) β} {P : β → Prop} {j}
      (h : Law.Spends (Sum.elim (fun _ => false) fun _ => true) g j fun b _ => P b) :
      Law.Spends (Sum.elim (fun _ => true) fun _ => true) ((raise g).via (typed l k last)) (30 * j) fun b _ => P b :=
    spends_via (c := fun _ => true) (typed_calls l k last) (one_mul j ▸ spends_via (k := 1)
      (fun | .inl z => z.elim | .inr z => ⟨le_rfl, fun _ => trivial⟩) h)
  refine ⟨fun p => (up (u.first p)).imp fun _ _ h => ⟨h.1, Nat.mul_le_mul_left _ h.2⟩, fun c t e ht => ?_,
    fun a t ht => Made.calls_of_spends (mul_add 30 _ _ ▸ up (Law.calls_iff.1 (u.last a t ht)))⟩
  by_cases ok : Plain l k last c
  · rw [code_of l k last ok t rfl]
    exact (up (u.host c t e ht)).imp fun _ _ h => ⟨h.1, (Nat.mul_le_mul_left 30 h.2).trans_eq (mul_add ..)⟩
  · obtain ⟨rho, h⟩ := not_forall.1 ok
    cases not_not.1 h
    exact (e rfl).elim

omit hl in
variable (k) in
def inside : ℕ := 2071236 + 510 * k.c + making k
omit hl in
theorem inside_eq : Owes.step (k.N.count + Fintype.card (Pairwise.OnHosts.Slot k.N)) k.c (0 * max 1 1 + 1 * (30 * 21546))
    (30 * 21546) = inside k ∧ 30 * 7 + 2 * (1 * (30 * 7)) = 630 := by
  simp only [Owes.step, most_true, inside, Parts.Sizes.Solvers.making]
  exact ⟨by ring, trivial⟩
variable (hc : k.K.Costs k.c) (hB : k.K.Blank)
include hc hB
theorem owed_keys (o₂ o₃) :
    (∀ c, Owed (kem l k last c) (KemCode.marks Up.isOra) Sum.isRight (values ·.2.2.2.1) Unset (fun j => max (max j 1) j)
      (inside k) 630) ∧
    Owed (table l k last) (KemCode.marks Up.isOra) o₂ (values ·.2.2.2.1) Unset (fun _ => 1) (inside k) 630 ∧
    Owed (pair l k last) (KemCode.marks Up.isOra) o₃ (values ·.2.2.2.1) Unset (fun _ => 1) (inside k) 630 ∧
    Owed (linked l k last) (KemCode.marks Up.isOra) (fun _ => false) (values ·.2.2.2.1) Unset (fun _ => 1) (inside k)
      630 := by
  obtain ⟨_, r⟩ := code_reads l k last
  have u := code_credit (l := l) (k := k) hl
  have f (z : (code l k last).σ) (h : Steady Bare z.2.lines) : Unset (values z) := (h 0).1.2 (h 0).2
  rw [← (inside_eq (k := k)).1, ← (inside_eq (k := k)).2]
  exact ⟨fun c => Owes.toKem_owed hc r u f refit_keeps costs hB c, Owes.toTable_owed hc r u f refit_keeps costs hB _,
    Owes.toPair_owed hc r u f refit_keeps costs hB _, Owes.keyed_owed hc r u f refit_keeps costs hB⟩
end MoulinUnaided.Whole.Real.Solvers
