import Gyre.Party.Many.Proof.Gifts
import Gyre.Party.Many.Proof.DeliverClaimsNeat
/-! # The vector of gifts, by party and by number

The typed program of a resharing lays the gifts out by party, and the code by the numbers of the new record. All else is alike. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup Party Plan View Event Suite)
open Gyre.Records.Typed (Duty everyone)
open Gyre.Reshare (slice moveRest)
variable {p : Setup} {π : Records.Primitives}

/-- The plan in which each vector that goes to the coordinator is laid out by `f`. -/
def relay (f : List Fq → List Fq) : Plan Fq → Plan Fq
  | .sum v k => .sum v fun o => relay f (k o)
  | .coin k => .coin fun r => relay f (k r)
  | .echo k => .echo (relay f k)
  | .show v n k => .show v n fun o => relay f (k o)
  | .tell v k => .tell (f v) (relay f k)
  | .lock k => .lock (relay f k)
  | .ask k => .ask fun m => relay f (k m)
  | .store rho t s1 => .store rho t s1
  | .stop => .stop
/-- The gifts in the order of numbers. -/
def laid (d : Duty p π) (u : List Fq) : List Fq := match d.job with
  | .reshare .. => (everyone d.next.com).flatMap (slice u)
  | _ => u
/-- The program of a typed process as the code runs it. -/
def code (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (t : Records.Typed.Proc p π) (B : Records.Typed.Batch p π) (V : Records.Typed.Seen p) : Plan Fq :=
  relay (laid t.duty) (t.plan Γ H E B V)

variable {f : List Fq → List Fq} {c : Plan Fq}
theorem relay_id (h : ∀ u, f u = u) (c : Plan Fq) : relay f c = c := by
  induction c <;> simp_all only [relay]
theorem relay_pre (c : Plan Fq) (e : Event p) : (relay f c).pre e = relay f (c.pre e) := by cases c <;> cases e <;> rfl
theorem relay_settle (c : Plan Fq) : (relay f c).settle = (relay f c.settle.1, c.settle.2) := by cases c <;> rfl
theorem relay_front (c : Plan Fq) : (relay f c).front.1 = c.front.1 := by cases c <;> rfl
theorem relay_front' (h : c.front.1 ≠ 4) : (relay f c).front = c.front := by cases c <;> first | rfl | exact absurd rfl h
theorem relay_shownAt (c : Plan Fq) (l n) : shownAt (relay f c) l n = shownAt c l n := by cases c <;> rfl
theorem relay_arrive (c : Plan Fq) (l n) : arrive (relay f c) l n = (relay f (arrive c l n).1, (arrive c l n).2) := by
  simp only [arrive, relay_settle, relay_shownAt]
theorem relay_marks (c : Plan Fq) (V : View p) : marks (relay f c) V = (relay f (marks c V).1, (marks c V).2) := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih => simp only [marks_append, ih, List.foldl_cons, List.foldl_nil, advance, relay_pre, relay_arrive]
theorem relay_tame (h : Tame c) : Tame (relay f c) := by
  induction c with
  | tell v k ih => exact ⟨by rw [relay_front]; exact h.1, ih h.2⟩
  | lock k ih => exact ⟨by rw [relay_front]; exact h.1, ih h.2⟩
  | echo k ih => exact ih h
  | store | stop => trivial
  | sum _ _ ih | «show» _ _ _ ih | coin _ ih | ask _ ih => exact fun o => ih o (h o)
theorem relay_moveRest (v : List Fq) : relay f (moveRest v) = moveRest (f v) := rfl
theorem tame_code (Γ : Suite) (H E) (t : Records.Typed.Proc p π) (B V) : Tame (code Γ H E t B V) := relay_tame (tame_program ..)
theorem arrive_code (Γ : Suite) (H E) (t : Records.Typed.Proc p π) (B V) : arrive (code Γ H E t B V) false 0 = (code Γ H E t B V, false, 0) := by
  rw [code, relay_arrive, Records.Typed.Proc.plan, arrive_program]
theorem laid_plain {d : Duty p π} (h : ∀ a n, d.job ≠ .reshare a n) (u) : laid d u = u := by
  unfold laid; split; exacts [absurd ‹_› (h _ _), rfl]
/-- Outside a resharing the code runs the typed program. -/
theorem code_plain {Γ : Suite} {H E} {t : Records.Typed.Proc p π} (h : ∀ a n, t.duty.job ≠ .reshare a n) (B V) : code Γ H E t B V = t.plan Γ H E B V :=
  relay_id (laid_plain h) _
/-- In a resharing it sends the gifts in the order of numbers. -/
theorem code_reshare {Γ : Suite} {H E} {t : Records.Typed.Proc p π} {a n all} (h : t.duty.job = .reshare a n)
    (e : (everyone t.duty.next.com).map (num t.duty.next.com) = all) (B V) : code Γ H E t B V =
    if 1280 * t.duty.next.com.f ≤ t.duty.rows B.M * (#V.D - t.duty.who.com.f) then
      moveRest (all.flatMap (gift t.duty.next.com.f t.s1 (Reshare.tape t.duty.who.com V.D t.points))) else .stop := by
  simp only [code, Records.Typed.Proc.plan, Duty.kind, h, Reshare.program_reshare]
  split_ifs
  · rw [relay_moveRest, ← gifts_relaid e]; simp only [laid, h]
  · rfl
/-- A resharing sends its gifts after the lock, and stops. -/
theorem reshare_tell {Γ : Suite} {H E} {t : Records.Typed.Proc p π} {a n} (h : t.duty.job = .reshare a n) {B V} {W : View p} {u k l}
    (e : (t.plan Γ H E B V).run W = (.tell u k, l)) :
    k = .stop ∧ l = true ∧ u = Reshare.gifts t.duty.next.com t.s1 (Reshare.tape t.duty.who.com V.D t.points) := by
  simp only [Records.Typed.Proc.plan, Duty.kind, h, Reshare.program_reshare] at e
  split_ifs at e
  · rcases Reshare.moveRest_run _ W with q | q | q | ⟨-, -, q⟩ <;> rw [q.2] at e <;> cases e
    exact ⟨rfl, rfl, rfl⟩
  · rw [Plan.stop_run] at e; cases e
end Gyre.Party.Many
