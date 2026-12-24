import Common.Hops.Proof.HiddenBase
import Rime.Estimates.Repair.Proof.ToolSpec
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Common
open Common.Hop.Key (lv cell lv_ret lv_draw lv_now lv_coin lv_cell lv_le_one avg_cell lazy_end avg_bind' avg_comm avg_const avg_mono avg_add avg_redraw)
open scoped ENNReal
variable {N P H X α σ : Type} {Y : X → Type} (places : X → List P) (pos : H → P)

abbrev Code (N H : Type) (Y : X → Type) := Prog (Many.Cell N H X) (Many.Cell.Ans Y)
def Waits (f : H → N) (l : List (H × N)) (x : X) (k : ℕ) (n : N) : Prop :=
  ∃ h, h ∉ l.map (·.1) ∧ f h = n ∧ (places x)[k]? = some (pos h)
def pick (b : Bool) (f : H → N) (l : List (H × N)) (x : X) (k : ℕ) (n : N) : N ⊕ H :=
  match l.find? fun y => y.2 = n ∧ (places x)[k]? = some (pos y.1) with
  | some y => .inr y.1
  | none => if u : b ∧ Waits places pos f l x k n then .inr u.2.choose else .inl n
def mark (b : Bool) (f : H → N) (l : List (H × N)) (x : X) (ns : List N) : List (N ⊕ H) :=
  ns.mapIdx (pick places pos b f l x)
theorem mark_same {f : H → N} {l : List (H × N)} {x : X} {ns : List N}
    (u : ¬ ∃ k n, ns[k]? = some n ∧ Waits places pos f l x k n) :
    mark places pos true f l x ns = mark places pos false f l x ns := by
  apply List.ext_getElem?; intro k
  simp only [mark, List.getElem?_mapIdx]
  cases e : ns[k]? with
  | none => rfl
  | some n =>
    show some (pick places pos true f l x k n) = some (pick places pos false f l x k n)
    unfold pick; split
    · rfl
    · rw [dif_neg (fun w => u ⟨k, n, e, w.2⟩), dif_neg (fun w => Bool.false_ne_true w.1)]
def send : (c : Many.Call N places pos) → (H → N) × List (H × N) →
    Code N H Y (c.Reply Y places pos × (H → N) × List (H × N))
  | .ask x ns, s => .ask (.point x (mark places pos false s.1 s.2 x ns)) fun y => .ret (y, s)
  | .eval x ns _, s => .ask (.point x ns) fun y => .ret (y, s)
  | .reveal h, s => .ret (match s.2.find? (·.1 = h) with
    | some p => (p.2, s)
    | none => (s.1 h, s.1, s.2 ++ [(h, s.1 h)]))
abbrev At (N : Type) (Y : X → Type) : X × List N → Type := fun p => Y p.1
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
def host : Hide.Host (Many.Call.Reply (N := N) Y places pos) (At N Y) (Many.Cell.Ans (N := N) (H := H) Y) where
  σ := (H → N) × List (H × N)
  ν := Many.Cell.law ν
  start := .draw (unif (H → N)) fun f => .ret (f, [])
  send := send places pos
  read b s p := .ask (.point p.1 (mark places pos b s.1 s.2 p.1 p.2)) .ret
  hit s p := .ret (decide (∃ k n, p.2[k]? = some n ∧ Waits places pos s.1 s.2 p.1 k n))
theorem host_ok : (host (N := N) places pos ν).Ok := by
  refine ⟨fun b s p => fun _ => trivial, fun _ _ => trivial, fun g s p e => ?_⟩
  have u : ¬ ∃ k n, p.2[k]? = some n ∧ Waits places pos s.1 s.2 p.1 k n := fun u => by
    have := congrArg (· true) e
    simp [host, fixed, u] at this
  show fixed g (.ask (.point p.1 (mark places pos true s.1 s.2 p.1 p.2)) .ret) =
    fixed g (.ask (.point p.1 (mark places pos false s.1 s.2 p.1 p.2)) .ret)
  rw [mark_same places pos u]
def world (b : Bool) : (c : Hide.Call (Many.Call N places pos) (X × List N)) → (H → N) × List (H × N) →
    Code N H Y (c.Reply (Many.Call.Reply Y places pos) (At N Y) × (H → N) × List (H × N))
  | .send c, s => send places pos c s
  | .ask p, s | .look p, s => .ask (.point p.1 (mark places pos b s.1 s.2 p.1 p.2)) fun y => .ret (y, s)
theorem answer_eq (b : Bool) : (host (N := N) places pos ν).answer b = world places pos b := by
  funext c s
  rcases c with c | p | p <;> rfl
theorem chance_eq (b : Bool) (D : Hide.Player (Many.Call.Reply (N := N) Y places pos) (At N Y) α)
    (out : α → (H → N) × List (H × N) → Bool) :
    Hide.chance (host places pos ν) b D (fun a s => .ret (out a s)) = (avg (unif (H → N)) fun f =>
      lv (Many.Cell.law ν) (world places pos b) (fun a s => Hop.indB (out a s)) D (f, []) fun _ => none).toReal := by
  unfold Hide.chance
  rw [answer_eq]
  congr 1
  refine (PMF.bind_apply ..).trans (tsum_congr fun f => congrArg _ ?_)
  exact lazy_end D out
end Rime.Estimates.Repair.ManyPf
