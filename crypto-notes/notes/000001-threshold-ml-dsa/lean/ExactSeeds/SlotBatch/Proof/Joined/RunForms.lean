import ExactSeeds.SlotBatch.Proof.Joined.RelNames
import ExactSeeds.SlotRuns.Proof.SumsReadsView
/-! The forms, rows and checks of one attempt under other names. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common
open SlotRuns SlotRuns.Engine
open SlotRuns.Proof.Setup.Congr (Gated not_gated)

variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s s' : G.Seen} {one : Bool} {c : Rg}

section Fields
variable (h : nameless s' = nameless s)
include h
theorem same_tag : s'.tag = s.tag := (congrArg Seen.tag h :)
theorem same_lay : s'.lay = s.lay := (congrArg Seen.lay h :)
theorem same_gateAt : s'.gateAt = s.gateAt := (congrArg Seen.gateAt h :)
theorem same_ct : s'.ct = s.ct := (congrArg Seen.ct h :)
theorem same_c : s'.c = s.c := (congrArg Seen.c h :)
theorem same_doubt : s'.doubt = s.doubt := (congrArg Seen.doubt h :)
theorem same_got : s'.got = s.got := (congrArg Seen.got h :)
theorem same_wt : s'.wt = s.wt := (congrArg Seen.wt h :)
theorem same_z : s'.z = s.z := (congrArg Seen.z h :)
theorem same_home : s'.home = s.home := by
  funext c x
  rcases c with _ | _ | _ <;> cases x <;> simp only [Seen.home, same_lay h, same_gateAt h]
end Fields

variable (φ : ℕ → ℕ)
/-- What a party holds on an attempt, under the numbers `φ` and with the gate `g`. -/
def renamed (s : G.Seen) (g : Name) : G.Seen :=
  { s with name := onName φ s.name, kept := onName φ s.kept, fresh := onName φ s.fresh, gate := g }
/-- A hand read under the numbers `φ`. -/
def pull (v : G.Hand) : G.Hand := ⟨fun c w => v.wire c (onWire φ c w), v.mask⟩
variable {φ}
theorem eq_renamed (h : nameless s' = nameless s) (n : s'.name = onName φ s.name) (k : s'.kept = onName φ s.kept)
    (f : s'.fresh = onName φ s.fresh) : s' = renamed φ s s'.gate := by
  cases s; cases s'
  cases h; cases n; cases k; cases f
  rfl

namespace Renaming
variable {g : Name} (v : G.Hand) (p : G.Hands)
theorem owner (P : Part) : (renamed φ s g).owner P = onName φ (s.owner P) := by cases P <;> rfl
theorem shifts : (renamed φ s g).shifts v = s.shifts (pull φ v) := by funext P; cases P <;> rfl
theorem inner (x n) : (renamed φ s g).inner v x n = s.inner (pull φ v) x n := by
  simp only [Seen.inner, shifts, owner]; rfl
theorem markPair (x i) : (renamed φ s g).markPair v x i = s.markPair (pull φ v) x i := by
  simp only [Seen.markPair, owner]; rfl
theorem nonceWire (i) : (renamed φ s g).nonceWire i = onWire φ .long (s.nonceWire i) := by
  unfold Seen.nonceWire
  split_ifs <;> rfl
theorem nonce : (renamed φ s g).nonce v = s.nonce (pull φ v) := by funext i; simp only [Seen.nonce, nonceWire]; rfl
theorem cross (early : Bool) : ∀ c x, (renamed φ s g).cross v early c x = s.cross (pull φ v) early c x
  | .two, .top .. => rfl
  | .two, .mark x => by simp only [Seen.cross, markPair]
  | .short, .fetch .. => inner ..
  | .short, .shift x => by simp only [Seen.cross, inner, owner]; rfl
  | .long, _ => rfl
theorem masked : ∀ c x, v.masked c x = (pull φ v).masked c x
  | .two, _ => rfl
  | .short, .fetch .. => rfl
  | .short, .shift _ => rfl
  | .long, _ => rfl
theorem line : ∀ c x, (Gated c x → g = onName φ s.gate) → (renamed φ s g).line A v c x = s.line A (pull φ v) c x
  | .two, .top .., _ => rfl
  | .two, .mark x, _ => by simp only [Seen.line, owner]; rfl
  | .short, .fetch .., _ => rfl
  | .short, .shift x, _ => by simp only [Seen.line, owner]; rfl
  | .long, .low k, e => by rw [e trivial]; simp only [Seen.line, nonce]; rfl
  | .long, .band k, e => by rw [e trivial]; rfl
  | .long, .release i, _ => by simp only [Seen.line, nonce]; rfl
theorem known : ∀ c x, (renamed φ s g).known c x = s.known c x
  | .two, _ => rfl
  | .short, _ => rfl
  | .long, x => by cases x <;> rfl
theorem home : (renamed φ s g).home = s.home := same_home rfl
theorem slot (c x c' w) : (renamed φ s g).slot c x c' (onWire φ c' w) = s.slot c x c' w := by
  have : (renamed φ s g).apart c' (onWire φ c' w) = s.apart c' w := by rcases c' with _ | _ | _ <;> cases w <;> rfl
  simp only [Seen.slot, home, this]
theorem only (c x t) : pull φ ((renamed φ s g).only p c x t) = s.only (fun n => pull φ (p n)) c x t := by
  simp only [pull, Seen.only, slot]
theorem less (c x e t) (k : Gated c x → g = onName φ s.gate) :
    (renamed φ s g).less A p c x e t = s.less A (fun n => pull φ (p n)) c x e t := by
  simp only [Seen.less, line _ c x k, only, home, known, ← masked]
theorem crossAt (e c x t) : (renamed φ s g).crossAt p e c x t = s.crossAt (fun n => pull φ (p n)) e c x t := by
  simp only [Seen.crossAt, home, cross]
theorem part (c x) (k : Gated c x → g = onName φ s.gate) :
    (renamed φ s g).part A p c x = s.part A (fun n => pull φ (p n)) c x := by
  funext t; simp only [Seen.part, crossAt, less p c x _ t k]
theorem rest (c x t) (k : Gated c x → g = onName φ s.gate) :
    (renamed φ s g).rest A p c x t = s.rest A (fun n => pull φ (p n)) c x t := less p c x _ t k
theorem row (c x t) (k : Gated c x → g = onName φ s.gate) :
    (renamed φ s g).row A p c x t = s.row A (fun n => pull φ (p n)) c x t := by
  simp only [Seen.row, crossAt, rest p c x t k]
theorem factors (t) : ∀ c x, (renamed φ s g).factors p t c x = s.factors (fun n => pull φ (p n)) t c x
  | .two, (x, i) => by simp only [Seen.factors, markPair]; rfl
  | .short, .inl ⟨T, i⟩ => by simp only [Seen.factors, shifts, owner]; rfl
  | .short, .inr ⟨x, n⟩ => by simp only [Seen.factors, owner]; rfl
theorem batch (n : c ≠ .long) : (renamed φ s g).batch A p one c = s.batch A (fun n => pull φ (p n)) one c := by
  simp only [Seen.batch, factors, fun x t => rest (A := A) (g := g) (s := s) (φ := φ) p c x t fun k => absurd k (not_gated n x)]
  rfl
theorem folded (n : c ≠ .long) : ∀ t, (renamed φ s g).folded A p one c t = s.folded A (fun n => pull φ (p n)) one c t
  | 0 => batch p n
  | t + 1 => by simp only [Seen.folded, folded n t]; rfl
theorem term_level (n : c ≠ .long) (t m) :
    (renamed φ s g).term A p one (.level c t m) = s.term A (fun n => pull φ (p n)) one (.level c t m) := by
  funext a; simp only [Seen.term, folded p n]; rfl
theorem term_opened (n : c ≠ .long) (t) :
    (renamed φ s g).term A p one (.opened c t) = s.term A (fun n => pull φ (p n)) one (.opened c t) := by
  funext a; simp only [Seen.term, folded p n]
theorem tested {k : Check} (e : ∀ x : Place Γ.σ c, Covers (Γ.fast && one) k c x → Gated c x → g = onName φ s.gate) (w i) :
    (renamed φ s g).tested A p one k w c i = s.tested A (fun n => pull φ (p n)) one k w c i := by
  funext a
  unfold Seen.tested
  by_cases f : Folds Γ k c
  · rw [if_pos f, if_pos f, folded p f.2.2]; rfl
  · rw [if_neg f, if_neg f]
    exact if_congr Iff.rfl (sum_congr rfl fun x hx => by rw [row p c x a (e x (mem_filter.1 hx).2)]) rfl
end Renaming
end ExactSeeds.SlotBatch.Joined.Proof
