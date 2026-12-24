import LargeTables.Proof.Signer.Late.Number
import LargeTables.Proof.Signer.Late.Sound
import MoulinTables.Proof.Late.Cells
import MoulinTables.Proof.Late.Shift

/-! # The game in which kits and coins are drawn late, and nonces early -/
noncomputable section
namespace LargeTables.Signer.Late
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} (N : Counts) (ball : Seed → Out) (key : Key)

/-- A nonce with its mask μ. -/
structure Nonce where (x : Pair) (mask : Vec 5 Fq)
def passes (x : Pair) (c : Chal) (D : Long) : ℝ≥0∞ := inner.toOuterMeasure {y | (kitAt key.2 x c D y.1 y.2).Passes (index D)}
/-- The summed noise on the coset of Ω. -/
def noise (v : Moves) (x : Pair) (Ω : Vec 6 Fq) : PMF Pair := (smoothed .three v.offset x).bind fun z => given (v.rest .three z) (image key.1.2 · = Ω)
abbrev Nonces := Name → Nonce
/-- The reply to a verdict. -/
def shown (n : Nonce) (c : Chal) (b : Prop) : Option (Vec 5 Fq) := if b then some (n.mask + modq (scale c key.2.1)) else none
theorem chance_eq (x : Pair) (c : Chal) (D : Long) : large.chance key.2 x () () c D = passes key x c D := by
  simp only [passes, ← mean_ind, mean_inner, mean_bind', mean_pure']

def mid : (x : Ask p) → Seen₁ p × Nonces → PMF (x.Shown × Option (Seen₁ p × Nonces))
  | .key, u => .pure ((some key.pub, []), some (u.1.note .key (some key.pub), u.2))
  | .nonce a, u => Row.three.table.bind fun x => (unif (Vec 5 Fq)).map fun μ => (((), []), some (u.1.note (.nonce a ()) (), update u.2 a ⟨x, μ⟩))
  | .kit κ, u => .pure (((), []), some (u.1.note (.kit κ ()) (), u.2))
  | .coin n, u => .pure (((), []), some (u.1.note (.coin n) (), u.2))
  | .commit a C split, u => (unif (Vec 5 Fq)).bind fun e => (unif (Vec 6 Fq)).bind fun Ω => (noise key (split.moves C a) (u.2 a).x Ω).map fun y =>
      (((e, Ω - key.1.2.app e), []), some (u.1.note (.commit a (split.moves C a)) (e, Ω - key.1.2.app e),
        update u.2 a { u.2 a with mask := modq y.1 - e }))
  | .plus κ l i, u => (u.1.plus κ l i).map fun y => ((y, []), some (u.1.note (.plus κ l i) y, u.2))
  | .complete l, u => (unif p.Toss).bind fun κ => if u.1.Guessed κ l then .pure ((κ, []), none) else
      (openAll ball key.1.2 l l.positions).map fun w => ((κ, w.1), some (u.1.note (.complete l) κ w.2, u.2))
  | .number a κ c, u => (unif Long).map fun D => ((D, []), some (u.1.note (.mask a κ c) D, u.2))
  | .verdict a κ c D, u => (biased (passes key (u.2 a).x c D)).map fun b : Bool =>
      ((shown key (u.2 a) c b, []), some (u.1.note (.verdict a κ c D) (shown key (u.2 a) c b), u.2))

/-- The late game on the vault's calls. -/
def last (x : Ask p) (s : Seen₁ p) : PMF (x.Shown × Option (Seen₁ p)) :=
  (lateAnswer ball key.pub (keyed _ key.2) x.use s).map fun r => ((x.down r.1.1, r.1.2), r.2)
theorem through_late : through (late (p := p) N ball key.pub (keyed _ key.2)) =
    guarded (fun (x : Ask p) (s : Seen₁ p) => s.Allows N x.use) (fun x => (x.refuse, [])) (last ball key) := by
  funext x s
  rcases s with _ | s
  · exact PMF.pure_map ..
  · simp only [through, late, guarded]
    split_ifs
    · rfl
    · exact PMF.pure_map ..

variable {ball key}
/-- Each call notes its reply in the record. -/
theorem late_next {F : Form} {k test} {x : Use F p} {s : Seen F p} {r} (hr : r ∈ (lateAnswer ball k test x s).support) {t} (ht : t ∈ r.2) :
    ∃ y o, t = s.note x y o := by
  have plain {l : PMF x.Reply} {r : x.Shown × Option (Seen F p)} (hr : r ∈ (l.map fun r => ((r, []), some (s.note x r))).support) (ht : t ∈ r.2) :
      ∃ y o, t = s.note x y o := by
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨y, [], (Option.some.inj ht).symm⟩
  cases x with
  | complete l =>
    obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    split_ifs at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr] at ht; cases ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨κ, w.2, (Option.some.inj ht).symm⟩
  | _ => exact plain hr ht
theorem last_next {x : Ask p} {s : Seen₁ p} {r} (hr : r ∈ (last ball key x s).support) {t} (ht : t ∈ r.2) : ∃ y o, t = s.note x.use y o := by
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact late_next hr' ht

end LargeTables.Signer.Late
