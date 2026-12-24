import MoulinTables.Proof.Three
import MoulinTables.Proof.Late.Cells
import MoulinTables.Proof.Late.Sound
import MoulinTables.Proof.Late.Shift

/-! # The game in which kits and coins are drawn late, and nonces early -/
noncomputable section
namespace MoulinTables.Late
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {m : ℕ} (N : Counts) (ball : Seed → Out) (key : Key)

/-- The hidden piece of `r` that a true reply fixes. -/
def hid (r : Cover m) (x : Pair) : Fin 256 → Short := (fun i => (product x key.2 i : Short)) - ∑ U, r.known U - r.reply
/-- The hidden piece of `r̂` that `D` fixes. -/
def pin (n : Nonce m) (φ : Face m) (c : Chal) (D : Fp) : Fp := D - statistic key.2 n c - ∑ U, (φ.known U).1 - widened φ.reply
/-- The hidden `υ` and the coin. -/
def inner : PMF (Fp × ℕ × ℕ) := do pure (← unif Fp, ← Row.three.coin)
def passes (n : Nonce m) (φ : Face m) (c : Chal) (D : Fp) : ℝ≥0∞ :=
  inner.toOuterMeasure {y | (Kit.mk φ (pin key n φ c D, y.1) y.2).Passes .three (index m D)}
/-- The summed noise on the coset of `Ω`. -/
def noise (v : Moves) (x : Pair) (Ω : Vec 6 Fq) : PMF Pair := (smoothed .three v.offset x).bind fun z => given (v.rest .three z) (image key.1.2 · = Ω)
abbrev Nonces (p : Profile) := Name → Nonce p.seeds
/-- The reply to a verdict. -/
def shown (n : Nonce m) (c : Chal) (b : Prop) : Option (Vec 5 Fq) := if b then some (n.mask + modq (scale c key.2.1)) else none

def mid : (x : Ask p) → Seen₃ p × Nonces p → PMF (x.Shown × Option (Seen₃ p × Nonces p))
  | .key, u => .pure ((some key.pub, []), some (u.1.note .key (some key.pub), u.2))
  | .nonce a v, u => Row.three.table.bind fun x => (unif (Fin 256 → Short)).bind fun r => (unif (Vec 5 Fq)).map fun μ =>
      let e := (fun i => (product x key.2 i : Short)) - ∑ U, v U - r
      ((e, []), some (u.1.note (.nonce a v) ⟨v, e⟩, update u.2 a ⟨⟨v, e⟩, x, r, μ⟩))
  | .kit κ v, u => (unif ((Fin p.seeds → Fp) × Dial)).map fun r => ((r, []), some (u.1.note (.kit κ v) ⟨fun U => (v U, r.1 U), r.2⟩, u.2))
  | .coin n, u => .pure (((), []), some (u.1.note (.coin n) (), u.2))
  | .commit a C split, u => (unif (Vec 5 Fq)).bind fun e => (unif (Vec 6 Fq)).bind fun Ω => (noise key (split.moves C a) (u.2 a).x Ω).map fun y =>
      (((e, Ω - key.1.2.app e), []), some (u.1.note (.commit a (split.moves C a)) (e, Ω - key.1.2.app e),
        update u.2 a { u.2 a with mask := modq y.1 - e }))
  | .plus κ l i, u => (u.1.plus κ l i).map fun y => ((y, []), some (u.1.note (.plus κ l i) y, u.2))
  | .complete l, u => (unif Toss).bind fun κ => if u.1.Guessed κ l then .pure ((κ, []), none) else
      (openAll ball key.1.2 l l.positions).map fun w => ((κ, w.1), some (u.1.note (.complete l) κ w.2, u.2))
  | .mask a κ c, u => (unif Fp).map fun D => ((D, []), some (u.1.note (.mask a κ c) D, u.2))
  | .verdict a κ c D, u => (biased (passes key (u.2 a) (u.1.face κ) c D)).map fun b : Bool =>
      ((shown key (u.2 a) c b, []), some (u.1.note (.verdict a κ c D) (shown key (u.2 a) c b), u.2))

/-- The late game on the vault's calls. -/
def last (x : Ask p) (s : Seen₃ p) : PMF (x.Shown × Option (Seen₃ p)) :=
  (lateAnswer ball key.pub (keyed _ key.2) x.use s).map fun r => ((x.down r.1.1, r.1.2), r.2)
theorem through_late : through (late (p := p) N ball key.pub (keyed _ key.2)) =
    guarded (fun (x : Ask p) (s : Seen₃ p) => s.Allows N x.use) (fun x => (x.refuse, [])) (last ball key) := by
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
theorem last_next {x : Ask p} {s : Seen₃ p} {r} (hr : r ∈ (last ball key x s).support) {t} (ht : t ∈ r.2) : ∃ y o, t = s.note x.use y o := by
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact late_next hr' ht

end MoulinTables.Late
