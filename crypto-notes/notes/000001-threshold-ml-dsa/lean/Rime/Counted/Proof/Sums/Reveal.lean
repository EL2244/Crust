import Rime.Counted.Proof.Signing.Win
import Rime.Counted.Proof.Sums.Bind
open Cost Rime.Counted.Signing
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {x : Caps} {θ : Ghost x} {φ : Fees}
open Common (digest)

def bindIn (y : Shown x) : U x.ρ x.W (Done x Seed) := opened y.1.2.2.2.1 y.2.2.1 >>= fun l => bindWith y l (y.1.2.2.2.1.find y.2.2.1.ssid)
abbrev Ask (x : Caps) := Dig × SignerSet x.G × (Fin x.ρ.n → Dig) × Masked.Wraps x.ρ × Bytes
abbrev ask (b : ℕ) : _root_.Cost.Rep (Ask x) := both (sized 514) (both (sized 6) (both (sized 2576) (both wraps (sized b))))
def revealIn (y : Stage x) (a : Tok x.ρ) (q : Ask x) : U x.ρ x.W (Done x Seed) :=
  digest fips y.1.pk q.2.2.2.2 >>= fun mu => Share.side (.s (.session y.1.gid mu q.2.1 (fun j => q.2.2.1 j) q.2.2.2.1)) >>= fun ct =>
    if y.2.2.2.2.1.bind ct then bindIn (y, a, ⟨q.2.1, mu, ct, q.2.2.1, q.2.2.2.1⟩, q.1, q.2.2.2.2) else pure (gone y)
theorem bindIn_made (x : Caps) : Made 26000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Flips E] δ θ φ b a j [Fact (j < 2 ^ 290)]
    (y : Shown x) w, y.1.2.2.2.1.group = some y.1.1 → y.1.2.1 ∈ y.2.2.1.S.1 → shows b a j y w →
    _root_.Cost.Ex E δ (beneath θ φ) w (bindIn y) (done (b + 528) a j) c (1848708000 + (x.ρ.t - 1) * φ.big + φ.req + φ.op) := by
  apply Exists.intro; refine ⟨fun E _ δ θ φ b a j _ y w e i h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    unfold bindIn
    apply within
    · apply next (Ex.from inferInstance ((opened_made x).spec E δ θ φ a j (y.1.2.2.2.1, y.2.2.1))); intro l
      exact Ex.from (bothOf inferInstance (bothOf inferInstance (Ev.into inferInstance))) fun u =>
        (bindWith_made x).spec E δ θ φ b a j (y, l.a, y.1.2.2.2.1.find y.2.2.1.ssid) u e i
    · omega
  · exact Sized.out.trans (by decide +kernel)
abbrev revealSteps (x : Caps) (φ : Fees) (b : ℕ) : ℕ := 1863800000 + 4 * b + x.ρ.t * φ.big + φ.req + φ.op + 2 * φ.call +
  (19742 + 23042 * x.ρ.K + b) * φ.bit
theorem revealIn_made (x : Caps) : Made 31000 fun c => ∀ E φ [Lends E x φ] δ θ b a j [Fact (j < 2 ^ 290)] (y : Stage x × Tok x.ρ × Ask x) w,
    b ≤ φ.β + 2 ^ 21 → y.1.2.2.2.1.group = some y.1.1 → y.1.2.1 ∈ y.2.2.2.1.1 → both (stage a j) (both tok (ask b)) y w →
    _root_.Cost.Ex E δ (beneath θ φ) w (revealIn y.1 y.2.1 y.2.2) (done (b + 528) a j) c (revealSteps x φ b) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ b a j _ y w l e i h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    have : Le 15618 (φ.β + 2 ^ 23) := ⟨by omega⟩; have : Le (b + 514) (φ.β + 2 ^ 23) := ⟨by omega⟩
    obtain ⟨t, e'⟩ : ∃ t, x.ρ.t = t + 1 := ⟨x.ρ.t - 1, by have := (row_facts _ L.row).2.1; omega⟩
    unfold revealIn
    apply within
    · apply next inferInstance; intro mu
      apply next inferInstance; intro ct
      apply branch
      · infer_instance
      · exact Ex.from (Ev.into inferInstance) fun u => (bindIn_made x).spec E δ θ φ b a j
          (y.1, y.2.1, ⟨y.2.2.2.1, mu.a, ct.a, y.2.2.2.2.1, y.2.2.2.2.2.1⟩, y.2.2.1, y.2.2.2.2.2.2) u e i
      · exact (ret evGone).mono (done_le (by omega)) le_rfl
    · simp only [revealSteps, e', Nat.add_sub_cancel]; ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev Fields (x : Caps) := Dig × SignerSet x.G × (Fin x.ρ.n → Dig) × Masked.Wraps x.ρ × Bytes × Bytes
def revealOn (y : Stage x) (q : Fields x) : U x.ρ x.W (Done x Seed) :=
  y.2.2.2.2.2.other.elim (pure (idle y)) fun o => o.2.elim
    (if o.1.1 = q.1 ∧ y.2.1 ∈ q.2.1.1 ∧ q.2.2.2.2.1.length < 256 then
      if q.2.2.1 y.2.1 = o.1.2.cm then revealIn y o.1.2 (q.1, q.2.1, q.2.2.1, q.2.2.2.1, format q.2.2.2.2.1 q.2.2.2.2.2) else pure (gone y)
    else pure (idle y)) fun _ => pure (idle y)
theorem asked_reveal (y : Stage x) (u S cms z ctx M) : asked y (.reveal u S cms z ctx M) = revealOn y (u, S, cms, z, ctx, M) := by
  obtain ⟨g, i, k, s, r, o, _ | ⟨a, _ | c⟩⟩ := y <;> try rfl
  simp only [asked, Share.request, revealOn, Option.elim]
  split_ifs <;> try rfl
  refine congrArg _ (funext fun mu => congrArg _ (funext fun ct => ?_))
  simp only [bindIn, opened]
  split_ifs <;> rfl
theorem reveal_made (x : Caps) : Made 32000 fun c => ∀ E φ [Lends E x φ] δ θ b a j [Fact (j < 2 ^ 290)] y (q : Fields x) t,
    b ≤ φ.β + 2 ^ 10 → y.2.2.2.1.group = some y.1 → stage a j y t → (code q).size ≤ b →
    _root_.Cost.Ex E δ (beneath θ φ) (pair t (code q)) (revealOn (x := x) y q) (done (b + 542) a j) c (revealSteps x φ (b + 14) + 14 * b + 10000) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ b a j _ y q t l e h g => ?_, ?_⟩
  · have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    replace g : (code q.2.2.2.2.1).size + (code q.2.2.2.2.2).size ≤ b := by obtain ⟨_, _, _, _, _, _⟩ := q; simp only [size_two] at g ⊢; omega
    have : Has _ _ t := ⟨h⟩
    have : Has (both (sized 514) (both (sized 6) (both (sized 2576) (both wraps (both (sized b) (sized b)))))) q (code q) :=
      ⟨⟨rfl, Small.out q.1⟩, ⟨rfl, Small.out q.2.1⟩, ⟨rfl, digs_size q.2.2.1⟩, ⟨rfl, Small.out q.2.2.2.1⟩, ⟨rfl, (Nat.le_add_right ..).trans g⟩,
        rfl, (Nat.le_add_left ..).trans g⟩
    have w : wd b ≤ 260 := wd_eq _ ▸ Nat.succ_le_succ (Nat.size_le.2 (by have := L.long.2; omega))
    have f {v c c' m m'} (h : Ev E v q.2.2.2.2.1 (sized b) c m) (h' : Ev E v q.2.2.2.2.2 (sized b) c' m') :=
      h.via h' fun u u' p p' => format_made.spec E b _ _ u u' p.1 p'.1 (by omega)
    unfold revealOn
    apply within
    · apply orNone inferInstance ((ret evIdle).mono (done_le (by omega)) le_rfl); intro o
      apply orNone inferInstance
      · apply given
        · infer_instance
        · intro i
          apply branch
          · infer_instance
          · exact Ex.from (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance
              (bothOf inferInstance (f inferInstance inferInstance))))))) fun u => (revealIn_made x).spec E φ δ θ (b + 14) a j
                (y, o.a.1.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1, format q.2.2.2.2.1 q.2.2.2.2.2) u (by omega) e i.2.1
          · exact (ret evGone).mono (done_le (by omega)) le_rfl
        · exact (ret evIdle).mono (done_le (by omega)) le_rfl
      · intro _; exact (ret evIdle).mono (done_le (by omega)) le_rfl
    · simp only [wd_eq, sz, show Nat.size 5 = 3 by decide] at *; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
