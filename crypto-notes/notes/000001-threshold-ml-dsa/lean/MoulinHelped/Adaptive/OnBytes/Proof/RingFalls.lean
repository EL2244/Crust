import MoulinHelped.Adaptive.OnBytes.Proof.RingPlan
import MoulinHelped.Proof.KemRinged
import MoulinHelped.Proof.SharpSpreadBase
import Common.Hops.Proof.LawVal
/-! # A potential on the host keys and the encapsulations bounds an event of the watched ring -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The encapsulation from g to h on the coins m. -/
def capsule (x : Party G → Dig) (g h : Party G) (m : MoulinMajority.Coins) : Capsule G := let y := k.K.enc (k.K.gen (x h)).1 m
  ⟨g, h, y.1, List.ofFn y.2, List.ofFn m⟩
/-- A static kit with the same KEM, for the lemmas on one key. -/
def bare (K : Kem) : MoulinHelped.Kit ⟨0, 0, 0, 0, 0, 0, ∅, Fin.elim0, Fin.elim0, 0, fun _ => .c32, 0⟩ := ⟨K, id, 0⟩
/-- The places that are left for the pair p. -/
def left (l : List (Capsule G)) (p : Party G × Party G) : ℕ := k.r - l.countP fun c => c.sender = p.1 ∧ c.host = p.2
variable {k}
theorem left_snoc {s : Ring G} {g h : Party G} (may : s.May k g h) (m : MoulinMajority.Coins) (p : Party G × Party G) :
    left k s.made p = left k (s.made ++ [capsule k s.seeds g h m]) p + if p = (g, h) then 1 else 0 := by
  have c := may.2.2.2.2
  unfold left; rw [List.countP_append]
  by_cases e : p = (g, h)
  · subst e; simp only [capsule, List.countP_singleton, and_self, decide_true, if_true]; omega
  · have : ¬ (g = p.1 ∧ h = p.2) := fun u => e (Prod.ext u.1.symm u.2.symm)
    simp [capsule, List.countP_singleton, this, e]
theorem left_same {s : Ring G} {g h : Party G} (m m' : MoulinMajority.Coins) (p : Party G × Party G) :
    left k (s.made ++ [capsule k s.seeds g h m]) p = left k (s.made ++ [capsule k s.seeds g h m']) p := by
  simp only [left, List.countP_append, List.countP_singleton, capsule]
variable (Ψ : (Party G → Dig) → List (Capsule G) → ℝ≥0∞) {fin : Bool → Seen G → Prop}
  (last : ∀ b σ, fin b σ → 1 ≤ Ψ σ.s.seeds σ.s.made)
  (step : ∀ (s : Ring G) g h, s.May k g h → avg (unif MoulinMajority.Coins) (fun m => Ψ s.seeds (s.made ++ [capsule k s.seeds g h m])) ≤ Ψ s.seeds s.made)
  (len : ∀ y m, (k.K.enc y m).1.length = 1568)
include step len in
theorem step_falls (T : PairPoint → Stream) (x : RingCall G) (s : Ring G) {l} (u : Rg.fair l x) (F : x.Reply × Ring G → ℝ≥0∞)
    (hF : ∀ r, Rg.sized x r.1 → F r ≤ Ψ r.2.seeds r.2.made) :
    avg (fixed (V := fun _ => Stream) T (Ring.answer k true x s)) F ≤ Ψ s.seeds s.made := by
  cases x with
  | ask key y => exact (avg_pure ..).trans_le (hF _ trivial)
  | mine n y => exact (avg_pure ..).trans_le (hF _ trivial)
  | fall h => exact (avg_pure ..).trans_le (hF _ trivial)
  | theirs h ct y =>
    simp only [Ring.answer, Ring.step]
    split <;> exact (avg_pure ..).trans_le (hF _ trivial)
  | enc g h c =>
    obtain rfl : c = none := u
    simp only [Ring.answer, Ring.step]
    split_ifs with may
    · refine le_trans ?_ (step s g h may)
      refine (avg_bind ..).trans_le (avg_le_avg (p := unif MoulinMajority.Coins) fun m _ => (avg_pure ..).trans_le (hF _ ?_))
      rintro y ⟨rfl⟩; exact len ..
    · exact (avg_pure ..).trans_le (hF _ nofun)
include last step len
theorem val_falls (T : PairPoint → Stream) (p : Prog (RingCall G) RingCall.Reply Bool) : ∀ l (σ : Seen G), RingFair l p →
    val (fun x (σ : Seen G) => fixed (V := fun _ => Stream) T ((fun r => (r.1, σ.after k x r.2)) <$> Ring.answer k true x σ.s))
      (fun b σ => fixed (V := fun _ => Stream) T (pure (decide (fin b σ))) true) p σ ≤ Ψ σ.s.seeds σ.s.made := by
  induction p with
  | ret b =>
    intro l σ _; rw [val_ret]
    by_cases c : fin b σ
    · exact (PMF.coe_le_one _ _).trans (last b σ c)
    · simp [fixed_pure, c]
  | draw q f ih => intro l σ u; rw [val_draw]; exact (avg_le_avg fun b m => ih b l σ (u b m)).trans (avg_const q _).le
  | ask x f ih =>
    intro l σ u; rw [val_ask, fixed_map, avg_map]
    exact step_falls Ψ step len T x σ.s u.1 _ fun r z => ih r.1 _ (σ.after k x r.2) (u.2 _ z)
theorem watch_le {B : RingCaller G} (fair : ∀ pk, RingFair [] (B pk)) (top : avg (unif (Party G → Dig)) (Ψ · []) ≠ ⊤) :
    (watch k fin).chance B ≤ (avg (unif (Party G → Dig)) (Ψ · [])).toReal := by
  rw [watch, chance_on]
  refine ENNReal.toReal_mono top ((lazy_le _ _ (pure false) (pure false) 0 (avg (unif (Party G → Dig)) (Ψ · [])) fun T => ?_).trans (by simp [lazy_pure]))
  refine le_trans ?_ le_add_self
  rw [play, fixed_bind, bind_true]
  refine (avg_bind ..).trans_le (avg_le_avg (p := unif (Party G → Dig)) fun x _ => (avg_pure ..).trans_le ?_)
  exact (fixed_run ..).trans_le (val_falls Ψ last step len T _ [] _ (fair _))
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
