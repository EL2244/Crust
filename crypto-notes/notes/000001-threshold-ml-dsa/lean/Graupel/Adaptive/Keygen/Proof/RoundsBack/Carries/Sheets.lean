import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Flow
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Base
import Graupel.Adaptive.Keygen.Proof.Wire.LaysStore
/-! # The pads carry the move: two tables that differ on pads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Graupel.Keygen.Whole (Padded Public Stream)
open Graupel.Keygen.Whole.Order (Grows)
open Graupel.Keygen.Whole.Mirror (map_same with_left)
open Graupel.Keygen.Links (Tools Lines Peer)
open Wire (Notes note noting Note)
open Back.Gather (Low low low_left low_right known)
open Back.Gather.Carry (bind_one)
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {α : Type}

/-! ## Single calls -/
abbrev Spot (Λ : Tools) := Λ.Paired Λ.Name Λ.Hist
abbrev Sheet (Λ : Tools) (U : Back.Under T N F) := Notes Λ × Low U
theorem sheets_left (x) (t : Sheet Λ U) : sheets U (.inl x) t = (low U x t.2).map fun r => (r.1, t.1, r.2) := by
  simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem read_none {z} {t : Sheet Λ U} (e : t.1 z = none) :
    sheets U (.inr (.read z)) t = (Wire.Cell.law Λ (.inr z)).map fun y => (y, update t.1 z (some y), t.2) := by
  simp only [sheets, under, noting, e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem read_some {z y} {t : Sheet Λ U} (e : t.1 z = some y) : sheets U (.inr (.read z)) t = .pure (y, t) := by
  simp only [sheets, under, noting, e, Option.elim_some, lawWith_pure, PMF.pure_map]
theorem sheets_write (z y) (t : Sheet Λ U) : sheets U (.inr (.write z y)) t = .pure ((), update t.1 z y, t.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
theorem sheets_fill (z y) (t : Sheet Λ U) : sheets U (.inr (.fill z y)) t =
    .pure ((t.1 (.inr (.inl z))).getD y, update t.1 (.inr (.inl z)) (some ((t.1 (.inr (.inl z))).getD y)), t.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
/-- No call below takes back a fixed answer. -/
theorem low_grows (keep : Retains U) (x) (l : Low U) : ∀ r ∈ (low U x l).support, Grows (known P l) (known P r.2) := by
  intro r hr
  rcases x with x | z
  · rw [low_left] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rintro (z | (ω | ω | ω)) a e
    exacts [keep _ _ y hy _ _ e, e, e, e]
  · rw [low_right] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨g, -⟩ := Keygen.Whole.Order.ro_keeps Stream.dist hy
    rintro (z' | (ω | ω | ω)) a e
    · exact e
    all_goals
      simp only [known] at e ⊢
      split_ifs at e ⊢
      exacts [e, g _ _ e]
theorem low_calm {x} (n : ∀ i, x ≠ .inl (.inl (.inl (.corrupt i)))) (l : Low U) : ∀ r ∈ (low U x l).support, U.fallen r.2.2 = U.fallen l.2 := by
  intro r hr
  rcases x with x | z
  · rw [low_left] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact U.keeps _ _ (fun i e => n i (congrArg _ e)) y hy
  · rw [low_right] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl

/-! ## The relation -/
def IsPad : Spot Λ → Prop | (_, _, _, .pad ..) => True | _ => False
def plus (x : Padded) (y : Lines) : Lines := (y.1 + x, y.2)
theorem plus_zero (y : Lines) : plus 0 y = y := Prod.ext (add_zero _) rfl
/-- The first table is the second one with G added to the pads of pairs. -/
structure Pair (G : Spot Λ → Padded) (a b : Sheet Λ U) : Prop where
  pairs : ∀ z, a.1 (.inr (.inl z)) = (b.1 (.inr (.inl z))).map (plus (G z))
  others : ∀ z, (∀ c, z ≠ .inr (.inl c)) → a.1 z = b.1 z
  low : a.2 = b.2
variable (P) in
/-- From b to b', the pads outside S stay, no pad is taken back, the fixed answers grow, and nobody falls. -/
structure Later (S : Spot Λ → Prop) (b b' : Sheet Λ U) : Prop where
  pads : ∀ z, IsPad z → ¬ S z → b'.1 (.inr (.inl z)) = b.1 (.inr (.inl z))
  keeps : ∀ z, IsPad z → b.1 (.inr (.inl z)) ≠ none → b'.1 (.inr (.inl z)) ≠ none
  grows : Grows (known P b.2) (known P b'.2)
  calm : U.fallen b'.2.2 = U.fallen b.2.2
variable {G : Spot Λ → Padded} {S : Spot Λ → Prop} {a b b' b'' : Sheet Λ U}
theorem Later.refl : Later P S b b := ⟨fun _ _ _ => rfl, fun _ _ => id, .refl _, rfl⟩
theorem Later.trans (u : Later P S b b') (v : Later P S b' b'') : Later P S b b'' :=
  ⟨fun z p n => (v.pads z p n).trans (u.pads z p n), fun z p e => v.keeps z p (u.keeps z p e), u.grows.trans v.grows, v.calm.trans u.calm⟩
theorem Later.mono {S' : Spot Λ → Prop} (u : Later P S b b') (e : ∀ z, S z → S' z) : Later P S' b b' :=
  ⟨fun z p n => u.pads z p fun s => n (e z s), u.keeps, u.grows, u.calm⟩
theorem Pair.pair (e : Pair G a b) (c : Spot Λ) {y y' : Lines} (v : y = plus (G c) y') :
    Pair G (update a.1 (.inr (.inl c)) (some y), a.2) (update b.1 (.inr (.inl c)) (some y'), b.2) := by
  refine ⟨fun c' => ?_, fun z n => ?_, e.low⟩ <;> dsimp only
  · by_cases q : c' = c
    · subst q; rw [update_self, update_self, v]; rfl
    · have q' : (Sum.inr (Sum.inl c') : Wire.Spot ⊕ Wire.Secret Λ) ≠ .inr (.inl c) := fun u => q (by cases u; rfl)
      rw [update_of_ne q', update_of_ne q']; exact e.pairs c'
  · rw [update_of_ne (n c), update_of_ne (n c)]; exact e.others z n
theorem Pair.other (e : Pair G a b) {z} (n : ∀ c, z ≠ .inr (.inl c)) (y) :
    Pair G (update a.1 z (some y), a.2) (update b.1 z (some y), b.2) := by
  refine ⟨fun c => ?_, fun c m => ?_, e.low⟩ <;> dsimp only
  · rw [update_of_ne (n c).symm, update_of_ne (n c).symm]; exact e.pairs c
  · by_cases q : c = z
    · subst q; rw [update_self, update_self]
    · rw [update_of_ne q, update_of_ne q]; exact e.others c m
theorem later_update (z y) (n : ∀ c, z = .inr (.inl c) → IsPad c → S c) : Later P S b (update b.1 z (some y), b.2) := by
  refine ⟨fun c p s => update_of_ne (fun q => s (n c q.symm p)) .., fun c _ e => ?_, .refl _, rfl⟩
  dsimp only
  by_cases q : Sum.inr (Sum.inl c) = z
  · subst q; rw [update_self]; nofun
  · rwa [update_of_ne q]
/-- A read of a stream of a pair. -/
theorem read_both (c : Spot Λ) (s : IsPad c → S c) (e : Pair G a b) :
    Coupled (fun r r' => r.1 = plus (G c) r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2 ∧ r'.2.1 (.inr (.inl c)) ≠ none) 1 0
      (sheets U (.inr (.read (.inr (.inl c)))) a) (sheets U (.inr (.read (.inr (.inl c)))) b) := by
  rcases u : b.1 (.inr (.inl c)) with _ | y
  · rw [read_none u, read_none ((e.pairs c).trans (by rw [u]; rfl))]
    intro φ φ' _ le
    rw [mean_map, mean_map, one_mul, add_zero]
    refine (Eq.symm (mean_unif_equiv (Equiv.addRight ((G c, 0) : Lines)) _)).trans_le (mean_mono _ fun y _ => le _ _
      ⟨Prod.ext rfl (add_zero _), e.pair c (Prod.ext rfl (add_zero _)),
        later_update _ _ fun c' q p => by cases q; exact s p, by dsimp only; rw [update_self]; nofun⟩)
  · rw [read_some u, read_some ((e.pairs c).trans (by rw [u]; rfl))]
    exact Coupled.pure ⟨rfl, e, .refl, by rw [u]; nofun⟩
/-- A call that is no fall and touches no pad. -/
def Plain : (After.Call After.ideal F T N ⊕ Stream) ⊕ Note Λ → Prop
  | .inl x => ∀ i, x ≠ .inl (.inl (.inl (.corrupt i)))
  | .inr (.read (.inr (.inl c))) | .inr (.write (.inr (.inl c)) _) | .inr (.fill c _) => ¬ IsPad c
  | .inr (.search _) => False
  | _ => True
theorem call_both (keep : Retains U) (flat : ∀ c, ¬ IsPad c → G c = 0) {x} (p : Plain x) (e : Pair G a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2) 1 0 (sheets U x a) (sheets U x b) := by
  have other {z} (n : ∀ c, z ≠ .inr (.inl c)) : Coupled (fun r r' => r.1 = r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2) 1 0
      (sheets U (.inr (.read z)) a) (sheets U (.inr (.read z)) b) := by
    rcases u : b.1 z with _ | y
    · rw [read_none u, read_none ((e.others z n).trans u)]
      exact map_same _ fun y _ => ⟨rfl, e.other n _, later_update _ _ fun c q => (n c q).elim⟩
    · rw [read_some u, read_some ((e.others z n).trans u)]; exact Coupled.pure ⟨rfl, e, .refl⟩
  rcases x with x | ((z | c | z) | ⟨z | c | z, y⟩ | ⟨c, y⟩ | z)
  · rw [sheets_left, sheets_left, e.low]
    exact map_same _ fun r hr => ⟨rfl, ⟨e.pairs, e.others, rfl⟩, fun _ _ _ => rfl, fun _ _ => id, low_grows keep _ _ r hr, low_calm p _ r hr⟩
  · exact other nofun
  · exact (read_both c (fun q => (p q).elim) e).mono (fun r r' u => ⟨by rw [u.1, flat c p, plus_zero], u.2.1, u.2.2.1⟩) le_rfl le_rfl
  · exact other nofun
  · rw [sheets_write, sheets_write]
    exact Coupled.pure ⟨rfl, e.other (fun _ q => by cases q) _, later_update _ _ nofun⟩
  · rw [sheets_write, sheets_write]
    exact Coupled.pure ⟨rfl, e.pair c (by rw [flat c p, plus_zero]),
      later_update _ _ fun c' q s => by cases q; exact (p s).elim⟩
  · rw [sheets_write, sheets_write]
    exact Coupled.pure ⟨rfl, e.other (fun _ q => by cases q) _, later_update _ _ nofun⟩
  · have same : a.1 (.inr (.inl c)) = b.1 (.inr (.inl c)) := by
      rw [e.pairs c, flat c p, show plus 0 = id from funext plus_zero, Option.map_id]; rfl
    rw [sheets_fill, sheets_fill, same]
    exact Coupled.pure ⟨rfl, e.pair c (by rw [flat c p, plus_zero]),
      later_update _ _ fun c' q s => by cases q; exact (p s).elim⟩
  · exact p.elim
/-- **Plain code** runs alike on the two tables. -/
theorem plain_both (keep : Retains U) (flat : ∀ c, ¬ IsPad c → G c = 0) {p : Lower Λ T N F α} (hp : Only Plain p) (e : Pair G a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2) 1 0 (lawWith (sheets U) p a) (lawWith (sheets U) p b) := by
  induction p generalizing a b with
  | ret x => exact Coupled.pure ⟨rfl, e, .refl⟩
  | draw l k ih => exact Keygen.Whole.Mirror.bind_same _ fun x _ => ih x (hp x) e
  | ask x k ih =>
    refine bind_one (call_both (P := P) (S := S) keep flat hp.1 e) fun r r' u => ?_
    rw [← u.1]
    exact (ih r.1 (hp.2 _) u.2.1).mono (fun _ _ v => ⟨v.1, v.2.1, u.2.2.trans v.2.2⟩) le_rfl le_rfl
/-- Code with no fall leaves the fallen parties below as they are. -/
def Calm : (After.Call After.ideal F T N ⊕ Stream) ⊕ Note Λ → Prop | .inl x => ∀ i, x ≠ .inl (.inl (.inl (.corrupt i))) | _ => True
theorem calm_law {p : Lower Λ T N F α} (hp : Only Calm p) (t : Sheet Λ U) :
    ∀ r ∈ (lawWith (sheets U) p t).support, U.fallen r.2.2.2 = U.fallen t.2.2 := by
  induction p generalizing t with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih x (hp x) t r hx
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih y.1 (hp.2 _) y.2 r hb).trans ?_
    rcases x with x | (z | ⟨z, v⟩ | ⟨z, v⟩ | z)
    · rw [sheets_left] at hy
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact low_calm hp.1 _ w hw
    · rcases u : t.1 z with _ | v
      · rw [read_none u] at hy; obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
      · rw [read_some u] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [sheets_write] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [sheets_fill] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]
    · simp only [sheets, under, noting, lawWith_pure, PMF.pure_map] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]
end Graupel.Adaptive.Keygen.RoundsBack.Carry
