import RimeCapped.Levers.Proof.Rejection.FromCoreBase
import RimeCapped.Levers.Proof.Rejection.Arming
import RimeCapped.Proof.Rejection.ToSimBase
/-! # The simulator's run, step by step, and the states that match -/
noncomputable section
namespace RimeCapped.Levers.Reject.Follow
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open RimeCapped.Reject.Follow (mean_ro merged afterRead merged_after law_ask)
open scoped ENNReal
variable {ρ : Row} {σ β : Type} {h : (c : Box.Call ρ) → σ → PMF (c.Reply × σ)} {T : Bytes → Option Out} {b : σ}

theorem worth_sample (l : PMF β) (k : β → Box.Player ρ Prop) : worth h (sample l >>= k) T b = mean l fun v => worth h (k v) T b :=
  worth_draw ..
theorem worth_box (c : Box.Call ρ) (k : c.Reply → Box.Player ρ Prop) :
    worth h (Sim.box c >>= k) T b = mean (h c b) fun r => worth h (k r.1) T r.2 := worth_call ..
theorem worth_hashed (y : Bytes) (k : Out → Box.Player ρ Prop) : worth h (Sim.hash y >>= k) T b =
    mean ((T y).elim (unif Out) pure) fun o => worth h (k o) (update T y (some o)) b := worth_hash ..
/-- A program that calls H alone, run through the simulator's own calls. -/
theorem worth_own (q : P β) (k : β → Box.Player ρ Prop) : ∀ T, worth h (q.via Sim.hash >>= k) T b =
    mean (lawWith (ro fun _ => unif Out) q T) fun r => worth h (k r.1) r.2 b := by
  induction q with
  | ret a => exact fun T => (mean_pure (a, T) fun r => worth h (k r.1) r.2 b).symm
  | draw l f ih => exact fun T => (worth_draw ..).trans ((congrArg _ (funext fun v => ih v T)).trans (mean_bind ..).symm)
  | ask y f ih =>
    intro T
    refine ((congrArg (worth h · T b) (bind_assoc (Sim.hash y) _ k)).trans (worth_hashed y _)).trans ?_
    rw [lawWith, mean_bind, mean_ro]
    exact congrArg _ (funext fun o => ih o _)
theorem challenges_own (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) : challenges (Sim.hash (ρ := ρ)) mu I a = (challenges (call : Bytes → P Out) mu I a).via Sim.hash := by
  simp only [challenges, via_each, via_map, via_challengeOf', via_call]
/-- One read through the simulator is one read of the merged table. -/
theorem worth_read (s : Sim.State ρ) (y : Bytes) (k : Out → Box.Player ρ Prop) : worth h (Sim.read s y >>= k) T b =
    mean ((merged s.written T y).elim (unif Out) pure) fun o => worth h (k o) (afterRead s.written T y o) b := by
  unfold Sim.read merged afterRead
  rcases s.written y with _ | o
  · exact worth_hashed y k
  · exact (mean_pure' o fun o => worth h (k o) T b).symm
theorem worth_via (s : Sim.State ρ) (q : P Prop) : ∀ T, worth h (q.via (Sim.read s)) T b = law q (merged s.written T) True := by
  induction q with
  | ret a => exact fun T => rfl
  | draw l k ih => exact fun T => (worth_draw ..).trans (by simp only [ih]; exact (PMF.bind_apply ..).symm)
  | ask y k ih =>
    intro T
    rw [law_ask]
    exact (worth_read s y _).trans (mean_congr _ fun o ho => by rw [ih, merged_after ho])

/-! ## States that match -/
variable (A : Mat) (g : Seed → Out) (x : Pair)
abbrev Hid (ρ : Row) := (ρ.Index × Vec 6 ℤ) × Option Out
/-- The simulator's arm, and what it arms the box with. -/
def coined (o : Option Out) : Option (Out × Challenge) := o.map fun o => (o, chal g o)
def armed (ρ : Row) (arm : Option (Out × Challenge)) : Option (Challenge × Vec 6 Fq) :=
  arm.map fun v => (v.2 - ρ.fixed, scale (v.2 - ρ.fixed) (image A (whole x)))
/-- A record of the engine, the simulator's attempt and the entry of the box. -/
inductive Match : Option (Rec ρ × Hid ρ) → Option (Sim.Attempt ρ) → Option (Box.Entry ρ) → Prop
  | none (e) : Match none none e
  | done (base keys k coin e) : Match none (some ⟨base, keys, k, coin, .done⟩) e
  | blind (ℓ keys k o r e) : Match (some (⟨ℓ, none, keys, low k, .drawn⟩, (k, r), o)) (some ⟨none, keys, k, none, .drawn⟩) e
  | drawn (ℓ base keys k o r z) : Match (some (⟨ℓ, some base, keys, low k, .drawn⟩, (k, r), o)) (some ⟨some base, keys, k, coined g o, .drawn⟩)
      (some ⟨ℓ, armed A x ρ (coined g o), k, z, none⟩)
  | dropped (ℓ base keys l I k r o coin e) : Match (some (⟨ℓ, base, keys, l, .dropped I⟩, (k, r), o)) (some ⟨base, keys, k, coin, .dropped⟩) e
  | kept (ℓ base keys l e I k r o z) : Match (some (⟨ℓ, base, keys, l, .kept e I⟩, (k, r), o)) (some ⟨base, keys, k, coined g o, .kept e I r⟩)
      (some ⟨ℓ, armed A x ρ (coined g o), k, z, some (some (I, r))⟩)
  | aimed (ℓ base keys l I k r y c v) (coin : Bool) (arm z) (hc : coin → armed A x ρ arm = some (c, scale c (image A (whole x)))) :
      Match (some (⟨ℓ, base, keys, l, .aimed I (point k + modq r) y c⟩, v, if coin then some 0 else none)) (some ⟨base, keys, k, arm, .aimed I y c coin⟩)
        (some ⟨ℓ, armed A x ρ arm, k, z, some (some (I, r))⟩)
  | flagged (ℓ base keys l I k r c v coin z) : Match (some (⟨ℓ, base, keys, l, .flagged I (point k + modq r) c⟩, v))
      (some ⟨base, keys, k, coin, .flagged⟩) (some ⟨ℓ, some (c, scale c (image A (whole x))), k, z, some (some (I, r))⟩)
/-- The state of the engine's host, the simulator's state, the state of the late box and the table of H. -/
structure Link (u : Shared ρ × (ℕ → Option (Rec ρ × Hid ρ))) (s : Sim.State ρ) (b : Box.State (knows ρ x)) (T : Bytes → Option Out) : Prop where
  key : s.key = u.1.key.map (image A (whole x), ·)
  books : b.books = u.1.books
  aimed : s.aimed = u.1.aimed
  flagged : s.flagged = u.1.flagged
  met : s.met = u.1.met
  lost : s.lost = false
  table : u.1.table = merged s.written T
  seeds : ∀ y, y.length = 48 → T y = preload g y
  fresh : ∀ y, y ∉ s.met → y.length ≠ 48 → T y = none ∧ s.written y = none
  each : ∀ j, Match A g x (u.2 j) (s.attempts j) (b.entries j)
variable {A g x}
theorem each_update {R : ℕ → Option (Rec ρ × Hid ρ)} {a a' : ℕ → Option (Sim.Attempt ρ)} {e e' : ℕ → Option (Box.Entry ρ)}
    (h : ∀ i, Match A g x (R i) (a i) (e i)) {j : ℕ} {u} (ha : ∀ i, i ≠ j → a' i = a i) (he : ∀ i, i ≠ j → e' i = e i)
    (m : Match A g x u (a' j) (e' j)) (i : ℕ) : Match A g x (update R j u i) (a' i) (e' i) := by
  by_cases c : i = j
  · subst c; rwa [update_self]
  · rw [update_of_ne c, ha i c, he i c]; exact h i
end RimeCapped.Levers.Reject.Follow
