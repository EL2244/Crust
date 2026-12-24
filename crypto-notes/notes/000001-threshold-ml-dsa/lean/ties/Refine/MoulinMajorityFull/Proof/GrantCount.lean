import Refine.MoulinMajorityFull.Proof.GrantForm
import Refine.MoulinMajorityFull.Proof.KeyShareBytes
open Common Refine.MoulinMajorityFull.Words Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Refine.MoulinMajorityFull.Words (keyBytes)
variable {G : Setup}

def Marks (h : Party G) (joins : Bool) (p : Dig × Dig) (g : Grant G) : Prop :=
  g.host = h ∧ g.joins = joins ∧ g.r.«name» = List.ofFn p.1 ∧ g.new = List.ofFn p.2
def grantsLeft (gs : List (Grant G)) (h : Party G) (joins : Bool) (p : Dig × Dig) : ℕ := gs.countP fun g => decide (Marks h joins p g)
def Tracks (s n c : ℕ) : Prop := n ≤ c ∧ (n = c ∨ Words.top ≤ n + s)
theorem Tracks.zero_iff {s n c : ℕ} (h : Tracks s n c) (hs : s < Words.top) : n = 0 ↔ c = 0 := by unfold Tracks at h; omega
theorem Tracks.add {s n c : ℕ} (h : Tracks s n c) (r : ℕ) : Tracks s (min Words.top (n + r)) (r + c) := by unfold Tracks at *; omega
theorem Tracks.spend {s n c : ℕ} (h : Tracks s n c) : Tracks (s + 1) (n - 1) (c - 1) := by unfold Tracks at *; omega
theorem Tracks.mono {s s' n c : ℕ} (h : Tracks s n c) (e : s ≤ s') : Tracks s' n c := by unfold Tracks at *; omega
def JoinQ.Names (X : Tables) (j : JoinQ) (r : Report) : Prop := committeeHash X j.old = r.committee ∧
  ∃ z : Report, keyBytes z = j.key ∧ X.keyHash z.rho z.t = X.keyHash r.rho r.t
structure GrantsAre (X : Tables) (h : Party G) (gs : List (Grant G)) (s : ℕ) (q : ApprovalsQ) : Prop where
  old : ∀ p, Tracks s (runsAt q.old p) (grantsLeft gs h false p)
  new : ∀ p, Tracks s (runsAt q.new p) (grantsLeft gs h true p)
  file : ∀ p, ∀ g ∈ gs, Marks h true p g → ∀ e ∈ q.new p, e.1.Names X g.r
  apart : ∀ b p, ∀ g ∈ gs, Marks h b p g → g.apart

variable {X : Tables} {h : Party G} {gs gs' : List (Grant G)} {s : ℕ} {q q' : ApprovalsQ}
theorem Marks.unique {b b' p p'} {g : Grant G} (m : Marks h b p g) (m' : Marks h b' p' g) : b = b' ∧ p = p' :=
  ⟨m.2.1.symm.trans m'.2.1, Prod.ext (List.ofFn_injective (m.2.2.1.symm.trans m'.2.2.1)) (List.ofFn_injective (m.2.2.2.symm.trans m'.2.2.2))⟩
theorem grantsLeft_zero {b p} : grantsLeft gs h b p = 0 ↔ ∀ g ∈ gs, ¬ Marks h b p g := by simp [grantsLeft]
theorem grantsLeft_add {b p} {g : Grant G} (m : Marks h b p g) (n : ℕ) (b' p') :
    grantsLeft (.replicate n g ++ gs) h b' p' = (if b' = b ∧ p' = p then n else 0) + grantsLeft gs h b' p' := by
  rw [grantsLeft, List.countP_append, List.countP_replicate]
  congr 1
  exact if_congr (decide_eq_true_iff.trans ⟨fun m' => m'.unique m, fun e => e.1 ▸ e.2 ▸ m⟩) rfl rfl
theorem grantsLeft_erase {b p} {g : Grant G} (m : Marks h b p g) (hg : g ∈ gs) (b' p') :
    grantsLeft (gs.erase g) h b' p' = grantsLeft gs h b' p' - if b' = b ∧ p' = p then 1 else 0 := by
  rw [grantsLeft, List.countP_erase]
  congr 1
  exact if_congr ((and_iff_right hg).trans (decide_eq_true_iff.trans ⟨fun m' => m'.unique m, fun e => e.1 ▸ e.2 ▸ m⟩)) rfl rfl
theorem runsAt_added {β : Type} (f : Dig × Dig → Option (β × ℕ)) (p v n p') :
    runsAt (added f p v n) p' = if p' = p then min Words.top (runsAt f p + n) else runsAt f p' := by
  rw [runsAt, added, Function.update_apply]
  split <;> rfl
theorem runsAt_spent {β : Type} (f : Dig × Dig → Option (β × ℕ)) (p p') :
    runsAt (Function.update f p ((f p).map fun e => (e.1, e.2 - 1))) p' = runsAt f p' - if p' = p then 1 else 0 := by
  rw [runsAt, Function.update_apply]
  split
  · next e => rw [e, runsAt]; cases f p <;> rfl
  · rfl
theorem JoinQ.Names.hash {j : JoinQ} {r r' : Report} (a : j.Names X r) (b : j.Names X r') :
    r.committee = r'.committee ∧ X.keyHash r.rho r.t = X.keyHash r'.rho r'.t := by
  obtain ⟨a1, z, ez, a2⟩ := a
  obtain ⟨b1, z', ez', b2⟩ := b
  obtain ⟨e1, e2⟩ := keyBytes_inj (ez.trans ez'.symm)
  exact ⟨a1.symm.trans b1, by rw [← a2, ← b2, e1, e2]⟩

namespace GrantsAre
theorem start (X : Tables) (gs : List (Grant G)) : GrantsAre X h (gs.filter (·.host ≠ h)) 0 {} := by
  have none : ∀ b p, ∀ g ∈ gs.filter (·.host ≠ h), ¬ Marks h b p g := fun b p g m c => by simpa [c.1] using (List.mem_filter.1 m).2
  exact ⟨fun p => by rw [grantsLeft_zero.2 (none _ p)]; exact ⟨le_rfl, .inl rfl⟩,
    fun p => by rw [grantsLeft_zero.2 (none _ p)]; exact ⟨le_rfl, .inl rfl⟩, fun p g m c => (none _ p g m c).elim,
    fun b p g m c => (none b p g m c).elim⟩
variable (H : GrantsAre X h gs s q)
include H
theorem congr (e : gs'.filter (fun g => g.host = h ∧ g.r.«name».length = 64) = gs.filter fun g => g.host = h ∧ g.r.«name».length = 64) :
    GrantsAre X h gs' s q := by
  have own : ∀ {b p} {g : Grant G}, Marks h b p g → g.host = h ∧ g.r.«name».length = 64 := fun m => ⟨m.1, by simp [m.2.2.1]⟩
  have cut : ∀ (l : List (Grant G)) b p, grantsLeft l h b p =
      grantsLeft (l.filter fun g => g.host = h ∧ g.r.«name».length = 64) h b p := fun l b p => by
    rw [grantsLeft, grantsLeft, List.countP_filter]
    exact List.countP_congr fun g _ => by simpa using fun m => own m
  have mem : ∀ {b p}, ∀ g ∈ gs', Marks h b p g → g ∈ gs := fun g m c =>
    (List.mem_filter.1 (e ▸ List.mem_filter.2 ⟨m, decide_eq_true (own c)⟩)).1
  exact ⟨fun p => by rw [cut, e, ← cut]; exact H.old p, fun p => by rw [cut, e, ← cut]; exact H.new p,
    fun p g m c => H.file p g (mem g m c) c, fun b p g m c => H.apart b p g (mem g m c) c⟩
theorem spend {t : Asked} {p} (e : ApprovalsQ.pairOf t = some p) {new : Bool} {g : Grant G} (hg : g ∈ gs)
    (m : Marks h new p g) : GrantsAre X h (gs.erase g) (s + 1) (q.spend t new) := by
  have step : ∀ {n c : ℕ} (b : Prop) [Decidable b], Tracks s n c →
      Tracks (s + 1) (n - if b then 1 else 0) (c - if b then 1 else 0) := fun b _ t => by
    split
    · exact t.spend
    · exact t.mono (Nat.le_succ _)
  rw [ApprovalsQ.spend, e]
  refine ⟨fun k => ?_, fun k => ?_, fun k x hx c y hy => ?_, fun b k x hx => H.apart b k x (List.mem_of_mem_erase hx)⟩
  · rw [grantsLeft_erase m hg]
    cases new
    · simpa [runsAt_spent] using step (k = p) (H.old k)
    · simpa using (H.old k).mono (Nat.le_succ _)
  · rw [grantsLeft_erase m hg]
    cases new
    · simpa using (H.new k).mono (Nat.le_succ _)
    · simpa [runsAt_spent] using step (k = p) (H.new k)
  · have old := H.file k x (List.mem_of_mem_erase hx) c
    cases new
    · exact old y hy
    · simp only [if_true, Function.update_apply] at hy
      split at hy
      · next c => obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy; exact old z (c ▸ hz)
      · exact old y hy
theorem reshare {named : Dig} {new : Bytes} {runs : ℕ} (e : q.reshare X named new runs = some q') {r : Report}
    (hr : r.«name» = List.ofFn named) {apart : Prop} (ha : apart) :
    GrantsAre X h (.replicate runs ⟨h, false, r, committeeHash X new, apart⟩ ++ gs) s q' := by
  have m : Marks h false (named, fix 64 (committeeHash X new)) ⟨h, false, r, committeeHash X new, apart⟩ :=
    ⟨rfl, rfl, hr, (ofFn_fix 64 _ (hashed_length ..)).symm⟩
  unfold ApprovalsQ.reshare at e
  split_ifs at e
  cases e
  refine ⟨fun k => ?_, fun k => ?_, fun k x hx c => ?_, fun b k x hx c => ?_⟩
  · rw [grantsLeft_add m, runsAt_added]
    by_cases c : k = (named, fix 64 (committeeHash X new))
    · simpa [c] using (H.old _).add runs
    · simpa [c] using H.old k
  · simpa [grantsLeft_add m] using H.new k
  · rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx] at c; cases c.2.1
    · exact H.file k x hx c
  · rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact ha
    · exact H.apart b k x hx c
theorem join_test (hs : s < Words.top) (p) {old : Bytes} {y : Report} (hy : y.committee = committeeHash X old) :
    (∀ e ∈ q.new p, e.2 = 0 ∨ e.1.Same X old y) ↔ ∀ g ∈ gs.find? fun g => decide (Marks h true p g),
      g.r.committee = y.committee ∧ X.keyHash g.r.rho g.r.t = X.keyHash y.rho y.t := by
  have zero := ((H.new p).zero_iff hs).trans grantsLeft_zero
  constructor
  · intro t g hg
    have mem := List.mem_of_find?_eq_some hg
    have m : Marks h true p g := by simpa using List.find?_some hg
    rcases e : q.new p with _ | x
    · exact (zero.1 (by rw [runsAt, e]; rfl) g mem m).elim
    rcases t x e with z | same
    · exact (zero.1 (by rw [runsAt, e]; exact z) g mem m).elim
    · exact (H.file p g mem m x e).hash ⟨same.1.trans hy.symm, same.2⟩
  · intro t x e
    rcases f : gs.find? fun g => decide (Marks h true p g) with _ | g
    · exact .inl (by simpa [runsAt, Option.mem_def.1 e] using zero.2 (by simpa using f))
    obtain ⟨a, z, ez, b⟩ := H.file p g (List.mem_of_find?_eq_some f) (by simpa using List.find?_some f) x e
    exact .inr ⟨a.trans ((t g f).1.trans hy), z, ez, b.trans (t g f).2⟩
theorem join (hs : s < Words.top) {report old new : Bytes} {runs : ℕ} (e : q.join X report old new runs = some q') {y : Report}
    (hy : reportOn X old report = some y) {apart : Prop} (ha : apart) :
    GrantsAre X h (.replicate runs ⟨h, true, y, committeeHash X new, apart⟩ ++ gs) s q' := by
  obtain ⟨reads, -, on⟩ := reportOn_eq_some.1 hy
  have m : Marks h true (fix 64 y.«name», fix 64 (committeeHash X new)) ⟨h, true, y, committeeHash X new, apart⟩ :=
    ⟨rfl, rfl, (ofFn_fix 64 _ reads.2.1).symm, (ofFn_fix 64 _ (hashed_length ..)).symm⟩
  unfold ApprovalsQ.join at e
  rw [hy, Option.bind_some] at e
  dsimp only at e
  split_ifs at e with _ test
  cases e
  refine ⟨fun k => ?_, fun k => ?_, fun k x hx c z hz => ?_, fun b k x hx c => ?_⟩
  · simpa [grantsLeft_add m] using H.old k
  · rw [grantsLeft_add m, runsAt_added]
    by_cases c : k = (fix 64 y.«name», fix 64 (committeeHash X new))
    · simpa [c] using (H.new _).add runs
    · simpa [c] using H.new k
  · simp only [added, Function.update_apply] at hz
    split at hz
    · next here =>
      cases hz
      subst here
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact ⟨on.symm, y, rfl, rfl⟩
      have zero := ((H.new _).zero_iff hs).trans grantsLeft_zero |>.1.mt fun n => n x hx c
      rcases f : q.new (fix 64 y.«name», fix 64 (committeeHash X new)) with _ | w
      · exact (zero (by rw [runsAt, f]; rfl)).elim
      rcases test w f with z | same
      · exact (zero (by rw [runsAt, f]; exact z)).elim
      have := (H.file _ x hx c w f).hash (r' := y) ⟨same.1.trans on.symm, same.2⟩
      exact ⟨on.symm.trans this.1.symm, y, rfl, this.2.symm⟩
    · next other =>
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx] at c; exact (other (c.unique m).2).elim
      · exact H.file k x hx c z hz
  · rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact ha
    · exact H.apart b k x hx c
end GrantsAre
end Refine.MoulinMajorityFull
