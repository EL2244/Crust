import Refine.Serac.Proof.Honest.Points
import Refine.Serac.Proof.Terms.Draws
/-! # The weights of a release do not depend on the signer -/
noncomputable section
namespace Refine.Serac.Proof.Honest.Second
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg inSlot bar slotOf)
open Refine.Serac.Terms.Proof (bind_at map_at pure_at run_some)
variable {R : Type} [CommRing R]

/-- The place before draw number g, and the value of this draw. -/
def place (n : Draws R) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, g + 1 => place n ((n i).getD (0, 0)).2 g
def value (n : Draws R) (i g : ℕ) : R := ((n (place n i g)).getD (0, 0)).1
theorem fold_some (n : Draws R) : ∀ (l : List R) (s : R) (i : ℕ) (r : R) (e : ℕ),
    l.foldlM (fun sum x => (sum + x * ·) <$> n) s i = some (r, e) →
    r = s + ∑ g ∈ range l.length, l.getD g 0 * value n i g ∧ e = place n i l.length
  | [], s, i, r, e, h => by cases h; simp [place]
  | x :: l, s, i, r, e, h => by
    rw [List.foldlM_cons, bind_at, map_at] at h
    obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨a, m⟩, h0, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨e1, e2⟩ := fold_some n l _ _ _ _ h2
    refine ⟨?_, by rw [e2]; simp [place, h0]⟩
    rw [e1, List.length_cons, sum_range_succ']
    simp [value, place, h0, add_assoc, add_comm]
/-- The place before the group of item number k. -/
def start (n : Draws R) (len : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | b :: L, i, k + 1 => start n len L (place n i (len b)) k
  | _, i, _ => i
theorem map_some (n : Draws R) (G : ℕ → List R) (len : ℕ → ℕ) (hl : ∀ b, (G b).length = len b) : ∀ (L : List ℕ) (i : ℕ) (r : List R) (e : ℕ),
    (L.mapM fun b => (G b).foldlM (fun sum x => (sum + x * ·) <$> n) 0 : Draws _) i = some (r, e) →
    (∀ k < L.length, r.getD k 0 = ∑ g ∈ range (len (L.getD k 0)), (G (L.getD k 0)).getD g 0 * value n (start n len L i k) g) ∧
      e = start n len L i L.length
  | [], i, r, e, h => by cases h; simp [start]
  | b :: L, i, r, e, h => by
    rw [List.mapM_cons, bind_at] at h
    obtain ⟨⟨a, m⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    rw [bind_at] at h
    obtain ⟨⟨ws, m'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨e1, e2⟩ := fold_some n _ _ _ _ _ h1
    rw [hl] at e1 e2
    obtain ⟨f1, f2⟩ := map_some n G len hl L _ _ _ h2
    subst e2
    refine ⟨fun k hk => ?_, by simpa [start] using f2⟩
    cases k with
    | zero => simpa [start] using e1
    | succ k => simpa [start] using f1 k (by simpa using hk)

/-- The places of slot b, and the count of its groups. -/
def places (p : profile.Profile) (b : ℕ) : List ℕ :=
  (List.range (4 * p.cores.stages.val)).flatMap fun s => (inSlot p.cores (block p.cores) b).map (s * block p.cores + ·)
def groups (p : profile.Profile) (b : ℕ) : ℕ := ((places p b).length + 255) / 256
def onTop (p : profile.Profile) (vw : Common.Bytes) (b g : ℕ) : K :=
  value (nextK (oracle "serac/weights" vw)) (start (nextK (oracle "serac/weights" vw)) (groups p) (List.range (slots p)) 0 b) g
def onLow (p : profile.Profile) (vw : Common.Bytes) (g : ℕ) : F :=
  value (nextF (oracle "serac/weights" vw)) (start (nextK (oracle "serac/weights" vw)) (groups p) (List.range (slots p)) 0 (slots p)) g

theorem weighed_some {sh : key.Share} {vw k a rest top low} (e : weighed sh vw k a rest = some (top, low)) :
    (∀ b < slots sh.group.profile, top[b]! = ∑ g ∈ range (groups sh.group.profile b), (topGroups sh k a b).getD g 0 * onTop sh.group.profile vw b g) ∧
    low = ∑ g ∈ range 140, (lowGroups k rest).getD g 0 * onLow sh.group.profile vw g := by
  unfold weighed at e
  obtain ⟨i', e⟩ := run_some e
  rw [bind_at] at e
  obtain ⟨⟨t, m⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  rw [bind_at] at e
  obtain ⟨⟨lo, m'⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨f1, f2⟩ := map_some _ (topGroups sh k a) (groups sh.group.profile) (fun b => by simp [topGroups, bar, groups, places]) _ _ _ _ h1
  obtain ⟨g1, -⟩ := fold_some _ _ _ _ _ _ h2
  rw [List.length_range] at f1 f2
  refine ⟨fun b hb => ?_, ?_⟩
  · have := f1 b hb
    rw [show (List.range (slots sh.group.profile)).getD b 0 = b by simp [hb]] at this
    rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    exact this
  · rw [g1, zero_add, show (lowGroups k rest).length = 140 by simp [lowGroups]]
    simp only [onLow, f2]

theorem mem_places {p : profile.Profile} (hp : Row p) {b l : ℕ} (h : l ∈ places p b) :
    l < 6144 ∧ slotOf p.cores (block p.cores) (l % 1536 % block p.cores) = b := by
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨x1, x2⟩ := NunatakCores.Proof.mem_inSlot.1 hx
  have be := hp.cores.block_eq.1
  have hs := List.mem_range.1 hs
  refine ⟨?_, ?_⟩
  · have : (s + 1) * block p.cores ≤ 4 * p.cores.stages.val * block p.cores := Nat.mul_le_mul_right _ hs
    rw [Nat.mul_assoc, be, Nat.succ_mul] at this
    omega
  · rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left _ be), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x1, x2]

theorem flat_get {α : Type} [Inhabited α] (n : ℕ) (g : ℕ → List α) : ∀ m, (∀ s < m, (g s).length = n) →
    ((List.range m).flatMap g).length = m * n ∧ ∀ l < m * n, ((List.range m).flatMap g)[l]! = (g (l / n))[l % n]!
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨a, b⟩ := flat_get n g m fun s hs => h s (by omega)
    have c := h m (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, a, c, Nat.succ_mul], fun l hl => ?_⟩
    rw [Nat.succ_mul] at hl
    by_cases lt : l < m * n
    · rw [← b l lt, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · have pos : 0 < n := by omega
      have e1 : l / n = m := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have e2 : l % n = l - m * n := by rw [Nat.mod_def, e1, Nat.mul_comm]
      rw [e1, e2, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), a]

end Refine.Serac.Proof.Honest.Second
