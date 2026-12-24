import Refine.Serac.Statement.Terms.First
import Refine.Serac.Proof.Terms.Base
/-! # Lists of values over P and in K as tables, and sums of pads over sets of holders -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open serac.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.First
open Common (Bytes)
variable {π : Model} {β γ : Type}

/-- n draws in turn. -/
def rep (x : Draws β) : ℕ → Draws (List β)
  | 0 => pure []
  | n + 1 => do let a ← x; let l ← rep x n; pure (a :: l)
theorem mapM_draw (x : Draws β) (f : γ → β → γ) (l : List γ) : (l.mapM fun v => f v <$> x) = List.zipWith f l <$> rep x l.length := by
  induction l with
  | nil => simp [rep]
  | cons a l ih => simp [rep, List.mapM_cons, ih]
theorem rep_length (x : Draws β) {n i : ℕ} {r : List β × ℕ} (h : rep x n i = some r) : r.1.length = n := by
  induction n generalizing i r with
  | zero => cases h; rfl
  | succ n ih =>
    have e : rep x (n + 1) i = (x i).bind fun a => (rep x n a.2).map fun b => (a.1 :: b.1, b.2) := by
      show (x i).bind _ = _
      congr 1; funext a
      show (rep x n a.2).bind _ = _
      cases rep x n a.2 <;> rfl
    simp only [e, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, b, hb, rfl⟩ := h
    simp [ih hb]
theorem rep_run (x : Draws β) {n : ℕ} {l : List β} (h : (rep x n).run' 0 = some l) : l.length = n := by
  simp only [StateT.run', Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact rep_length x hr
theorem run'_map (f : β → γ) (x : Draws β) (i : ℕ) : (f <$> x).run' i = (x.run' i).map f := by
  show ((x i).bind _).map _ = ((x i).map _).map _
  cases x i <;> rfl

instance : Inhabited Both := ⟨⟨[], []⟩⟩
/-- Values by their number. -/
def tab (n : ℕ × ℕ) (P : ℕ → Six) (Q : ℕ → K) : Both := ⟨(List.range n.1).map P, (List.range n.2).map Q⟩
theorem range_get [Inhabited β] (g : ℕ → β) {n i : ℕ} (h : i < n) : ((List.range n).map g)[i]! = g i := by simp [h]
theorem range_self [Inhabited β] (l : List β) : (List.range l.length).map (l[·]!) = l :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
theorem tab_self (x : Both) {n : ℕ × ℕ} (hp : x.p.length = n.1) (hk : x.k.length = n.2) : x = tab n (x.p[·]!) (x.k[·]!) := by
  unfold tab; rw [← hp, ← hk, range_self, range_self]
theorem tab_congr {n : ℕ × ℕ} {P P' : ℕ → Six} {Q Q' : ℕ → K} (hp : ∀ i < n.1, P i = P' i) (hk : ∀ i < n.2, Q i = Q' i) :
    tab n P Q = tab n P' Q' := by
  unfold tab
  rw [List.map_congr_left fun i hi => hp i (List.mem_range.1 hi), List.map_congr_left fun i hi => hk i (List.mem_range.1 hi)]
theorem zeros_eq (n : ℕ × ℕ) : Both.zeros n = tab n 0 0 := by
  unfold Both.zeros tab
  congr 1 <;> exact List.ext_getElem (by simp) (by simp)
theorem zip_range [Inhabited γ] (f : β → γ → β) (g : ℕ → β) {n : ℕ} {l : List γ} (h : l.length = n) :
    List.zipWith f ((List.range n).map g) l = (List.range n).map fun i => f (g i) l[i]! :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by simp at h1; simp [h1.2]
theorem shift_eq (x : Both) (s t : Tape) (σ : ℤ) : x.shift s t σ = ((rep (nextSix s) x.p.length).run' 0).bind fun p =>
    ((rep (nextK t) x.k.length).run' 0).map fun k => ⟨.zipWith (fun v y => v + σ • y) x.p p, .zipWith (· + ·) x.k k⟩ := by
  unfold Both.shift
  rw [mapM_draw (nextSix s) fun v y => v + σ • y, mapM_draw (nextK t) fun v y => v + y, run'_map, run'_map]
  cases (rep (nextSix s) x.p.length).run' 0 <;> cases (rep (nextK t) x.k.length).run' 0 <;> rfl
/-- A shift adds σ times the shift of zeros. -/
theorem shift_tab {n : ℕ × ℕ} {s t : Tape} {y : Both} (h : (Both.zeros n).shift s t 1 = some y) :
    y.p.length = n.1 ∧ y.k.length = n.2 ∧ ∀ P Q σ, (tab n P Q).shift s t σ = some (tab n (fun i => P i + σ • y.p[i]!) fun i => Q i + y.k[i]!) := by
  rw [zeros_eq, shift_eq] at h
  simp only [tab, List.length_map, List.length_range, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, k, hk, rfl⟩ := h
  have lp := rep_run _ hp; have lk := rep_run _ hk
  have ep : List.zipWith (fun v y => v + (1 : ℤ) • y) ((List.range n.1).map (0 : ℕ → Six)) p = p := by
    rw [zip_range _ _ lp]; simpa [← lp] using range_self p
  have ek : List.zipWith (· + ·) ((List.range n.2).map (0 : ℕ → K)) k = k := by
    rw [zip_range _ _ lk]; simpa [← lk] using range_self k
  rw [ep, ek]
  refine ⟨lp, lk, fun P Q σ => ?_⟩
  rw [shift_eq]
  simp only [tab, List.length_map, List.length_range, hp, hk, Option.bind_some, Option.map_some, zip_range _ _ lp, zip_range _ _ lk]

/-- L lists the set O. -/
def Lists (O : Finset π.Party) (L : List ℕ) : Prop := L.Nodup ∧ ∀ l, l ∈ L ↔ ∃ h : l < π.N, (⟨l, h⟩ : π.Party) ∈ O
theorem Lists.sum [AddCommMonoid β] {O : Finset π.Party} {L : List ℕ} (h : Lists O L) (g : ℕ → β) : (L.map g).sum = ∑ l ∈ O, g l.val := by
  rw [← List.sum_toFinset _ h.1, show ∑ l ∈ O, g l.val = ∑ x ∈ O.map Fin.valEmbedding, g x from (sum_map O Fin.valEmbedding g).symm]
  congr 1
  ext l
  simp only [List.mem_toFinset, h.2, mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, b⟩ => ⟨_, b, rfl⟩, fun ⟨a, b, e⟩ => e ▸ ⟨a.2, b⟩⟩
theorem Is.lists {O : Finset π.Party} {U : ℕ} (h : Is O U) : Lists O (listed U) :=
  ⟨List.nodup_range.filter _, fun l => ⟨lt_of_listed h, fun ⟨a, b⟩ => by
    have := (h.2.2 _).1 b; have := h.1
    simp only [listed, List.mem_filter, List.mem_range]
    exact ⟨by omega, ‹_›⟩⟩⟩
theorem Is.others {O : Finset π.Party} {U : ℕ} (h : Is O U) (j : π.Party) : Lists ((O \ ∅).erase j) ((listed U).filter (· ≠ j.val)) :=
  ⟨h.lists.1.filter _, fun l => by
    simp only [List.mem_filter, h.lists.2, sdiff_empty, mem_erase, decide_eq_true_eq, ne_eq, Fin.ext_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩⟩
theorem Is.helpers {p : Profile} {O : Finset π.Party} {U : ℕ} (h : Is O U) (hN : π.N = N p) : Lists ((univ \ O) \ ∅) (helpers p U) :=
  ⟨List.nodup_range.filter _, fun l => by
    simp only [Serac.helpers, List.mem_filter, List.mem_range, sdiff_empty, mem_sdiff, mem_univ, true_and, h.2.2, ← hN]
    simp⟩
/-- A fold over a listed set whose steps add terms. -/
theorem Lists.fold {σ : Type} [AddCommMonoid β] {O : Finset π.Party} {L : List ℕ} (h : Lists O L) (step : σ → ℕ → Option σ) (φ : β → σ)
    (g : π.Party → β) (hs : ∀ l ∈ O, ∀ x, step (φ x) l.val = some (φ (x + g l))) (x : β) : L.foldlM step (φ x) = some (φ (x + ∑ l ∈ O, g l)) := by
  have e : ∑ l ∈ O, g l = (L.map (entry g)).sum := by rw [h.sum]; simp
  have : ∀ l ∈ L, ∀ x, step (φ x) l = some (φ (x + entry g l)) := fun l hl x => by
    obtain ⟨a, b⟩ := (h.2 l).1 hl
    rw [entry_of_lt _ a]; exact hs _ b x
  rw [e]; clear e h
  induction L generalizing x with
  | nil => simp
  | cons a L ih => simp [List.foldlM_cons, this a (by simp), ih _ (fun i hi => this i (List.mem_cons_of_mem _ hi)), add_assoc]
theorem Lists.shifts {O : Finset π.Party} {L : List ℕ} (h : Lists O L) {n : ℕ × ℕ} (s t : ℕ → Tape) (σ : ℕ → ℤ) (y : π.Party → Both)
    (hy : ∀ l ∈ O, (Both.zeros n).shift (s l.val) (t l.val) 1 = some (y l)) (P : ℕ → Six) (Q : ℕ → K) :
    L.foldlM (fun x l => x.shift (s l) (t l) (σ l)) (tab n P Q) =
      some (tab n (fun i => P i + ∑ l ∈ O, σ l.val • (y l).p[i]!) fun i => Q i + ∑ l ∈ O, (y l).k[i]!) := by
  have := h.fold (fun x l => x.shift (s l) (t l) (σ l)) (fun x : (ℕ → Six) × (ℕ → K) => tab n x.1 x.2)
    (fun l => (fun i => σ l.val • (y l).p[i]!, fun i => (y l).k[i]!)) (fun l hl x => (shift_tab (hy l hl)).2.2 _ _ _) (P, Q)
  rw [this]
  congr 2 <;> funext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-! ## Spread and cells -/
theorem spread_congr [AddGroup β] {g g' : ℕ → β} (h : ∀ i < 128, g i = g' i) : spread g = spread g' := funext fun i => by
  unfold spread; have := i.2; split_ifs <;> simp (disch := omega) only [h]
theorem spread_add [AddCommGroup β] (g g' : ℕ → β) : spread (fun i => g i + g' i) = spread g + spread g' := funext fun i => by
  simp only [spread, Pi.add_apply]; split_ifs <;> abel
theorem spread_sum {ι : Type} [AddCommGroup β] (O : Finset ι) (g : ι → ℕ → β) : spread (fun i => ∑ l ∈ O, g l i) = ∑ l ∈ O, spread (g l) :=
  funext fun i => by simp only [spread, Finset.sum_apply]; split_ifs <;> simp
theorem spread_mul [CommRing β] (a : β) (g : ℕ → β) (i : Fin 256) : spread (fun i => a * g i) i = a * spread g i := by
  simp only [spread]; split_ifs <;> simp
theorem cells_congr {g g' : ℕ → K} (h : ∀ a < 64, g a = g' a) : cells g = cells g' := funext fun _ =>
  sum_congr rfl fun a ha => h a (mem_range.1 (mem_filter.1 ha).1)
theorem cells_add (g g' : ℕ → K) : cells (fun a => g a + g' a) = cells g + cells g' := funext fun _ => sum_add_distrib
theorem cells_sum {ι : Type} (O : Finset ι) (g : ι → ℕ → K) : cells (fun a => ∑ l ∈ O, g l a) = ∑ l ∈ O, cells (g l) :=
  funext fun _ => by rw [Finset.sum_apply]; exact sum_comm
theorem cells_mul (x : K) (g : ℕ → K) (c : Fin 64) : cells (fun a => x * g a) c = x * cells g c := (mul_sum ..).symm

/-! ## The three forms -/
variable {S : ℕ}
theorem toward_get [Zero β] [Inhabited β] (y : π.Party → β) {i : ℕ} (h : i < (listed S).length) : (toward S y)[i]! = entry y (listed S)[i]! := by
  simp [toward, h]
theorem toward_eq [Zero β] (y : π.Party → β) : toward S y = (List.range (listed S).length).map fun i => entry y (listed S)[i]! :=
  List.ext_getElem (by simp [toward]) fun i h _ => by simp [toward] at h ⊢; simp [h]
theorem isPool_tab (P : ℕ → Six) (Q : ℕ → K) : IsPool (tab (129, 1) P Q) (spread P, P 128, Q 0) :=
  ⟨by simp [tab], by simp [tab], by
    rw [spread_congr (g := ((tab (129, 1) P Q).p[·]!)) (g' := P) fun i hi => range_get P (by omega)]
    simp only [tab]; rw [range_get P (by omega), range_get Q (by omega)]⟩
/-- The products of a kit, with that of its pool in place of the constant. -/
def withPool (a : K) (Q : ℕ → K) (i : ℕ) : K := if i = 0 then a else Q (i - 1)
theorem cons_get (a : K) (l : List K) (i : ℕ) : (a :: l)[i]! = withPool a (l[·]!) i := by cases i <;> simp [withPool]
theorem _root_.Refine.Serac.Terms.First.IsKit.parts {pool x : Both} {y : Six × (Fin 64 → K) × (π.Party → Twin)} (h : IsKit S pool x y) :
    y.1 = x.p[0]! ∧ y.2.1 = cells (withPool pool.k[0]! (x.k[·]!)) ∧
    ∀ i < (listed S).length, entry y.2.2 (listed S)[i]! = (x.p[1 + i]!, x.k[63 + i]!) := by
  obtain ⟨hp, hk, -, hc⟩ := h
  refine ⟨by simp [hp], by rw [hc]; exact cells_congr fun a _ => cons_get .., fun i hi => ?_⟩
  have e : x.k[63 + i]! = (x.k.drop 63)[i]! := by simp [List.getElem!_eq_getElem?_getD]
  rw [e, hk, hp, add_comm 1 i]
  simp [toward, hi]
theorem isKit_tab (pool : Both) (P : ℕ → Six) (Q : ℕ → K) (z : π.Party → Twin)
    (h : ∀ i < (listed S).length, entry z (listed S)[i]! = (P (1 + i), Q (63 + i))) :
    IsKit S pool (tab (1 + (listed S).length, 63 + (listed S).length) P Q) (P 0, cells (withPool pool.k[0]! Q), z) := by
  refine ⟨?_, ?_, by simp [tab], cells_congr fun a ha => ?_⟩
  · simp only [tab, toward_eq, List.map_map, add_comm 1, List.range_succ_eq_map, List.map_cons]
    congr 1
    exact List.map_congr_left fun i hi => by simp only [Function.comp, h i (List.mem_range.1 hi), add_comm 1]
  · simp only [tab, toward_eq, List.map_map, List.range_add, List.map_append]
    rw [List.drop_left' (by simp)]
    exact List.map_congr_left fun i hi => by simp only [Function.comp, h i (List.mem_range.1 hi)]
  · rw [cons_get]; unfold withPool; split_ifs
    · rfl
    · exact (range_get Q (by omega)).symm
theorem ofFn_get [Inhabited β] {n : ℕ} (y : Fin n → β) (i : Fin n) : (List.ofFn y)[i.val]! = y i := by simp
theorem ofFn_range {n : ℕ} (P : ℕ → β) : (List.ofFn fun i : Fin n => P i) = (List.range n).map P := List.ext_getElem (by simp) (by simp)
theorem _root_.Refine.Serac.Terms.First.IsNonce.get {x : Both} {y : Fin 256 → Six} (h : IsNonce x y) (i : Fin 256) : y i = x.p[i.val]! := by
  unfold IsNonce at h
  generalize e : List.ofFn y = l at h
  subst h
  show y i = l[i.val]!
  rw [← e, ofFn_get]
theorem isNonce_tab (P : ℕ → Six) (Q : ℕ → K) : IsNonce (tab (256, 0) P Q) fun i => P i := by
  unfold IsNonce tab
  rw [ofFn_range]; rfl

end Refine.Serac.Terms.Proof
