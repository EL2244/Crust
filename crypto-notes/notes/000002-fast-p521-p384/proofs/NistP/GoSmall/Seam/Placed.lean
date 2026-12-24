import NistP.GoSmall.Seam.Memory
/-! # Places for the cells of a call -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Classical

/-- The cells below N have the places pos, in words below M; the object of parameter i starts at base i. -/
structure Placed (gs : List Given) (N M : ℕ) (pos base : ℕ → ℕ) : Prop where
  inj : ∀ i < N, ∀ j < N, pos i = pos j → i = j
  top : ∀ i < N, pos i < M
  unit : ∀ g ∈ gs, g.unit = 1 ∨ g.unit = 2 ∨ g.unit = 4 ∨ g.unit = 8
  ends : ∀ i g, gs[i]? = some g → g.pointer → ¬ g.data → 8 * base i + g.size.getD 0 ≤ 8 * M
  runs : ∀ i g, gs[i]? = some g → ∀ r ∈ g.runs, r.2.1 + r.2.2 ≤ N ∧ r.1 % 8 = 0 ∧ ∀ t < r.2.2, pos (r.2.1 + t) = base i + r.1 / 8 + t
  alone : ∀ i g, gs[i]? = some g → g.runs ≠ [] → ∀ g' ∈ gs, ∀ r ∈ g'.runs, ∀ t < r.2.2,
    (∃ q ∈ g.runs, q.2.1 ≤ r.2.1 + t ∧ r.2.1 + t < q.2.1 + q.2.2) ∨ pos (r.2.1 + t) < base i ∨ 8 * base i + g.size.getD 0 ≤ 8 * pos (r.2.1 + t)

/-- The object consists of the cells from a on, below N. -/
def Given.Flat (g : Given) (N a : ℕ) : Prop := 8 * a + g.size.getD 0 ≤ 8 * N ∧ (∀ r ∈ g.runs, r.1 % 8 = 0 ∧ r.2.1 = a + r.1 / 8 ∧ r.2.1 + r.2.2 ≤ N) ∧
  ∀ c, a ≤ c → 8 * c < 8 * a + g.size.getD 0 → ∃ q ∈ g.runs, q.2.1 ≤ c ∧ c < q.2.1 + q.2.2

theorem Given.flat_one {g : Given} {N a n} (r : g.runs = [(0, a, n)]) (s : g.size = some (8 * n)) (l : a + n ≤ N) : g.Flat N a := by
  refine ⟨by simp [s]; omega, by simp [r, l], fun c x y => ⟨(0, a, n), by simp [r], x, ?_⟩⟩
  simp [s] at y ⊢; omega

theorem data_runs {g : Given} (h : ¬ (g.pointer ∧ ¬ g.data)) : g.runs = [] := by
  unfold Given.data Given.pointer Given.runs at *; split <;> simp_all

/-- All objects of cells are flat. -/
theorem placed_flat {gs : List Given} {N} (unit : ∀ g ∈ gs, g.unit = 1 ∨ g.unit = 2 ∨ g.unit = 4 ∨ g.unit = 8) (flat : ∀ g ∈ gs, g.pointer → ¬ g.data → ∃ a, g.Flat N a) :
    ∃ base, Placed gs N N id base := by
  have pick (i : ℕ) : ∃ a, ∀ g, gs[i]? = some g → g.pointer → ¬ g.data → g.Flat N a := by
    cases e : gs[i]? with
    | none => exact ⟨0, nofun⟩
    | some g =>
      by_cases x : g.pointer ∧ ¬ g.data
      · obtain ⟨a, f⟩ := flat g (List.mem_of_getElem? e) x.1 x.2; exact ⟨a, fun _ q _ _ => Option.some.inj q ▸ f⟩
      · exact ⟨0, fun _ q a b => absurd (Option.some.inj q ▸ ⟨a, b⟩) x⟩
  choose base H using pick
  have fl {i : ℕ} {g : Given} (e : gs[i]? = some g) (n : g.runs ≠ []) : g.Flat N (base i) := by
    have : g.pointer ∧ ¬ g.data := by_contra fun x => n (data_runs x)
    exact H i g e this.1 this.2
  refine ⟨base, fun _ _ _ _ => id, fun _ => id, unit, fun i g e a b => (H i g e a b).1, fun i g e r hr => ?_, fun i g e n g' _ r _ t _ => ?_⟩
  · have := (fl e (List.ne_nil_of_mem hr)).2.1 r hr
    exact ⟨this.2.2, this.1, fun t _ => by simp only [id]; omega⟩
  · simp only [id]
    by_cases x : base i ≤ r.2.1 + t ∧ 8 * (r.2.1 + t) < 8 * base i + g.size.getD 0
    · exact .inl ((fl e n).2.2 _ x.1 x.2)
    · right; omega

/-- The first object has fields without cells; the others are flat and share no cell with it.  The words of these fields are free. -/
theorem placed_first {g : Given} {gs : List Given} {N} (unit : ∀ g' ∈ g :: gs, g'.unit = 1 ∨ g'.unit = 2 ∨ g'.unit = 4 ∨ g'.unit = 8)
    (own : ∀ r ∈ g.runs, r.1 % 8 = 0 ∧ r.2.1 + r.2.2 ≤ N ∧ r.1 + 8 * r.2.2 ≤ g.size.getD 0)
    (apart : g.runs.Pairwise fun r q => (r.2.1 + r.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ r.2.1) ∧ (r.1 + 8 * r.2.2 ≤ q.1 ∨ q.1 + 8 * q.2.2 ≤ r.1))
    (flat : ∀ g' ∈ gs, g'.pointer → ¬ g'.data → (∃ a, g'.Flat N a) ∧ ∀ r ∈ g.runs, ∀ q ∈ g'.runs, r.2.1 + r.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ r.2.1) :
    ∃ pos base, Placed (g :: gs) N (N + g.size.getD 0 / 8 + 1) pos base ∧ base 0 = N ∧ ∀ x, (∀ r ∈ g.runs, 8 * x < r.1 ∨ r.1 + 8 * r.2.2 ≤ 8 * x) → ∀ i < N, pos i ≠ N + x := by
  have pick (i : ℕ) : ∃ a, ∀ g', gs[i]? = some g' → g'.pointer → ¬ g'.data → g'.Flat N a := by
    cases e : gs[i]? with
    | none => exact ⟨0, nofun⟩
    | some g' =>
      by_cases x : g'.pointer ∧ ¬ g'.data
      · obtain ⟨a, f⟩ := (flat g' (List.mem_of_getElem? e) x.1 x.2).1; exact ⟨a, fun _ q _ _ => Option.some.inj q ▸ f⟩
      · exact ⟨0, fun _ q a b => absurd (Option.some.inj q ▸ ⟨a, b⟩) x⟩
  choose base H using pick
  have ptr {g' : Given} (n : g'.runs ≠ []) : g'.pointer ∧ ¬ g'.data := by_contra fun x => n (data_runs x)
  have two {r q} (hr : r ∈ g.runs) (hq : q ∈ g.runs) : r = q ∨ (r.2.1 + r.2.2 ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ r.2.1) ∧ (r.1 + 8 * r.2.2 ≤ q.1 ∨ q.1 + 8 * q.2.2 ≤ r.1) := by
    by_cases e : r = q
    · exact .inl e
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rcases Nat.lt_trichotomy i j with l | rfl | l
      · exact .inr (List.pairwise_iff_getElem.1 apart i j hi hj l)
      · exact absurd rfl e
      · exact .inr ((List.pairwise_iff_getElem.1 apart j i hj hi l).imp .symm .symm)
  have place (c : ℕ) : ∃ p, (∀ r ∈ g.runs, r.2.1 ≤ c → c < r.2.1 + r.2.2 → p = N + r.1 / 8 + (c - r.2.1)) ∧ ((∀ r ∈ g.runs, c < r.2.1 ∨ r.2.1 + r.2.2 ≤ c) → p = c) := by
    by_cases x : ∃ r ∈ g.runs, r.2.1 ≤ c ∧ c < r.2.1 + r.2.2
    · obtain ⟨r, hr, a⟩ := x
      refine ⟨N + r.1 / 8 + (c - r.2.1), fun q hq b d => ?_, fun y => ?_⟩
      · rcases two hr hq with rfl | z; · rfl
        omega
      · have := y r hr; omega
    · exact ⟨c, fun r hr a b => absurd ⟨r, hr, a, b⟩ x, fun _ => rfl⟩
  choose pos inside outside using place
  have cases (c : ℕ) : (∃ r ∈ g.runs, r.2.1 ≤ c ∧ c < r.2.1 + r.2.2 ∧ pos c = N + r.1 / 8 + (c - r.2.1)) ∨ (∀ r ∈ g.runs, c < r.2.1 ∨ r.2.1 + r.2.2 ≤ c) ∧ pos c = c := by
    by_cases x : ∃ r ∈ g.runs, r.2.1 ≤ c ∧ c < r.2.1 + r.2.2
    · obtain ⟨r, hr, a⟩ := x; exact .inl ⟨r, hr, a.1, a.2, inside c r hr a.1 a.2⟩
    · have y : ∀ r ∈ g.runs, c < r.2.1 ∨ r.2.1 + r.2.2 ≤ c := fun r hr => by_contra fun z => x ⟨r, hr, by omega⟩
      exact .inr ⟨y, outside c y⟩
  have other {i : ℕ} {g' : Given} {q : ℕ × ℕ × ℕ} {t : ℕ} (e : gs[i]? = some g') (hq : q ∈ g'.runs) (ht : t < q.2.2) : pos (q.2.1 + t) = q.2.1 + t ∧ q.2.1 + t < N := by
    have p := ptr (List.ne_nil_of_mem hq)
    have f := flat g' (List.mem_of_getElem? e) p.1 p.2
    have := (H i g' e p.1 p.2).2.1 q hq
    exact ⟨outside _ fun r hr => by have := f.2 r hr q hq; omega, by omega⟩
  refine ⟨pos, fun i => match i with | 0 => N | i + 1 => base i, ⟨fun i hi j hj e => ?_, fun i hi => ?_, unit, fun i g' e a b => ?_, fun i g' e r hr => ?_, fun i g' e n g'' m r hr t ht => ?_⟩, rfl, fun x hx i hi e => ?_⟩
  · rcases cases i with ⟨r, hr, a⟩ | a <;> rcases cases j with ⟨q, hq, b⟩ | b
    · have := own r hr; have := own q hq
      rcases two hr hq with rfl | z <;> omega
    all_goals omega
  · rcases cases i with ⟨r, hr, a⟩ | a
    · have := own r hr; omega
    · omega
  · match i, e with
    | 0, e => cases e; dsimp only; omega
    | i + 1, e => have := (H i g' e a b).1; dsimp only; omega
  · match i, e with
    | 0, e => cases e; have := own r hr; exact ⟨this.2.1, this.1, fun t ht => by rw [inside _ r hr (by omega) (by omega)]; dsimp only; omega⟩
    | i + 1, e =>
      have p := ptr (List.ne_nil_of_mem hr)
      have := (H i g' e p.1 p.2).2.1 r hr
      exact ⟨this.2.2, this.1, fun t ht => by rw [(other e hr ht).1]; dsimp only; omega⟩
  · match i, e with
    | 0, e =>
      cases e
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨r, hr, by omega, by omega⟩
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem m
        have := other hj hr ht; right; dsimp only; omega
    | i + 1, e =>
      have p := ptr n
      have f := H i g' e p.1 p.2
      dsimp only
      rcases cases (r.2.1 + t) with ⟨q, hq, a⟩ | a
      · have := f.1; right; omega
      · by_cases x : base i ≤ r.2.1 + t ∧ 8 * (r.2.1 + t) < 8 * base i + g'.size.getD 0
        · exact .inl (f.2.2 _ x.1 x.2)
        · right; omega
  · rcases cases i with ⟨r, hr, a⟩ | a
    · have := own r hr; have := hx r hr; omega
    · omega

/-- What Executes asks of data. -/
def Sized (env : ℕ → Data) (gs : List Given) : Prop :=
  ∀ g ∈ gs, g.data → g.content ≠ .nothing → g.bytes env = g.unit * (g.elements env).length ∧ ∀ n ∈ g.length env, g.off + g.unit * n ≤ g.bytes env

def byteAt (l : List ℕ) (u o : ℕ) : UInt8 := .ofNat (l.getD (o / u) 0 >>> (8 * (o % u)))

/-- Cells in a row of M words at c, and each object of data at a place of its own. -/
theorem laid_of {gs N M pos base mem env} {μ : Bytes'} (P : Placed gs N M pos base) (z : Sized env gs) (c : At) (d : ℕ → At) (w : ℕ → ℕ) (lo hi) (hw : ∀ i < N, w (pos i) = (mem i).toNat)
    (hc : ∀ o < 8 * M, μ (c.plus o) = some (.ofNat (w (o / 8) >>> (8 * (o % 8)))))
    (hd : ∀ i g, gs[i]? = some g → g.data → (∀ o < g.bytes env, μ ((d i).plus o) = some (byteAt (g.elements env) g.unit o)) ∧ Apart (d i) (g.bytes env) c (8 * M) ∧
      ∀ j g', gs[j]? = some g' → g'.data → i ≠ j → Apart (d i) (g.bytes env) (d j) (g'.bytes env)) :
    Laid mem env gs μ ⟨N, fun i => c.plus (8 * pos i), fun i => if gs[i]?.any (·.data) then d i else c.plus (8 * base i), lo, hi⟩ := by
  have none {g : Given} (x : ¬ g.data) : g.elements env = [] := by unfold Given.data Given.pointer Given.elements at *; split <;> simp_all
  have size {g : Given} (x : ¬ g.data) : g.bytes env = g.size.getD 0 := by simp [Given.bytes, none x]
  have run {g : Given} (n : g.runs ≠ []) : g.pointer ∧ ¬ g.data := by_contra fun x => n (data_runs x)
  have near {g' : Given} {r : ℕ × ℕ × ℕ} {t : ℕ} (m : g' ∈ gs) (hr : r ∈ Given.runs g') (ht : t < r.2.2) : r.2.1 + t < N := by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m; have := (P.runs j g' hj r hr).1; omega
  have away {a n i} (x : Apart a n c (8 * M)) (hi : i < N) : Apart a n (c.plus (8 * pos i)) 8 := by have := P.top i hi; unfold Apart At.plus at *; dsimp only; omega
  refine ⟨fun i hi j x e b hb => ?_, fun i hi j hj ne => ?_, fun i g e r hr => ?_, fun i g e j x ex b hb => ?_, fun i g e p o ho => ?_, fun i g e p g' m r hr t ht => ?_,
    fun i g e n g' m r hr t ht => ?_, fun i g e p _ => ?_⟩ <;> dsimp only at *
  · have := P.top i hi
    match j, e with
    | 0, e =>
      cases e
      rw [show (c.plus (8 * pos i)).plus (8 * 0 + b) = c.plus (8 * pos i + b) by simp [At.plus, Nat.add_assoc], hc _ (by omega), show (8 * pos i + b) / 8 = pos i by omega, show (8 * pos i + b) % 8 = b by omega, hw i hi]
  · have : pos i ≠ pos j := fun x => ne (P.inj i hi j hj x)
    unfold Apart At.plus; dsimp only; omega
  · have := P.runs i g e r hr
    refine ⟨this.1, fun t ht => ?_⟩
    simp only [e, Option.any_some, (run (List.ne_nil_of_mem hr)).2, Bool.false_eq_true, if_false, this.2.2 t ht, At.plus, Prod.mk.injEq, true_and]; omega
  · by_cases p : g.data
    · have lt := (List.getElem?_eq_some_iff.1 ex).1
      have ne : g.content ≠ .nothing := fun q => by simp [Given.elements, q] at lt
      have s := (z g (List.mem_of_getElem? e) p ne).1
      have u : 0 < g.unit := by omega
      have : g.unit * j + b < g.unit * (g.elements env).length := by have := Nat.mul_le_mul_left g.unit (Nat.succ_le_of_lt lt); rw [Nat.mul_succ] at this; omega
      simp only [e, Option.any_some, p, if_true]
      rw [(hd i g e p).1 _ (s ▸ this), byteAt, Nat.mul_add_div u, Nat.mul_add_mod, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, Nat.add_zero, List.getD_eq_getElem?_getD, ex]; rfl
    · simp [none p] at ex
  · by_cases q : g.data <;> simp only [e, Option.any_some, q, Bool.false_eq_true, if_true, if_false]
    · rw [(hd i g e q).1 o ho]; rfl
    · have := P.ends i g e p q
      rw [size q] at ho
      rw [show (c.plus (8 * base i)).plus o = c.plus (8 * base i + o) by simp [At.plus, Nat.add_assoc], hc _ (by omega)]; rfl
  · simp only [e, Option.any_some, p, if_true]; exact away (hd i g e p).2.1 (near m hr ht)
  · refine (P.alone i g e n g' m r hr t ht).imp_right fun x => ?_
    simp only [e, Option.any_some, (run n).2, Bool.false_eq_true, if_false, size (run n).2, Apart, At.plus]; omega
  · simp only [e, Option.any_some, p, if_true]
    refine ⟨fun c hc => away (hd i g e p).2.1 hc, fun j g' e' p' ne => .inr ?_⟩
    by_cases q : g'.data <;> simp only [e', Option.any_some, q, Bool.false_eq_true, if_true, if_false]
    · exact (hd i g e p).2.2 j g' e' q ne
    · have := P.ends j g' e' p' q; have := (hd i g e p).2.1
      rw [size q]; unfold Apart At.plus at *; dsimp only; omega

theorem words_of {gs N M pos base} (P : Placed gs N M pos base) (mem : ℕ → W) (other : ℕ → ℕ) : ∃ w : ℕ → ℕ, (∀ i < N, w (pos i) = (mem i).toNat) ∧ ∀ x, (∀ i < N, pos i ≠ x) → w x = other x :=
  ⟨fun x => if h : ∃ i < N, pos i = x then (mem h.choose).toNat else other x, fun i hi => by
    have h : ∃ j < N, pos j = pos i := ⟨i, hi, rfl⟩
    simp only [dif_pos h]; rw [P.inj _ h.choose_spec.1 i hi h.choose_spec.2], fun x n => dif_neg fun ⟨i, hi, e⟩ => n i hi e⟩

end NistP.GoSmall.Seam
