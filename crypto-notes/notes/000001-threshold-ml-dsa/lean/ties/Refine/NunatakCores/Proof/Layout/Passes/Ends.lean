import Refine.NunatakCores.Proof.Layout.Passes.Parts
/-! # The last steps of Algorithm 2 are not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable [Sl] [Dp]
variable (W : Words64) {p : Profile} {r : Roles} {j₀ : ℕ} {B : ℕ → ℕ} {M : ℕ} {c : circuit.Builder} {n : ℕ} (h : St ⟨p, r, j₀, B⟩ M c n)
  (hM : 10000 ≤ M) (hp : Row p)
  {count side s : ℕ} (hs : s < p.slots.val) (hc : 0 < count ∧ count ≤ 384) (h1 : count * placesIn p side s ≤ M) (h2 : count * groupsIn p side s ≤ M)
include W h hM hp hs hc h1 h2

theorem places_ok {l : List Wire} (hr : l.length = lines p) (hl : ∀ w ∈ l, Bits (count * groupsIn p side s) c w) (hn : n + 2 * M < 2 ^ 31) :
    byPlace count (runs p (size p side) s) l c ⦃ w c' => St ⟨p, r, j₀, B⟩ M c' (n + 2 * M) ∧ Ext c c' ∧ Bits (count * placesIn p side s) c' w ∧
      (∃ v, (node c'.P w.val).op = .Concat v ∧ ∀ y ∈ v.val, y.1 ∈ l) ∧ ∀ j < 32,
        (∀ x ∈ l, (node c.P x.val).ready.val = 0 ∧ (node c.P x.val).known.val = 2 ^ j) →
          Wired c'.P w .Bit (count * placesIn p side s) 0 (2 ^ j) ⦄ :=
  have := hp.lines_le
  have g0 := hp.groups_le side hs
  byPlace_ok W h hM hc (by rw [runs_length, hr]) (by rw [runs_length]; omega) (by rw [runs_sum hp hs]) h1 h2 hl
    (Nat.mul_pos hc.1 (by omega)) rfl (first_run h.2 side hs) hn

theorem digits_ok {sums : List (List Wire)} {d low : ℕ} (hd : d ≤ 24) (hl : sums.length = lines p)
    (hw : ∀ l ∈ sums, l.length = d ∧ ∀ w ∈ l, Bits (count * groupsIn p side s) c w) (hn : n + 48 * M < 2 ^ 31) :
    (List.range' low (d - low)).mapM (m := Build) (fun i => do byPlace count (runs p (size p side) s) (← sums.mapM (item · i))) c
      ⦃ out c' => St ⟨p, r, j₀, B⟩ M c' (n + 48 * M) ∧ Ext c c' ∧ out.length = d - low ∧ ∀ w ∈ out, Bits (count * placesIn p side s) c' w ⦄ := by
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun _ w e => Bits (count * placesIn p side s) e w) (2 * M) 24 (48 * M) h (by simp; omega) (by omega) hn
    (fun _ _ _ _ e x => e.bits x) fun i hi e m x he hm => ?_) ?_
  · have : i < d := by simp at hi; omega
    refine bind_then (items_mem e fun l hl => (hw l hl).1 ▸ this) ?_
    rintro out _ ⟨rfl, a, b⟩
    refine weaken (places_ok W he hM hp hs hc h1 h2 (a.trans hl) (fun w hw' => ?_) hm) fun _ _ y => ⟨y.1, y.2.1, y.2.2.1⟩
    obtain ⟨l, u, v⟩ := b w hw'
    exact x.bits ((hw l u).2 w v)
  · rintro out e ⟨a, b, l, -, f⟩
    exact ⟨a, b, by simpa using l, fun w hw => (f w hw).choose_spec.2⟩

theorem nonce_kept_ok {u : List (List (List Wire))} {k : ℕ} (hr : IsRoles p r) (hu : Dithers p r k 3 c u) (ek : k = count * groupsIn p side s) (hn : n + 54 * M < 2 ^ 31) :
    (u.flatMap fun x => (List.range 3).map fun e => x.map (·[e]!)).mapM (byPlace count (runs p (size p side) s)) c
      ⦃ out c' => St ⟨p, r, j₀, B⟩ M c' (n + 54 * M) ∧ Ext c c' ∧ out.length = 3 * T p ∧ (∀ w ∈ out, Bits (count * placesIn p side s) c' w) ∧
        ∀ i (h : i < out.length), Wired c'.P out[i] .Bit (count * placesIn p side s) 0 (2 ^ signer r (i / 3)) ∧
          ∃ l, (node c'.P out[i].val).op = .Concat l ∧ ∀ y ∈ l.val, Source c'.P y.1 .Bit k (own (signer r (i / 3))) ⦄ := by
  obtain ⟨t1, t2⟩ := threes (fun (x : List (List Wire)) e => x.map (·[e]!)) u
  have := hp.f_le
  have u1 := hu.1
  have all : ∀ j (h : j < u.length), ∀ e < 3, (u[j].map (·[e]!)).length = lines p ∧
      ∀ w ∈ u[j].map (·[e]!), Live c w ∧ Source c.P w .Bit k (own (signer r j)) := by
    intro j hj e he
    obtain ⟨a, b⟩ := hu.2 j hj
    refine ⟨by simpa using a, fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    exact (b y hy).2 _ (get_mem ((b y hy).1 ▸ he))
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun (l : List Wire) w e => Bits (count * placesIn p side s) e w ∧
    (∃ v, (node e.P w.val).op = .Concat v ∧ ∀ y ∈ v.val, y.1 ∈ l) ∧ ∀ j < 32, (∀ x ∈ l, Source c.P x .Bit k (own j)) →
      Wired e.P w .Bit (count * placesIn p side s) 0 (2 ^ j)) (2 * M) 27 (54 * M) h (by unfold T at u1; omega) (by omega) hn
    (fun _ _ _ _ e x => ⟨e.bits x.1, let ⟨v, a, b⟩ := x.2.1; ⟨v, (e.grows.op x.1.2.1.1).trans a, b⟩, fun j hj y => e.grows.wired (x.2.2 j hj y)⟩)
    fun l hl e m x he hm => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨hj, e', he', eq⟩ := t2 i hi
    obtain ⟨a, b⟩ := all _ hj e' he'
    rw [eq]
    refine weaken (places_ok W he hM hp hs hc h1 h2 a (fun w hw => ek ▸ x.bits (Source.bits (b w hw).1 (b w hw).2)) hm) ?_
    rintro w d ⟨y1, y2, y3, y4, y5⟩
    refine ⟨y1, y2, y3, y4, fun j hj z => y5 j hj fun w hw => ?_⟩
    have := (x.grows.source (z w hw)).1
    exact ⟨this.2.1, this.2.2.trans (by simp only [own, knowers]; rw [word_val (by omega)])⟩
  · rintro out d ⟨a, b, l, e, f⟩
    refine ⟨a, b, by rw [l, t1, u1], fun w hw => (f w hw).choose_spec.2.1, fun i hi => ?_⟩
    obtain ⟨-, ⟨v, y1, y2⟩, y3⟩ := e i (l ▸ hi) hi
    obtain ⟨hj, e', he', eq⟩ := t2 i (l ▸ hi)
    rw [eq] at y2 y3
    have lt : signer r (i / 3) < 32 := listed_lt (get_mem (by rw [signers_length hr]; omega))
    exact ⟨y3 _ lt fun w hw => ((all _ hj e' he').2 w hw).2, v, y1, fun y hy => b.grows.source ((all _ hj e' he').2 _ (y2 y hy)).2⟩

omit hp hs hc h1 h2
theorem g_ok {digits : List Wire} {k : ℕ} (U : ℕ → ℕ) (hk : k ≤ M) (k0 : 0 < k) (tc : Dp.t < Sl.cap)
    (hU : ∀ e, Seated ⟨p, r, j₀, B⟩ (U e) p.f.val ∧ (Sl.s = 0 ∨ U e = r.preparers.val)) (hl : digits.length = 3) (hw : ∀ w ∈ digits, Bits k c w)
    (hn : n + 10 * M < 2 ^ 31) :
    (List.range 3).mapM (m := Build) (fun e => do «open» ⟨vec [], some (← item digits e), none⟩ (U e)) c
      ⦃ g c' => St ⟨p, r, j₀, B⟩ M c' (n + 10 * M) ∧ Ext c c' ∧ g.length = 3 ∧ ∀ u ∈ g, Disclosed c'.P u .Bit k ⦄ := by
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun _ u e => Disclosed e.P u .Bit k) (3 * M + 8) 3 (10 * M) h (by simp) (by omega) hn
    (fun _ _ _ _ e x => e.grows.opened x) fun i hi e m x he hm => ?_) ?_
  · exact bind_item (hl ▸ List.mem_range.1 hi) fun a ha => open_ok W he hk hm (x.bits (hw a ha)) k0 (hU i) tc
  · rintro out e ⟨a, b, l, -, f⟩
    exact ⟨a, b, by simpa using l, fun w hw => (f w hw).choose_spec.2⟩
theorem pairs_ok {digits : List Wire} {k m : ℕ} (hk : k ≤ M) (k0 : 0 < k) (tc : Dp.t < Sl.cap) (hm : m ≤ 16) (hl : m ≤ digits.length) (hw : ∀ w ∈ digits, Bits k c w)
    (hn : n + 33 * M < 2 ^ 31) :
    (List.range (m / 2)).mapM (m := Build) (fun i => do Gate.keep gates [(← item digits (2 * i), ← item digits (2 * i + 1))] none) c
      ⦃ out c' => St ⟨p, r, j₀, B⟩ M c' (n + 33 * M) ∧ Ext c c' ∧ out.length = m / 2 ∧ ∀ w ∈ out, BitsAt (Dp.t + 1) k c' w ⦄ := by
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun _ w e => BitsAt (Dp.t + 1) k e w) (4 * (M + 8)) 8 (33 * M) h (by simp; omega) (by omega) hn
    (fun _ _ _ _ e x => e.bits x) fun i hi e m x he hm => ?_) ?_
  · have := List.mem_range.1 hi
    exact bind_item (by omega) fun a ha => bind_item (by omega) fun b hb =>
      (steady W hk k0).keep (l := [(a, b)]) tc he hm (by simp) (by simpa using ⟨x.bits (hw a ha), x.bits (hw b hb)⟩) (by simp)
  · rintro out e ⟨a, b, l, -, f⟩
    exact ⟨a, b, by simpa using l, fun w hw => (f w hw).choose_spec.2⟩
theorem outputs_ok {kept : List Wire} {k : ℕ} (hl : kept.length ≤ 28) (hw : ∀ w ∈ kept, Bits k c w) (hn : n + M < 2 ^ 31) :
    kept.forM (m := Build) (fun w => act (Program.output · w)) c ⦃ _u c' => St ⟨p, r, j₀, B⟩ M c' (n + M) ∧ Ext c c' ∧ ∀ w ∈ kept, Output c'.P w k ⦄ :=
  weaken ((countedSt ⟨p, r, j₀, B⟩ M).forM kept _ (fun w e => Bits k e w) (fun w e => Output e.P w k) h (by omega) (fun _ _ _ e x => e.bits x)
    (fun _ _ _ e x => e.grows.output x) hw fun _ _ _ a b d => output_ok W b d a) fun _ _ ⟨a, b⟩ => ⟨(countedSt ⟨p, r, j₀, B⟩ M).mono a (by omega), b⟩

end Refine.NunatakCores.Proof.Pass
