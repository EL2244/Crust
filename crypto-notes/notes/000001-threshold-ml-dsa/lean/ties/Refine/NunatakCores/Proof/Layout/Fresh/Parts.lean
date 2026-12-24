import Refine.NunatakCores.Proof.Layout.Fresh.Dealt
/-! # The steps of Algorithm 2 -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
theorem threes {α β : Type} (g : α → ℕ → β) (u : List α) : (u.flatMap fun x => (List.range 3).map (g x)).length = 3 * u.length ∧
    ∀ i (h : i < (u.flatMap fun x => (List.range 3).map (g x)).length), ∃ h' : i / 3 < u.length, ∃ e < 3,
      (u.flatMap fun x => (List.range 3).map (g x))[i] = g u[i / 3] e := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have e : ((x :: u).flatMap fun x => (List.range 3).map (g x)) = g x 0 :: g x 1 :: g x 2 :: u.flatMap fun x => (List.range 3).map (g x) := rfl
    simp only [e, List.length_cons, ih.1]
    refine ⟨by omega, fun i h => ?_⟩
    match i with
    | 0 => exact ⟨by omega, 0, by omega, rfl⟩
    | 1 => exact ⟨by omega, 1, by omega, rfl⟩
    | 2 => exact ⟨by omega, 2, by omega, rfl⟩
    | i + 3 =>
      obtain ⟨a, e, b, d⟩ := ih.2 i (by rw [ih.1]; omega)
      exact ⟨by omega, e, b, by simp only [List.getElem_cons_succ, d, show (i + 3) / 3 = i / 3 + 1 by omega]⟩
theorem get_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
/-- The dithers of the signers, by line and digit. -/
def Dithers (p : Profile) (r : Roles) (k t : ℕ) (c : circuit.Builder) (u : List (List (List Wire))) : Prop :=
  u.length = T p ∧ ∀ j (h : j < u.length), u[j].length = lines p ∧
    ∀ y ∈ u[j], y.length = t ∧ ∀ w ∈ y, Live c w ∧ Source c.P w .Bit k (own (signer r j))
theorem Dithers.ext {p r k t c c' u} (h : Dithers p r k t c u) (e : Ext c c') : Dithers p r k t c' u :=
  ⟨h.1, fun j hj => ⟨(h.2 j hj).1, fun y hy => ⟨((h.2 j hj).2 y hy).1, fun w hw =>
    let x := ((h.2 j hj).2 y hy).2 w hw; ⟨e.live x.1, e.grows.source x.2⟩⟩⟩⟩

variable (W : Words64) {M : ℕ} {c : circuit.Builder} {n : ℕ} (h : St M c n) (hM : 10000 ≤ M) {p : Profile} {r : Roles} (hp : Row p)
  (hr : IsRoles p r) {k : ℕ} (hk : k ≤ M)
include W h hM hp hr hk

theorem xi_ok (s : ℕ) (ht : c.P.terms.n = p.n) (hn : n + 35 * M < 2 ^ 31) :
    (List.range (chain p).D).mapM (fun i => source (family p r s i) .Residue k) c ⦃ xi c' => St M c' (n + 35 * M) ∧ Ext c c' ∧
      xi.length = (chain p).D ∧ ∀ i (h : i < xi.length), Live c' xi[i] ∧ Source c'.P xi[i] .Residue k (family p r s i) ⦄ := by
  have := hp.lines_le
  refine weaken ((countedSt M).mapM' _ _ (fun i w d => Live d w ∧ Source d.P w .Residue k (family p r s i)) (2 * M + 3) 17 (35 * M) h
    (by simp; omega) (by omega) hn (fun _ _ _ _ e x => ⟨e.live x.1, e.grows.source x.2⟩) fun i _ d m e hd hm => ?_) ?_
  · refine weaken (source_ok W hd (by omega) (.inr rfl) ?_) fun _ _ ⟨a, b⟩ => ⟨(countedSt M).mono a (by omega), b⟩
    have := dealer_lt hp hr s i; have := hp.n_le
    unfold family; split
    · show (word _).val < 32
      rw [word_val (by omega)]; omega
    · show (word32 _).val < _
      rw [within_val hp hr, e.grows.terms, ht]; exact within_lt hp hr s i
  · rintro xi d ⟨a, b, l, e, -⟩
    simp only [List.length_range] at l e
    exact ⟨a, b, l, fun i hi => by simpa using e i (l ▸ hi) hi⟩

theorem dealts_ok (s : ℕ) {xi : List Wire} {b top : ℕ} (ht : top = 3 ∨ top = 4) (hb : b ≤ 23) (hl : xi.length = (chain p).D)
    (hx : ∀ w ∈ xi, Live c w ∧ IsWire c.P w.val .Residue k) (hn : n + 1037 * M < 2 ^ 31) :
    (xi.take (dealers p)).zipIdx.mapM (fun x => dealt (dealer p r s x.2) x.1 b top) c ⦃ out c' => St M c' (n + 1037 * M) ∧ Ext c c' ∧
      out.length = dealers p ∧ ∀ i (h : i < out.length), out[i].1.length = 22 + top ∧ (∀ w ∈ out[i].1, Input c'.P w (dealer p r s i) k) ∧
        out[i].2.length = b + top ∧ ∀ w ∈ out[i].2, Bits k c' w ⦄ := by
  have := hp.lines_le; have := (chain_facts hp).2.2
  have len : (xi.take (dealers p)).zipIdx.length = dealers p := by simp; omega
  refine weaken ((countedSt M).mapM' _ _ (fun (x : Wire × ℕ) (y : List Wire × List Wire) d => y.1.length = 22 + top ∧ (∀ w ∈ y.1, Input d.P w (dealer p r s x.2) k) ∧
    y.2.length = b + top ∧ ∀ w ∈ y.2, Bits k d w) (61 * M) 17 (1037 * M) h (by omega) (by omega) hn
    (fun _ _ _ _ e x => ⟨x.1, fun w hw => e.grows.input (x.2.1 w hw), x.2.2.1, fun w hw => e.bits (x.2.2.2 w hw)⟩) fun x hx' d m e hd hm => ?_) ?_
  · have := dealer_lt hp hr s x.2; have := hp.n_le
    have hm' := hx _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hx'))
    exact dealt_ok W hd hM hk (by omega) ht hb (e.live hm'.1) (e.grows.isWire hm'.2) hm
  · rintro out d ⟨a, b, l, e, -⟩
    exact ⟨a, b, l.trans len, fun i hi => by simpa using e i (l ▸ hi) hi⟩

theorem dithers_ok {t : ℕ} (ht : t ≤ 3) (hn : n + 217 * M < 2 ^ 31) :
    (listed r.signers.val).mapM (fun j => times (lines p) (times t (source (own j) .Bit k))) c ⦃ u c' => St M c' (n + 217 * M) ∧ Ext c c' ∧
      Dithers p r k t c' u ⦄ := by
  have := hp.lines_le; have := hp.f_le; have len := signers_length hr
  refine weaken ((countedSt M).mapM' _ _ (fun j (x : List (List Wire)) d => x.length = lines p ∧ ∀ y ∈ x, y.length = t ∧ ∀ w ∈ y, Live d w ∧ Source d.P w .Bit k (own j))
    (24 * M + 36) 9 (217 * M) h (by unfold T at len; omega) (by omega) hn
    (fun _ _ _ _ e x => ⟨x.1, fun y hy => ⟨(x.2 y hy).1, fun w hw => let z := (x.2 y hy).2 w hw; ⟨e.live z.1, e.grows.source z.2⟩⟩⟩)
    fun j hj d m e hd hm => ?_) ?_
  · refine times_ok _ _ (fun (y : List Wire) d => y.length = t ∧ ∀ w ∈ y, Live d w ∧ Source d.P w .Bit k (own j)) (6 * M + 9) 4 (24 * M + 36) hd (by omega) (by omega) hm
      (fun _ _ _ e x => ⟨x.1, fun w hw => ⟨e.live (x.2 w hw).1, e.grows.source (x.2 w hw).2⟩⟩) fun d m _ hd hm => ?_
    refine times_ok _ _ (fun w d => Live d w ∧ Source d.P w .Bit k (own j)) (2 * M + 3) 3 (6 * M + 9) hd ht (by omega) hm
      (fun _ _ _ e x => ⟨e.live x.1, e.grows.source x.2⟩) fun d m _ hd hm => ?_
    have := listed_lt hj
    refine weaken (source_ok W hd (by omega) (.inl rfl) ?_) fun _ _ ⟨a, b⟩ => ⟨(countedSt M).mono a (by omega), b⟩
    show (word j).val < 32
    rw [word_val (by omega)]; omega
  · rintro u d ⟨a, b, l, e, -⟩
    refine ⟨a, b, l.trans len, fun j hj => ?_⟩
    have := e j (l ▸ hj) hj
    rwa [signer, getElem!_pos (listed r.signers.val) j (l ▸ hj)]

omit hr in
theorem sums_ok {words : List (List Wire)} {u : List (List (List Wire))} {d t : ℕ} (ht : t ≤ 3) (hd : 3 ≤ d ∧ d ≤ 24)
    (hl : words.length = (chain p).D) (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Bits k c w) (hu : Dithers p r k t c u)
    (hn : n + 5261 * M < 2 ^ 31) :
    Gate.lines gates (chain p) words ((List.range (lines p)).map fun line => (List.range t).map fun e => u.map fun x => (x[line]!)[e]!) c
      ⦃ out c' => St M c' (n + 5261 * M) ∧ Ext c c' ∧ out.length = lines p ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Bits k c' w ⦄ := by
  obtain ⟨f1, f2, f3⟩ := chain_facts hp
  have := hp.lines_le; have := hp.f_le
  set more := (List.range (lines p)).map fun line => (List.range t).map fun e => u.map fun x => (x[line]!)[e]! with hmore
  have hu1 : u.length ≤ 9 := by have := hu.1; unfold T at this; omega
  have w1 : (more.map weight).sum ≤ 108 := by
    have : (more.map weight).sum = lines p * (t * u.length) := by simp [hmore, weight, Function.comp_def]
    exact this ▸ Nat.mul_le_mul (by omega : lines p ≤ 4) (Nat.mul_le_mul ht hu1)
  have w2 : (weight (chain p).inner + weight (chain p).lines) * d ≤ 32 * 24 := Nat.mul_le_mul f2 hd.2
  have w3 : 6 * ((weight (chain p).inner + weight (chain p).lines) * d + (more.map weight).sum) * (M + 8 + 1) ≤ 5256 * (M + 8 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have D0 : 0 < (chain p).D := hp.onChain (P := fun _ _ c => 0 < c.D) (by decide)
  refine weaken (lines_total (steady W hk) (chain p) words more d h (by omega) (by omega) (hl ▸ f1)
    (List.ne_nil_of_length_pos (by omega)) hw (by simp [hmore, lines]) fun m hm => ?_) fun _ _ ⟨a, b⟩ => ⟨(countedSt M).mono a (by omega), b⟩
  obtain ⟨line, hline, rfl⟩ := List.mem_map.1 hm
  refine ⟨by simp; omega, fun l hl w hw => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨a, b⟩ := hu.2 j hj
  obtain ⟨y, z⟩ := b _ (get_mem (a ▸ List.mem_range.1 hline))
  have := z _ (get_mem (y ▸ List.mem_range.1 he))
  exact Source.bits this.1 this.2

end Refine.NunatakCores.Proof
