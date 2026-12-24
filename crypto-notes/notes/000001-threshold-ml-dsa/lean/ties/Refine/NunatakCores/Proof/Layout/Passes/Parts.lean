import Refine.NunatakCores.Proof.Layout.Passes.Dealt
/-! # The steps of Algorithm 2 are not refused -/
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
  (hM : 10000 ≤ M) (hp : Row p) (hr : IsRoles p r) {k : ℕ} (hk : k ≤ M) (k0 : 0 < k)
include W h hM hp hr hk k0

theorem xi_ok (s : ℕ) (ht : c.P.terms.n = p.n) (hn : n + 35 * M < 2 ^ 31) :
    (List.range (chain p).D).mapM (fun i => source (family p r s i) .Residue k) c ⦃ xi c' => St ⟨p, r, j₀, B⟩ M c' (n + 35 * M) ∧ Ext c c' ∧
      xi.length = (chain p).D ∧ ∀ i (h : i < xi.length), Live c' xi[i] ∧ Source c'.P xi[i] .Residue k (family p r s i) ⦄ := by
  have := hp.lines_le
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun i w d => Live d w ∧ Source d.P w .Residue k (family p r s i)) (2 * M + 3) 17 (35 * M) h
    (by simp; omega) (by omega) hn (fun _ _ _ _ e x => ⟨e.live x.1, e.grows.source x.2⟩) fun i hi d m e hd hm => ?_) ?_
  · refine weaken (source_ok W hd (by omega) (.inr rfl) ?_ k0 (hd.family s (List.mem_range.1 hi))) fun _ _ ⟨a, b⟩ => ⟨(countedSt ⟨p, r, j₀, B⟩ M).mono a (by omega), b⟩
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
    (xi.take (dealers p)).zipIdx.mapM (fun x => dealt (dealer p r s x.2) x.1 b top) c ⦃ out c' => St ⟨p, r, j₀, fun j => B j + k⟩ M c' (n + 1037 * M) ∧
      Ext c c' ∧ out.length = dealers p ∧ ∀ i (h : i < out.length), out[i].1.length = 22 + top ∧ (∀ w ∈ out[i].1, Input c'.P w (dealer p r s i) k) ∧
        out[i].2.length = b + top ∧ ∀ w ∈ out[i].2, Bits k c' w ⦄ := by
  have := hp.lines_le; have := (chain_facts hp).2.2
  have len : (xi.take (dealers p)).zipIdx.length = dealers p := by simp; omega
  have lt : ∀ x ∈ (xi.take (dealers p)).zipIdx, x.2 < dealers p := fun x hx => by
    have := List.snd_lt_of_mem_zipIdx hx; simp at this; omega
  have z : (xi.take (dealers p)).zipIdx.length * (61 * M) ≤ 17 * (61 * M) := Nat.mul_le_mul_right _ (by omega)
  refine weaken (owners_ok _ (fun x => dealer p r s x.2) (61 * M) k j₀ _ (fun (x : Wire × ℕ) (y : List Wire × List Wire) d => y.1.length = 22 + top ∧
    (∀ w ∈ y.1, Input d.P w (dealer p r s x.2) k) ∧ y.2.length = b + top ∧ ∀ w ∈ y.2, Bits k d w) h (by omega) ?_ (fun _ => le_rfl)
    (fun _ _ _ _ e x => ⟨x.1, fun w hw => e.grows.input (x.2.1 w hw), x.2.2.1, fun w hw => e.bits (x.2.2.2 w hw)⟩) fun x hx' d m j B' hj e hd hm => ?_) ?_
  · refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.of_map (·.2) (by simpa using List.nodup_range'))
    have := h.2.dealer_inj s (lt a ha) (lt b hb) e
    have u := List.mem_zipIdx_iff_getElem?.1 ha; have v := List.mem_zipIdx_iff_getElem?.1 hb
    rw [this, v] at u; exact Prod.ext (Option.some.inj u).symm this
  · have := dealer_lt hp hr s x.2; have := hp.n_le
    have hm' := hx _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hx'))
    obtain rfl : j = j₀ := hj.elim id id
    exact dealt_ok W hd hM hk k0 (h.2.dealer_prep s (lt x hx')) (by omega) ht hb (e.live hm'.1) (e.grows.isWire hm'.2) hm
  · rintro out d ⟨a, b, e⟩
    exact ⟨a.mono (by omega), b, e.length_eq.symm.trans len, fun i hi => by simpa using e.get (e.length_eq ▸ hi) hi⟩

theorem dithers_ok {t : ℕ} (ht : t ≤ 3) (hn : n + 217 * M < 2 ^ 31) :
    (listed r.signers.val).mapM (fun j => times (lines p) (times t (source (own j) .Bit k))) c ⦃ u c' => St ⟨p, r, j₀, B⟩ M c' (n + 217 * M) ∧ Ext c c' ∧
      Dithers p r k t c' u ⦄ := by
  have := hp.lines_le; have := hp.f_le; have len := signers_length hr
  refine weaken ((countedSt ⟨p, r, j₀, B⟩ M).mapM' _ _ (fun j (x : List (List Wire)) d => x.length = lines p ∧ ∀ y ∈ x, y.length = t ∧ ∀ w ∈ y, Live d w ∧ Source d.P w .Bit k (own j))
    (24 * M + 36) 9 (217 * M) h (by unfold T at len; omega) (by omega) hn
    (fun _ _ _ _ e x => ⟨x.1, fun y hy => ⟨(x.2 y hy).1, fun w hw => let z := (x.2 y hy).2 w hw; ⟨e.live z.1, e.grows.source z.2⟩⟩⟩)
    fun j hj d m e hd hm => ?_) ?_
  · refine times_ok _ _ (fun (y : List Wire) d => y.length = t ∧ ∀ w ∈ y, Live d w ∧ Source d.P w .Bit k (own j)) (6 * M + 9) 4 (24 * M + 36) hd (by omega) (by omega) hm
      (fun _ _ _ e x => ⟨x.1, fun w hw => ⟨e.live (x.2 w hw).1, e.grows.source (x.2 w hw).2⟩⟩) fun d m _ hd hm => ?_
    refine times_ok _ _ (fun w d => Live d w ∧ Source d.P w .Bit k (own j)) (2 * M + 3) 3 (6 * M + 9) hd ht (by omega) hm
      (fun _ _ _ e x => ⟨e.live x.1, e.grows.source x.2⟩) fun d m _ hd hm => ?_
    have := listed_lt hj
    refine weaken (source_ok W hd (by omega) (.inl rfl) ?_ k0 (hd.2.own (hd.2.signer hj))) fun _ _ ⟨a, b⟩ => ⟨(countedSt ⟨p, r, j₀, B⟩ M).mono a (by omega), b⟩
    show (word j).val < 32
    rw [word_val (by omega)]; omega
  · rintro u d ⟨a, b, l, e, -⟩
    refine ⟨a, b, l.trans len, fun j hj => ?_⟩
    have := e j (l ▸ hj) hj
    rwa [signer, getElem!_pos (listed r.signers.val) j (l ▸ hj)]

omit hr in
theorem sums_ok {words : List (List Wire)} {u : List (List (List Wire))} {d t : ℕ} (ht : t ≤ 3) (hd : 3 ≤ d ∧ d ≤ 24)
    (hl : words.length = (chain p).D) (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Bits k c w) (hu : Dithers p r k t c u)
    (tc : Dp.t + 216 ≤ Sl.cap) (hn : n + 5261 * M < 2 ^ 31) :
    Gate.lines gates (chain p) words ((List.range (lines p)).map fun line => (List.range t).map fun e => u.map fun x => (x[line]!)[e]!) c
      ⦃ out c' => St ⟨p, r, j₀, B⟩ M c' (n + 5261 * M) ∧ Ext c c' ∧ out.length = lines p ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, BitsAt (Dp.t + 216) k c' w ⦄ := by
  have deep : ((chain p).inner.length + 1) * d ≤ 9 * 24 := Nat.mul_le_mul (by have := chain_inner_le hp; omega) hd.2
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
  refine weaken (lines_graded (steady W hk k0) (chain p) words more d h (by omega) (by omega) (hl ▸ f1) (t := Dp.t) (by omega)
    (List.ne_nil_of_length_pos (by omega)) hw (by simp [hmore, lines]) fun m hm => ?_) fun _ _ ⟨a, b, e, f⟩ =>
      ⟨(countedSt ⟨p, r, j₀, B⟩ M).mono a (by omega), b, e, fun l hl => ⟨(f l hl).1, fun w hw => ((f l hl).2 w hw).up (by omega)⟩⟩
  obtain ⟨line, hline, rfl⟩ := List.mem_map.1 hm
  refine ⟨by simp; omega, fun l hl w hw => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨a, b⟩ := hu.2 j hj
  obtain ⟨y, z⟩ := b _ (get_mem (a ▸ List.mem_range.1 hline))
  have := z _ (get_mem (y ▸ List.mem_range.1 he))
  exact Source.bits this.1 this.2

end Refine.NunatakCores.Proof.Pass
