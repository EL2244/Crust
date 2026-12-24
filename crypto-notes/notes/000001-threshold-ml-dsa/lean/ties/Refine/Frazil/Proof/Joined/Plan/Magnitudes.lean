import Refine.Frazil.Proof.Joined.Depth.Named
import Refine.Frazil.Proof.Joined.Lively
import Refine.Frazil.Proof.Batch.Parts
/-! # The magnitudes and the adders of a part, on gates with a budget -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical
open seed_engine.program (Program Wire Public)
open frazil.batch (Builder)
open frazil.profile (Profile)
open frazil.tables (Constants)
open Refine.Frazil.Batch (Builds call gates lanesOf deeper magnitudes)
open Refine.Frazil.Tables (Form «alias» rows shared adders kept Split FitDeeper)
open Depth
set_option maxRecDepth 8000

section
variable (p : Profile) (k : Constants)
/-- The numbers of sources for the places and for the coins. -/
def sourceCounts (short : Bool) (a : ℕ) : ℕ × ℕ :=
  if ¬ Pulls p 0 then (4 + a + (k.cells.val[a]!).bits.val, 0) else if short then (4 + a + (deeper p a).cells.bits.val, 0)
  else (4 + a + 15 + if Split (deeper p a) (4 + a) then 1 else 0, 4 + a + (deeper p a).cells.bits.val - 17)
/-- The rounds of the forms of a magnitude. -/
def magnitudeDepths (short : Bool) (a : ℕ) : List (Form ℕ) :=
  let (x, y) := (List.replicate (sourceCounts p k short a).1 0, List.replicate (sourceCounts p k short a).2 0)
  if short then «alias» depth (if Pulls p 0 then (deeper p a).cells else k.cells.val[a]!) (digitsOf (4 + a)) (x.take (4 + a)) (x.drop (4 + a))
  else if Pulls p 0 then shared wdepth 0 (deeper p a) (4 + a) x y
  else rows depth (nats (k.rows.val[a]!).val) (x.take (4 + a - 1)) (x.drop (4 + a - 1))
/-- The kept bits and the columns of a part with adders, and their rounds. -/
def columns (a : ℕ) (bits : List Wire × List Wire) (sign pieces : List Wire) : Builds (List Public × List (Form Wire)) := do
  let m ← (← magnitudes p k false a bits).mapM (kept gates)
  let x ← m.mapM fun b => gates.sum [b, sign[0]!] false
  adders lanesOf (x ++ [← gates.sum [sign[0]!] true]) pieces (if Pulls p 1 then [] else sign)
def columnDepths (a : ℕ) : Id (List ℕ × List (Form ℕ)) := do
  let m ← (magnitudeDepths p k false a).mapM (kept depth)
  let x ← m.mapM fun b => depth.sum [b, 0] false
  adders wdepth (x ++ [← depth.sum [0] true]) (List.replicate ((4 + a + 1) * p.n.val) 0) (if Pulls p 1 then [] else [0])
end
theorem deeper_facts (p : Profile) {a : ℕ} (ha : a < 2) : FitDeeper (deeper p a) (4 + a) (52 + 12 * a) ∧ ∀ j < 4 + a,
    Varies (nats (deeper p a).own.val) (4 + a - 2) 17 j ∨ Varies (nats (deeper p a).deep.val) (4 + a - 1) (35 + 12 * a) j := by
  obtain ⟨D, e, -⟩ := spec_imp_exists (deeper_vary p.row (decide (Pulls p 1)))
  have ex : ∃ D, frazil.tables.levers.tables p.row (decide (Pulls p 1)) = .ok D := ⟨D, e⟩
  have a1 := Tables.Proof.deeper_shaped p.row (decide (Pulls p 1))
  have a2 := deeper_vary p.row (decide (Pulls p 1))
  rw [ex.choose_spec, spec_ok] at a1 a2
  have lt : a < ex.choose.val.length := by simpa using ha
  have m : ex.choose.val[a]! ∈ ex.choose.val[a]? := by rw [getElem!_pos _ a lt]; exact List.getElem?_eq_getElem lt
  rw [deeper, dif_pos ex]
  exact ⟨(a1 a ha _ m).1, a2 a _ m⟩
theorem counts_le {p k} (hk : frazil.tables.constants p.row = ok k) (short) {a : ℕ} (ha : a < 2) :
    (sourceCounts p k short a).1 + (sourceCounts p k short a).2 ≤ 72 := by
  have := (Batch.cell_facts (Batch.shaped hk) ha).1.bits
  have := (deeper_facts p ha).1.sizes
  unfold sourceCounts
  split_ifs <;> omega
theorem sources_eq (p k short a lanes) : (Batch.sourcesOf p k short a lanes = (·, []) <$> Batch.fair (sourceCounts p k short a).1 lanes ∧
      (sourceCounts p k short a).2 = 0) ∨ Batch.sourcesOf p k short a lanes = (do
    let own ← Batch.fair (sourceCounts p k short a).1 lanes
    (own, ·) <$> Batch.fair (sourceCounts p k short a).2 (5 * lanes / 64)) := by
  unfold Batch.sourcesOf sourceCounts
  by_cases d : Pulls p 0
  · simp only [if_neg (not_not.2 d)]
    cases short
    exacts [.inr rfl, .inl ⟨rfl, rfl⟩]
  · simp only [if_pos d]; exact .inl ⟨trivial, trivial⟩
theorem tr_spec {C α : Type} {S Ext} {x : StateT C Result α} {c m P} (h : Tr S Ext x c m P) : x c ⦃ a d => S d m ∧ Ext c d ∧ P d a ⦄ :=
  spec_mono h fun ⟨_, _⟩ t => t
theorem upto_zeros (m : ℕ) : Upto 0 (List.replicate m 0) := fun _ h => (List.eq_of_mem_replicate h).le
theorem upto_sub {r} {l l' : List ℕ} (h : Upto r l) (s : l' ⊆ l) : Upto r l' := fun x hx => h x (s hx)

variable {p : Profile} {k : Constants} {S : Builder → ℕ → Prop} {Ext : Builder → Builder → Prop} {R : ℕ → Builder → Wire → ℕ → Prop}
  {Q : ℕ → Builder → Public → ℕ → Prop} {N g : ℕ} (H : Lanes lanesOf S Ext R Q (64 * g) N 180) (g0 : 0 < g)
  (count : ∀ {b w r m}, S b m → R (64 * g) b w r → ∃ u : Usize, u.val = 64 * g ∧ Program.count b.program w = ok u)
  (hk : frazil.tables.constants p.row = ok k) {a : ℕ} (ha : a < 2) {b : Builder} {m : ℕ} (h : S b m) {x : List Wire × List Wire}
include H g0 count hk ha h
theorem magnitudes_tr (short) (hm : m + 1900 ≤ N) (h1 : List.Forall₂ (R (64 * g) b) x.1 (List.replicate (sourceCounts p k short a).1 0))
    (h2 : List.Forall₂ (R (5 * g) b) x.2 (List.replicate (sourceCounts p k short a).2 0)) :
    Tr S Ext (magnitudes p k short a x) b (m + 1900) fun b' y => List.Forall₂ (FormRel (R (64 * g) b')) y (magnitudeDepths p k short a) ∧
      y.length = 4 + a ∧ (∀ t ∈ y, Form.Small 16 t) ∧ (∀ s ∈ magnitudeDepths p k short a, FormUpto 79 s) ∧
      (short = false → ∀ s ∈ magnitudeDepths p k short a, Form.Named s) := by
  have L := H.law (64 * g) (by omega) le_rfl
  obtain ⟨fit, fr⟩ := Batch.cell_facts (Batch.shaped hk) ha
  obtain ⟨fd, vary⟩ := deeper_facts p ha
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  have b1 := fit.bits
  have b2 := fd.sizes
  have b3 := fr.2.2.2.1
  have z1 := upto_zeros (sourceCounts p k short a).1
  have z2 := upto_zeros (sourceCounts p k short a).2
  have n1 := List.length_replicate (n := (sourceCounts p k short a).1) (a := 0)
  have n2 := List.length_replicate (n := (sourceCounts p k short a).2) (a := 0)
  unfold magnitudes magnitudeDepths
  dsimp only
  generalize List.replicate (sourceCounts p k short a).1 0 = s at *
  generalize List.replicate (sourceCounts p k short a).2 0 = t at *
  unfold sourceCounts at n1 n2
  cases short
  · simp only [Bool.false_eq_true, if_false] at n1 n2 ⊢
    split
    · rename_i d
      rw [if_neg (not_not.2 d)] at n1 n2
      have w : 4 + a + 15 ≤ s.length ∧ s.length ≤ 4 + a + 16 := by rw [n1]; split <;> omega
      obtain ⟨u, eu, e⟩ := count h (get_rel h1 (show 0 < _ by omega))
      have q : Tr S Ext (call fun _ c => (·, c) <$> Program.count c x.1[0]!) b m fun c y => c = b ∧ y = u := by
        have z : call (fun _ c => (·, c) <$> Program.count c x.1[0]!) b = ok (u, b) := by
          simp only [call, e, map_eq_pure_bind, bind_tc_ok, pure_bind]; rfl
        rw [Tr, z, spec_ok]
        exact ⟨h, L.refl b, rfl, rfl⟩
      refine L.bind q ?_
      rintro _ _ - - ⟨rfl, rfl⟩
      rw [eu, Nat.mul_div_cancel_left g (by norm_num)]
      exact L.weak (shared_tr (ρ := 0) H g0 h _ (by omega) hm h1 h2 (by omega) (by omega) z1 z2 (by omega)) le_rfl fun _ _ _ q =>
        ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, fun _ => shared_named (by omega) w.1 (by omega) (by rw [show t.length - (4 + a - 1) = 35 + 12 * a by omega]; exact vary)⟩
    · rename_i d
      rw [if_pos d] at n1
      have e : (x.1.take (4 + a - 1)).length = 3 + a := by rw [List.length_take]; omega
      have v := rows_vary p.row
      rw [hk, spec_ok] at v
      refine L.weak (rows_tr (ρ := 0) L h _ (by omega) (List.forall₂_take _ h1) (List.forall₂_drop _ h1) (by omega) (by rw [List.length_drop]; omega)
        (upto_sub z1 (List.take_subset ..)) (upto_sub z1 (List.drop_subset ..)) (by omega)) (by omega) fun _ _ _ q =>
        ⟨q.1, by omega, q.2.2.1, fun s hs => form_mono (q.2.2.2 s hs) (by omega), fun _ => rows_named fun j hj => ?_⟩
      rw [List.length_take, List.length_drop, show min (4 + a - 1) s.length = 3 + a by omega, show s.length - (4 + a - 1) = (k.cells.val[a]!).bits.val + 1 by omega] at *
      exact v a ha j (by omega)
  · simp only [if_true] at n1 ⊢
    generalize eT : (if Pulls p 0 then (deeper p a).cells else k.cells.val[a]!) = T
    obtain ⟨f, l⟩ : Tables.Fit T (4 + a) ∧ s.length = 4 + a + T.bits.val := by
      subst eT
      split <;> rename_i d
      exacts [⟨fd.cells, by rw [n1, if_neg (not_not.2 d)]⟩, ⟨fit, by rw [n1, if_pos d]⟩]
    have e : (x.1.take (4 + a)).length = 4 + a := by rw [List.length_take]; omega
    have le : 5 * 2 ^ (4 + a) + 1000 + 2 * (4 + a) ≤ 1200 := by interval_cases a <;> norm_num
    have len : (digitsOf (4 + a)).length = 4 + a := by simp
    refine L.weak (alias_tr (ρ := 0) L h T (digitsOf (4 + a)) (by rw [e, len]; omega) (List.forall₂_take _ h1) (List.forall₂_drop _ h1) (e.symm ▸ f)
      (by rw [List.length_drop]; omega) (upto_sub z1 (List.take_subset ..)) (upto_sub z1 (List.drop_subset ..)) (by omega)) (by rw [e, len]; omega)
      fun _ _ _ q => ⟨q.1, q.2.1.trans len, fun t ht => ⟨(q.2.2.1 t ht).1.trans (by omega), (q.2.2.1 t ht).2⟩,
        fun s hs => form_mono (q.2.2.2.2 s hs) (by omega), nofun⟩

theorem columns_tr {sign pieces} (hm : m + 2400 ≤ N) (hn : 1 ≤ p.n.val ∧ p.n.val ≤ 4)
    (h1 : List.Forall₂ (R (64 * g) b) x.1 (List.replicate (sourceCounts p k false a).1 0))
    (h2 : List.Forall₂ (R (5 * g) b) x.2 (List.replicate (sourceCounts p k false a).2 0)) (hs : List.Forall₂ (R (64 * g) b) sign [0])
    (hp : List.Forall₂ (R (64 * g) b) pieces (List.replicate ((4 + a + 1) * p.n.val) 0)) :
    Tr S Ext (columns p k a x sign pieces) b (m + 2400) fun b' y => let z := Id.run (columnDepths p k a)
      List.Forall₂ (Q (64 * g) b') y.1 z.1 ∧ y.1.length = 5 + a ∧ List.Forall₂ (Carry (R (64 * g) b') 86) y.2 z.2 ∧ y.2.length ≤ 3 ∧
      ∃ top rest, z.2 = ⟨[], [top], false⟩ :: rest ∧ Upto top z.1 := by
  have L := H.law (64 * g) (by omega) le_rfl
  have s0 : R (64 * g) b sign[0]! 0 := get_rel hs (by rw [hs.length_eq]; simp)
  unfold columns columnDepths
  refine L.bind (magnitudes_tr H g0 count hk ha h false (by omega) h1 h2) fun b1 fs u1 e1 ⟨a1, a2, a3, a4, a5⟩ => ?_
  refine L.bind (L.mapM _ _ (fun c t s => ((FormRel (R (64 * g) c) t s ∧ FormUpto 79 s) ∧ Form.Named s) ∧ Form.Small 16 t)
    (fun c y s => R (64 * g) c y s ∧ s ≤ 80) 21 (fun e q => ⟨⟨⟨L.form e q.1.1.1, q.1.1.2⟩, q.1.2⟩, q.2⟩) (fun e q => ⟨L.lasts e q.1, q.2⟩)
    (fun c m' t s hs hm' q => L.weak (kept_tr L hs (k := 16) hm' q.1.1.1 q.2.1 q.2.2 (named_of q.1.1.1 q.1.2) q.1.1.2 (by omega)) le_rfl
      fun _ _ _ y => ⟨y.1.1, y.2⟩) fs _ b1 _ u1 (by omega)
    (List.forall₂_iff_get.2 ⟨a1.length_eq, fun j j1 j2 => ⟨⟨⟨(List.forall₂_iff_get.1 a1).2 j j1 j2, a4 _ (List.get_mem ..)⟩, a5 rfl _ (List.get_mem ..)⟩,
      a3 _ (List.get_mem ..)⟩⟩)) fun b2 ms u2 e2 p2 => ?_
  have l2 : ms.length = 4 + a := p2.length_eq.trans ((length_mapM ..).trans (a1.length_eq.symm.trans a2))
  refine L.bind (L.mapM _ _ (fun c y s => (R (64 * g) c y s ∧ s ≤ 80) ∧ R (64 * g) c sign[0]! 0) (fun c y s => R (64 * g) c y s ∧ s ≤ 80) 1
    (fun e q => ⟨⟨L.lasts e q.1.1, q.1.2⟩, L.lasts e q.2⟩) (fun e q => ⟨L.lasts e q.1, q.2⟩)
    (fun c m' y s hs hm' q => L.weak (L.sum_tr false hs hm' (by simp) (by simp) (.cons q.1.1 (.cons q.2 .nil))) le_rfl
      fun _ _ _ y => ⟨y, most_upto (upto_two q.1.2 (by omega))⟩) ms _ b2 _ u2 (by omega) (p2.imp fun _ _ q => ⟨q, L.lasts (L.trans e1 e2) s0⟩))
    fun b3 xs u3 e3 p3 => ?_
  have l3 : xs.length = 4 + a := p3.length_eq.trans ((length_mapM ..).trans (p2.length_eq.symm.trans l2))
  have e13 := L.trans e1 (L.trans e2 e3)
  refine L.bind (L.sum_tr true u3 (by omega) (by simp) (by simp) (.cons (L.lasts e13 s0) .nil)) fun b4 y u4 e4 p4 => ?_
  have e14 := L.trans e13 e4
  refine L.weak (adders_tr (ρ := 80) (n := p.n.val) H (by omega) le_rfl u4 (by omega) (snoc_rel (L.all e4 (p3.imp fun _ _ q => q.1)) p4) (L.all e14 hp)
    (by split; exacts [.nil, L.all e14 hs]) (by simp; omega) hn (by rw [hp.length_eq]; simp [l3, Nat.mul_comm]) (by split <;> simp [hs.length_eq])
    (upto_snoc (right_of p3 fun _ _ q => q.2) (Nat.zero_le _)) (upto_mono (upto_zeros _) (by omega)) (by split <;> simp [Upto]) (by omega))
    (by omega) fun _ _ _ q => ⟨q.1, q.2.1.trans (by simp; omega), q.2.2⟩

end Refine.Frazil.Joined
