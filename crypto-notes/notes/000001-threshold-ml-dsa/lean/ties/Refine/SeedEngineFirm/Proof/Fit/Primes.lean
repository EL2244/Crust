import Refine.SeedEngineFirm.Proof.Fit.Build
import Refine.SeedEngineFirm.Proof.Sweep.Packs
import Refine.SeedEngineFirm.Proof.Sweep.Units
/-! # The charts of the rings over a prime field -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {t : keys.Terms} (W : Words64) (h : Valid t) (count : Usize) (hc : count.val < cap)

theorem cells_flat {T A : Type} [Inhabited T] {N : Usize} {Is : T → A → Prop} (rd : T → A) {l : List (Array T N)} {n : ℕ} (hl : l.length = n) (hN : 0 < N.val)
    (h : ∀ a ∈ l, ∀ x ∈ a.val, Is x (rd x)) : Cells Is (l.flatMap (·.val)) (N.val * n) fun p => rd (l.flatMap (·.val))[p]! :=
  ⟨by rw [length_flat, hl], (all_places hN).1 fun i hi c hc => by
    simp only [flat_at l (hl ▸ hi) hc]; exact h _ (at_mem (hl ▸ hi)) _ (at_mem (by rw [(l[i]!).property]; exact hc))⟩
theorem part_sum {R : Type} [CommRing R] (z : R) {ty} (l : List (UScalar ty)) {D i n : ℕ} (hl : l.length = D * n) (hi : i < n) :
    let p := ((nats l).drop (D * i)).take D
    ∑ c ∈ range p.length, (p[c]! : R) * z ^ c = ∑ c ∈ range D, ((l[D * i + c]!).val : R) * z ^ c := by
  have : D * i + D ≤ D * n := by nlinarith
  dsimp only
  rw [List.length_take, List.length_drop, nats_length, min_eq_left (by omega)]
  exact sum_congr rfl fun c hc => by rw [nats_bang]; simp [List.getElem!_eq_getElem?_getD, mem_range.1 hc]
theorem flat_res (a) : flatOf (.Residues a) = a.val := by simp [flatOf, residuesIn, fsOf, psOf]
theorem flat_F (a) : flatOf (.F a) = a.val.flatMap (·.val) := by simp [flatOf, residuesIn, fsOf, psOf]
theorem flat_P (a) : flatOf (.P a) = a.val.flatMap (·.val) := by simp [flatOf, residuesIn, fsOf, psOf]
theorem isQ_inj (a b : U32) (x y : Fq) (ha : IsQ a x) (hb : IsQ b y) : a = b ↔ x = y :=
  ⟨fun e => by rw [← ha.2, e, hb.2], fun e => UScalar.eq_of_val_eq (Rings.cast_q_inj ha.1 hb.1 (ha.2.trans (e.trans hb.2.symm)))⟩
theorem isS_inj (a b : U32) (x y : Fs) (ha : IsS a x) (hb : IsS b y) : a = b ↔ x = y :=
  ⟨fun e => by rw [← ha.2, e, hb.2], fun e => UScalar.eq_of_val_eq (Rabin.cast_p_inj ha.1 hb.1 (ha.2.trans (e.trans hb.2.symm)))⟩
/-- The vector holds len residues, which read as u. -/
def Flat {B : Type} (Is : U32 → B → Prop) (len : ℕ) (d : store.Data) (u : ℕ → B) : Prop := rowOf d = [] ∧ wordsOf d = [] ∧ Cells Is (flatOf d) len u
theorem Flat.congr {B : Type} {Is : U32 → B → Prop} {len} (d u v) (h : Flat Is len d u) (e : ∀ i < len, u i = v i) : Flat Is len d v :=
  ⟨h.1, h.2.1, h.2.2.congr e⟩

include W hc in
theorem through_flat {B : Type} [CommRing B] {Is : U32 → B → Prop} {ring : program.Ring} {short : Bool}
    (hr : (ring = .Residue ∨ ring = .F) ∧ short = false ∨ (ring = .Short ∨ ring = .P26) ∧ short = true) {far a} {H U : U32} (S : Setting t far a H.val U.val)
    (pick : U8 × U32 × U32 → U32) (w : ℕ → B) (h0 : Is 0#u32 0) (hw : ∀ j : Usize, j.val < t.n.val → firm.fit.weight t U j a ⦃ x => Is (pick x) (w j.val) ⦄)
    (step : ∀ x a b y z c, Is (pick x) c → Is a y → Is b z → (if short then (do let (i, j, k) := x; let p ← fp.mul k b; let s ← fp.add a p; ok (i, j, k, s))
      else (do let (i, j, k) := x; let p ← mldsa.ring.mul j b; let s ← mldsa.ring.add a p; ok (i, j, k, s))) ⦃ i j k s => (i, j, k) = x ∧ Is s (y + c * z) ⦄)
    (d : Slice store.Data) {v : ℕ → ℕ → B} {len} (hl : len = rowUnits (degreeOf t) ring count.val false)
    (hd : List.Forall₂ (fun x l => Flat Is len x (v l)) d.val (listed H.val)) {post : store.Data → Prop}
    (k : ∀ x : alloc.vec.Vec U32, Cells Is x.val len (fun i => ∑ l ∈ members U.val, w l * v l i) → firm.sweep.typed ring x ⦃ post ⦄) :
    firm.fit.through t ring count H d U a ⦃ post ⦄ := by
  have := cap_eq
  have main : (do let all ← program.members H; let s ← keys.Terms.small t; let len ← firm.sweep.row s ring count false
                  let v ← firm.fit.through_values t (len, short) all.deref d U a; firm.sweep.typed ring v) ⦃ post ⦄ := by
    step as ⟨all, ha⟩
    step with small_spec t S.valid as ⟨e, he⟩
    step with (Pass.rowSizes W).2.2 ring |>.2 e _ count false he (by omega) as ⟨n, hn⟩
    obtain rfl : len = n.val := hl.trans hn.symm
    step with through_values_spec S all.deref (by simpa using ha) d short n pick w h0 hw step (hd.imp fun _ _ h => h.2.2) as ⟨x, hx⟩
    exact k x hx
  rcases hr with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simpa only [firm.fit.through, bind_tc_ok, Bool.false_eq_true, if_false] using main
theorem stepQ (x : U8 × U32 × U32) (a b y z c) (hx : IsQ x.2.1 c) (ha : IsQ a y) (hb : IsQ b z) :
    (if false then (do let (i, j, k) := x; let p ← fp.mul k b; let s ← fp.add a p; ok (i, j, k, s))
      else (do let (i, j, k) := x; let p ← mldsa.ring.mul j b; let s ← mldsa.ring.add a p; ok (i, j, k, s))) ⦃ i j k s => (i, j, k) = x ∧ IsQ s (y + c * z) ⦄ := by
  obtain ⟨i, j, k⟩ := x
  simp only [Bool.false_eq_true, if_false, uncurry_apply_pair]
  step with mulQ_spec _ _ hx hb as ⟨p, hp⟩
  step with addQ_spec _ _ ha hp as ⟨s, hs⟩
  exact hs
theorem stepS (x : U8 × U32 × U32) (a b y z c) (hx : IsS x.2.2 c) (ha : IsS a y) (hb : IsS b z) :
    (if true then (do let (i, j, k) := x; let p ← fp.mul k b; let s ← fp.add a p; ok (i, j, k, s))
      else (do let (i, j, k) := x; let p ← mldsa.ring.mul j b; let s ← mldsa.ring.add a p; ok (i, j, k, s))) ⦃ i j k s => (i, j, k) = x ∧ IsS s (y + c * z) ⦄ := by
  obtain ⟨i, j, k⟩ := x
  simp only [if_true, uncurry_apply_pair]
  step with fp.mul_spec _ _ hx hb as ⟨p, hp⟩
  step with fp.add_spec _ _ ha hp as ⟨s, hs⟩
  exact hs
theorem map_cells {T B : Type} [Inhabited T] {good : T → Prop} {rd : T → B} {l : List T} {n u} (h : Cells (fun a y => good a ∧ rd a = y) l n u) :
    l.length = n ∧ (∀ a ∈ l, good a) ∧ l.map rd = (List.range n).map u :=
  ⟨h.1, all_of fun i hi => (h.2 i (h.1 ▸ hi)).1, map_of_get h.1 fun i hi => (h.2 i hi).2⟩
theorem of_one {ring} {A : Type} [CommRing A] (G : Reading t ring count.val A A) (u : ℕ → A) (e : G.of u = fun i => joinOn (RingHom.id A) 0 1 fun c => u (1 * i + c)) :
    G.of u = u := by rw [e]; funext i; rw [joinOn_one, one_mul, add_zero]

def readQ : Reading t .Residue count.val Fq Fq := ⟨pointQ, (·.q), .id _, 0, 1, Vec.qs, .q, free_one, one_pos, apart_nat (by decide) (sizes h).1,
  fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def readF : Reading t .F count.val Fq F := ⟨pointQ, (·.q), AdjoinRoot.of _, genF, 11, Vec.fs, .f, Rings.coeffs_zero Rings.monic_F Rings.degree_F, by decide,
  apart_nat (by decide) (sizes h).1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def readS : Reading t .Short count.val Fs Fs := ⟨pointS, (·.s), .id _, 0, 1, Vec.ss, .ten, free_one, one_pos, apart_nat (by decide) (sizes h).1,
  fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩
def readP : Reading t .P26 count.val Fs P26 := ⟨pointS, (·.s), AdjoinRoot.of _, genP, 26, Vec.ts, .p26, Rings.coeffs_zero Rabin.monic_P Rabin.degree_P,
  by decide, apart_nat (by decide) (sizes h).1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, nofun⟩⟩

def chartQ : Chart t .Residue count Fq := (readQ h count).chart count.val (one_mul _).symm True (Flat IsQ count.val) Flat.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.residue k
    refine ⟨fun p => res a.val[p]!, ⟨rfl, rfl, by rw [flat_res]; exact ⟨h1, fun i _ => ⟨Residue.red_get h2 i, rfl⟩⟩⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]; exact getD_map res (by omega))
  (fun a H U d v S _ hd => through_flat W count hc (.inl ⟨.inl rfl, rfl⟩) S (·.2.1) _ isQ_zero
    (fun j hj => spec_mono (weight_spec h U j a S.reads S.lt hj) fun _ k => k.2.1) stepQ d rfl hd fun x hx => by
      rw [Pass.typed_same x (.inl rfl), of_one count _ _ rfl]
      exact (spec_ok _).2 ⟨rfl, map_cells hx⟩)
  fun _ _ _ _ => differs_flat W isQ_inj (by simp) hc (by have := cap_eq; omega)
def chartS : Chart t .Short count Fs := (readS h count).chart count.val (one_mul _).symm True (Flat IsS count.val) Flat.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.ten k
    refine ⟨fun p => resS a.val[p]!, ⟨rfl, rfl, by rw [flat_res]; exact ⟨h1, fun i _ => ⟨redS_get h2 i, rfl⟩⟩⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]; exact getD_map resS (by omega))
  (fun a H U d v S _ hd => through_flat W count hc (.inr ⟨.inl rfl, rfl⟩) S (·.2.2) _ isS_zero
    (fun j hj => spec_mono (weight_spec h U j a S.reads S.lt hj) fun _ k => k.2.2) stepS d rfl hd fun x hx => by
      rw [Pass.typed_same x (.inr rfl), of_one count _ _ rfl]
      exact (spec_ok _).2 ⟨rfl, map_cells hx⟩)
  fun _ _ _ _ => differs_flat W isS_inj (by simp) hc (by have := cap_eq; omega)
def chartF : Chart t .F count Fq := (readF h count).chart (11 * count.val) rfl True (Flat IsQ (11 * count.val)) Flat.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.f k
    refine ⟨_, ⟨rfl, rfl, by rw [flat_F]; exact cells_flat res h1 (by decide) fun b hb x hx => ⟨h2 b hb x hx, rfl⟩⟩, fun i hi => ?_⟩
    refine (getD_map elF (by omega)).trans ((Residue.elF_eq _).trans (sum_congr rfl fun c hc => ?_))
    rw [← flat_at a.val (by omega) (mem_range.1 hc), ← Residue.inF_res]; rfl)
  (fun a H U d v S _ hd => through_flat W count hc (.inl ⟨.inr rfl, rfl⟩) S (·.2.1) _ isQ_zero
    (fun j hj => spec_mono (weight_spec h U j a S.reads S.lt hj) fun _ k => k.2.1) stepQ d rfl hd fun x hx => by
      refine spec_mono (Pass.typed_f (m := degreeOf t) x (map_cells hx).2.1 hx.1) fun r hr => IsVec.other (m := degreeOf t) (planes := 1) ?_ (by simp) _ _
      rw [← List.map_congr_left fun i hi => ?_]
      · exact hr
      rw [Residue.fOf_eq, part_sum genF x.val hx.1 (List.mem_range.1 hi)]
      exact sum_congr rfl fun c hc => by rw [← Residue.inF_res, (hx.2 _ (place_lt (List.mem_range.1 hi) (mem_range.1 hc))).2]; rfl)
  fun _ _ _ _ => differs_flat W isQ_inj (by simp) hc (by have := cap_eq; omega)
def chartP : Chart t .P26 count Fs := (readP h count).chart (26 * count.val) rfl True (Flat IsS (26 * count.val)) Flat.congr
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, h1, h2⟩ := v.p26 k
    refine ⟨_, ⟨rfl, rfl, by rw [flat_P]; exact cells_flat resS h1 (by decide) fun b hb x hx => ⟨h2 b hb x hx, rfl⟩⟩, fun i hi => ?_⟩
    refine (getD_map elP (by omega)).trans ((elP_eq _).trans (sum_congr rfl fun c hc => ?_))
    rw [← flat_at a.val (by omega) (mem_range.1 hc), ← inP_res]; rfl)
  (fun a H U d v S _ hd => through_flat W count hc (.inr ⟨.inr rfl, rfl⟩) S (·.2.2) _ isS_zero
    (fun j hj => spec_mono (weight_spec h U j a S.reads S.lt hj) fun _ k => k.2.2) stepS d rfl hd fun x hx => by
      refine spec_mono (Pass.typed_p (m := degreeOf t) x (map_cells hx).2.1 hx.1) fun r hr => IsVec.other (m := degreeOf t) (planes := 1) ?_ (by simp) _ _
      rw [← List.map_congr_left fun i hi => ?_]
      · exact hr
      rw [pOf_eq, part_sum genP x.val hx.1 (List.mem_range.1 hi)]
      exact sum_congr rfl fun c hc => by rw [← inP_res, (hx.2 _ (place_lt (List.mem_range.1 hi) (mem_range.1 hc))).2]; rfl)
  fun _ _ _ _ => differs_flat W isS_inj (by simp) hc (by have := cap_eq; omega)

end Refine.SeedEngineFirm.Proof.Fit
