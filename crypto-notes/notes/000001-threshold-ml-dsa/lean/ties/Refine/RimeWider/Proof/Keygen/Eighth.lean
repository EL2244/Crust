import Refine.RimeWider.Proof.Keygen.Eighth.Openings
/-! # Openings, the record and Load -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Late
open AllLive.Tie (vec_index)

namespace Late
theorem coef_pairOf (f : ℕ → ℤ) {p : ℕ} (h : p < 2816) : coef (pairOf f) p = f p := by
  unfold coef pairOf
  split_ifs with a b
  · rfl
  · exact congrArg f (show 1280 + (p - 1280) = p by omega)
  · omega
theorem bitPack_len {n : ℕ} (b : ℕ) (f : Fin n → ℕ) : (bitPack b f).length = n * b / 8 := by rw [bitPack, List.length_ofFn]
/-- A record begins with the name of its row, and holds rho from place 69 on. -/
theorem record_parts {φ : Fns} {ρ : Row} (hρ : ρ ∈ rows) {rho : Bytes} (hr : rho.length = 32) (t : Vec 6 Fq) (phi : ℕ → ℕ)
    (salt origin digests : Bytes) : let b := record φ ρ rho t phi salt origin digests
    b.take 5 = ρ.title ∧ (part b 69 1952).take 32 = rho := by
  have l1 := (tame hρ).title.1
  have l2 : (ρ.digest φ).length = 64 := H_length _ _ _
  simp only [record, List.append_assoc]
  refine ⟨List.take_left' l1, ?_⟩
  rw [part, List.take_take, ← List.append_assoc, List.drop_left' (by rw [List.length_append, l1, l2])]
  exact List.take_left' hr
/-- Seeds of 32 bytes, one for each place of a list with no repeat. -/
theorem seeds_flat {l : List ℕ} (nd : l.Nodup) {b : Bytes} {f : ℕ → Bytes} (hl : b.length = 32 * l.length)
    (h : ∀ m ∈ l, part b (32 * l.idxOf m) 32 = f m) : b = l.flatMap f := by
  have e : l.flatMap f = (List.range l.length).flatMap fun j => (b.drop (32 * j)).take 32 := by
    have k : l = (List.range l.length).map (l[·]!) :=
      List.ext_getElem (by simp) fun j h1 _ => by rw [List.getElem_map, List.getElem_range, getElem!_pos l j h1]
    conv_lhs => rw [k, List.flatMap_map]
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [getElem!_pos l j hj, ← h _ (List.getElem_mem hj), nd.idxOf_getElem]; rfl
  rw [e, AllLive.Tie.flatMap_parts, List.take_of_length_le hl.le]
end Late
/-- The record of a run under the name of the row ρ'. -/
def Run.recordOn (φ : Fns) (u : Run) (ρ' : Row) : Bytes :=
  let ρ := u.d.ρ; let e := ρ.parties.map (u.opening φ)
  let phi (p : ℕ) := (e.map (unpackAt · 0 ρ.grid p)).sum % 2 ^ ρ.grid
  let t := (e.map (unpackQ 6 · (352 * ρ.grid) 23)).sum - (2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (u.rho φ)) (pairOf (phi ·))
  RimeWider.record φ ρ' (u.rho φ) t phi (u.salt φ) (u.d.did φ) (e.flatMap (φ.H "opening" [·]))
theorem record_on (φ : Fns) (u : Run) : u.record φ = u.recordOn φ u.d.row := rfl
/-- What round 8 adds to a run. -/
theorem Core.eight {φ : Fns} {x : keygen.KeyGen} {w : Run} (hc : Core φ x w 7) {rc kid z a} (er : bytes rc.val = w.record φ)
    (ek : bytes kid.val = w.d.kid φ (w.view φ 1) ⟨w.d.ρ, w.record φ⟩) (hz : IsSigner φ z a) :
    Core φ { x with record := rc, kid := kid, signer := some z } { w with signer := some a } 8 := by
  have vw (r : ℕ) : Run.view φ { w with signer := some a } r = w.view φ r :=
    view_same (u := w) (u' := { w with signer := some a }) rfl rfl r
  have ts : Run.toss φ { w with signer := some a } = w.toss φ :=
    toss_congr (u := w) (u' := { w with signer := some a }) rfl (vw 1) rfl
  have rc : Run.record φ { w with signer := some a } = w.record φ :=
    record_congr (u := w) (u' := { w with signer := some a }) rfl ts (vw 4) rfl rfl
  refine ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin,
    ⟨hc.seeds.1, fun m hm _ => hc.seeds.2 m hm (.inl (by omega))⟩, fun c => by omega, fun _ => hc.pairs (by omega),
    fun _ => by rw [vw]; exact hc.first (by omega), fun _ => hc.coins (by omega), fun _ => ?_, fun _ => hc.contributions (by omega),
    fun _ => ⟨by rw [rc]; exact er, by rw [rc, vw]; exact ek, .some hz⟩⟩
  have k := hc.toss (by omega)
  simp only [Run.salt, Run.rho, Run.sd, Run.drawOn] at k ⊢
  rw [ts, vw]; exact k

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {w : Run} (v : Values)
include hX
/-- The record that the openings give, under the name of a row. -/
theorem recorded_spec {s : keygen.Setup} (hc : IsKeys φ s w.d) {y : params.Row} {ρ' : Row} (hy : IsRow y ρ') (same : ρ'.grid = w.d.ρ.grid)
    {rho : Array U8 32#usize} {salt : Array U8 64#usize} (e1 : bytes salt.val = w.salt φ) (e2 : bytes rho.val = w.rho φ) (o : Values)
    (ho : Opened φ o.val w) (all : ∀ j ∈ w.d.ρ.parties, w.Opens φ j) :
    keygen.Setup.recorded s y rho salt o ⦃ r => bytes r.val = w.recordOn φ ρ' ⦄ := by
  have big := usize_big
  have hρ := hc.row.listed
  have T := tame hρ
  have hN := T.sizes.2.2.1
  have ⟨_, _, _, _, _, eg⟩ := hc.row.sizes
  have hg : s.row.grid.val ≤ 10 := by have := T.grid; omega
  unfold keygen.Setup.recorded
  refine spec_bind (sums_spec _ hc ho fun j hj => (all j hj).2) ?_
  rintro ⟨phi, t⟩ ⟨f1, f2, t1, t2, t3⟩
  have p0 : 0 < 2 ^ w.d.ρ.grid := by positivity
  have b10 : 2 ^ w.d.ρ.grid ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have uf : AllUnder (2 ^ w.d.ρ.grid) phi.val 11 := under_of f1.ge fun p hp => by rw [f2 p hp]; exact Nat.mod_lt _ p0
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneU32) phi = ok phi := by
    obtain ⟨s', e, k⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 256#usize core.clone.CloneU32).clone)
      (s := phi.slice) fun a _ => by
        obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl); exact e)
    simp [alloc.vec.CloneVec.clone, e, ← k]
  simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, _root_.ct.open_slice]
  refine spec_bind (show _ ⦃ (· = phi) ⦄ by rw [cl]; exact (spec_ok _).2 rfl) fun sc0 e0 => ?_
  rw [e0]
  refine inverse_spec _ hg fun inv i1 i2 => ?_
  have lp : phi.slice.val.length = 11 := f1
  refine spec_bind (scale_by_spec phi.slice inv (by rw [lp]; exact ⟨uf.1, fun k hk j hj => (uf.2 k hk j hj).trans_le
    (b10.trans (by decide))⟩) i1) fun sc ⟨s1, s2, s3⟩ => ?_
  rw [lp] at s1 s2 s3
  refine spec_bind (hX.matrix _) ?_
  rintro ⟨m, fine⟩ ⟨hm, -⟩
  have ls : (alloc.vec.Vec.deref (⟨sc⟩ : alloc.vec.Vec Poly)).val = sc.val := deref_val _
  refine spec_bind (image_spec hm _ (by rw [ls, s1]) (by rw [ls]; exact s2)) fun img ⟨g1, g2, g3⟩ => ?_
  rw [ls, image_of (u := (2 ^ w.d.ρ.grid : Fq)⁻¹) (y := pairOf fun p => (((w.d.ρ.parties.map (w.opening φ)).map
    (unpackAt · 0 w.d.ρ.grid p)).sum % 2 ^ w.d.ρ.grid : ℕ)) fun p hp => by
      rw [s3 p hp, i2, eg, coef_pairOf _ hp, ← f2 p hp]; rfl, e2] at g3
  unfold keygen.Setup.recorded_loop
  refine spec_bind (polys_loop (fun s : alloc.vec.Vec Poly × alloc.vec.Vec Poly => s.1.val) (·.1) _ (·.2 = img) (· - ·) img.val (t, img)
    ⟨t1, t2⟩ rfl ?_ ?_) ?_
  · rintro l it it' ⟨u, u'⟩ hl en eu lu ru
    obtain rfl : img = u' := eu.symm
    dsimp only at lu ru
    simp only [keygen.Setup.recorded_loop.body, en, bind_tc_ok]
    step as ⟨c, back, ec, eback⟩
    refine spec_bind (vec_index img l (lt_of_lt_of_eq hl g1.symm)) fun d ed => ?_
    rw [← getElem!_pos u.val l.val (by omega)] at ec
    refine spec_bind (Refine.Mldsa.sub_assign_spec c d (ec ▸ ru) (ed ▸ g2.2 _ hl)) fun g ⟨k1, k2⟩ => ?_
    exact (spec_ok _).2 ⟨_, g, rfl, rfl, by rw [eback, alloc.vec.Vec.set_val_eq], k1, by rw [k2, ec, ed]⟩
  · rintro it it' ⟨u, _⟩ en
    simp only [keygen.Setup.recorded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rintro t' ⟨⟨t'', _⟩, et, u1, u2, u3⟩
  obtain rfl : t' = t'' := et
  dsimp only at u1 u2 u3
  refine spec_bind (openings_spec hX _ (by rw [ho.length]; exact hN)) fun dg ed => ?_
  have ld : dg.val.length ≤ 2 ^ 16 := by
    have : ((owned o.val).flatMap (φ.H "opening" [·])).length ≤
        ((owned o.val).map fun b => (φ.H "opening" [b]).length).length • 64 := by
      rw [List.length_flatMap]
      exact List.sum_le_card_nsmul _ _ fun n hn => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn; exact (H_length _ _ _).le
    rw [← ed, bytes_length] at this
    simp only [owned, List.length_map, ho.length, smul_eq_mul] at this
    omega
  refine spec_mono (record_spec hX hy _ _ _ _ _ _ (by rw [deref_val]; exact ⟨u1, u2⟩) (by rw [deref_val, same]; exact ⟨f1, uf⟩)
    (by rw [deref_val]; exact ld)) fun rec er => ?_
  rw [er, deref_val, deref_val, deref_val, ed, ho.1, e1, e2, hc.did, u3, t3, g3]
  simp only [Run.recordOn, record, same, packed_same (w := w.d.ρ.grid) (n := 11) f2]
  rfl
/-- The call makes the record and the party on the row with no mark. -/
theorem load_plain (h : Ready φ x w 7 v.val) : keygen.KeyGen.load x v ⦃ r x' => Gives (fun y a => y.val = [] ∧ ∃ rec kid z,
    x' = { x with record := rec, kid := kid, signer := some z } ∧ bytes rec.val = w.recordOn φ w.d.ρ ∧
    bytes kid.val = w.d.kid φ (w.view φ 1) ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ ∧ IsSigner φ z a) r (do
      blame w.d.ρ.parties (w.Opens φ)
      assemble φ (← Group.on φ w.d.ρ (w.recordOn φ w.d.ρ)) w.i ((w.held φ).flatMap w.seeds)) ⦄ := by
  have big := usize_big
  have hc := h.core
  have hρ := hc.setup.row.listed
  have T := tame hρ
  have h9 : w.d.ρ ∈ nine := (described_nine hc.setup.read).1
  have hN := T.sizes.2.2.1
  have ⟨_, _, _, _, _, eg⟩ := hc.setup.row.sizes
  have hg : x.s.row.grid.val ≤ 10 := by have := T.grid; omega
  have ⟨e1, e2, e3, _⟩ := hc.toss (by omega)
  unfold keygen.KeyGen.load
  refine spec_bind (opened_spec hX hc.setup.toIsKeys e3 _ _ v (by rw [deref_val, deref_val]; exact hc.contributions (by omega))
    h.closed) fun r hr => ?_
  rcases hr.cases with ⟨o, _, rfl, eb, ho⟩ | ⟨e, rfl, eb⟩
  swap
  · simp only [eb, branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 rfl
  simp only [eb, branch_ok, bind_tc_ok, ok_bind]
  refine spec_bind (recorded_spec hX hc.setup.toIsKeys hc.setup.row rfl e1 e2 _ (by rw [deref_val]; exact ho) (blame_ok eb)) fun rec er => ?_
  have r12 : (w.recordOn φ w.d.ρ).take 5 = w.d.ρ.title ∧ (part (w.recordOn φ w.d.ρ) 69 1952).take 32 = w.rho φ :=
    record_parts hρ (by rw [← e2]; simp) _ _ _ _ _
  have r1 := r12.1
  have r2 := r12.2
  refine spec_bind (read_spec hX _ fun ρ' k => ?_) fun r hr => ?_
  · rw [deref_val, er, r1, T.title.2 h9] at k
    cases k; exact hc.setup.fills
  rw [deref_val, er, read_is_on (r1 ▸ T.title.2 h9)] at hr
  rcases hr.cases with ⟨y, g, rfl, eg', hy⟩ | ⟨e, rfl, eg'⟩
  swap
  · simp only [eg', branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have eG := (on_ok eg').1
  have eρ : g.ρ = w.d.ρ := by rw [eG]
  simp only [eg', branch_ok, bind_tc_ok, ok_bind]
  refine spec_bind (hX.kid _ _ _ _) fun kid ek => ?_
  have ek : bytes kid.val = w.d.kid φ (w.view φ 1) ⟨w.d.ρ, w.recordOn φ w.d.ρ⟩ := by
    rw [ek, hc.setup.did, hc.first (by omega), e2, hy.gid, eG, ← r2]; rfl
  refine spec_bind (assemble_spec hX hy x.i (by rw [eρ, hc.party.1]; exact hc.party.2) _
    (by rw [deref_val, eρ, hc.party.1]; exact hc.seeds.1)) fun r' hr' => ?_
  rw [deref_val, hc.party.1, seeds_flat (l := w.held φ) (held_nodup _) (by rw [bytes_length]; exact hc.seeds.1) fun m hm =>
    hc.seeds.2 m hm (.inl (by omega))] at hr'
  rcases hr'.cases with ⟨z, a, rfl, ea, hz⟩ | ⟨e, rfl, ea⟩
  swap
  · simp only [ea, branch_err, err_out, bind_tc_ok]
    exact (spec_ok _).2 rfl
  simp only [ea, branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rec, kid, z, rfl, er, ek, hz⟩
theorem load_spec (h : Ready φ x w 7 v.val) (hb : w.d.bound = false) :
    keygen.KeyGen.load x v ⦃ r x' => Gives (Made φ x w 8 x') r (w.eighth φ) ⦄ := by
  have e : w.d.row = w.d.ρ := by rw [Description.row, hb]; rfl
  refine spec_mono (load_plain hX v h) ?_
  rintro ⟨r, x'⟩ k
  unfold Run.eighth
  rw [record_on, e, ← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc]
  rw [← LawfulMonad.bind_assoc] at k
  obtain ⟨y, a, rfl, ea, y0, rec, kid, z, rfl, er, ek, hz⟩ | ⟨_, rfl, ea⟩ := Gives.cases k
  · rw [ea]
    exact ⟨by rw [Same, y0]; rfl, by simp [y0], h.core.eight (by rwa [record_on, e]) (by rwa [record_on, e]) hz, rfl, rfl⟩
  · rw [ea]; rfl
end Refine.RimeWider
