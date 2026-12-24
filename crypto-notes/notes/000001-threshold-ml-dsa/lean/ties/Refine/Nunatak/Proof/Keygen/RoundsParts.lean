import Refine.Nunatak.Proof.Keygen.RoundsState
import Refine.Nunatak.Proof.Keygen.Draws
import Refine.Nunatak.Proof.Keygen.Layout
/-! # The openings of ρ and t, and the echoes -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Aeneas.Std _root_.Nunatak.Protocol in
theorem bne_iff {a b : Usize} {i j : Party} (ha : a.val = i) (hb : b.val = j) : (a != b) = true ↔ i ≠ j := by
  rw [bne_iff_ne, ne_eq, usize_iff ha hb]
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

/-! ## Arrays of three -/

section Three
variable {T : Type} [Inhabited T] (a : Std.Array T 3#usize) {j : Usize} (h : j.val < 3)
include h
theorem assert3 : massert (j < 3#usize) = ok () := by simp [massert]; scalar_tac
theorem read3 : Array.index_usize a j = ok a.val[j.val]! := by
  obtain ⟨y, e, s⟩ := spec_imp_exists (Array.index_usize_spec a j (by scalar_tac))
  rw [e, s, getElem!_pos]
theorem borrow3 : Array.index_mut_usize a j = ok (a.val[j.val]!, a.set j) := by
  simp only [Array.index_mut_usize, read3 a h, bind_tc_ok]
theorem write3 (v : T) : Array.update a j v = ok (a.set j v) := by
  obtain ⟨y, e, s⟩ := spec_imp_exists (Array.update_spec a j v (by scalar_tac))
  rw [e, s]
theorem get3 (v : T) (i : ℕ) : (a.set j v).val[i]! = if i = j.val then v else a.val[i]! := by
  rw [Array.set_val_eq, set_at _ _ _ _ (by scalar_tac)]
end Three
theorem party_lt {j : Usize} {p : Party} (h : j.val = p) : j.val < 3 := h ▸ p.isLt
theorem zero_new {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem zero_get {Z : Type} (i : zeroize.Zeroize Z) (x : Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i ⟨x⟩ = ok x := rfl
/-- The numbers of the next two parties. -/
theorem succ_eq {β : Type} {a : Usize} {p : Party} (h : a.val = p) (d : Usize) (e : Fin 3) (hd : d.val = e) :
    ∃ b : Usize, b.val = (p + e : Party) ∧ ∀ k : Usize → Result β, (do let i ← a + d; let i1 ← i % 3#usize; k i1) = k b := by
  have := p.isLt; have := e.isLt
  obtain ⟨i, e₁, s₁⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := d) (by scalar_tac))
  obtain ⟨b, e₂, s₂⟩ := spec_imp_exists (Usize.rem_spec i (y := 3#usize) (by scalar_tac))
  exact ⟨b, by rw [Fin.val_add]; scalar_tac, fun k => by simp only [e₁, e₂, bind_tc_ok]⟩
theorem third_eq {β : Type} {a b : Usize} {p p' : Party} (h : a.val = p) (h' : b.val = p') (ne : p ≠ p') :
    ∃ c : Usize, c.val = third p' p ∧ ∀ k : Usize → Result β, (do let i ← 3#usize - a; let i1 ← i - b; k i1) = k c := by
  have t : ∀ p p' : Party, p ≠ p' → p'.val ≤ 3 - p.val ∧ (third p' p).val = 3 - p.val - p'.val := by decide
  have := t p p' ne; have := p.isLt
  obtain ⟨i, e₁, s₁⟩ := spec_imp_exists (Usize.sub_spec (x := 3#usize) (y := a) (by scalar_tac))
  obtain ⟨c, e₂, s₂⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := b) (by scalar_tac))
  exact ⟨c, by scalar_tac, fun k => by simp only [e₁, e₂, bind_tc_ok]⟩
/-- A loop over the three parties that writes place j at turn j. -/
theorem three_loop {T : Type} [Inhabited T] (body : Span × Std.Array T 3#usize → Result (ControlFlow (Span × Std.Array T 3#usize)
    (Std.Array T 3#usize))) (Q : Party → T → Prop) (s : Std.Array T 3#usize)
    (hs : ∀ (i : Usize) (p : Party) it it' (x : Std.Array T 3#usize), i.val = p → nextOf it = ok (some i, it') →
      x.val[p.val]! = s.val[p.val]! → body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ Q p y.val[p.val]! ∧
        ∀ k ≠ p.val, y.val[k]! = x.val[k]! ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 3#usize⟩, s) ⦃ r => ∀ p : Party, Q p r.val[p.val]! ⦄ := by
  refine index_loop body (fun k x => (∀ p : Party, p.val < k → Q p x.val[p.val]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ _ s
    (by simp) ⟨fun _ h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i ⟨i.val, hi⟩ it it' x rfl e (h2 _ le_rfl)) ?_
    rintro _ ⟨y, rfl, a, b⟩
    refine ⟨y, rfl, fun p hp => ?_, fun j hj => (b j (by simp; omega)).trans (h2 j (by omega))⟩
    by_cases c : p.val = i.val
    · obtain rfl : p = ⟨i.val, hi⟩ := Fin.ext c
      exact a
    · rw [b _ c]; exact h1 p (by omega)
  · rintro it it' x e ⟨h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, fun p => h1 p p.isLt⟩

/-! ## The model's openings -/

variable {H : Hashes} {own : Bytes} {st : State H}
variable (H) in
/-- The key of the keyed hash of piece j of ρ (0) or t (1). -/
abbrev openKey (st : State H) (j : Party) (w : Fin 2) : Bytes :=
  str32 ((record H (st.keys (j + 1)) st.sid).opening (PState.openIdx j w))
variable (H) in
def rhoOpen (st : State H) (j : Party) : Rho := if st.me = j + 1 then (record H (st.keys j) st.sid).rho else
  H.mac (openKey H st j 0) (label "open") (rhoBytes (record H (st.keys j) st.sid).rho)
variable (H) in
def tOpen (st : State H) (y : Vec 6 Fq) (j : Party) : Vec 6 Fq ⊕ Str32 := if st.me = j + 1 then .inl y else
  .inr (read32 (.ofFn (H.mac (openKey H st j 1) (label "open") (packQ y))))
theorem run_macRho (k v) : run (α := Rho) H own (ask (.macRho k v)) = some (H.mac (str32 k) (label "open") (rhoBytes v)) := rfl
theorem run_macT (k v) :
    run (α := Str32) H own (ask (.macT k v)) = some (read32 (.ofFn (H.mac (str32 k) (label "open") (packQ v)))) := rfl
theorem run_digest (k v) : run (α := Str64) H own (ask (.digest k v)) = some (oracle H (.digest k v)) := rfl
theorem run_rhoOpening (j) : run H own (st.rhoOpening noExt j) = some (rhoOpen H st j) := by
  unfold PState.rhoOpening PState.rhoPiece rhoOpen
  by_cases e : st.me = j + 1 <;> simp [e] <;> rfl
theorem run_tOpening {ext A j y} (h : run H own (st.tPiece ext A j) = some y) :
    run H own (st.tOpening ext A j) = some (tOpen H st y j) := by
  unfold PState.tOpening tOpen
  by_cases e : st.me = j + 1 <;> simp [e, h] <;> rfl
theorem run_takeRho (v h : Rho) : run H own (st.takeRho noExt v h) =
    if h = H.mac (openKey H st st.me 0) (label "open") (rhoBytes v) then
      some (xor (xor v (record H (st.keys (st.me + 1)) st.sid).rho) (record H (st.keys (st.me + 2)) st.sid).rho) else none := by
  unfold PState.takeRho PState.rhoPiece
  simp only [run_bind, run_valuesAt, run_macRho, run_need, run_pure, Option.bind_some]
  split <;> rfl

/-! ## The crate's openings -/

theorem job_eq (roles) : nunatak.keygen.Job.Insts.CoreCmpPartialEqJob.eq (.Generate roles) .Import = ok false ∧
    nunatak.keygen.Job.Insts.CoreCmpPartialEqJob.eq .Import .Import = ok true := by
  constructor <;> simp [nunatak.keygen.Job.Insts.CoreCmpPartialEqJob.eq, read_discriminant, nunatak.keygen.Job.read_discriminant]
theorem add_into (sum piece : alloc.vec.Vec U32) {T U : Vec 6 Fq} (hs : Below q sum.val T) (hp : Below q piece.val U)
    (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hb : ∀ it v, body (it, v) = nunatak.keygen.Keygen.take_t_loop.body piece it v) :
    loop body (⟨0#usize, 1536#usize⟩, sum) ⦃ r => Below q r.val (T + U) ⦄ := by
  obtain ⟨l₁, v₁⟩ := below_iff.1 hs
  obtain ⟨l₂, v₂⟩ := below_iff.1 hp
  refine spec_mono (vec_fill body id id (fun i y => ∀ h : i < 6 * 256, y.val = ((T + U) ⟨i, h⟩).val) 0#usize 1536#usize sum
    (by simp) (by simp [l₁]) ?_ ?_) ?_
  · intro i it it' x _ hi e hl hx
    simp only [id, hb, nunatak.keygen.Keygen.take_t_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    have hi' : i.val < 6 * 256 := hi
    step with vec_read x i (by omega) as ⟨a, ea⟩
    step with vec_read piece i (by omega) as ⟨b, eb⟩
    have ha : a.val = (T ⟨i.val, hi'⟩).val := by rw [ea, hx]; exact v₁ ⟨i.val, hi'⟩
    have hb' : b.val = (U ⟨i.val, hi'⟩).val := by rw [eb]; exact v₂ ⟨i.val, hi'⟩
    have la := ZMod.val_lt (T ⟨i.val, hi'⟩)
    have lb := ZMod.val_lt (U ⟨i.val, hi'⟩)
    step with Mldsa.add_spec a b (by rw [ha]; exact la) (by rw [hb']; exact lb) as ⟨c, lc, ec⟩
    step with vec_write x i (by omega) as ⟨_, back, _, w⟩
    refine ⟨c, _, fun h => val_of_cast lc ?_, w c, rfl⟩
    rw [Pi.add_apply, ← ZMod.natCast_zmod_val (T _), ← ZMod.natCast_zmod_val (U _), ← ha, ← hb']
    exact ec
  · intro it it' x e
    simp [hb, nunatak.keygen.Keygen.take_t_loop.body, e]
  · rintro _ ⟨y, rfl, a, b, -⟩
    exact below_iff.2 ⟨a.trans l₁, fun i => b i.val (by simp) i.isLt i.isLt⟩

variable [nunatak.Ext] (R : Runs H) {x : nunatak.keygen.Keygen} (K : Keyed H x st)
include R K
theorem rho_openings_spec : nunatak.keygen.Keygen.rho_openings x ⦃ out => ∀ j : Party,
    bytes (out.val[j.val]!).val = if j = st.me then [] else rhoBytes (rhoOpen H st j) ⦄ := by
  unfold nunatak.keygen.Keygen.rho_openings nunatak.keygen.Keygen.rho_openings_loop
  step as ⟨out, ho⟩
  refine three_loop _ (fun j v => bytes v.val = if j = st.me then [] else rhoBytes (rhoOpen H st j)) out ?_ ?_
  · intro i p it it' y hi e hy
    simp only [nunatak.keygen.Keygen.rho_openings_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    by_cases z : p ≠ st.me
    · rw [if_pos ((bne_iff hi K.party).2 z)]
      step with rho_piece_spec R K i hi as ⟨a, ha⟩
      simp only [Std.lift, bind_tc_ok]
      step with opening_spec R K i hi 0#u32 (w := 0) rfl as ⟨v, hv⟩
      simp only [assert3 (party_lt hi), borrow3 _ (party_lt hi), write3 _ (party_lt hi), bind_tc_ok,
        spec_ok]
      refine ⟨_, rfl, ?_, fun k n => by simp only [get3 _ (party_lt hi), if_neg (hi ▸ n)]⟩
      rw [get3 _ (party_lt hi), if_pos hi.symm, if_neg z, hv, to_slice_val, ha, rhoOpen]
      split <;> rfl
    · rw [if_neg (mt (bne_iff hi K.party).1 z)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hy, ho, if_pos (not_not.1 z)]; rfl, fun _ _ => rfl⟩
  · intro it it' y e
    simp [nunatak.keygen.Keygen.rho_openings_loop.body, e]
theorem take_rho_spec (value tag : Slice U8) {v h : Rho} (hv : bytes value.val = rhoBytes v) (ht : bytes tag.val = rhoBytes h) :
    nunatak.keygen.Keygen.take_rho x value tag ⦃ r x' => match run H own (st.takeRho noExt v h) with
      | some ρ => r = .Ok () ∧ ∃ a, x' = { x with rho := a } ∧ bytes a.val = rhoBytes ρ
      | none => r = .Err .Key ⦄ := by
  unfold nunatak.keygen.Keygen.take_rho
  step with opening_tag_spec R K x.party K.party 0#u32 (w := 0) rfl as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  replace hb : b = true ↔ h = H.mac (openKey H st st.me 0) (label "open") (rhoBytes v) := by
    rw [hb, to_slice_val, ha, ht, hv]; exact List.ofFn_inj.trans eq_comm
  rw [run_takeRho]
  split
  · rename_i z
    rw [if_pos (hb.1 (hb1 ▸ z))]
    obtain ⟨i, hi, e⟩ := succ_eq (β := _) K.party 1#usize 1 rfl
    rw [e]
    step with rho_piece_spec R K i hi as ⟨f, hf⟩
    obtain ⟨i', hi', e'⟩ := succ_eq (β := _) K.party 2#usize 2 rfl
    rw [e']
    step with rho_piece_spec R K i' hi' as ⟨g, hg⟩
    have at_ {l : List U8} {y : Rho} (e : bytes l = rhoBytes y) (k : Fin 32) : l.length = 32 ∧ (l[k.val]!).val = (y k).val := by
      have n : l.length = 32 := by simpa using congrArg List.length e
      have := bytes_getD (l := l) (i := k.val) (by omega)
      rw [e, rhoBytes, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at this
      exact ⟨n, by rw [getElem!_pos]; exact this.symm⟩
    have L : nunatak.keygen.Keygen.take_rho_loop ⟨0#usize, 32#usize⟩ x.rho value f g ⦃ a => bytes a.val = rhoBytes
        (xor (xor v (record H (st.keys (st.me + 1)) st.sid).rho) (record H (st.keys (st.me + 2)) st.sid).rho) ⦄ := by
      unfold nunatak.keygen.Keygen.take_rho_loop
      refine spec_mono (fill_loop _ (fun i y => ∀ h : i < 32, y.val = ((xor (xor v (record H (st.keys (st.me + 1)) st.sid).rho)
        (record H (st.keys (st.me + 2)) st.sid).rho) ⟨i, h⟩).val) _ _ x.rho (by simp) (by simp) ?_ ?_) ?_
      · intro k it it' y _ hk e _ _
        have hk' : k.val < 32 := hk
        obtain ⟨n₁, v₁⟩ := at_ hv ⟨k.val, hk'⟩
        obtain ⟨n₂, v₂⟩ := at_ hf ⟨k.val, hk'⟩
        obtain ⟨n₃, v₃⟩ := at_ hg ⟨k.val, hk'⟩
        simp only [nunatak.keygen.Keygen.take_rho_loop.body, e, bind_tc_ok, Std.lift]
        step as ⟨c₁, e₁⟩
        step as ⟨c₂, e₂⟩
        step as ⟨c₃, e₃⟩
        step as ⟨y', e₄⟩
        refine ⟨_, fun _ => ?_, by rw [e₄]⟩
        rw [getElem!_pos _ _ (by simpa [n₁] using hk')] at v₁
        rw [getElem!_pos _ _ (by simpa [n₂] using hk')] at v₂
        rw [getElem!_pos _ _ (by simpa [n₃] using hk')] at v₃
        have m (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := Fin.xor_val_of_two_pow (w := 8) a b
        simp only [UScalar.val_xor, e₁, e₂, e₃, Nunatak.Engine.Keygen.xor, m]
        exact congrArg₂ _ (congrArg₂ _ v₁ v₂) v₃
      · intro it it' y e
        simp [nunatak.keygen.Keygen.take_rho_loop.body, e]
      · rintro y ⟨p, -⟩
        refine List.ext_getElem (by simp) fun k a b => Fin.ext ?_
        have hk : k < 32 := by simpa using b
        have := bytes_getD (l := y.val) (i := k) (by simpa using a)
        rw [List.getD_eq_getElem _ _ a] at this
        rw [this, ← getElem!_pos, p k (by simp) hk hk]
        simp only [rhoBytes, List.getElem_ofFn]
    step with L as ⟨a1, h1⟩
    step
    exact ⟨a1, rfl, h1⟩
  · rename_i z
    rw [if_neg fun y => z (hb1 ▸ hb.2 y)]
    exact (spec_ok _).2 rfl

theorem opening_t {j : Usize} {p : Party} (hj : j.val = p) (v : alloc.vec.Vec U8) {y : Vec 6 Fq} (hv : bytes v.val = packQ y) :
    nunatak.keygen.Keygen.opening x j 1#u32 v.deref ⦃ r => bytes r.val = tBytes (tOpen H st y p) ⦄ := by
  refine spec_mono (opening_spec R K j hj 1#u32 (w := 1) rfl _) fun r hr => ?_
  rw [hr, deref_val, hv, tOpen]
  split
  · rfl
  · exact (str32_read32' (by simp)).symm
variable {ρ : Rho} (hρ : bytes x.rho.val = rhoBytes ρ) {S : Party → ModPair}
  (hs : ∀ p ≠ st.me, IsPiece (x.pieces.val[p.val]!).val (S p))
include hρ hs in
theorem t_openings_spec : nunatak.keygen.Keygen.t_openings x ⦃ out x' => (∃ t, x' = { x with t := t } ∧
    Below q t.val (tOf (expandA ρ) (S (st.me + 1)) + tOf (expandA ρ) (S (st.me + 2)))) ∧ ∀ j : Party,
    bytes (out.val[j.val]!).val = if j = st.me then [] else tBytes (tOpen H st (tOf (expandA ρ) (S j)) j) ⦄ := by
  unfold nunatak.keygen.Keygen.t_openings nunatak.keygen.Keygen.t_openings_loop0
  simp only [vec_wiped]
  step with expand_a_spec x.rho hρ as ⟨a, ha⟩
  step as ⟨out, ho⟩
  let part (k : ℕ) : Vec 6 Fq := ∑ p : Party with p.val < k ∧ p ≠ st.me, tOf (expandA ρ) (S p)
  have L := index_loop (fun y : Span × alloc.vec.Vec U32 × Std.Array (alloc.vec.Vec U8) 3#usize =>
      nunatak.keygen.Keygen.t_openings_loop0.body x.job x.party x.step x.own x.nonce x.heard x.held x.keys x.sid x.pieces x.work
        x.rho x.t x.pk x.t0 a y.1 y.2.1 y.2.2)
    (fun k y => (if ∃ p : Party, p.val < k ∧ p ≠ st.me then Below q y.1.val (part k) else y.1.val = []) ∧ ∀ j : Party,
      bytes (y.2.val[j.val]!).val = if j = st.me ∨ k ≤ j.val then [] else tBytes (tOpen H st (tOf (expandA ρ) (S j)) j))
    (fun y => Below q y.1.val (part 3) ∧ ∀ j : Party,
      bytes (y.2.val[j.val]!).val = if j = st.me then [] else tBytes (tOpen H st (tOf (expandA ρ) (S j)) j))
    0#usize 3#usize (alloc.vec.Vec.new U32, out) (by simp) ⟨by simp, fun j => by rw [ho]; simp⟩ ?_ ?_
  · step with L as ⟨sum, out1, h1, h2⟩
    refine ⟨⟨sum, rfl, ?_⟩, h2⟩
    convert h1 using 1
    simp only [part, Finset.sum_filter, Fin.sum_univ_three]
    generalize st.me = m
    fin_cases m <;> simp [add_comm] <;> rfl
  · rintro i it it' ⟨sum, y⟩ hi e ⟨h1, h2⟩
    obtain ⟨p, hp⟩ : ∃ p : Party, i.val = p := ⟨⟨i.val, hi⟩, rfl⟩
    have lt := party_lt hp
    simp only [nunatak.keygen.Keygen.t_openings_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_wiped, s2_len, packed_t,
      room_new]
    have outs (v : alloc.vec.Vec U8) (hv : bytes v.val = tBytes (tOpen H st (tOf (expandA ρ) (S p)) p)) (z : p ≠ st.me)
        (j : Party) : bytes ((((y.set i y.val[i.val]!).set i v).val[j.val]!).val) =
          if j = st.me ∨ i.val + 1 ≤ j.val then [] else tBytes (tOpen H st (tOf (expandA ρ) (S j)) j) := by
      simp only [get3 _ lt]
      by_cases c : j.val = i.val
      · obtain rfl : j = p := Fin.ext (c.trans hp)
        rw [if_pos c, hv, if_neg (not_or.2 ⟨z, by omega⟩)]
      · rw [if_neg c, if_neg c, h2]; exact if_congr (or_congr_right (by omega)) rfl rfl
    have more (z : p ≠ st.me) : part (i.val + 1) = part i.val + tOf (expandA ρ) (S p) := by
      simp only [part]
      rw [add_comm (Finset.sum _ _), ← Finset.sum_insert (f := fun p => tOf (expandA ρ) (S p)) (by simp [hp])]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ne_eq] at z ⊢
      omega
    by_cases z : p ≠ st.me
    · rw [if_pos ((bne_iff hp K.party).2 z), read3 _ lt, bind_tc_ok]
      step with public_piece_spec a (x.pieces.val[i.val]!).deref ha (by rw [deref_val, hp]; exact hs p z) as ⟨piece, hpiece⟩
      step as ⟨b, hb⟩
      have now : ∃ p : Party, p.val < i.val + 1 ∧ p ≠ st.me := ⟨p, by omega, z⟩
      have pk := pack_spec piece.deref (alloc.vec.Vec.new U8) (by rw [deref_val]; exact hpiece) (by decide)
        (by have := usize_big; simp; omega)
      split at h1
      · have ne : ¬ b = true := by
          have := (below_iff.1 h1).1
          rw [hb]; intro w; rw [List.isEmpty_iff.1 w] at this; simp at this
        rw [if_neg ne]
        unfold nunatak.keygen.Keygen.t_openings_loop0_loop0
        step with add_into sum piece h1 hpiece (fun y => nunatak.keygen.Keygen.t_openings_loop0_loop0.body piece y.1 y.2)
          (fun _ _ => rfl) as ⟨sum1, h3⟩
        step with pk as ⟨v, hv⟩
        refine spec_bind (opening_t R K hp v (hv.trans (List.nil_append _))) fun v4 h4 => ?_
        simp only [assert3 lt, borrow3 _ lt, write3 _ lt, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by rw [if_pos now, more z]; exact h3, outs v4 h4 z⟩
      · rename_i none
        have ye : b = true := by rw [hb, h1]; rfl
        have zero : part i.val = 0 := Finset.sum_eq_zero fun k hk => absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ none
        rw [if_pos ye]
        step as ⟨sum1, h3⟩
        step with pk as ⟨v, hv⟩
        refine spec_bind (opening_t R K hp v (hv.trans (List.nil_append _))) fun v4 h4 => ?_
        simp only [assert3 lt, borrow3 _ lt, write3 _ lt, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, ?_, outs v4 h4 z⟩
        rw [if_pos now, more z, zero, zero_add]
        rw [show sum1.val = piece.val by first | (rw [← deref_val piece, h3]; rfl) | (rw [← deref_val piece, ← h3]; rfl) | simpa using h3]
        exact hpiece
    · rw [if_neg (mt (bne_iff hp K.party).1 z)]
      obtain rfl : p = st.me := not_not.1 z
      have same (k : Party) : k.val < i.val + 1 ∧ k ≠ st.me ↔ k.val < i.val ∧ k ≠ st.me := by
        simp only [Fin.ext_iff, ne_eq]; omega
      refine (spec_ok _).2 ⟨_, rfl, by simpa only [part, same] using h1, fun j => (h2 j).trans (if_congr ?_ rfl rfl)⟩
      simp only [Fin.ext_iff]; omega
  · rintro it it' ⟨sum, y⟩ e ⟨h1, h2⟩
    simp only [nunatak.keygen.Keygen.t_openings_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [if_pos ⟨st.me + 1, Fin.isLt _, by generalize st.me = m; revert m; decide⟩] at h1
    exact ⟨_, rfl, h1, fun j => (h2 j).trans (if_congr (or_iff_left (by have := j.isLt; simp)) rfl rfl)⟩
include hρ in
theorem take_t_spec {T : Vec 6 Fq} (ht : Below q x.t.val T) (value tag : Slice U8) (len : value.val.length = 4416)
    (low_ : x.job = .Import → x.t0.val.length = 1536) :
    nunatak.keygen.Keygen.take_t x value tag ⦃ r x' =>
      if bytes tag.val ≠ .ofFn (H.mac (openKey H st st.me 1) (label "open") (bytes value.val)) then r = .Err .Key else
      match unpackQ (6 * 256) (bytes value.val) 0 with
      | none => r = .Err .Malformed
      | some v => if x.job = .Import ∧ ¬ (bytes x.pk.val = (PK.of (ρ, expandA ρ) (T + v)).encode ∧
          Below q x.t0.val (modq (low (T + v)))) then r = .Err .Key else r = .Ok () ∧ ∃ t pk t0,
          x' = { x with t := t, pk := pk, t0 := t0 } ∧ Below q t.val (T + v) ∧
            bytes pk.val = (PK.of (ρ, expandA ρ) (T + v)).encode ∧ Below q t0.val (modq (low (T + v))) ⦄ := by
  unfold nunatak.keygen.Keygen.take_t nunatak.keygen.Keygen.take_t_loop
  step with opening_tag_spec R K x.party K.party 1#u32 (w := 1) rfl as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok, s2_len, vec_wiped]
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  rw [to_slice_val, ha] at hb
  replace hb := hb.trans eq_comm
  split
  · rename_i z
    simp only [if_neg (not_not.2 (hb.1 (hb1 ▸ z)))]
    step with unpack_spec (6 * 256) value 1536#usize rfl (by decide) (by decide) as ⟨r, hr⟩
    rw [if_pos (by rw [len])] at hr
    cases u : unpackQ (6 * 256) (bytes value.val) 0 <;> rw [u] at hr <;> cases r <;> try exact hr.elim
    · cases (hr : _ = Abort.Malformed)
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · rename_i v w
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with add_into x.t w ht hr (fun y => nunatak.keygen.Keygen.take_t_loop.body w y.1 y.2) (fun _ _ => rfl) as ⟨t, h1⟩
      step with split_public_spec x.rho _ (expandA ρ) hρ (by rw [deref_val]; exact h1) as ⟨pk, t0, h2, h3⟩
      cases j : x.job with
      | Generate roles =>
        rw [(job_eq roles).1]
        simp only [bind_tc_ok, Bool.false_eq_true, if_false, reduceCtorEq, false_and, spec_ok]
        exact ⟨rfl, t, pk, t0, rfl, h1, h2, h3⟩
      | Import =>
        rw [(job_eq ⟨0#usize, 0#usize, 0#usize⟩).2]
        simp only [if_true, bind_tc_ok, true_and]
        step as ⟨b3, e3⟩
        step with same_values_spec t0.deref x.t0.deref (by rw [deref_val, deref_val, (below_iff.1 h3).1, low_ j]) as ⟨b4, e4⟩
        step as ⟨b5, e5⟩
        have : b5 = true ↔ bytes x.pk.val = (PK.of (ρ, expandA ρ) (T + v)).encode ∧ Below q x.t0.val (modq (low (T + v))) := by
          rw [e5, Bool.and_eq_true, e3, e4, deref_val, deref_val, deref_val, deref_val, h2, eq_comm]
          refine and_congr_right fun _ => ⟨fun e => e ▸ h3, fun e => ?_⟩
          exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (Eq.trans h3 e.symm)
        split
        · simp only [if_neg (not_not.2 (this.1 ‹_›))]
          exact (spec_ok _).2 ⟨rfl, t, pk, t0, rfl, h1, h2, h3⟩
        · simp only [if_pos (mt this.2 ‹_›)]
          exact (spec_ok _).2 rfl
  · rename_i z
    simp only [if_pos (show _ ≠ _ from fun y => z (hb1 ▸ hb.2 y))]
    exact (spec_ok _).2 rfl
include hρ hs in
theorem echo_spec {t : Vec 6 Fq} (ht : Below q x.t.val t) : nunatak.keygen.Keygen.echo x ⦃ out => ∀ j : Party,
    bytes (out.val[j.val]!).val = if j = st.me then [] else str64 (oracle H (.digest
      ((record H (st.keys (third st.me j)) st.sid).echo st.me) (.echo st.sid ρ t (S (third st.me j))))) ++
      str64 (oracle H (.digest (record H (st.keys j) st.sid).hashSalt (.pieceHash (S j)))) ⦄ := by
  unfold nunatak.keygen.Keygen.echo nunatak.keygen.Keygen.echo_loop
  step as ⟨out, ho⟩
  refine three_loop _ (fun j v => bytes v.val = if j = st.me then [] else str64 (oracle H (.digest
      ((record H (st.keys (third st.me j)) st.sid).echo st.me) (.echo st.sid ρ t (S (third st.me j))))) ++
      str64 (oracle H (.digest (record H (st.keys j) st.sid).hashSalt (.pieceHash (S j))))) out ?_ ?_
  · intro i p it it' y hi e hy
    have lt := party_lt hi
    simp only [nunatak.keygen.Keygen.echo_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    by_cases z : p ≠ st.me
    · rw [if_pos ((bne_iff hi K.party).2 z)]
      step with echo_tag_spec R K x.party K.party i hi (Ne.symm z) hρ ht
        (hs _ ((by decide : ∀ a b : Party, a ≠ b → third b a ≠ b) _ _ z)) as ⟨a, ha⟩
      simp only [Std.lift, bind_tc_ok, assert3 lt, borrow3 _ lt, write3 _ lt, uncurry_apply_pair]
      step with seal_of_spec R K i hi (hs p z) as ⟨a1, h1⟩
      step with joined_spec a.to_slice a1.to_slice (by simp) as ⟨v, hv⟩
      refine ⟨_, rfl, ?_, fun k n => by simp only [get3 _ lt, if_neg (hi ▸ n)]⟩
      rw [get3 _ lt, if_pos hi.symm, if_neg z, hv, bytes_append, to_slice_val, to_slice_val, ha, h1]
    · rw [if_neg (mt (bne_iff hi K.party).1 z)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hy, ho, if_pos (not_not.1 z)]; rfl, fun _ _ => rfl⟩
  · intro it it' y e
    simp [nunatak.keygen.Keygen.echo_loop.body, e]

end Refine.Nunatak.Keygen
