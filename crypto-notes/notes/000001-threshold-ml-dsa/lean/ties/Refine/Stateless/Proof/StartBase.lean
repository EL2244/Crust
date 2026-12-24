import Refine.Stateless.Statement.Steps
import Refine.Stateless.Proof.Pieces
import Refine.Stateless.Proof.Tags
import Refine.Stateless.Proof.Code
import Refine.Stateless.Proof.Listing
import Refine.Stateless.Proof.Wipes
/-! # Small calls of src/party.rs: sums, polynomials, codes, the lasting key and places -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H IsMat IsNonce IsTag RustTag IsKey IsChallenge Clears vec_read slice_read vec_write set_at zeros vec_fill
  nats_iff ints_iff below_iff val_of_cast clone32 clone64 Q_val q_val)

/-- A product or a sum of small sizes, as a capacity is computed. -/
theorem room_mul {β : Type} {x y : Usize} {f : Usize → Result β} {P : β → Prop} (h : x.val * y.val ≤ 2 ^ 30)
    (hf : ∀ z : Usize, z.val = x.val * y.val → f z ⦃ r => P r ⦄) : (x * y >>= f) ⦃ r => P r ⦄ :=
  spec_bind (Usize.mul_spec (x := x) (y := y) (by scalar_tac)) fun z e => hf z (by simpa using e)
theorem room_add {β : Type} {x y : Usize} {f : Usize → Result β} {P : β → Prop} (h : x.val + y.val ≤ 2 ^ 30)
    (hf : ∀ z : Usize, z.val = x.val + y.val → f z ⦃ r => P r ⦄) : (x + y >>= f) ⦃ r => P r ⦄ :=
  spec_bind (Usize.add_spec (x := x) (y := y) (by scalar_tac)) fun z e => hf z (by simpa using e)
theorem tag_len : nunatak.tags.TAG_BYTES ⦃ r => r.val = 27 ⦄ := by
  unfold nunatak.tags.TAG_BYTES nunatak.params.TAG_ROWS
  exact spec_mono (Usize.mul_spec (by scalar_tac)) fun _ e => by simpa using e
theorem low_entry : party.LOW_ENTRY ⦃ r => r.val = 4445 ⦄ := by
  unfold party.LOW_ENTRY
  refine room_add (by simp) fun a ea => spec_bind tag_len fun b eb => ?_
  have ea : a.val = 4418 := by simpa using ea
  exact spec_mono (Usize.add_spec (x := a) (y := b) (by scalar_tac)) fun _ e => by rw [e, ea, eb]
theorem high_entry : party.HIGH_ENTRY.val = 5472 := by unfold party.HIGH_ENTRY; rfl

theorem clone_u32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

@[step] theorem party_plus_spec (a b : Slice U32) {n : ℕ} {x y : Fin n → Fq} (ha : Below q a.val x) (hb : Below q b.val y) :
    party.plus a b ⦃ r => Below q r.val (x + y) ⦄ := by
  obtain ⟨la, ha⟩ := below_iff.1 ha
  obtain ⟨lb, hb⟩ := below_iff.1 hb
  unfold party.plus party.plus_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < n, v.val = ((x + y) ⟨j, hj⟩).val) _ _ o (by simp)
    (by simp [eo]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [party.plus_loop.body, vec_wipe, e, bind_tc_ok, id]
    have hi' : i.val < n := by simpa [la] using hi
    step with slice_read as ⟨u, eu⟩
    step with slice_read as ⟨v, ev⟩
    have e1 : u.val = (x ⟨i.val, hi'⟩).val := eu ▸ ha ⟨i.val, hi'⟩
    have e2 : v.val = (y ⟨i.val, hi'⟩).val := ev ▸ hb ⟨i.val, hi'⟩
    step with Mldsa.add_spec u v (e1 ▸ ZMod.val_lt _) (e2 ▸ ZMod.val_lt _) as ⟨w, bw, ew⟩
    step with vec_write z i (by rw [lz, eo]; simpa using hi) as ⟨c, back, _, hb⟩
    refine ⟨w, _, fun _ => val_of_cast bw ?_, hb w, rfl⟩
    rw [ew, e1, e2]; simp
  · intro it it' z e
    simp [party.plus_loop.body, e]
  rintro _ ⟨v, rfl, lv, hv, -⟩
  exact below_iff.2 ⟨by simp [lv, eo, la], fun i => hv i (by simp) (by simp [la]) i.2⟩

@[step] theorem with_product_spec (a b : Slice U32) (f : U32) {n : ℕ} {x y : Fin n → Fq} (ha : Below q a.val x)
    (hb : Below q b.val y) (hf : f.val < q) : party.with_product a b f ⦃ r => Below q r.val (x + (f.val : Fq) • y) ⦄ := by
  obtain ⟨la, ha⟩ := below_iff.1 ha
  obtain ⟨lb, hb⟩ := below_iff.1 hb
  unfold party.with_product party.with_product_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < n, v.val = ((x + (f.val : Fq) • y) ⟨j, hj⟩).val) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [party.with_product_loop.body, vec_wipe, e, bind_tc_ok, id]
    have hi' : i.val < n := by simpa [la] using hi
    step with slice_read as ⟨u, eu⟩
    step with slice_read as ⟨v, ev⟩
    have e1 : u.val = (x ⟨i.val, hi'⟩).val := eu ▸ ha ⟨i.val, hi'⟩
    have e2 : v.val = (y ⟨i.val, hi'⟩).val := ev ▸ hb ⟨i.val, hi'⟩
    step with Mldsa.mul_spec f v hf (e2 ▸ ZMod.val_lt _) as ⟨m, bm, em⟩
    step with Mldsa.add_spec u m (e1 ▸ ZMod.val_lt _) bm as ⟨w, bw, ew⟩
    step with vec_write z i (by rw [lz, eo]; simpa using hi) as ⟨c, back, _, hb⟩
    refine ⟨w, _, fun _ => val_of_cast bw ?_, hb w, rfl⟩
    rw [ew, em, e1, e2]; simp
  · intro it it' z e
    simp [party.with_product_loop.body, e]
  rintro _ ⟨v, rfl, lv, hv, -⟩
  exact below_iff.2 ⟨by simp [lv, eo, la], fun i => hv i (by simp) (by simp [la]) i.2⟩

theorem to_vec32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  step as ⟨r, e⟩
  exact congrArg (·.val) e.symm

/-- Polynomial p of a vector, as words. -/
theorem poly_words (v : Slice U32) (p : Usize) (h : 256 * (p.val + 1) ≤ v.val.length) :
    party.poly v p ⦃ r => r.val = (v.val.drop (256 * p.val)).take 256 ⦄ := by
  unfold party.poly
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨s, es, ls⟩
  step with to_vec32 as ⟨r, er⟩
  rw [er, es, List.slice, ei, e2, e1, show 256 * (p.val + 1) - 256 * p.val = 256 by omega]

@[step] theorem party_poly_spec (v : Slice U32) (p : Usize) {n : ℕ} {x : Vec n Fq} (hv : Below q v.val x) (hp : p.val < n) :
    party.poly v p ⦃ r => Below q r.val fun k : Fin 256 => x (finProdFinEquiv (⟨p.val, hp⟩, k)) ⦄ := by
  obtain ⟨lv, hv⟩ := below_iff.1 hv
  refine spec_mono (poly_words v p (by rw [lv]; nlinarith)) fun r er => below_iff.2 ⟨?_, fun k => ?_⟩
  · rw [er, List.length_take, List.length_drop, lv]
    have : 256 * (p.val + 1) ≤ n * 256 := by nlinarith
    omega
  · have := hv (finProdFinEquiv (⟨p.val, hp⟩, k))
    rw [← this, er]
    have hk := k.2
    simp only [finProdFinEquiv_apply_val, List.getElem!_eq_getElem?_getD, List.getElem?_take, hk, if_true, List.getElem?_drop]
    rw [Nat.add_comm]

@[step] theorem item_code_spec (ν : U32) (a : Option U32) : party.item_code ν a ⦃ r =>
    bytes r.val = match a with | none => le 4 1 ++ le 4 ν.val | some a => le 4 0 ++ le 4 ν.val ++ le 4 a.val ⦄ := by
  have := usize_big
  unfold party.item_code
  cases a with
  | none =>
    step with code_number_spec as ⟨o, eo⟩
    have lo : o.val.length = 4 := by simpa using congrArg List.length eo
    step with code_number_spec as ⟨r, er⟩
    rw [er, eo]; simp
  | some a =>
    step with code_number_spec as ⟨o, eo⟩
    have lo : o.val.length = 4 := by simpa using congrArg List.length eo
    step with code_number_spec as ⟨o1, e1⟩
    have l1 : o1.val.length = 8 := by simpa [lo] using congrArg List.length e1
    step with code_number_spec as ⟨r, er⟩
    rw [er, e1, eo]; simp

theorem lasting_spec [nunatak_stateless.Ext] {O : Oracles} (hO : Runs O) (k : Std.Array U8 32#usize) (d : Std.Array U8 64#usize)
    (v : U32) (w : Usize) (hw : w.val < 4) : tags.lasting k d v w ⦃ c m =>
      IsRows c.values.val (O.lasting (bytes k.val) (bytes d.val) v.val w.val).1 ∧
      IsLasting m.val (O.lasting (bytes k.val) (bytes d.val) v.val w.val).2 ⦄ := by
  unfold tags.lasting nunatak.tags.Chi.from_values
  step as ⟨i, ei⟩
  have e : i.val = w.val := by rw [ei, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  obtain ⟨⟨a, b⟩, er, h⟩ := spec_imp_exists (hO.lasting k d v i)
  rw [e] at h
  simp only [er, bind_tc_ok]
  exact (spec_ok _).2 h

deriving instance DecidableEq for adder.Role
deriving instance DecidableEq for link.Kind
theorem role_eq (a b : adder.Role) : adder.Role.Insts.CoreCmpPartialEqRole.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [adder.Role.Insts.CoreCmpPartialEqRole.eq, read_discriminant, adder.Role.read_discriminant]
theorem role_ne (a b : adder.Role) :
    core.cmp.PartialEq.ne.trait_default adder.Role.Insts.CoreCmpPartialEqRole a b = ok (!decide (a = b)) :=
  ne_of_eq _ (role_eq a b)
theorem kind_eq (a b : link.Kind) : link.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [link.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, link.Kind.read_discriminant]

/-- The roles of a valid session, as the run holds them. -/
theorem roles_val (r : link.Session) : r.roles.val = [r.roles.val[0]!, r.roles.val[1]!, r.roles.val[2]!] := by
  have hl : r.roles.val.length = 3 := r.roles.property
  generalize r.roles.val = l at hl
  match l, hl with
  | [a, b, c], _ => rfl

/-- The other evaluator of a run, and its place. -/
theorem other_spec {s : Listing} {L : Setting} {r : party.Run} (h : Begun s L r) (ho : L.other = s.model.other L.me) :
    party.Run.other r ⦃ j p => j.val = L.other.val ∧ p.val = if r.role = .First then 2 else 1 ⦄ := by
  obtain ⟨hs, hv, hp, -, -⟩ := h.session
  obtain ⟨-, e1, e2⟩ := hv.roles
  have hE : s.E₁ ≠ s.E₂ := hv.2.2.2.2.2.1
  have l1 : (r.session.roles.val[1]!).val = s.E₁ := by rw [← hs]; rfl
  have l2 : (r.session.roles.val[2]!).val = s.E₂ := by rw [← hs]; rfl
  unfold party.Run.other
  rw [role_eq]
  rcases h.role with ⟨er, ee⟩ | ⟨er, ee⟩
  · simp only [er, decide_true, bind_tc_ok, if_true]
    step as ⟨i, ei⟩
    refine ⟨?_, rfl⟩
    rw [ho, Session.other, if_pos (Fin.ext (by rw [e1, ee])), e2, ← l2, ei, hp, getElem!_pos]
  · simp only [er, reduceCtorEq, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
    step as ⟨i, ei⟩
    refine ⟨?_, rfl⟩
    rw [ho, Session.other, if_neg (fun x => hE (by rw [← e1, ← x, ee])), e1, ← l1, ei, hp, getElem!_pos]

/-- The place of a nonce among distinct nonces. -/
theorem nonce_place_spec (r : party.Run) (ν : U32) {l : List Index} {x : Index}
    (h : List.Forall₂ (fun (y : party.NonceHeld) (n : Index) => y.nu.val = n.val) r.nonces.val l) (hl : l.Nodup) (hx : x ∈ l)
    (e : ν.val = x.val) : party.Run.nonce_place r ν ⦃ k => k.val = l.idxOf x ⦄ := by
  have ll := h.length_eq
  have hi := List.idxOf_lt_length_of_mem hx
  unfold party.Run.nonce_place party.Run.nonce_place_loop
  refine index_loop _ (fun j (k : Usize) => l.idxOf x < j → k.val = l.idxOf x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' k hi' en hk
    have hi' : i.val < l.length := by simpa [ll] using hi'
    simp only [party.Run.nonce_place_loop.body, vec_wipe, en, bind_tc_ok]
    step as ⟨y, ey⟩
    have hy : y.nu.val = l[i.val].val := by rw [ey]; exact (List.forall₂_iff_get.1 h).2 i.val (by omega) hi'
    split
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, fun _ => ?_⟩
      have : l[i.val] = x := Fin.ext (by rw [← hy, c, e])
      rw [← this, List.Nodup.idxOf_getElem hl]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, fun j => hk ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 j with j | j
      · exact j
      · exact absurd (UScalar.eq_of_val_eq (by rw [hy, e]; simp [← j])) c
  · intro it it' k en hk
    simp only [party.Run.nonce_place_loop.body, vec_wipe, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk (by simpa [ll] using hi)⟩

end Refine.Stateless
