import Refine.RimeEarned.Proof.Round
import Refine.RimeEarned.Proof.Nonce.First
import Refine.RimeEarned.Proof.Admit
import Refine.RimeEarned.Proof.Fit
import Refine.RimeEarned.Proof.Moves
import Refine.RimeEarned.Proof.Group.Shown
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Hash
/-! # The matrix of a key, its column 1, and the group -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem matrix_spec (set : mldsa.params.Set) (rho) : group.matrix set rho
    ⦃ (Gives (IsMatrix · ·) · (must .nobody (expandA (Mldsa.par set) real Mldsa.used (bytes rho.val)))) ⦄ := by
  unfold group.matrix
  refine spec_bind (Mldsa.try_expand_a_spec set rho) fun ⟨m, b⟩ ⟨_, h1, h2⟩ => ?_
  cases e : expandA (Mldsa.par set) real Mldsa.used (bytes rho.val) with
  | none =>
    have : b = false := by simpa [e] using h1
    subst this; exact (spec_ok _).2 rfl
  | some A =>
    have : b = true := by simpa [e] using h1
    subst this; exact (spec_ok _).2 (h2 A e)
theorem Draw.column_spec {k l : ℕ} {m} {A : Vector (Vector Rq l) k} (hm : IsMatrix m A) (s : Usize) (hs : s.val < l) :
    group.column m s ⦃ r => r.length = k ∧ AllRed r.val k ∧ vq r.val k = A.map (intt ·[s.val]!) ⦄ := by
  obtain ⟨mk, ml, k8, l7, hr⟩ := id hm
  have := @usize_big
  unfold group.column group.column_loop
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => o.val.length = k ∧ ∀ j < k, o.val[j]! = (m.rows.val[j]!).val[s.val]!) ?_ ?_
  · refine index_loop _ (fun n (o : alloc.vec.Vec Poly) => o.val.length = n ∧ ∀ j < n, o.val[j]! = (m.rows.val[j]!).val[s.val]!)
      _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
    · rintro i it it' o hi e ⟨a1, a2⟩
      have hi : i.val < k := mk ▸ hi
      simp only [group.column_loop.body, e, bind_tc_ok]
      refine spec_bind (Mldsa.read_spec _ i (by simp; omega)) fun b1 e1 => ?_
      refine spec_bind (Mldsa.read_spec _ s (by simp; omega)) fun b2 e2 => ?_
      step as ⟨o1, e3⟩
      refine ⟨_, rfl, by simp [e3, a1], fun j hj => ?_⟩
      rw [e3]
      by_cases c : j < i.val
      · rw [← a2 j c]; simp_lists
      · obtain rfl : j = i.val := by omega
        rw [← e1, ← e2, ← a1]; simp
    · rintro it it' o e hI
      simp only [group.column_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, mk ▸ hI⟩
  · rintro out ⟨lo, ho⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have red : AllRed out.val k := ⟨lo.ge, fun i hi => by rw [ho i hi]; exact (hr ⟨i, hi⟩).1.2 _ hs⟩
    subst mk
    refine spec_bind (Mldsa.vector_intt_spec _ _ red) fun s2 ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨h3.1.trans lo, h1, ?_⟩
    rw [vec_mk_val]
    refine h2.trans (Vector.ext fun i hi => ?_)
    rw [Vector.getElem_map, Vector.getElem_map, Mldsa.vq_getElem, getElem!_pos (A[i]) _ hs]
    change intt (rq out.val[i]!) = _
    rw [ho i hi, ← Mldsa.vq_getElem _ l _ hs, (hr ⟨i, hi⟩).2]
    rfl
/-- The second forming gives the sum on the values of the first. -/
theorem again_of {gx : group.Group} {pk : Slice U8} (l32 : 32 ≤ pk.length) {rho : Array U8 32#usize} (er : rho.val = pk.val.take 32)
    (em : group.matrix gx.row.set rho = ok (.Ok gx.a)) (ec : group.column gx.a 1#usize = ok gx.a1) (et : mldsa.hash.tr pk = ok gx.tr)
    (ev : pick.moves gx.row.listed = ok gx.moves) (ep : gx.pk.deref = pk) {s} (es : gx.shown = ok s) :
    group.again gx.row gx.did pk gx.low.deref ⦃ (· = .Ok s) ⦄ := by
  unfold group.again
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, a1, b1⟩
  step as ⟨s2, a2⟩
  have e : (Array.repeat 32#usize 0#u8).from_slice s2 = rho := Aeneas.Std.Array.ext _ _ (by
    rw [Array.from_slice_val _ _ (by rw [a2]; simpa using b1), a2, a1, er]; simp [List.slice])
  unfold group.Group.shown at es
  simp only [ep] at es
  simp only [e, em, ec, et, ev, bind_tc_ok]
  rw [← bind_assoc_eq, es, bind_tc_ok]
  exact (spec_ok _).2 rfl
/-- Group::new on a public key of the format's length, with t0 and the images. -/
theorem group_new_spec (h : IsRow x ρ) (did gid) (pk : Slice U8) (hp : pk.length = ρ.P.pkLen) (low) {t₀} (hl : Holds ρ.k low.val t₀ ∧ Within ρ.nP 4096 t₀)
    (images : alloc.vec.Vec (alloc.vec.Vec Poly)) {T : List (Vector Rq ρ.k)} (hT : T.length = if ρ.kind = .fixed then ρ.T else 0)
    (hi : List.Forall₂ (fun v t => v.length = ρ.k ∧ AllRed v.val ρ.k ∧ vq v.val ρ.k = t) images.val T) :
    group.Group.new x did gid pk low images ⦃ (Gives IsGroup · (do
      let A ← must .nobody (expandA ρ.P real Mldsa.used ((bytes pk.val).take 32))
      pure ⟨ρ, bytes did.val, bytes gid.val, A, bytes pk.val, real.h (bytes pk.val) 64, t₀, T⟩)) ⦄ := by
  have hk := h.sizes.k
  have l32 : 32 ≤ pk.length := by rw [hp]; rcases h.sizes.format with e | e <;> rw [e] <;> decide +kernel
  have hx := matrix_spec x.set
  have hw := Mldsa.with_matrix_spec x.set pk
  rw [h.set] at hx hw
  unfold group.Group.new
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, a1, b1⟩
  step as ⟨s2, a2⟩
  have er : bytes ((Array.repeat 32#usize 0#u8).from_slice s2).val = (bytes pk.val).take 32 := by
    rw [Array.from_slice_val _ _ (by rw [a2]; simpa using b1), a2, a1, ← bytes_take]; simp [List.slice]
  have er' : ((Array.repeat 32#usize 0#u8).from_slice s2).val = pk.val.take 32 := by
    rw [Array.from_slice_val _ _ (by rw [a2]; simpa using b1), a2, a1]; simp [List.slice]
  generalize (Array.repeat 32#usize 0#u8).from_slice s2 = rho at er er' ⊢
  obtain ⟨r, em, hm⟩ := spec_imp_exists (hx rho)
  rw [em, bind_tc_ok]
  rw [er] at hm
  cases e : expandA ρ.P real Mldsa.used ((bytes pk.val).take 32) with
  | none =>
    rw [e] at hm
    cases r with
    | Ok _ => exact hm.elim
    | Err z =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact (spec_ok _).2 (show why z = .nobody from hm)
  | some A =>
  rw [e] at hm
  cases r with
  | Err _ => exact hm.elim
  | Ok m =>
  have hm : IsMatrix m A := hm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨tr, et, htr⟩ := spec_imp_exists (Mldsa.tr_spec pk)
  rw [et, bind_tc_ok]
  refine spec_bind (hw m tr) fun o ⟨o1, o2⟩ => ?_
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 ⟨hp, hm.1, hm.2.1⟩)
  obtain ⟨o3, -, o4⟩ := o2 key rfl
  obtain ⟨c1, ec, h1⟩ := spec_imp_exists (Draw.column_spec hm 1#usize (by show 1 < ρ.l; omega))
  obtain ⟨v1, ev1, ev⟩ := spec_imp_exists (to_vec_spec pk)
  obtain ⟨w, g0, ew, e0⟩ := wide_returns h
  obtain ⟨g1, e1⟩ := coarse_returns h
  obtain ⟨g2, e2⟩ := fine_returns h
  obtain ⟨pl, e3⟩ := planes_returns h
  obtain ⟨tb, e4⟩ := tables_returns
  obtain ⟨ad, e5⟩ := admit_returns h
  obtain ⟨mv, e6, -⟩ := spec_imp_exists (moves_spec x.listed (h.listed ▸ h.sizes.pick.2.2.2.1))
  obtain ⟨l1, e7, -⟩ := spec_imp_exists (l1_spec h)
  have e8 := e3
  rw [e7, bind_tc_ok] at e8
  have ep : v1.deref = pk := Slice.ext _ _ (by rw [deref_val]; exact ev)
  have mk : m.k.val ≤ 8 ∧ m.l.val ≤ 7 := ⟨hm.1 ▸ hm.2.2.1, hm.2.1 ▸ hm.2.2.2.1⟩
  obtain ⟨s, es, -⟩ := spec_imp_exists (shown_spec ⟨x, did, gid, m, c1, v1, tr, low, images, key, g0, g1, g2, pl, tb, ad, mv, 0#u64⟩
    mk.1 mk.2 (by have : c1.length = ρ.k := h1.1; show c1.length ≤ _; omega) (by have := hl.1.1; show low.val.length ≤ _; omega))
  have sealed : group.Group.sound ⟨x, did, gid, m, c1, v1, tr, low, images, key, g0, g1, g2, pl, tb, ad, mv, s⟩ = ok true :=
    sound_of mk.1 mk.2 es
  simp only [core.hint.black_box, bind_tc_ok]
  refine spec_bind (again_of (gx := ⟨x, did, gid, m, c1, v1, tr, low, images, key, g0, g1, g2, pl, tb, ad, mv, s⟩) l32 er' em ec et e6 ep es) fun r hr => ?_
  subst hr
  simp only [bind_tc_ok]
  rw [ec, bind_tc_ok, ev1, bind_tc_ok, ew, bind_tc_ok, e0, e1, e2, e4, e5, e6, e7]
  simp only [bind_tc_ok]
  step as ⟨u, hu⟩
  obtain rfl : u = 1099511627776#u64 := by scalar_tac
  rw [e8]
  simp only [bind_tc_ok]
  step as ⟨row, erow⟩
  subst erow
  rw [sealed, bind_tc_ok, if_pos rfl]
  refine ⟨h, ⟨rfl, rfl, ?_, htr⟩, ⟨hm, h1⟩, ⟨o3, htr ▸ o4 A hm⟩, hl, ⟨hT, hi⟩, ⟨by rw [ew, bind_tc_ok, e0], e1, e2, e4, e5, e3, e6⟩, sealed⟩
  show bytes v1.val = _
  rw [ev]
end Refine.RimeEarned
