import Refine.SeedEngineFirm.Statement.Claims
import Refine.SeedEngineFirm.Proof.Base
import Refine.Mldsa.Main
import Refine.Mldsa.Proof.Listed
import Fips204.Proof.Claims
import Refine.SeedEngine.Proof.Keys.Blank
/-! # Signed claims -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open seed_engine.firm.claims (Tag Signer Roster)
open Fips204 (ml87 real)
open Refine.Mldsa (read used IsPublic IsSigning Gives)
open Reader
namespace Claims

theorem whole {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem whole_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok (a.to_slice, a.from_slice) := by
  unfold core.array.Array.index_mut
  rw [show (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)).index_mut a.to_slice () = ok (a.to_slice, id) from rfl, bind_tc_ok]
  rfl
theorem context_eq : bytes firm.claims.CONTEXT.val = firmContext := by unfold firm.claims.CONTEXT; decide +kernel
theorem message_spec (W : Words64) (kid on : Array U8 64#usize) (tag : Tag) (j : Usize) (values : Slice U8) (h : values.val.length < 2 ^ 60) :
    firm.claims.message kid tag j on values ⦃ r => bytes r.val = claimText (bytes kid.val) tag j.val (bytes on.val) (bytes values.val) ⦄ := by
  unfold firm.claims.message
  have hm := usize_max W
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i1, _⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 => ?_
  refine spec_bind (extend_spec _ _ (by simp [h2, h1]; omega)) fun o3 h3 => ?_
  refine spec_mono (extend_spec _ _ (by simp [h3, h2, h1]; omega)) fun o4 h4 => ?_
  have e : [byte (IScalar.hcast .U8 (read_discriminant tag : Isize))] = le 1 (tagNo tag) := by
    rw [← le_one]; congr 1; cases tag <;> simp [read_discriminant, firm.claims.Tag.read_discriminant, tagNo]
  rw [h4, h3, h2, h1, claimText, ← low_byte, ← e]
  simp
theorem holds_spec (W : Words64) {r b} (h : IsRoster r b) (tag) (j : Usize) (on : Array U8 64#usize) (values sig : Slice U8) (hv : values.val.length < 2 ^ 60) :
    firm.claims.Roster.holds r tag j on values sig ⦃ x => (x = true ↔ Signs b tag j.val (bytes on.val) (bytes values.val) (bytes sig.val)) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold firm.claims.Roster.holds
  step with message_spec W r.kid on tag j values hv as ⟨m, hm⟩
  have hl := h3.length_eq
  split
  · rename_i c
    have c' : j.val < r.keys.val.length := by scalar_tac
    step as ⟨pk, hpk⟩
    obtain ⟨k1, k2⟩ := (List.forall₂_iff_get.1 h3).2 j.val c' (by omega)
    simp only [List.get_eq_getElem, ← hpk] at k1 k2
    refine spec_mono ((Refine.Mldsa.refines.2.2.2.2.2.1 pk _ k2).1 _ _ sig) fun x hx => ?_
    rw [hx, k1, deref_val, deref_val, hm, h1, h2, Signs, getElem!_pos b.keys _ (by omega)]
    exact ⟨fun e => ⟨by omega, e⟩, fun e => e.2⟩
  · rename_i c
    exact (spec_ok _).2 ⟨nofun, fun e => absurd e.1 (by scalar_tac)⟩
theorem expand_spec (keys : Slice (alloc.vec.Vec U8)) (i : Usize) (h : i.val < keys.val.length) : firm.claims.expand keys i ⦃ r =>
    (r.isSome ↔ keys.val[i.val] ∉ keys.val.take i.val ∧ WellFormed (bytes keys.val[i.val].val)) ∧
      ∀ key ∈ r, key.set = .MlDsa87 ∧ IsPublic key (bytes keys.val[i.val].val) ⦄ := by
  unfold firm.claims.expand
  step as ⟨s, hs, _⟩
  step as ⟨v, hv⟩
  rw [contains_eq _ vec_eq, bind_tc_ok, hs, hv, List.slice, List.drop_zero, Nat.sub_zero]
  split
  · rename_i c; exact (spec_ok _).2 (by simpa using fun k => absurd (by simpa using c) k)
  rename_i c
  step as ⟨v0, hv0⟩
  step with Refine.Mldsa.filled_spec .MlDsa87 v0.deref as ⟨f, hf⟩
  rw [deref_val, hv0] at hf
  split
  swap
  · rename_i d; exact (spec_ok _).2 ⟨iff_of_false nofun fun w => d (hf ▸ decide_eq_true w.2.2.2), nofun⟩
  rename_i d
  step as ⟨v1, hv1⟩
  step with (Refine.Mldsa.refines.2.2.2.1 .MlDsa87 v1.deref).1 as ⟨o, h1, h2⟩
  rw [deref_val, hv1] at h1 h2
  have : WellFormed (bytes keys.val[i.val].val) ↔ o.isSome := by
    rw [h1, WellFormed, bytes_length]
    exact and_congr_right' (and_iff_left (of_decide_eq_true (hf.symm.trans d)))
  cases o with
  | none => simp_all
  | some k => simp only [branch_some, bind_tc_ok, spec_ok]; exact ⟨by simpa [this] using c, h2⟩
theorem expanded_spec (keys : Slice (alloc.vec.Vec U8)) : firm.claims.expanded keys ⦃ r => let pks := keys.val.map (bytes ·.val)
    (r.isSome ↔ pks.Nodup ∧ ∀ pk ∈ pks, WellFormed pk) ∧
      ∀ x ∈ r, List.Forall₂ (fun key pk => key.set = .MlDsa87 ∧ IsPublic key pk) x.val pks ⦄ := by
  unfold firm.claims.expanded firm.claims.expanded_loop
  have inj : Function.Injective fun v : alloc.vec.Vec U8 => bytes v.val := fun a b h =>
    alloc.vec.Vec.ext _ _ (bytes_injective h)
  have := keys.property
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec _) => let pks := (keys.val.take k).map (bytes ·.val)
    pks.Nodup ∧ (∀ pk ∈ pks, WellFormed pk) ∧ List.Forall₂ (fun key pk => key.set = .MlDsa87 ∧ IsPublic key pk) o.val pks) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' o - hi e ⟨h1, h2, h3⟩
    have hi' : i.val < keys.val.length := by simpa using hi
    have hl := h3.length_eq
    simp only [firm.claims.expanded_loop.body, e, bind_tc_ok]
    step with expand_spec keys i hi' as ⟨x, k1, k2⟩
    cases x with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      refine .inr ⟨_, rfl, ⟨nofun, fun ⟨a, b⟩ => k1.2 ⟨fun m => ?_, b _ (List.mem_map_of_mem (List.getElem_mem _))⟩⟩, nofun⟩
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem m
      rw [List.getElem_take] at ej
      have := ((List.nodup_map_iff inj).1 a).getElem_inj_iff.1 ej
      simp at hj; omega
    | some k =>
      simp only [branch_some, bind_tc_ok]
      have : o.val.length < Usize.max := by simp at hl; omega
      step as ⟨o1, ho1⟩
      obtain ⟨k3, k4⟩ := k1.1 rfl
      refine .inl ⟨_, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append, ho1]
      refine ⟨List.nodup_append.2 ⟨h1, by simp, fun a ha b hb e' => k3 ?_⟩, by simpa [or_imp, forall_and] using ⟨by simpa using h2, k4⟩,
        List.rel_append h3 (.cons (k2 _ rfl) .nil)⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      rw [List.map_singleton, List.mem_singleton] at hb
      exact inj (e'.trans hb) ▸ hy
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [firm.claims.expanded_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2 h3
    exact ⟨_, rfl, ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩, fun x hx => by cases hx; exact h3⟩
theorem draw_spec {s p} (h : IsSigner s p) (n : U64) : firm.claims.Signer.draw s n ⦃ r => bytes r.val = p.draw n.val ⦄ := by
  unfold firm.claims.Signer.draw
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole, Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with prf_spec s.coins.val "seed-engine/firm-draw" _ ⟨by decide, by decide +kernel⟩ as ⟨u, hu⟩
  step with squeeze_array u (Array.repeat 64#usize 0#u8) hu as ⟨u1, v, hv, _⟩
  rw [hv, Pen.draw, ← h.2.2.2.1]
  simp [joined, Rust.parts, u64_to_le]
theorem sign_spec (W : Words64) {s p} (h : IsSigner s p) (kid on : Array U8 64#usize) (tag) (values : Slice U8) {n sig} (hv : values.val.length < 2 ^ 60)
    (g : p.Gives (claimText (bytes kid.val) tag p.me (bytes on.val) (bytes values.val)) n sig) :
    firm.claims.Signer.sign s kid tag on values ⦃ r s' => bytes r.val = sig ∧ IsSigner s' { p with uses := n } ⦄ := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  unfold firm.claims.Signer.sign
  step with message_spec W kid on tag s.me values hv as ⟨m, hm⟩
  step as ⟨out, _, ho⟩
  rw [← h1, ← hm] at g3 g4
  have main : firm.claims.Signer.sign_loop s.key s.context s.coins s.more s.used m out false ⦃ i o => i.val = n ∧ bytes o.val = sig ⦄ := by
    unfold firm.claims.Signer.sign_loop
    refine loop.spec_decr_nat (fun q => n - q.1.val + if q.2.2 then 0 else 1) (fun q => p.uses ≤ q.1.val ∧ if q.2.2 then q.1.val = n ∧ bytes q.2.1.val = sig
      else q.2.1.val.length = 4627 ∧ q.1.val < n) _ _ _ ?_ ⟨h6.ge, by simpa [h6, g1, firm.claims.SIGNATURE_BYTES] using ho⟩
    rintro ⟨i, o, d⟩ ⟨k2, k3⟩
    cases d <;> simp only [firm.claims.Signer.sign_loop.body, Bool.false_eq_true, if_false, if_true] at k2 k3 ⊢
    swap
    · exact (spec_ok _).2 k3
    obtain ⟨k1, k3⟩ := k3
    step as ⟨i1, hi1⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with short_spec s.coins.val "seed-engine/firm-hedge" _ ⟨by decide, by decide +kernel⟩ as ⟨r, hr⟩
    step with (Refine.Mldsa.refines.2.2.2.2.1 s.key _ h3 s.context.deref m.deref (Array.repeat 11#usize 0#u8) (Array.repeat 64#usize 0#u8)
      r o.slice).1 as ⟨d, o1, w⟩
    obtain ⟨w1, w2, w3⟩ := w
    have e : (Fips204.sign (Refine.Mldsa.par s.key.set) real used p.key (bytes m.deref.val) (bytes s.context.deref.val) (bytes r.val)).join =
        p.attempt (bytes m.val) i1.val := by
      rw [h2, hr, Pen.attempt, ← h5, deref_val, deref_val, h4]; simp [joined, Rust.parts, u64_to_le, Refine.Mldsa.par]
    rw [e] at w1 w3
    have l : o.slice.val.length = (Refine.Mldsa.par s.key.set).sigLen := by rw [h2]; exact k1
    cases d
    · have : p.attempt (bytes m.val) i1.val = none := by simpa [l] using w1
      have : i1.val ≠ n := fun c => by rw [c, g3] at this; cases this
      exact ⟨by omega, by simpa using ⟨by rw [w2 rfl]; exact k1, by omega⟩, by simp; omega⟩
    · have e1 := w3 rfl
      have : i1.val = n := by_contra fun c => by rw [g4 _ (by omega) (by omega)] at e1; cases e1
      have e2 : bytes o1.val = sig := by rw [this, g3] at e1; exact (Option.some.inj e1).symm
      exact ⟨by omega, by simpa using ⟨this, e2⟩, by simp; omega⟩
  step with main as ⟨i, o, k1, k2⟩
  exact ⟨k2, h1, ⟨h2, h3⟩, h4, h5, k1⟩
/-- A signature has 4,627 bytes. -/
theorem gives_length {p : Pen} {m n s} (g : p.Gives m n s) : s.length = 4627 := by
  have e := g.2.2.1
  unfold Pen.attempt Fips204.sign at e
  split at e
  · cases e
  generalize short _ _ _ = rnd at e
  obtain ⟨m, e⟩ : ∃ m, Fips204.signInternal ml87 real used p.key m rnd = some s := by
    generalize _ ++ m = m at e
    exact ⟨m, by cases h : Fips204.signInternal ml87 real used p.key m rnd <;> simp_all⟩
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  obtain ⟨u, -, ea, -⟩ := (Fips204.attempts_eq_some _ _ _ _).1 ea
  obtain ⟨a, -, ea⟩ := Option.bind_eq_some_iff.1 ea
  dsimp only at ea
  have : ct.length = 64 := by
    split_ifs at ea
    · cases ea
    · cases ea
    · rw [← (Prod.mk.inj (Option.some.inj (Option.some.inj ea))).1]; exact List.length_ofFn
  simp only [Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
    Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, this]
  decide
theorem new_spec (me : Usize) (seed : Array U8 32#usize) (fresh : Array U8 64#usize) :
    let own := oracle "seed-engine/firm-own" (bytes seed.val ++ bytes fresh.val)
    firm.claims.Signer.new seed me fresh ⦃ r => if bytes fresh.val = List.replicate 64 0 then r = none else
      match Fips204.keyGen ml87 real used (bytes seed.val) with
      | some (pk, sk) => ∃ s v, r = some (s, v) ∧ bytes v.val = pk ∧ IsSigner s ⟨me.val, sk, firmContext, (read own 0 32, read own 32 32), 0⟩
      | none => r = none ⦄ := by
  intro own
  unfold firm.claims.Signer.new
  simp only [Std.lift, bind_tc_ok, SeedEngine.Proof.blank_eq, decide_eq_true_eq]
  split <;> rename_i z
  · exact (spec_ok _).2 rfl
  step as ⟨pub, _, hp⟩
  step as ⟨n, hn⟩
  step as ⟨v, _, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    whole_mut, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with Refine.Mldsa.refines.2.1 .MlDsa87 seed pub.slice v.slice as ⟨b, pk, sk, w⟩
  obtain ⟨w1, -, w3⟩ := w
  have l : pub.slice.val.length = (Refine.Mldsa.par .MlDsa87).pkLen ∧ v.slice.val.length = (Refine.Mldsa.par .MlDsa87).skLen :=
    ⟨(show pub.val.length = 2592 by simpa [firm.claims.KEY_BYTES] using hp), hv.trans hn⟩
  change _ → Fips204.keyGen ml87 _ _ _ = some (bytes pk.val, bytes sk.val) at w3
  cases b
  · have : Fips204.keyGen ml87 real used (bytes seed.val) = none := by simpa [l, Refine.Mldsa.par] using w1
    simp [this]
  have e := w3 rfl
  obtain ⟨-, ls, A, hA, -⟩ := (Fips204.Main.correct _ (Refine.Mldsa.par_stock .MlDsa87) _ _ _ _).1 _ e
  simp only [if_true]
  step with (Refine.Mldsa.refines.2.2.2.1 .MlDsa87 (alloc.vec.Vec.deref ⟨sk⟩)).2 as ⟨o, h1, h2⟩
  rw [deref_val, vec_mk_val] at h1 h2
  have rho (p) (b : Bytes) : (Fips204.skDecode p b).rho = Fips204.part b 0 32 := by rw [Fips204.skDecode_form]
  rw [rho] at hA
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨by simpa using ls, Option.isSome_of_mem hA⟩)
  simp only [branch_some, bind_tc_ok]
  step with oracle_spec "seed-engine/firm-own" _ ⟨by decide, by decide +kernel⟩ as ⟨u, hu⟩
  step with squeeze_array u (Array.repeat 32#usize 0#u8) hu as ⟨u1, a, ha, hu1⟩
  step with squeeze_array u1 (Array.repeat 32#usize 0#u8) hu1 as ⟨u2, c, hc, _⟩
  step as ⟨x, hx⟩
  revert e
  generalize Fips204.keyGen ml87 real used (bytes seed.val) = made
  rintro rfl
  refine ⟨_, _, rfl, rfl, rfl, h2 _ rfl, by rw [hx, context_eq], ?_, rfl⟩
  simp only [ha, hc, own]
  simp [joined, Rust.parts]
end Claims
open Claims

theorem rosters_holds : Rosters := by
  refine fun W => ⟨fun kid keys => ?_, fun a b => ?_, fun r b h => ⟨(spec_ok _).2 h.1, fun c hc => ?_, holds_spec W h⟩⟩
  · unfold firm.claims.Roster.new
    step with expanded_spec keys as ⟨o, h1, h2⟩
    cases o with
    | none => simpa using by simpa using h1
    | some v =>
      simp only [branch_some, bind_tc_ok]
      step as ⟨c, hc⟩
      exact ⟨h1, fun x hx => by cases hx; exact ⟨rfl, by rw [hc, context_eq], h2 _ rfl⟩⟩
  · unfold firm.claims.holders
    simp only [Std.lift, bind_tc_ok]
    exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts] using hr
  · unfold firm.claims.Roster.under
    step*
    exact ⟨h.1, by rw [v_post], h.2.2⟩

theorem signers_holds : Signers := by
  refine fun W => ⟨fun me seed fresh => spec_mono (new_spec me seed fresh) fun r => ?_, fun s p h => ⟨fun c hc => ?_, draw_spec h _, fun hu => ?_, fun kid on tag values n sig hv g => sign_spec W h kid on tag values hv g⟩⟩
  · intro h
    split at h <;> rename_i z
    · rwa [if_pos z]
    rw [if_neg z]
    split at h <;> rename_i e <;> split <;> rename_i e' <;> cases e.symm.trans e' <;> exact h
  · unfold firm.claims.Signer.under
    step*
    exact ⟨h.1, h.2.1, by rw [v_post], h.2.2.2⟩
  · unfold firm.claims.Signer.impl.coins
    have := h.2.2.2.2
    step as ⟨i, hi⟩
    have h' : IsSigner { s with used := i } { p with uses := p.uses + 1 } := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by simp; omega⟩
    step with draw_spec h' i as ⟨a, ha⟩
    exact ⟨by rw [ha, show i.val = p.uses + 1 by omega]; rfl, h'⟩

end Refine.SeedEngineFirm.Proof
