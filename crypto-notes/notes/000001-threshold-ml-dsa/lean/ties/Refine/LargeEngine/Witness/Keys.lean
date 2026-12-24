import Refine.LargeEngine.Statement.Witnessed
import Refine.LargeEngine.Proof.Setup
import Refine.LargeEngine.Witness.Plans
import Refine.LargeEngine.Proof.Calls.Planes
import Refine.LargeEngine.Proof.Laws
import Refine.SeedEngine.Proof.Setup.Met
/-! # The premises on keys, set-ups, lists and programs can be met -/
noncomputable section
namespace Refine.LargeEngine.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)
open Calls Refine.LargeEngine.Proof Refine.LargeEngine.Proof.Pairs Refine.LargeEngine.Proof.Setup Refine.LargeEngine.Proof.Threes
open Refine.SeedEngine.Proof.Setup (plainKem cutTo cutArray cutTo_length cutTo_inj cutArray_bytes cutVec_bytes)
attribute [local irreducible] cutTo

theorem reached {α β : Type} {rel : α → β → Prop} {m : Result (core.result.Result α Abort)} {y : Except Abort β} {z : β}
    (h : m ⦃ r => Matches rel r y ⦄) (e : y = .ok z) : ∃ a, rel a z := by
  obtain ⟨r, -, hr⟩ := spec_imp_exists h
  subst e
  cases r
  exacts [⟨_, hr⟩, hr.elim]
theorem slice_of (l : Bytes) (h : l.length < 2 ^ 32) : ∃ b : Slice U8, bytes b.val = l :=
  ⟨.from (unbytes l) (by have := @usize_big; simp; omega), by simp⟩
theorem salts_at (n j : ℕ) (h : j < n) (s : Bytes) (l : s.length = 64) :
    ((List.range n).flatMap fun _ => s).length = 64 * n ∧ (((List.range n).flatMap fun _ => s).drop (64 * j)).take 64 = s :=
  ⟨by rw [flat_length fun _ _ => l]; simp, flat_piece (fun _ => s) 64 _ (fun _ _ => l) j (by simpa using h)⟩
/-- Outside calls with a scheme that has no secrecy. -/
@[reducible] def plainExt : Ext where
  ext_Cipher_new _ := fail .panic
  ext_Cipher_encrypt _ _ _ := fail .panic
  ext_Cipher_pour _ _ _ _ _ := fail .panic
  ext_to_line _ := fail .panic
  ext_kem_key _ := fail .panic
  ext_encapsulate _ _ := fail .panic
  ext_decapsulate _ _ := fail .panic
  ext_public_key d := ok ⟨(cutArray 1568#usize d.val).to_slice⟩
  large_engine_ext_encapsulate _ c := ok (some (⟨(cutArray 1568#usize c.val).to_slice⟩, ⟨cutArray 32#usize c.val⟩))
  large_engine_ext_decapsulate _ c := ok (some ⟨cutArray 32#usize c.val⟩)
theorem plain_laws : @Encapsulates plainKem plainExt := by
  refine @Encapsulates.mk _ plainExt ⟨cutTo_length 1568, ?_⟩ (fun d => ?_) (fun k c => ?_) fun d c => ?_
  · intro k c x e
    rw [← Option.some.inj e]; exact cutTo_length 1568 c
  · exact (spec_ok _).2 (cutVec_bytes 1568#usize _)
  · exact (spec_ok _).2 (congrArg some (Prod.ext (cutVec_bytes 1568#usize _) (cutArray_bytes 32#usize _)))
  · exact (spec_ok _).2 (congrArg some (cutArray_bytes 32#usize _))

variable [W : Fact Words64]
/-! ## Terms -/
theorem terms_met : ∃ t p : Terms, IsList t 7 2 2 ∧ Valid t ∧ PartOf t p ∧ p.n.val = 5 ∧ ¬ Whole p ∧ numberAt p 0 = 0 := by
  obtain ⟨t, -, h⟩ := spec_imp_exists (Terms.new_spec 7#usize 2#usize 2#usize)
  obtain ⟨n, f, s, b, w⟩ : IsList t 7 2 2 := h
  have V : Valid t := ⟨fun i hi => by rw [w i (by omega), w (i + 1) (by omega)]; omega, by omega, by rw [b]; omega, by rw [deg]; omega,
    by rw [b, w _ (by omega)]; omega⟩
  obtain ⟨p, -, p1, p2, p3, p4⟩ := spec_imp_exists (Terms.among_spec t (Array.make 5#usize [0#usize, 1#usize, 2#usize, 4#usize, 6#usize]).to_slice 1#usize)
  have e : nats (Array.make 5#usize [0#usize, 1#usize, 2#usize, 4#usize, 6#usize]).to_slice.val = [0, 1, 2, 4, 6] := by simp [nats, Array.make]
  rw [e, if_pos ⟨⟨b, w⟩, V, by simp, by simp [n]⟩] at p4
  have p2 : p.n.val = 5 := by simpa using p2
  have num : ∀ j < 256, numberAt p j = [0, 1, 2, 4, 6].getD j 0 := fun j hj => by rw [p4.2 j hj, if_neg (by simp [n])]
  have pb : p.base.val = 2 := by rw [p1, b, s]
  have ps : p.slots.val = 1 := by rw [p3]; rfl
  have pf : p.f.val = 2 := by rw [p4.1, f]
  refine ⟨t, p, ⟨n, f, s, b, w⟩, V, ⟨⟨⟨b, w⟩, V, ⟨fun i hi => ?_, by omega, by omega, by rw [deg]; omega, ?_⟩⟩, ⟨p4.1, p1⟩, fun i hi => ?_,
    fun i hi h5 => ?_⟩, p2, fun h => by have := congrArg UScalar.val h.1; omega, num 0 (by omega)⟩
  · rw [num i (by omega), num (i + 1) (by omega)]
    have : i < 4 := by omega
    interval_cases i <;> simp
  · rw [pb, p2, num _ (by omega)]; simp
  · rw [num i (by omega), n]
    have : i < 5 := by omega
    interval_cases i <;> simp
  · rw [num i hi, if_neg fun h => by have := congrArg UScalar.val h.1; omega, List.getD_eq_default _ _ (by simp; omega)]
theorem part_met {c : Keys} {p : Terms} (F : Fit c) (P : PartOf c.terms p) (h : 0 < p.n.val) (e : numberAt p 0 = c.me.val) : ∃ c', Among c p c' := by
  have := P.valid.2.2.small
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Keys.among_spec c p F (by omega) (by omega))
  cases r
  exacts [absurd ⟨P, 0, h, e⟩ hr, ⟨_, hr.2⟩]

/-! ## The set-ups -/
theorem pairs_met {t : Terms} (L : IsList t 7 2 2) (V : Valid t) :
    ∃ k c, PairsReach plainKem t k ∧ Stores c k ∧ k.terms = t ∧ k.me = 0 ∧ k.groups = [] := by
  have := V.small
  obtain ⟨-, -, new, next, -⟩ := @paired_holds W.out plainExt plainKem plain_laws
  let kems : Slice (alloc.vec.Vec U8) := .from ((List.range 7).map fun j =>
    ⟨(cutArray 1568#usize (unbytes (List.replicate 64 (Fin.ofNat 256 j)))).to_slice⟩) (by have := @usize_big; simp; omega)
  have ek : owned kems.val = (List.range 7).map fun j => cutTo 1568 (List.replicate 64 (Fin.ofNat 256 j)) := by
    simp only [kems, owned, Slice.from_val, List.map_map, Function.comp_def, cutVec_bytes, bytes_unbytes]; rfl
  let d : Digest := Array.repeat 64#usize 0#u8
  let s : Digest := Array.repeat 64#usize 1#u8
  obtain ⟨x0, e0, r0⟩ : ∃ x, pairStart plainKem t 0 (owned kems.val) (bytes d.val) (bytes s.val) = .ok x ∧
      x.1.round = 1 ∧ x.1.terms = t ∧ x.1.me = 0 ∧ x.1.groups = [] := by
    refine ⟨_, if_pos ⟨V, L.2.2.2, by omega, by simp [ek, L.1], ?_, filled_ones _ (by simp), ?_, ?_⟩, rfl, rfl, rfl, rfl⟩ <;> rw [ek]
    · rw [zero_bytes]; rfl
    · refine List.nodup_range.map_on fun a ha b hb e => ?_
      have := congrArg Fin.val (show Fin.ofNat 256 a = Fin.ofNat 256 b from cutTo_inj (n := 1568) (by omega) e)
      simp only [Fin.val_ofNat, List.mem_range] at this ha hb
      omega
    · simp only [List.forall_mem_map]; exact fun _ _ => cutTo_length _ _
  obtain ⟨c0, h0, -⟩ := reached (new t 0#usize kems d s (by omega) fun k hk => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (by simpa only [kems, Slice.from_val] using hk); simp) e0
  obtain ⟨-, -, n0, -, n1, -⟩ := h0.keys.count
  obtain ⟨l1, l2⟩ := salts_at x0.1.n x0.1.me n0 x0.1.salt (by rw [← h0.secrets.2.2]; simp)
  obtain ⟨b0, eb0⟩ := slice_of _ (show List.length _ < _ by rw [l1]; omega)
  obtain ⟨x1, e1, r1⟩ : ∃ x, x0.1.step plainKem (bytes b0.val) = .ok x ∧ x.1.round = 2 ∧ x.1.terms = t ∧ x.1.me = 0 ∧ x.1.groups = [] := by
    rw [Pairing.step, if_pos r0.1, Pairing.encapsulate, eb0, if_neg (by simp [l1]), if_neg (by simp [l2, plainKem])]
    exact ⟨_, rfl, congrArg (· + 1) r0.1, r0.2⟩
  obtain ⟨c1, h1, -⟩ := reached (next _ _ b0 h0).1 e1
  obtain ⟨-, -, -, -, n2, -⟩ := h1.keys.count
  obtain ⟨b1, eb1⟩ := slice_of (zeros (1568 * (x1.1.n - 1))) (by simp [zeros]; omega)
  obtain ⟨x2, e2, r2⟩ : ∃ x, x1.1.step plainKem (bytes b1.val) = .ok x ∧ x.1.round = 3 ∧ x.1.terms = t ∧ x.1.me = 0 ∧ x.1.groups = [] := by
    rw [Pairing.step, if_neg (by omega), if_pos r1.1, Pairing.confirm, eb1, if_neg (by simp [zeros, plainKem])]
    exact ⟨_, rfl, congrArg (· + 1) r1.1, r1.2⟩
  obtain ⟨c2, h2, -⟩ := reached (next _ _ b1 h1).1 e2
  obtain ⟨-, -, n3, -⟩ := h2.keys.count
  have e3 : x2.1.finish (x2.1.rest.flatMap x2.1.held) = .ok x2.1.toRing3 := by
    have lh := keys_count h2.held
    rw [Pairing.finish, if_neg (by omega), if_neg, if_pos rfl]
    rw [flat_length (n := 32) fun l hl => by rw [← key_at h2.held (lh ▸ (mem_others.1 hl).1)]; simp, Ring3.rest, others_length, if_pos n3]
    simp
  refine ⟨_, _, ⟨_, _, _, fun i => [x0, x1, x2].getD i x0, fun i => [bytes b0.val, bytes b1.val, _].getD i [], e0, fun i hi => ?_, e3,
    fun i hi => ?_⟩, h2.keys, r2.2⟩ <;> interval_cases i
  exacts [e1, e2, ⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩]
theorem groups_met {c : Keys} {k : Ring3} (S : Stores c k) (e : k.groups = []) :
    ∃ k' c', GroupsReach k k' ∧ Stores c' k' ∧ k'.terms = k.terms ∧ k'.me = k.me ∧ k'.groups.length = (groupsOf k.n k.me).length := by
  obtain ⟨new, next, -⟩ := joined3_holds W.out
  let d : Digest := Array.repeat 64#usize 1#u8
  obtain ⟨x0, e0, r0⟩ : ∃ x, grouping k (bytes d.val) = .ok x ∧ x.1.round = 1 ∧ x.1.terms = k.terms ∧ x.1.me = k.me :=
    ⟨_, if_pos ⟨e, filled_ones _ (by simp)⟩, rfl, rfl, rfl⟩
  obtain ⟨c0, h0, -⟩ := reached ((new c d).2 k S) e0
  obtain ⟨-, -, n0, -, n1, -⟩ := h0.keys.1.count
  obtain ⟨l1, l2⟩ := salts_at x0.1.n x0.1.me n0 x0.1.salt (by rw [← h0.rest.1]; simp)
  obtain ⟨b0, eb0⟩ := slice_of _ (show List.length _ < _ by rw [l1]; omega)
  obtain ⟨x1, e1, r1⟩ : ∃ x, x0.1.step (bytes b0.val) = .ok x ∧ x.1.round = 2 ∧ x.1.terms = k.terms ∧ x.1.me = k.me := by
    rw [Grouping.step, if_pos r0.1, Grouping.make, eb0, if_neg (by simp [l1]), if_neg (by simp [l2])]
    exact ⟨_, rfl, congrArg (· + 1) r0.1, r0.2⟩
  obtain ⟨c1, h1, -⟩ := reached (next _ _ b0 h0).1 e1
  obtain ⟨-, -, n2, -, n3, -⟩ := h1.keys.1.count
  have small := total_le (n := x1.1.n) (j := x1.1.me) (len := fun j => 32 * (carriedBy x1.1.n x1.1.me j x1.1.me).length) (c := 2 ^ 20) fun j => by
    have := carried_small n2 (by omega) j x1.1.me; omega
  obtain ⟨b1, eb1⟩ := slice_of (zeros (total x1.1.n x1.1.me fun j => 32 * (carriedBy x1.1.n x1.1.me j x1.1.me).length)) (by simp [zeros]; omega)
  obtain ⟨x2, e2, r2⟩ : ∃ x, x1.1.step (bytes b1.val) = .ok x ∧ x.1.round = 3 ∧ x.1.terms = k.terms ∧ x.1.me = k.me ∧
      x.1.groups.length = (groupsOf k.n k.me).length := by
    rw [Grouping.step, if_neg (by omega), if_pos r1.1, Grouping.echo, eb1, if_neg (by simp [zeros])]
    exact ⟨_, rfl, congrArg (· + 1) r1.1, r1.2.1, r1.2.2, by simp [Grouping.all, Ring3.n, r1.2]⟩
  obtain ⟨c2, h2, -⟩ := reached (next _ _ b1 h1).1 e2
  have e3 : x2.1.finish x2.1.held = .ok x2.1.toRing3 := by rw [Grouping.finish, if_neg (by omega), if_neg (by simp), if_pos rfl]
  refine ⟨_, _, ⟨_, fun i => [x0, x1, x2].getD i x0, fun i => [bytes b0.val, bytes b1.val, _].getD i [], e0, fun i hi => ?_, e3,
    fun i hi => ?_⟩, h2.keys.1, r2.2⟩ <;> interval_cases i
  exacts [e1, e2, ⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩]

/-! ## Lists -/
omit W in
theorem all_some {α β : Type} {f : α → Option β} (h : ∀ a, (f a).isSome) : ∀ l : List α, (l.mapM f).isSome
  | [] => rfl
  | a :: l => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (all_some h l)
    simp [List.mapM_cons, hb, hm]
theorem data_met (ρ : Ring) : ∃ d, IsData d (some (ρ, .zero (coords ρ) 8)) := by
  cases ρ
  · obtain ⟨x, -, h⟩ := spec_imp_exists (Calls.Planes.new_spec (L := heldBit.toLaws) _ 8#usize 8#usize (by simp) (by simp)); exact ⟨.Bit x, h⟩
  · obtain ⟨x, -, h⟩ := spec_imp_exists (Calls.Planes.new_spec (L := heldSmall.toLaws) _ 8#usize 8#usize (by simp) (by simp)); exact ⟨.Small x, h⟩
  · obtain ⟨x, -, h⟩ := spec_imp_exists (Calls.Planes.new_spec (L := heldWide.toLaws) _ 8#usize 8#usize (by simp) (by simp)); exact ⟨.Wide x, h⟩
  · obtain ⟨x, -, h⟩ := spec_imp_exists (Calls.Planes.new_spec (L := heldQ.toLaws) _ 1#usize 8#usize (by simp) (by simp)); exact ⟨.Q x, h⟩
  · obtain ⟨x, -, h⟩ := spec_imp_exists (Calls.Planes.new_spec (L := heldHuge.toLaws) _ 8#usize 8#usize (by simp) (by simp)); exact ⟨.Huge x, h⟩

/-! ## A program -/
/-- The product of the first two vectors. -/
def product : Form := ⟨vec [(0#usize, 1#usize)], none, none⟩
theorem program_met {t : Terms} (V : Valid t) : ∃ c n, Build.Built c n ∧ c.refused = false ∧ c.plan.terms = t ∧
    ∃ s ∈ c.plan.steps.val, s.form.products.val ≠ [] := by
  have pv : product.products.val = [(0#usize, 1#usize)] := Build.vec_val (by simp)
  have w4 : (word 4).val = 4 := Build.word_small (by norm_num)
  obtain ⟨c, B, r, et, es, x, en⟩ : ∃ c, Build.Built c 20 ∧ c.refused = false ∧ c.plan.terms = t ∧ c.plan.steps.val = [] ∧
      ∃ x, c.plan.nodes.val = [⟨.Small, word 4, .Lanes, .Given, 0#usize⟩, ⟨.Small, word 4, .Lanes, .Drawn x, 1#usize⟩] := by
    refine ⟨_, .call (.source .Small .Lanes 4) (.call (m := 10) (.given .Small .Lanes 4) (.new t 2 V le_rfl (by norm_num))
      (by simp [Build.Call.cost]) (by norm_num)) (by simp [Build.Call.cost]) (by norm_num), ?_, rfl, rfl, ?_⟩
    · simp [Build.Call.next, Build.source, Build.given, Build.bind_run, Build.plan, Build.rule, Build.addNode, Build.takeWords, Build.new, Admits, V]
    · simp [Build.Call.next, Build.source, Build.given, Build.bind_run, Build.plan, Build.rule, Build.addNode, Build.takeWords, Build.new,
        Build.snoc_val]
  have fw : formWires product = [0#usize, 1#usize] := by rw [formWires, pv]; rfl
  have fc : Build.formCount c.plan product = 4 := by simp [Build.formCount, fw, Build.firstOf, nodeAt, en, w4, show product.star = none from rfl]
  refine ⟨_, 100, .call (.keep product) B (by simp [Build.Call.cost, fc, pv, Build.starSize, show product.star = none from rfl]) (by norm_num),
    ?_, et, ?_⟩
  · have : Build.Reads c.plan product False := by
      refine ⟨by simp [fw, Open, supplyOf, IsRoot, nodeAt, en, (Build.built_facts B).2.2.1.tests], by simp [fw], ?_, fun _ => ?_, by simp [product]⟩
      · simp [fw, Build.formRound, Build.readyOf, Build.formRing, Build.firstOf, Has, countAt, nodeAt, en, most]
      · simp [fw, fc, countAt, nodeAt, en, w4]
    simp [Build.Call.next, Build.keep, Build.bind_run, Build.map_run, Build.plan, Build.rule, Build.addNode, Build.takeWords, Build.addStep, r, fc,
      this, show product.star = none from rfl]
  · simp [Build.Call.next, Build.keep, Build.bind_run, Build.map_run, Build.plan, Build.rule, Build.addNode, Build.takeWords, Build.addStep,
      Build.snoc_val, es, pv]

end Refine.LargeEngine.Witness
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Refine.SeedEngine Witness

theorem keysCanHold_holds : KeysCanHold := fun w => by
  have : Fact Words64 := ⟨w⟩
  obtain ⟨t, p, L, V, P, p5, pw, p0⟩ := terms_met
  obtain ⟨k, c, R, S, kt, km, kg⟩ := pairs_met L V
  obtain ⟨k', c', R', S', kt', km', kg'⟩ := groups_met S kg
  refine ⟨t, p, L, V, P, p5, pw, ⟨plainExt, _, k, k', plain_laws, R, R', kg, ?_, ?_⟩, fun ρ => ?_, ?_, 9#usize, 256#u64, by simp, by simp, Reached.weighed_met V⟩
  · have := Proof.Pairs.groups_count S.count.2.2.1
    rw [Ring3.n, kt, L.1] at this kg'
    omega
  · have e : c.terms = t := S.names.1.trans kt
    have e' : c'.terms = t := S'.names.1.trans (kt'.trans kt)
    obtain ⟨a, A⟩ := part_met S.fit.1 (e ▸ P) (by omega) (by rw [p0, S.names.2.1, km])
    obtain ⟨a', A'⟩ := part_met S'.fit.1 (e' ▸ P) (by omega) (by rw [p0, S'.names.2.1, km', km])
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨c, a, S, e, A⟩, c', a', S', e', A'⟩
  · obtain ⟨d, hd⟩ := data_met ρ
    refine ⟨⟨ρ, 8#usize, 1#usize⟩, d, _, rfl, rfl, rfl, rfl, by simp [PartsOk], .cons hd .nil, ?_, fun h j s => ?_⟩
    · cases ρ <;> simp [Light, Vector.grid, Grid.zero, coords]
    · rw [underPads, Option.isSome_map]
      exact all_some (fun y => by split; rfl; cases ρ <;> first | rfl | exact absurd rfl h) _
  · obtain ⟨c, n, B, r, e, s, hs, hp⟩ := program_met V
    obtain ⟨Q, f⟩ : ∃ Q, Build.finish c = some Q := ⟨_, if_pos ⟨r, List.ne_nil_of_mem hs⟩⟩
    obtain ⟨F, E, es, -⟩ := ((Build.closes_holds w).2 c n B).2 Q f
    exact ⟨c, n, Q, B, r, f, F, E.1.trans e, s, es ▸ hs, hp⟩

end Refine.LargeEngine
