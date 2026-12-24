import Refine.Pingo.Proof.Bound.Frame
import Refine.Pingo.Proof.Bound.Draws
/-! # The root of a block -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
open Refine.Pingo.Signer (sizes kappaWidths)
open ControlFlow
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem early_known_is (nm : Slice U8) (h : nm.length ≤ 95) :
    session.bound.early_known key nm false ⦃ KnownIs K "pingo/early" (bytes nm.val) (sizes.take 258) 0 ⦄ := by
  unfold session.bound.early_known names.bound.sizes
  simp only [Bool.false_eq_true, if_false, bind_assoc, lift, bind_tc_ok]
  step with sizes_eq as ⟨a, ha⟩
  have := LEAF_val
  step as ⟨v, hv⟩
  step as ⟨s, h1, h2⟩
  have e : nats s.val = sizes.take 258 := by rw [h1, ← ha, this, show v.val = a.val from hv.trans (to_slice_val _)]; simp [nats, List.slice, List.map_take]
  have := known_is c (l := "pingo/early") (t := session.EARLY) (by unfold session.EARLY; exact named' _ (by simp)) nm s 0#usize h
    (fun k hk => sizes_small _ (List.mem_of_mem_take (by rw [← e]; exact List.mem_map_of_mem hk))) (by scalar_tac) (by simp)
  rwa [e] at this

/-- The step of Roots on block b. -/
def rootOf (K : Signer Γ) (O : Outside) (pid : Bytes) (b : ℕ) : P (Bytes × Held) := if Γ.Active b K.j then do
    let nm := input pid [b, K.party K.j]
    let leaves := (← ends (K.fixes O pid b [])).mapIdx fun k x => fix 64 (leafName nm k x.2
      ((order (Sum.elim (fun e => Signer.leafOf x.1 e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258))
    pure (List.ofFn (K.root nm leaves), Held.rooted leaves)
  else pure ([], .idle)

theorem root_runs {p : session.bound.Pool} (hk : p.plain.key.val = key) (hl : IsLayout K p.plain.layout) (hlate : p.late = false)
    (pid : Digest) (b : Usize) (out : alloc.vec.Vec U8)
    (ho : out.length < 2 ^ 60) (m : Bytes) :
    Runs (session.bound.Pool.root p pid b out) (rootOf K O (bytes pid.val) b.val m).run fun r y => ∃ v, y = .ok (v, m) ∧
      bytes r.2.val = bytes out.val ++ v.1 ∧ v.1.length ≤ 64 ∧ ∀ tr, HeldIs K O (bytes pid.val) tr b.val r.1 v.2 := by
  have mx := c.words.max
  have tn := c.turns
  have sz := c.size
  unfold session.bound.Pool.root rootOf
  simp only [arc_deref, bind_tc_ok, hk, hlate]
  refine Runs.step (spec_mono (c.set_spec K.j key.place c.isKey.set.2) fun party hp => ?_)
  refine Runs.step (spec_mono c.turns_spec fun n hn => ?_)
  refine Runs.step ?_; step as ⟨i, hi⟩
  refine Runs.step (spec_mono (c.own_slot b.val i (hn ▸ hi)) fun sl hs => ?_)
  have act := c.slot_some b.val
  rcases ha : K.slot b.val with _ | a <;> rw [ha] at hs act <;> rcases sl with _ | sl <;> first | cases hs | skip
  · have na : ¬ Γ.Active b.val K.j := fun h => by simpa using act.2 h
    rw [if_neg na, if_pos (by rfl)]
    exact Runs.ok ⟨_, rfl, by simp, by simp, fun _ => na⟩
  have ya : Γ.Active b.val K.j := act.1 rfl
  rw [if_pos ya, if_neg (by simp)]
  simp only [lift, bind_tc_ok, run_bind, run_ends]
  refine Runs.step (spec_mono (input_spec c.words pid _ (by simp)) fun u hu => ?_)
  have eu : bytes u.val = input (bytes pid.val) [b.val, K.party K.j] := by rw [hu, ← hp]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  refine Runs.step (spec_mono (early_known_is c _ (by simp [lu])) fun mask hm => ?_)
  rw [deref_val, eu] at hm
  have fx := fix_runs c pid b p.plain.layout.attempts hl.2
  rcases hy : K.fixes O (bytes pid.val) b.val [] with _ | y <;> rw [hy] at fx
  · rw [show session.bound.fix key pid b p.plain.layout.attempts false = div from fx]; show _ = _; simp
  refine Runs.step (spec_mono fx ?_)
  rintro ⟨fixed, radii, salts⟩ ⟨f1, f2, f3, f4⟩
  dsimp only at f1 f2
  simp only [uncurry_apply_pair, Option.map_some, Option.bind_eq_bind, Option.bind_some, run_pure]
  set L := y.mapIdx fun k x => fix 64 (leafName (input (bytes pid.val) [b.val, K.party K.j]) k x.2 ((order (Sum.elim (fun e =>
    Signer.leafOf x.1 e - e.centre + value (without K.j (K.leafPieces (bytes pid.val) b.val K.j e))) 0)).take 258)) with hL
  have lL : L.length = K.size := by rw [hL, List.length_mapIdx, f3]
  have lf : fixed.val.length = K.size := by rw [f1, List.length_map, f3]
  have ls : salts.val.val.length = K.size := by simpa [f3] using congrArg List.length f2
  have at' := hl.2
  refine Runs.some (spec_bind (Pₘ := fun r : alloc.vec.Vec Digest => r.val.map dig = L) ?_ fun lv hv => ?_)
  · unfold session.bound.Pool.root_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.map dig = L.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' v hk' e hv
      have kl : k.val < K.size := by omega
      have vl : v.val.length = k.val := by simpa [lL, kl.le] using congrArg List.length hv
      simp only [session.bound.Pool.root_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair,
        Bool.false_eq_true, if_false, bind_assoc]
      step as ⟨f, h2⟩
      have e2 : f = (y[k.val]'(by omega)).1 := by
        have := List.getElem_of_eq f1 (i := k.val) (by omega)
        simpa [h2] using this
      step with masked_leaf_spec c f (e2 ▸ f4 _ (List.getElem_mem _)) _ _ mask hm as ⟨z, hz⟩
      step as ⟨salt, h1⟩
      have e1 : bytes salt.val = (y[k.val]'(by omega)).2 := by
        have := List.getElem_of_eq f2 (i := k.val) (by simpa [ls] using kl)
        simpa [h1] using this
      have zl : z.val.val.length = 258 := by simpa [order_length] using congrArg List.length hz
      step with leaf_spec c.laws c.words (alloc.vec.Vec.deref u) k salt (alloc.vec.Vec.deref z.val) (by simp [Short, lu]) (by simp [zl]) as ⟨g, hg⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hv, hv1, List.map_append, List.map_singleton]
      simp only [hL, List.getElem_mapIdx]
      rw [dig, Rust.fixed, hg, deref_val, deref_val, eu, hz, e1, e2]
    · intro it it' v e hv
      simp only [session.bound.Pool.root_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hv⟩
  have ll : lv.val.length = K.size := by simpa [lL] using congrArg List.length hv
  step
  step with build_spec c.laws c.words (alloc.vec.Vec.deref u) (by simp [Short, lu]) (alloc.vec.Vec.deref lv) (by simp [ll]; omega) as ⟨nodes, hn'⟩
  rw [deref_val, deref_val, eu, hv] at hn'
  have n2 : 1 < nodes.val.length := by have := hn'.1; have := Nat.two_pow_pos (Nat.clog 2 L.length); omega
  step as ⟨r, hr⟩
  step as ⟨o, ho'⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, spec_ok]
  have top : K.root (input (bytes pid.val) [b.val, K.party K.j]) L = dig r := by
    have := hn'.2 _ le_rfl 1 (by simp) (by simp)
    rw [lL, getElem!_pos nodes.val 1 n2, ← hr] at this
    exact sure_of (by rw [Signer.depth, this]; rfl)
  refine ⟨_, rfl, ?_, by simp, fun _ => ⟨ya, hm, lL, hn', nofun⟩⟩
  rw [ho', bytes_append, top, dig, ofFn_fixed _ _ (by simp), to_slice_val]

end Bound
end Refine.Pingo
