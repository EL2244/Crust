import Refine.MoulinMajorityFull.Proof.PackedGivenGave
import Refine.MoulinMajorityFull.Proof.PackedGivenRoutes
open Rust Moulin
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull Finset
variable [X : Rust.Ext] {G : Setup} {t : _root_.MoulinMajority.Task G}

omit [X : Rust.Ext] in
@[step] theorem reply_read_spec (hw64 : System.Platform.numBits = 64) (ht : Packed.Ok t) {gv : packed.given.Gives} (hg : GivesIs gv t) (field1 : wire.Field)
    (pk : packed.routes.Packing) (hp : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing = ok pk)
    (read : alloc.vec.Vec field.Fp) (hR : ∀ w ∈ read.val, FpOk w) (own : Slice U8) (T : List Fp)
    (ho : bytes own.val = pack [(false, T.length)] (ofP fun i => T.getD i 0)) (hTl : T.length ≤ 2 ^ 23)
    (hn : (lensOf pk.reveals.val).sum ≤ 2 ^ 22) (hkn : t.slots * (lensOf pk.reveals.val).sum ≤ 2 ^ 23)
    (hmix : ∀ sh ∈ pk.reveals.val, sh.kind = .Mixed → (t.slots * sh.covers.val.length) % (Check.ceilDiv 256 t.slots * t.slots) = 0)
    (hcov : ∀ sh ∈ pk.reveals.val, ∀ c ∈ sh.covers.val, t.slots * c.val + t.slots ≤ T.length)
    (hrl : t.slots * (lensOf pk.reveals.val).sum ≤ read.val.length)
    (common : alloc.vec.Vec U8) (hcb : common.val.length ≤ 2 ^ 50) (priv : Slice (alloc.vec.Vec U8))
    (hpl : priv.val.length = #t.parties) (hpb : ∀ j (h : j < priv.val.length), (priv.val[j]).val.length ≤ 2 ^ 50) :
    packed.routes.reply_read field1 gv read own common priv ⦃ r =>
      let held := heldAll t.slots pk.reveals.val (read.val.map fpOf) T
      let S := sidesL t.slots pk.reveals.val held
      ((∃ sh ∈ pk.reveals.val, sh.kind = .Square) ∧ ¬ rootedL pk.reveals.val held →
        r.1 = .Err (End.Failed Test.SquareOrBit) ∧ r.2.1 = common ∧ r.2.2 = priv) ∧
      ((¬ ∃ sh ∈ pk.reveals.val, sh.kind = .Square) ∨ rootedL pk.reveals.val held → ∃ h, r.1 = .Ok h ∧
        h.val.map (fun v => bytes v.val) = held.map (fun x => pack [(false, x.length)] (ofP fun i => x.getD i 0)) ∧
        bytes r.2.1.val = bytes common.val ++ pack [(false, S.2.2.length)] (ofP fun i => S.2.2.getD i 0) ∧
        r.2.2.val.length = #t.parties ∧ ∀ j (h1 : j < r.2.2.val.length) (h2 : j < priv.val.length),
          bytes (r.2.2.val[j]).val = bytes (priv.val[j]).val ++ partBytes t j S.1 S.2.1) ⦄ := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold packed.routes.reply_read
  have big : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw64]
  have hol : own.val.length = Form.size [(false, T.length)] := by
    have := congrArg List.length ho; rwa [bytes_length, pack_length_size] at this
  have hfs : Form.size [(false, T.length)] ≤ 2 ^ 26 := by rw [Bits.size_one]; simp [width]; omega
  step with Bits.read_p own hol (by omega) as ⟨told, htold⟩
  rw [ho, Bits.holdsP_pack] at htold
  obtain ⟨gT, eT⟩ := holdsP_vals htold
  have hTl' : told.val.length = T.length := by have := congrArg List.length eT; simpa using this
  rw [hp, bind_tc_ok]
  have hd : (alloc.vec.Vec.deref told).val.map fpOf = T := by rw [Code.deref_val]; exact eT
  step with gave_spec ht hg (alloc.vec.Vec.deref pk.reveals) (alloc.vec.Vec.deref told) read
    (by simpa [Code.deref_val] using gT) hR (by simpa [Code.deref_val] using hn) (by simpa [Code.deref_val] using hkn)
    (by simpa [Code.deref_val] using hmix) (by simpa [Code.deref_val, hTl'] using hcov) (by simpa [Code.deref_val] using hrl)
    as ⟨r, hr1, hr2⟩
  simp only [Code.deref_val, eT] at hr1 hr2
  by_cases hc : (∃ sh ∈ pk.reveals.val, sh.kind = .Square) ∧ ¬ rootedL pk.reveals.val (heldAll t.slots pk.reveals.val (read.val.map fpOf) T)
  · have e := hr1 hc.1.choose hc.1.choose_spec.1 hc.1.choose_spec.2 hc.2
    subst e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun h => ?_⟩
    rcases h with h | h
    · exact absurd hc.1 h
    · exact absurd h hc.2
  · have hc' : (¬ ∃ sh ∈ pk.reveals.val, sh.kind = .Square) ∨ rootedL pk.reveals.val (heldAll t.slots pk.reveals.val (read.val.map fpOf) T) := by
      by_cases h1 : ∃ sh ∈ pk.reveals.val, sh.kind = .Square
      · exact Or.inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      · exact Or.inl h1
    obtain ⟨c, p, h, hr, hh, hcv, hpl', hpj⟩ := hr2 hc'
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    set S := sidesL t.slots pk.reveals.val (heldAll t.slots pk.reveals.val (read.val.map fpOf) T) with hS
    have hS3 : S.1.length ≤ 2 ^ 24 ∧ S.2.1.length ≤ 2 ^ 24 ∧ S.2.2.length ≤ 2 ^ 24 := by
      have := sidesL_len t.slots pk.reveals.val (heldAll t.slots pk.reveals.val (read.val.map fpOf) T) (by simp [heldAll])
        pk.reveals.val.length le_rfl
      rw [List.take_of_length_le le_rfl, List.take_of_length_le (by simp [heldAll])] at this
      have hsumx : ((heldAll t.slots pk.reveals.val (read.val.map fpOf) T).map List.length).sum = t.slots * (lensOf pk.reveals.val).sum := by
        have e : (heldAll t.slots pk.reveals.val (read.val.map fpOf) T).map List.length = (lensOf pk.reveals.val).map (t.slots * ·) := by
          apply List.ext_getElem (by simp [lensOf, heldAll])
          intro i h1 h2
          have hi : i < pk.reveals.val.length := by simpa [heldAll] using h1
          simp [heldAll, List.getElem?_eq_getElem hi, heldOf_length, lensOf]
        rw [e, List.sum_map_mul_left, List.map_id']
      rw [hsumx] at this; rw [hS]; omega
    have hS22 := hS3.2.2
    have hsizeV : ∀ V : List Fp, V.length ≤ 2 ^ 24 →
        (pack [(false, V.length)] (ofP fun i => V.getD i 0)).length ≤ 2 ^ 28 := by
      intro V hV; rw [pack_length_size, Bits.size_one]; simp [width]; omega
    have hcl : c.val.length ≤ 2 ^ 28 := by
      have := congrArg List.length hcv; rw [bytes_length] at this; rw [this]; exact hsizeV _ hS22
    step with Code.extend_spec common (alloc.vec.Vec.deref c) (by rw [Code.deref_val]; omega) as ⟨c2, hc2⟩
    have hpl2 : p.val.length = priv.val.length := by rw [hpl', hpl]
    have hpjl : ∀ j (h : j < p.val.length), (p.val[j]).val.length ≤ 2 ^ 29 := by
      intro j h
      have e := congrArg List.length (hpj j h); rw [bytes_length] at e; rw [e]
      simp only [List.length_append]
      have w1 := pointsL_length_le (tableL (sPts t) (slotsOf t) t.f) #t.parties t.slots t.f j 0 S.1
      have w2 : (givenWide t j S.1).length ≤ 2 ^ 24 := le_trans w1 (le_trans (Nat.div_le_self _ _) hS3.1)
      have w3 : (givenKept t j S.2.1).length ≤ 2 ^ 24 := by
        unfold givenKept; split
        · exact le_trans (pointsL_length_le _ _ _ _ _ _ _) (le_trans (Nat.div_le_self _ _) hS3.2.1)
        · simp
      have := hsizeV _ w2; have := hsizeV _ w3; omega
    step with reply_read_loop_spec p priv (by omega) (by
        intro q h1 h2; have := hpb q h2; have := hpjl q h1; omega) as ⟨pr2, epr2⟩
    have hpr2l : pr2.val.length = priv.val.length := by have := congrArg List.length epr2; simpa [appendL] using this
    refine ⟨fun x hx hkx hnr => ?_, fun _ => ⟨h, rfl, hh, ?_, ?_, ?_⟩⟩
    · rcases hc' with h' | h'
      · exact absurd ⟨x, hx, hkx⟩ h'
      · exact absurd h' hnr
    · rw [hc2, bytes_append, Code.deref_val, hcv]
    · rw [hpr2l, hpl]
    · intro j h1 h2
      have := congrArg (fun l => l.getD j []) epr2
      simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1,
        List.getElem?_range (show j < (priv.val.map (·.val)).length by simpa using h2), Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem h2] at this
      rw [this, bytes_append, if_pos ⟨by omega, by simpa using (show j < p.val.length by omega)⟩]
      congr 1
      simp only [List.getElem?_eq_getElem (show j < p.val.length by omega), Option.map_some, Option.getD_some]
      exact hpj j (by omega)
end Refine.MoulinMajorityFull.Packed
