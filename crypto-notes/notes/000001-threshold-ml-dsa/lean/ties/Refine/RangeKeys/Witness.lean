import Refine.RangeKeys.Proof.Lives
/-! # The premises can be met -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code
open Refine.Nilas.Code (value)

/-- Functions with the lengths of the standards are answered by calls that return. -/
def CallsExist : Prop := ∀ O, Lengths O → ∃ X, Runs X O
/-- On a 64-bit machine some setting with f corrupt parties of four is in order, and the code makes its group from drawn keys. -/
def SettingMet : Prop := Wide → ∃ Y : Setting, Y.Ok ∧ Y.n = 4 ∧ Y.C.card = 1 ∧ 0 < Y.U ∧ Y.G.Λ ≤ 2 ^ 13 ∧ ∀ a, ∃ k grp,
  (∀ i, k i ∈ Y.keygen.support) ∧ Under (Y.X (based Y a)) (based Y a) grp (groupOf a k) ∧
    value (@shape.Group.new (Y.X (based Y a)) Y.domain ((value (vec (Refine.Nilas.encodeList Y.no (groupOf a k).L))).getD
      (alloc.vec.Vec.new U8)).deref) = some (.Ok grp)
/-- Each call replies, from the state that the call before it leaves, and r is the last reply. -/
inductive Chain (O : Oracles) (g : Group) : Bridge.Local → List Bridge.Call → Bytes → Prop
  | last {x c y r} : Bridge.step O g x c = (y, some (.ok r)) → Chain O g x [c] r
  | next {x c y r cs r'} : Bridge.step O g x c = (y, some (.ok r)) → Chain O g y cs r' → Chain O g x (c :: cs) r'
/-- A party can pass all nine rounds and the three of signing, up to a share of a response. -/
def Lives : Prop := ∃ (O : Oracles) (g : Group) (cs : List Bridge.Call) (req r : Bytes), Lengths O ∧ g.Ok ∧ cs.length = 11 ∧
  Chain O g .idle (cs ++ [.answer req]) r ∧ r ≠ []

theorem callsExist : CallsExist := fun O L => ⟨_, Witness.calls_run O L⟩
theorem settingMet : SettingMet := fun h => by
  have ok := Witness.four_ok h
  refine ⟨Witness.four, ok, rfl, rfl, Nat.one_pos, by decide, fun a => ?_⟩
  let k : Fin 4 → Bytes × Unit := fun i => (Witness.keyOfParty i, ())
  have hk : ∀ i, k i ∈ Witness.four.keygen.support := fun i =>
    (PMF.mem_support_map_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, rfl⟩
  have runs := ok.runs _ ((plain_based (a := a)).lengths ok)
  obtain ⟨r, hr, is⟩ := group_made ok a k hk
  have li : Witness.four.listed a (fun i => (k i).1) = Witness.keyOfParty := funext fun i => by
    unfold Setting.listed; split
    · rename_i c; rw [Finset.mem_singleton.1 c]; rfl
    · rfl
  obtain ⟨wf, lo⟩ := Witness.listOf_encode (set := 65) (.inl rfl) rfl (t := 2) (n := 4) (last := 0) (by omega) (by norm_num)
    Witness.keyOfParty fun _ => List.length_replicate
  have eL : Refine.Nilas.encodeList Witness.four.no (groupOf (Y := Witness.four) a k).L =
      Refine.Nilas.encodeList 65 ⟨2, 4, 0, List.ofFn Witness.keyOfParty⟩ := by rw [← li]; rfl
  obtain ⟨v, hv, e⟩ := spec_imp_exists (vec_spec (Refine.Nilas.encodeList Witness.four.no (groupOf (Y := Witness.four) a k).L) (by
    have w : 2 ^ 62 ≤ Usize.max := h
    have fl := Bridge.flatten_length Witness.keyOfParty (m := 1952) fun _ => List.length_replicate
    rw [eL, Refine.Nilas.encodeList]
    simp only [nilas_le, List.length_append, le_length, fl]; omega))
  obtain ⟨r', hr', hs⟩ := spec_imp_exists ((groups (based Witness.four a)).1 (X := Witness.four.X (based Witness.four a))
    Witness.four.domain v.deref h runs)
  rw [Refine.Nilas.Code.value_ok hv, Option.getD_some, Refine.Nilas.Code.value_ok hr'] at hr
  cases hr
  have nd : (List.ofFn Witness.keyOfParty).Nodup := List.nodup_ofFn.2 fun i j e => by
    have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  simp only [deref_val, e, eL, lo, wf, nd, not_true_eq_false, if_false] at hs
  obtain ⟨grp, rfl, -⟩ := (if_neg (by norm_num)).mp hs
  exact ⟨k, grp, hk, ⟨h, runs, is grp rfl⟩, by rw [Refine.Nilas.Code.value_ok hv, Option.getD_some, Refine.Nilas.Code.value_ok hr']⟩
open Witness Bridge in
theorem runsThrough : Lives := by
  obtain ⟨x2, _, e2, h2⟩ := join_ok
  obtain ⟨x3, _, e3, h3⟩ := deal_ok h2
  obtain ⟨q4, x4, _, e4, s4, h4⟩ := check_ok h3
  obtain ⟨x5, _, e5, a5, b5, c5⟩ := echoDeal_ok s4 h4
  have s5 : Heard' x5.session := a5 ▸ s4
  obtain ⟨_, e6⟩ := spares_ok s5
  obtain ⟨x7, _, e7, a7, b7⟩ := echoPlan_ok s5 c5
  obtain ⟨x8, _, e8, a8, b8, c8, d8⟩ := openKey_ok (x := x7) (a7 ▸ s5) (a7 ▸ b5 ▸ h4) b7
  have s8 : Heard' x8.session := a8 ▸ a7 ▸ s5
  obtain ⟨x9, _, e9, a9, b9, c9⟩ := vouch_ok s8 b8 c8
  have s9 : Heard' x9.session := a9 ▸ s8
  obtain ⟨y1, _, f1, a1, b1, _, c1⟩ := request_ok s9 (b9 ▸ d8)
  have t1 : Heard' y1.session := a1 ▸ s9
  obtain ⟨y2, _, f2, a2, b2, _, c2⟩ := open_ok t1 c1
  obtain ⟨y3, r, f3, ne⟩ := answer_ok (x := y2) (a2 ▸ t1) (b2.trans (b1.trans c9)) c2
  have st : ∀ {p : Step Bytes} {x y r}, p x = (.ok r, y) → stays p x = (.signer y, some (.ok r)) := fun e => by rw [stays, e]
  have nx : ∀ {α : Type} (f : α → Local) {r : Except range_keys.Abort (α × Bytes)} {y u}, r = .ok (y, u) →
      next f r = (f y, some (.ok u)) := fun f _ _ _ e => by rw [e]; rfl
  refine ⟨quiet, grp, [.hello 1 [] [], .join self' one ⟨0, 0, []⟩ (zeros 256) [] [] [], .deal ([0, 1, 1, 0] ++ zeros 12902) [] [] [],
    .check q4, .echoDeal (zeros 32 ++ [2, 3]), .spares (zeros 128), .echoPlan planBytes, .openKey (zeros 128),
    .vouch self' (zeros 102) [], .request (zeros 1732) 0 [] [], .open (zeros 4 ++ zeros 128)], zeros 4 ++ (1 :: zeros 102), r,
    quiet_lengths, grp_ok, rfl, ?_, ne⟩
  simp only [List.cons_append, List.nil_append]
  refine .next (by rw [step]; exact nx _ hello_ok) (.next (by rw [step]; exact nx _ e2) (.next (by rw [step]; exact nx _ e3) ?_))
  refine .next (by rw [step]; exact nx _ e4) (.next (by rw [step]; exact nx _ e5) (.next (by rw [step]; exact nx _ e6) ?_))
  refine .next (by rw [step]; exact nx _ e7) (.next (by rw [step]; exact nx _ e8) (.next (by rw [step]; exact nx _ e9) ?_))
  exact .next (by rw [step]; exact st f1) (.next (by rw [step]; exact st f2) (.last (by rw [step]; exact st f3)))

end Refine.RangeKeys
