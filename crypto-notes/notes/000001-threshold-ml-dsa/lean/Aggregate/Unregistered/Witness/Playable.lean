import Aggregate.Built.Witness.Playable
import Aggregate.Outer.Proof.Verifier.Wit
import Aggregate.Unregistered.Proof.Parts
open Aggregate.Circuit.Unregistered Aggregate.Iop.CoreWit Aggregate.Iop.Fields Aggregate.Iop.Keccak

/-! # Controls for the aggregate for unregistered keys

At toy free parts, with zero matrices, a submission on a published key and its message is admitted under both saltings,
meets the relation, and asserts a pair whose digits give a valid signature. One more entry that no bitmap covers, a salt
that was not asked, or a false accumulated claim makes the same submission fail.
-/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Fips204 Digest.Family
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)
open Aggregate.Iop.Fields (K)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.CoreWit (first Room le_phys item5_congr)
open Common (Bytes)

/-- At zero matrices each statement that fits has a witness: true units in the banks, the statement in its region. -/
theorem zero_witness {p : Pin} {kd : Kind} (h : CoreWit.Room p kd) (hs : 2 ^ p.ly.sl ≤ p.ly.top) (gm : ℕ) (st : List K) :
    ∃ W, (p.sys gm (fun _ _ _ _ => 0) st).Witness W := by
  obtain ⟨r1, r2, -, -⟩ := h
  let W (u : ℕ) : K := if u < 64 * 2 ^ p.ly.lu * (p.ly.nb + p.ly.na) then Wit.tableOf β p.ly Wit.honest u
    else if h : ∃ i < 2 ^ p.ly.sl, p.ly.phys (first p.ly + i) = u then st.getD h.choose 0 else 0
  have up (u : ℕ) (hu : first p.ly ≤ u) : ¬ p.ly.phys u < 64 * 2 ^ p.ly.lu * (p.ly.nb + p.ly.na) :=
    not_lt.2 (le_phys _ (r1.trans hu))
  refine ⟨W, fun u hu => ?_, ⟨⟨fun x _ _ => ?_, fun xh _ => ?_⟩, fun x _ => ?_, fun i hi => ?_⟩,
    item5_congr (fun u hu => if_pos hu) (Wit.honest_item5 β p.ly)⟩
  · change p.ly.top ≤ u at hu
    refine (if_neg (up u (by unfold first at r2 ⊢; omega))).trans (dif_neg ?_)
    rintro ⟨i, hi, e⟩
    have : first p.ly + i = u := Front.phys_injective p.ly e
    unfold first at this r2
    omega
  iterate 3 simp [Sys.MW, Pin.sys]
  · have h : ∃ j < 2 ^ p.ly.sl, p.ly.phys (first p.ly + j) = p.ly.phys (first p.ly + i) := ⟨i, hi, rfl⟩
    refine (if_neg (up _ (Nat.le_add_right _ _))).trans ((dif_pos h).trans ?_)
    exact congrArg (st.getD · 0) (Nat.add_left_cancel (Front.phys_injective p.ly h.choose_spec.2))

theorem rooms : ∀ b : Cls, ∀ kd ∈ Mod.Compiled.kindOf More.pinned b, CoreWit.Room (pinOf More.pinned b) kd ∧
    2 ^ (pinOf More.pinned b).ly.sl ≤ (pinOf More.pinned b).ly.top := by decide +kernel

theorem some_pair : ∃ x : (Streams.pairs 1008).X, ((Streams.pairs 1008).read x).isSome := by
  have gen (n : ℕ) : ((List.ofFn fun _ : Fin n => (0 : Fin (2 ^ 48)).val % 2 ^ 46).filter (· < Digest.P)).length = n := by
    rw [List.ofFn_const, List.filter_replicate_of_pos (by decide), List.length_replicate]
  have some (n m : ℕ) (h : m ≤ n) : (valuesOf m fun _ : Fin n => 0).isSome := by
    rw [valuesOf, if_neg (by rw [keptIn, gen]; omega), Option.isSome_some]
  refine ⟨fun _ => 0, ?_⟩
  simp only [Streams.pairs, Option.isSome_map]
  exact some 8600 8192 (by norm_num)

/-- Toy free parts: all zero. -/
def toy : Fixed := ⟨fun _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

/-- A submission of system 109 on the entries `l`, with one bitmap that sets the first `m` places, and the bytes `ws`. -/
def sub (l : List (Bytes × Bytes)) (m : ℕ) (ws : Bytes) : Sub := ⟨l, fun _ => 0, 0, 109 :: .ofNat _ (2 ^ m - 1) :: ws⟩

/-- The calls of the salt hash that name its salts. -/
def asked (o : Sub) : List ((Bool × Words Nw) × (Fin 8 → Word)) := [(nameOf (o.list 0), 0), (o.idName, 0)]

/-- A submission is admitted and meets the relation under the salting S, and it asserts the pair (pk, M). -/
def Plays (b : Bound) (S : Salting) (pk M : Bytes) : Prop :=
  ∃ F T calls s₀ o w, (form F b S).admitted T calls o ∧ (form F b S).proof.rel ((form F b S).stmt T s₀ o) w ∧
    (pk, M) ∈ (form F b S).asserts o

/-- **A submission is admitted and meets the relation** under both saltings, and it asserts a pair whose digits, in
range, give a valid signature. -/
def Playable : Prop := ∃ pk M X, InRange (ring 1008) X ∧ ∀ b,
  (∀ F S, Valid (mldsa65 real b) pk M ((form F b S).unpack pk M X)) ∧ Plays b onRequest pk M ∧ Plays b shown pk M

theorem acc_value (o : Sub) (l : Fin 4) :
    o.acc.getD (4 * vars o.cls + l) 0 = o.words.getD (4 * proofs o.cls + (4 * (free o.cls + 23) + l)) 0 := by
  obtain ⟨A, hA⟩ : ∃ A, o.acc = A ++ (List.range 4).map fun l => o.words.getD (4 * proofs o.cls + (4 * (free o.cls + 23) + l)) 0 :=
    ⟨_, rfl⟩
  have h := acc_length (o := o)
  rw [hA, List.length_append, List.length_map, List.length_range] at h
  rw [hA, List.getD_append_right _ _ _ _ (by omega), show 4 * vars o.cls + l.val - A.length = l.val by omega,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

theorem one_bit (i : ℕ) : (Fin.ofNat 256 (2 ^ 1 - 1)).val.testBit (i % 8) = decide (i % 8 = 0) := by
  have : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases i % 8 <;> decide

theorem sub_bit (e : Bytes × Bytes) (i : ℕ) : (sub [e] 1 []).bit 0 i = decide (i = 0) := by
  simp only [Sub.bit, sub, List.length_singleton, zero_mul, Nat.zero_add, Nat.add_zero]
  by_cases h : i < 8
  · rw [Nat.div_eq_of_lt h]
    show (Fin.ofNat 256 (2 ^ 1 - 1)).val.testBit (i % 8) = _
    rw [one_bit, Nat.mod_eq_of_lt h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp only [Fin.isValue, Fin.val_zero, Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm

theorem sub_facts (e : Bytes × Bytes) : let o := sub [e] 1 []
    o.cls = 109 ∧ proofs o.cls = 1 ∧ slots o.cls = 6 ∧ o.list 0 = [e] ∧ o.words = [] ∧ o.entries = [e] ∧
      placesOf o.entries.length (o.bit 0) = [0] := by
  intro o
  have hp : placesOf o.entries.length (o.bit 0) = [0] := by
    have e1 : (sub [e] 1 []).bit 0 = fun i => decide (i = 0) := funext (sub_bit e)
    have e2 : (sub [e] 1 []).entries.length = 1 := rfl
    simp only [placesOf, o, e1, e2]
    decide
  refine ⟨rfl, rfl, rfl, ?_, by
    show wordsOf (List.drop (1 + 1 * ((1 + 7) / 8)) [109, _]) = []
    simp [wordsOf, MessageClaim.chunks8], rfl, hp⟩
  rw [Sub.list, hp]
  simp [Sub.sorted, o, sub, List.mergeSort_singleton]

theorem sub_passes (e : Bytes × Bytes) (he : e.1.length = 1952) : (sub [e] 1 []).Passes toy := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hp⟩ := sub_facts e
  refine ⟨by simp [sub], by simp [sub], fun x hx => by simp [sub] at hx; rw [hx]; exact he, by rw [h1]; decide, ?_, ?_⟩
  · rw [h2, h3]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain rfl : c = 0 := by omega
      rw [hp]; decide
    · simp only [List.range_one, List.any_cons, List.any_nil, Bool.or_false]
      rw [hp, h6]; rfl
  · intro kd hkd el
    have z : ((More.Claim.sys toy.Ms ⟨(sub [e] 1 []).id, (sub [e] 1 []).cls, []⟩ kd).tab fun k =>
        el (vars (sub [e] 1 []).cls - 1 - k)) = 0 := by
      simp [More.Claim.sys, Sys.tab, Pin.sys, toy]
    refine z.trans ?_
    have v : ∀ l : Fin 4, (sub [e] 1 []).acc.getD (4 * vars (sub [e] 1 []).cls + l) 0 = 0 := fun l => by
      rw [acc_value, h5]; rfl
    show 0 = e4 fun l => _
    simp only [v]
    exact (show e4 0 = 0 by simp [e4_apply, of4, Fields.word]).symm

theorem plays (b : Bound) (S : Salting) (s₀ : S.Value) (e : Bytes × Bytes) (he : e.1.length = 1952)
    (hs : (sub [e] 1 []).Salted (S.fits s₀)) (calls : List (S.List' × S.Value))
    (ha : (sub [e] 1 []).Salted (S.asked calls)) : Plays b S e.1 e.2 := by
  obtain ⟨x, hx⟩ := some_pair
  obtain ⟨h1, -⟩ := sub_facts e
  have hk : (Mod.Compiled.kindOf More.pinned (109 : Cls)).isSome := by decide
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨r, rs⟩ := rooms 109 kd hkd
  let o := sub [e] 1 []
  obtain ⟨W, hW⟩ := zero_witness r rs kd.gm ((o.claim toy fun _ => x).stmt.map fun w => Fields.word w.val)
  refine ⟨toy, fun _ => x, calls, s₀, o, W, ⟨fun _ => hx, ha, sub_passes e he⟩, ?_, List.mem_singleton.2 rfl⟩
  have st : (form toy b S).stmt (fun _ => x) s₀ o = o.claim toy fun _ => x := if_pos hs
  rw [st]
  refine ⟨kd, by rw [show (o.claim toy fun _ => x).cls = 109 from h1]; exact hkd, ?_⟩
  have c : (o.claim toy fun _ => x).cls = 109 := h1
  unfold More.Claim.sys
  rw [c]
  exact hW

theorem playable : Playable := by
  obtain ⟨pk, M, sig, hv⟩ := Built.some_signature
  obtain ⟨X, -, hX, hu⟩ := Digest.Main.packing real .least pk M sig hv
  have parts : pk.length = 1952 ∧ ∃ A, expandA ml65 real .least (pkDecode ml65 pk).1 = some A := by
    simp only [verifyInternal, verifyMu, bind, pure] at hv
    split_ifs at hv with hl
    · cases hv
    refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), ?_⟩
    split at hv
    · exact (Option.bind_eq_some_iff.1 hv).imp fun A a => a.1
    · cases hv
  obtain ⟨len, A, hA⟩ := parts
  have ends : ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := ⟨_, by rw [hA]; rfl⟩
  have same : expandA ml65 real (reach real pk) (pkDecode ml65 pk).1 = some A := by
    rw [reach, dif_pos ends]
    obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 ends.choose_spec
    rw [hA', (expandA_keeps _).unique hA' hA]
  obtain ⟨i1, i2⟩ := (Digest.Main.ringInterleaving 1008).1 X hX
  refine ⟨pk, M, interleave (limit := 1008) X, i1, fun b => ⟨fun F S => ⟨.least, ?_⟩, ?_, ?_⟩⟩
  · have : signatureOf real pk M X = sig := by
      rw [← hu, signatureOf]
      simp only [Digest.unpack, same, hA]
    show verifyInternal ml65 real .least pk M (signatureOf real pk M (spread (interleave X))) = _
    rw [i2, this]; exact hv
  · refine plays b onRequest (fun _ => 0) (pk, M) len ⟨fun _ _ => trivial, trivial⟩ (asked (sub [(pk, M)] 1 [])) ⟨fun c hc => ?_, ?_⟩
    · obtain rfl : c = 0 := by have := (sub_facts (pk, M)).2.1; omega
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact plays b shown (fun _ => 0) (pk, M) len ⟨fun _ _ => rfl, rfl⟩ [] ⟨fun _ _ => trivial, trivial⟩

theorem sub_words (e : Bytes × Bytes) (ws : Bytes) : (sub [e] 1 ws).words = wordsOf ws := by
  have h : proofs (sub [e] 1 ws).cls = 1 := rfl
  simp only [Sub.words, h]
  show wordsOf (List.drop (1 + 1 * ((1 + 7) / 8)) (109 :: _ :: ws)) = _
  rfl

/-- **Controls.** A second entry whose place no bitmap sets, salts that the record of calls lacks, or a false accumulated
claim each make the same submission fail. -/
theorem refused (b : Bound) (e e' : Bytes × Bytes) (T) :
    ¬ (sub [e, e'] 1 []).Passes toy ∧ ¬ (form toy b onRequest).admitted T [] (sub [e] 1 []) ∧
    ¬ (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).Passes toy := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hb : (sub [e, e'] 1 []).bit 0 = fun i => decide (i = 0) := funext fun i => by
      simp only [Sub.bit, sub, List.length_cons, List.length_singleton, zero_mul, Nat.zero_add, Nat.add_zero]
      by_cases h : i < 8
      · rw [Nat.div_eq_of_lt h]
        show (Fin.ofNat 256 (2 ^ 1 - 1)).val.testBit (i % 8) = _
        rw [one_bit, Nat.mod_eq_of_lt h]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        simp only [Fin.isValue, Fin.val_zero, Nat.zero_testBit]
        exact (decide_eq_false (by omega)).symm
    have := h.2.2.2.2.1.2
    have e1 : proofs (sub [e, e'] 1 []).cls = 1 := rfl
    rw [e1] at this
    simp only [List.range_one, List.any_cons, List.any_nil, Bool.or_false, hb] at this
    simp [sub, placesOf] at this
    exact absurd this (by decide)
  · exact List.not_mem_nil h.2.1.2
  · obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.1 (by decide : (Mod.Compiled.kindOf More.pinned (109 : Cls)).isSome)
    have := h.2.2.2.2.2 kd hkd
    have z : ∀ P, (More.Claim.sys toy.Ms ⟨0, 109, []⟩ kd).tab P = 0 := fun P => by
      simp [More.Claim.sys, Sys.tab, Pin.sys, toy]
    have v : ∀ l : Fin 4, (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).acc.getD (4 * vars 109 + l) 0 =
        if l = 0 then 1 else 0 := fun l => by
      rw [show (109 : Cls) = (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).cls from rfl, acc_value]
      rw [sub_words,
        show proofs (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).cls = 1 from rfl,
        show free (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).cls = 20 from rfl]
      fin_cases l <;> decide +kernel
    rw [show (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).cls = 109 from rfl] at this
    simp only [v] at this
    rw [show (sub [e] 1 (List.replicate (8 * 176) 0 ++ [1, 0, 0, 0, 0, 0, 0, 0])).id = 0 from rfl, z] at this
    have zero : e4 0 = 0 := by simp [e4_apply, of4, Fields.word]
    have := congrFun (e4.injective (this.symm.trans zero.symm)) 0
    exact absurd this (by decide)

end Aggregate.Unregistered
