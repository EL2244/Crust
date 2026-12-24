import Digest.Ring
import Refine.Aggregate.Proof.Check.ModCover
import Refine.Aggregate.Proof.Check.ModMathParse
import Refine.Aggregate.Proof.Check.ModProved
import Refine.Aggregate.Proof.Check.ModSystems
import Refine.Aggregate.Proof.Check.Past
import Refine.Aggregate.Proof.Messages.Digest
import Refine.Aggregate.Proof.Messages.MathDig
import Refine.Aggregate.Statement.Calls
open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate.Messages aggregate_verify aggregate_verify.forms.two_layer aggregate_verify.systems

namespace Refine.Aggregate.Check.Mod
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Refine.Aggregate.Check Refine.Aggregate.Math.Check
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (saltOf)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open aggregate_verify.forms.two_layer (Asked)

section
open Refine.Aggregate.Math.Keccak Aggregate.Iop.Fidelity Refine.Aggregate.Math.Sponge

theorem unitDig_eq (s : List (Fin (2 ^ 64))) (code : List W) (i : Fin 7) :
    messageDigest s code i = ((digestM (s.map BitVec.ofFin) code).getD i 0).toFin := by
  have e := hashT_eq (s.map BitVec.ofFin) code (Shown.wide fun j => Fields.word (s.getD j 0).val) (fun l hl => by
    rw [Shown.wide, dif_pos hl, show (0 : Lane) = BitVec.ofFin 0 from rfl, List.getD_map]; rfl) i i.isLt
  have g : (Built.hashed limbs (fun j => Fields.word (s.getD j 0).val) 1 PinsTie.doms.msgList
      (code.map fun w => Fields.word w.toNat)).getD i 0 = kw ((digestM (s.map BitVec.ofFin) code).getD i 0) := by
    rw [← e, Built.hashed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    rfl
  show KeyLists.wd (Ran.num _) = _
  rw [g, kw, Shown.num_word (BitVec.isLt _)]
  exact Fin.ext (Nat.mod_eq_of_lt (BitVec.isLt _))

theorem ofFn_unitDig_words (s : List (Fin (2 ^ 64))) (code : List W) :
    List.ofFn (messageDigest s code) = (digestM (s.map BitVec.ofFin) code).map BitVec.toFin := by
  refine List.ext_getElem (by simp [digestM_length]) fun i a b => ?_
  rw [List.getElem_ofFn, unitDig_eq s code, List.getElem_map, List.getD_eq_getElem]

theorem ofFn_unitDig (salt : List Lane) (code : List W) :
    List.ofFn (messageDigest (salt.map BitVec.toFin) code) = (digestM salt code).map BitVec.toFin := by
  rw [ofFn_unitDig_words, List.map_map]
  exact congrArg (fun s => (digestM s code).map BitVec.toFin) (List.map_id' salt)

end

variable {c : header.Header} {com : Words Nw} {F : Mod.Scheme.Fixed Nw} {ready : Cls → Prop} {g : Cell Srt → Val}

theorem parse_iff (o : Mod.Scheme.Given Nw) (ho : Mod.Opens o.com) : ((Mod.parse F (g (.keys o.com)) o).on g).isSome ↔
    Shaped o ∧ AccOk F o ∧ ∃ kd, kindOf own (clsOf o) = some kd ∧
      ((coreOf F o kd (List.ofFn (cv (g (.keys o.com))))).on g).isSome := by
  rw [parse_on]
  split
  · rename_i h
    simp only [h.2.1, h.2.2, true_and]
    cases hk : kindOf own (clsOf o) with
    | none => exact iff_of_false (fun x => by cases x) fun ⟨_, x, _⟩ => by cases x
    | some kd =>
      simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
      cases hc : (coreOf F o kd (List.ofFn (cv (g (.keys o.com))))).on g with
      | none => exact Iff.rfl
      | some t =>
        obtain ⟨ch, e⟩ := Option.isSome_iff_exists.1 (outerCheck_past hc)
        simp only [Option.bind_some, e]
        exact Iff.rfl
  · rename_i h
    exact iff_of_false (fun x => by cases x) fun a => h ⟨⟨rfl, ho⟩, a.1, a.2.1⟩

theorem results_eq (o : Mod.Scheme.Given Nw) (h : Serves (clsOf o) (listSize o.com)) :
    results o = resultsAt o.com (innerCount (clsOf o)) (entriesOf o) o.call := by
  unfold results resultsAt
  rw [← h.2.1]
  obtain ⟨com, call, bs⟩ := o
  cases call <;> rfl

theorem valid_of_met {a : Asked} {k es} (h : NeedMet a (resultsAt com k es (callOf a))) : NeedValid a := by
  rcases a with ⟨m, _ | _⟩ | _
  · exact (h _ (List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, rfl⟩)).1
  all_goals trivial

section Kinds
open Refine.Aggregate (refusal)
variable {V M : Prop} {o : Mod.Scheme.Given Nw}

def Framed (V : Prop) (o : Mod.Scheme.Given Nw) : Prop := V ∧ ¬ (o.bytes = [] ∨ Mod.maxLen (listSize o.com) < o.bytes.length) ∧
  Serves (clsOf o) (listSize o.com) ∧ ¬ (o.bytes.length < 1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com) ∨
    ¬ 8 ∣ o.bytes.length - (1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com)))

open Classical in
theorem refusal_eq : refusal ready V M o = if ¬ V then .unsupported
    else if o.bytes = [] ∨ Mod.maxLen (listSize o.com) < o.bytes.length then .length
    else if ¬ Serves (clsOf o) (listSize o.com) then .proof
    else if o.bytes.length < 1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com) ∨
      ¬ 8 ∣ o.bytes.length - (1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com)) then .length
    else if ¬ ∀ c < innerCount (clsOf o), (classOf (listSize o.com)).Step4 (listSize o.com) (entriesOf o c) then .bitmap
    else if ¬ (classOf (listSize o.com)).Step5 (innerCount (clsOf o)) (entriesOf o) o.call then .cover
    else if ¬ M then .belowNeed else if ¬ ready (clsOf o) then .unsupported else .proof := by
  unfold refusal
  congr

open Classical in
theorem refusal_params (h : Framed V o) : refusal ready V M o =
    if ¬ ∀ c < innerCount (clsOf o), (classOf (listSize o.com)).Step4 (listSize o.com) (entriesOf o c) then .bitmap
    else if ¬ (classOf (listSize o.com)).Step5 (innerCount (clsOf o)) (entriesOf o) o.call then .cover
    else if ¬ M then .belowNeed else if ¬ ready (clsOf o) then .unsupported else .proof := by
  rw [refusal_eq, if_neg (not_not.2 h.1), if_neg h.2.1, if_neg (not_not.2 h.2.2.1), if_neg h.2.2.2]
end Kinds

theorem verify_with_spec [X : aggregate_verify.Ext] (I : Implements X g) (h0 : HeaderIs g c com) {S : Type}
    {inst : systems.Source S} {s : S} (hs : SystemsOk F ready inst s) (a : Asked) (ha : AskedOk a)
    (b : Slice U8) {T : Type} (di) (d : T) (hd : DigOk F com di d)
    (hn : I.named (clsOf ⟨com, callOf a, bytes b.val⟩) (nameOf F (g (.keys com)) ⟨com, callOf a, bytes b.val⟩)) :
    let o : Mod.Scheme.Given Nw := ⟨com, callOf a, bytes b.val⟩
    verify_with inst di .Module s c a b d ⦃ r => ExactK r
      (ready (clsOf o) ∧ ((Mod.parse F (g (.keys com)) o).on g).isSome ∧ NeedMet a (results o))
      (Refine.Aggregate.kind · = Refine.Aggregate.refusal ready ((callOf a).Ok (listSize com) ∧ NeedValid a)
        (NeedMet a (results o)) o)
      fun v => Shows c (results o) v.val ⦄ := by
  intro o
  have h := HeaderOk.of h0
  have hp := parse_iff (F := F) (g := g) o h.opens
  obtain ⟨-, -, n1, n2, -⟩ := id h.opens
  have hform : ((Mod.parse F (g (.keys com)) o).on g).isSome → Shaped o := fun x => (hp.1 x).1
  have hmax := maxLen_eq (listSize com)
  have hel := entryLen_le (n := listSize com)
  have hep := entryLen_pos (listSize com)
  have hmx : Mod.maxLen (listSize com) ≤ 2 ^ 17 := by rw [hmax]; split_ifs <;> omega
  unfold verify_with
  simp only [get_version, get_version_eq, h.version, decide_true, base.demand_eq, if_true,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with max_len_in_spec h hs as ⟨ml, hml⟩
  rw [if_neg (by have := maxLen_pos (listSize com); scalar_tac)]
  step with valid_spec h a ha as ⟨v1, hv1⟩
  split
  swap
  · refine (WP.spec_ok _).2 ⟨fun x => ‹¬ _› (hv1.2 ⟨(hform x.2.1).2.2.2.2.2.1, ?_⟩), ?_⟩
    · exact valid_of_met (results_eq o (hform x.2.1).1 ▸ x.2.2)
    · rw [refusal_eq, if_pos fun x => ‹¬ _› (hv1.2 x)]; rfl
  have hV := hv1.1 ‹_›
  have hok := hV.1
  have hol : o.bytes.length = b.val.length := bytes_length _
  split
  · have hbig : Mod.maxLen (listSize com) < b.val.length := by scalar_tac
    refine (WP.spec_ok _).2 ⟨fun x => ?_, ?_⟩
    · have := (hform x.2.1).2.2.1
      simp only [o, bytes_length] at this
      omega
    · rw [refusal_eq, if_neg (not_not.2 hV), if_pos (.inr (hol ▸ hbig))]; rfl
  have hbl : b.length ≤ Mod.maxLen (listSize com) := by scalar_tac
  step as ⟨o1, ho1⟩
  rcases o1 with _ | ⟨cls, rest⟩
  · simp only [core.option.Option.ok_or, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, WP.spec_ok]
    refine ⟨fun x => ?_, ?_⟩
    · have := (hform x.2.1).2.1
      simp [o, show b.val = [] from ho1] at this
    · rw [refusal_eq, if_neg (not_not.2 hV), if_pos (.inl (by simp [o, show b.val = [] from ho1, bytes]))]; rfl
  have hb : b.val = cls :: rest.val := ho1
  have hcls : clsOf o = byte cls := by simp [clsOf, o, hb, bytes]
  have hfit : ¬ (o.bytes = [] ∨ Mod.maxLen (listSize o.com) < o.bytes.length) := by
    rintro (x | x)
    · simp [o, hb, bytes] at x
    · rw [hol] at x; exact absurd x (not_lt.2 hbl)
  simp only [core.option.Option.ok_or, bind_tc_ok, uncurry_apply_pair]
  step with leaves_of_spec h cls as ⟨o2, ho2⟩
  rcases o2 with _ | k
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      WP.spec_ok]
    have hns : ¬ Serves (clsOf o) (listSize o.com) := fun x => not_serves (b := byte cls) ho2.symm (hcls ▸ x)
    exact ⟨fun x => hns (hform x.2.1).1, by rw [refusal_eq, if_neg (not_not.2 hV), if_neg hfit, if_pos hns]; rfl⟩
  obtain ⟨hserve, hk, -⟩ := serves_of_leaves (b := byte cls) n1 n2 ho2.symm
  have hk4 : k.val ≤ 4 := by rcases leavesOf_cases (k := k.val) ho2.symm with e | e <;> omega
  have hke : k.val * Mod.entryLen (listSize com) ≤ 4 * 511 := Nat.mul_le_mul hk4 hel
  simp only [bind_tc_ok]
  step with head_spec h cls as ⟨hd1, hhd⟩
  rw [headOf, ← ho2] at hhd
  simp only [Option.map_some, Option.getD_some] at hhd
  step as ⟨len, hlen⟩
  have hlen' : len.val = k.val * Mod.entryLen (listSize com) := by omega
  have hbr : b.val.length = rest.val.length + 1 := by rw [hb]; rfl
  have hsv : Serves (clsOf o) (listSize o.com) := hcls ▸ hserve
  have hhead : 1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com) = 1 + len.val := by rw [hcls, hk, hlen']
  have htail : tailOf o = bytes (rest.val.drop len.val) := by
    rw [tailOf, hcls, hk]
    simp only [o, hb, bytes, List.map_cons, List.map_drop, hlen']
    rw [add_comm, List.drop_succ_cons]
  split
  · have hlt : rest.val.length < len.val := ‹rest.len < len›
    refine (WP.spec_ok _).2 ⟨fun x => ?_, ?_⟩
    · have := (hform x.2.1).2.1
      rw [hcls, hk] at this
      simp only [o, bytes_length] at this
      omega
    · rw [refusal_eq, if_neg (not_not.2 hV), if_neg hfit, if_neg (not_not.2 hsv), if_pos (.inl (by omega))]; rfl
  have hge : ¬ rest.val.length < len.val := ‹¬ rest.len < len›
  step as ⟨i4, hi4⟩
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
  have hrest : i4.val = o.bytes.length - (1 + innerCount (clsOf o) * Mod.entryLen (listSize o.com)) := by
    have : i4.val = rest.val.length - len.val := by rw [hi4]; rfl
    omega
  have htl : (tailOf o).length = i4.val := by
    rw [htail, bytes_length, List.length_drop, hi4]; rfl
  split
  swap
  · have h8 : ¬ 8 ∣ i4.val := fun x => ‹¬ (_ == _) = true› (beq_iff_eq.2 (Nat.mod_eq_zero_of_dvd x))
    refine (WP.spec_ok _).2 ⟨fun x => h8 (htl ▸ (hform x.2.1).2.2.2.1), ?_⟩
    rw [refusal_eq, if_neg (not_not.2 hV), if_neg hfit, if_neg (not_not.2 hsv), if_pos (.inr (hrest ▸ h8))]; rfl
  have h8 : 8 ∣ i4.val := Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 ‹(_ == _) = true›)
  have hfr : Framed ((callOf a).Ok (listSize com) ∧ NeedValid a) o :=
    ⟨hV, hfit, hsv, fun x => x.elim (fun y => by omega) fun y => y (hrest ▸ h8)⟩
  step as ⟨ents, words, he1, hw1, he2, hw2⟩
  step with bitmap_bytes_spec h as ⟨bb, hbb⟩
  step as ⟨el, hel2⟩
  have hel3 : el.val = Mod.entryLen (listSize com) := by omega
  step with read_entries_spec h ents k el hk4 hel3 (by rw [he1, hlen', hel3]) as ⟨r4, hr4⟩
  have hes : ∀ i < k.val, entryOf (((bytes ents.val).drop (i * el.val)).take el.val) = entriesOf o i := fun i hi => by
    have := chunk_eq (bytes b.val) (e := el.val) hi
    rw [entriesOf, ← hel3, ← this, he2, hlen', ← hel3, hb]
    simp [bytes, List.map_take]
  rcases r4 with v | err
  swap
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      WP.spec_ok]
    have hno : ¬ ∀ i < innerCount (clsOf o), (classOf (listSize o.com)).Step4 (listSize o.com) (entriesOf o i) :=
      fun x => hr4.1 fun i hi => by rw [hes i hi]; exact x i (by rw [hcls, hk]; exact hi)
    exact ⟨fun x => hno (hform x.2.1).2.2.2.2.2.2.2.1, by rw [refusal_params hfr, if_pos hno, hr4.2]; rfl⟩
  obtain ⟨h4, hvl, hv⟩ := hr4
  have h4' : ∀ i < innerCount (clsOf o), (classOf (listSize o.com)).Step4 (listSize o.com) (entriesOf o i) := fun i hi => by
    rw [hcls, hk] at hi; rw [← hes i hi]; exact h4 i hi
  have hv' : Reads (listSize com) v.deref.val (entriesOf o) := fun i hi => by
    simp only [deref_val] at hi ⊢
    exact ⟨(hv i hi).1, (hv i hi).2.trans (hes i (hvl ▸ hi))⟩
  have hvd : v.deref.length = innerCount (byte cls) := by rw [Slice.length, deref_val, hk]; exact hvl
  have hres : results o = resultsAt com v.deref.length (entriesOf o) (callOf a) := by
    rw [results_eq o (hcls ▸ hserve), hcls, hvd]
  simp only [bind_tc_ok]
  step with covered_spec h a ha hok v.deref hv' as ⟨r5, hr5⟩
  rw [← hres] at hr5
  rcases r5 with out | err
  swap
  · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      WP.spec_ok]
    rw [hvd, ← hcls] at hr5
    refine ⟨fun x => hr5.1 ⟨(hform x.2.1).2.2.2.2.2.2.2.2, x.2.2⟩, ?_⟩
    rw [refusal_params hfr, if_neg (not_not.2 h4')]
    rcases hr5.2 with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [if_pos x]; rfl
    · rw [if_neg (not_not.2 x), if_pos fun y => hr5.1 ⟨x, y⟩]; rfl
  obtain ⟨⟨h5, hmet⟩, hshow⟩ := hr5
  have h5' : (classOf (listSize o.com)).Step5 (innerCount (clsOf o)) (entriesOf o) o.call := by rw [hcls, ← hvd]; exact h5
  have hlast := (refusal_params (ready := ready) (M := NeedMet a (results o)) hfr).trans
    ((if_neg (not_not.2 h4')).trans ((if_neg (not_not.2 h5')).trans (if_neg (not_not.2 hmet))))
  simp only [bind_tc_ok]
  step with named_spec h hs cls hserve as ⟨r6, hr6⟩
  rcases r6 with ⟨p, t⟩ | err
  swap
  · exact (WP.spec_ok _).2 ⟨fun x => hr6 (hcls ▸ x.1), by rw [hlast, if_pos fun x => hr6 (hcls ▸ x)]; rfl⟩
  obtain ⟨hready, hkey, kind, hkind, hsys⟩ := hr6
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.1 (kind_of_serves hserve)
  have hwt : bytes words.val = tailOf o := by rw [htail, hw2]
  have hwl : words.length = i4.val := by rw [← htl, ← hwt, bytes_length]
  have hpr := proved_spec I F h0 a ha cls hserve v.deref hv' hvd (by rw [hvd, hk]; exact hk4) h5 words (hwl ▸ h8)
    (by rw [hwl, hi4]; show rest.val.length - _ ≤ _; have : b.val.length ≤ _ := hbl; omega) p hkey t kind hkind hsys di d hd hkd (by
      have hn' : I.named (clsOf o) (List.ofFn (cv (g (.keys com))) ++ 0 :: (Mod.Scheme.statement F com (clsOf o)
          (names (classOf (listSize com)) (callOf a) (entriesOf o)) (pt (wordsOf (tailOf o)))).tail) := hn
      rw [hcls, ← hwt] at hn'
      exact hn')
  have hsteps : Steps (classOf (listSize com)) (listSize com) (innerCount (clsOf o)) (callOf a) (entriesOf o) :=
    ⟨hok, short207 a ha, h4', h5'⟩
  simp only [uncurry_apply_pair]
  step with hpr as ⟨r7, hr7⟩
  · have hacc : _ ↔ ((Mod.parse F (g (.keys com)) o).on g).isSome := (hp.trans (Iff.intro
      (fun x => And.intro (hwl ▸ htl ▸ x.1.2.2.2.2.1) (And.intro x.2.1 (by
        obtain ⟨kd', e, y⟩ := x.2.2
        rw [hcls, hkd] at e
        exact Option.some.inj e ▸ y)))
      fun x => ⟨⟨hcls ▸ hserve, by rw [hcls, hk]; simp only [o, bytes_length]; omega,
        by simpa only [o, bytes_length] using hbl, htl ▸ h8, htl ▸ hwl ▸ x.1, hsteps⟩, x.2.1, kd, hcls ▸ hkd, x.2.2⟩)).symm
    unfold AccOk coreOf stmtFrom at hacc
    rw [hcls, ← hwt] at hacc
    rcases r7 with _ | err
    · simp only [bind_tc_ok, WP.spec_ok]
      exact ⟨⟨hcls ▸ hready, hacc.1 hr7.1, hmet⟩, hshow⟩
    · simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        WP.spec_ok]
      obtain ⟨hno, z, rfl⟩ := hr7
      exact ⟨fun x => hno (hacc.2 x.2.1), by rw [hlast, if_neg (not_not.2 (hcls ▸ hready))]; rfl⟩

theorem verify_as_spec [X : aggregate_verify.Ext] (I : Implements X g) (h0 : HeaderIs g c com) (hF : F.dig = messageDigest)
    {S : Type} {inst : systems.Source S} {s : S} (hs : SystemsOk F ready inst s) (a : Asked) (ha : AskedOk a)
    (b : Slice U8)
    (hn : I.named (clsOf ⟨com, callOf a, bytes b.val⟩) (nameOf F (g (.keys com)) ⟨com, callOf a, bytes b.val⟩)) :
    let o : Mod.Scheme.Given Nw := ⟨com, callOf a, bytes b.val⟩
    verify_as inst .Module s c a b ⦃ r => ExactK r
      (ready (clsOf o) ∧ ((Mod.parse F (g (.keys com)) o).on g).isSome ∧ NeedMet a (results o))
      (Refine.Aggregate.kind · = Refine.Aggregate.refusal ready ((callOf a).Ok (listSize com) ∧ NeedValid a)
        (NeedMet a (results o)) o)
      fun v => Shows c (results o) v.val ⦄ := by
  unfold verify_as
  refine verify_with_spec I h0 hs a ha b _ c (fun picks hr => ?_) hn
  simp only [verify_as.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlicePickedVecArrayU647.call_once]
  step with salt_spec (HeaderOk.of h0) as ⟨salt, hsalt⟩
  step with digests_of (fun code => List.ofFn (messageDigest (wds salt.val) code)) Picked.Insts.CoreBorrowBorrowMessageList
    salt picks held (fun x hx => ⟨borrow_eq x, hr x hx⟩) (fun code => by rw [Messages.wds_eq]; exact ofFn_unitDig _ _)
    as ⟨v, r, e, hv⟩
  subst e
  rw [hsalt] at hv
  rw [hF]
  exact (WP.spec_ok _).2 hv

end Refine.Aggregate.Check.Mod
