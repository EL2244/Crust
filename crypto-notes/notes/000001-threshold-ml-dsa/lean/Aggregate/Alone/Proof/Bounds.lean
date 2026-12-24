import Aggregate.Alone.Proof.Compile
import Aggregate.Alone.Proof.Run
import Aggregate.Built.Proof.Digest
import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Decoder.Proof.Decode
import Aggregate.Inner.Proof.Events.Top
import Aggregate.Inner.Proof.Relation.Table
import Aggregate.Main
open Aggregate.Iop.Entries Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Shown Aggregate.Iop.InnerGame Aggregate.Iop.Mod.Fidelity.KeyTable Aggregate.Iop.Mod.InnerGame

/-! # The inner proof alone: the theorems -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Alone
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.WalkGame Aggregate.Form
open Aggregate.Iop.Fidelity.Shown (System sorts cut kindOf texts foldReader base input label digest digests kindOf_mem)
open Aggregate.Iop.InnerGame (column wordOfCell nums)
open Aggregate.Iop.KeyLists (Addr addr)
open Fips204 (real Bound expandA ml65 pkDecode verifyInternal)
open Aggregate.Outer (Ends)
open Aggregate.Iop.Fields (K)

variable {β : Type} {ys : List (Shown.System β)} {x : Claim} {π : Proof} {D : Compressed.DB (Cell sorts) sorts.Val}

theorem tree_mem (x : Claim) : x.tree.x ∈ classes := by
  unfold Claim.tree Indices.classOf
  split_ifs
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem verify_calls : (verify ys x π).Calls (fun _ => true) (2 ^ 23) := by
  unfold verify
  split_ifs with h
  · exact calls_mono (calls_bind (cap_calls (tree_mem x)) fun _ => calls_bind (b := 0) (record_calls _) fun _ => trivial)
      (by have := h.2; omega)
  · trivial

theorem entry_residues (G : Digest.KeyMatrix) (t : Digest.Row) (c : Fin 2) (u : Fin 256) :
    G t c u = ((entry Mod.pinned (Built.residues G) t.number c u : ℤ) : ZMod Digest.P) := by
  have val (a : ZMod Digest.P) : a = ((((Fin.ofNat Digest.P a.val : Fin Digest.P) : ℕ) : ℤ) : ZMod Digest.P) := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt a), Int.cast_natCast, ZMod.natCast_zmod_val]
  rcases t with t | t
  · rw [entry, if_pos (show Digest.Row.number (.inl t) < Mod.pinned.k from t.2), grid, dif_pos ⟨t.2, c.2⟩, Mod.int,
      dif_pos u.2]
    exact val _
  · have e : Digest.Row.number (.inr t) - Mod.pinned.k = t := Nat.add_sub_cancel_left _ _
    rw [entry, if_neg (show ¬ Digest.Row.number (.inr t) < Mod.pinned.k from (Nat.le_add_right 16 t).not_gt), e, grid, dif_pos ⟨t.2, c.2⟩, Mod.int, dif_pos u.2]
    exact val _

/-- A table that meets the circuit gives digits that meet the relation. -/
theorem holds_of_serves (hx : x.Sized) {h : Mod.InnerGame.Head} (hb : h.bm = x.signers) (hw : ∀ i, h.words i.val = x.words i)
    {a} (ha : Serves (h.on x.messages x.tree.rows) a) :
    let Z := h.on x.messages x.tree.rows
    x.Holds fun j => .of fun c g => .of fun u => Decode.digit (Decode.blk (Z.old.slotsOf a (Z.l.slot Mod.pinned j))) (g + 6 * c) u := by
  intro Z
  let S : Shard := ⟨x.keys.length, (x.keys.getD · x.filler), x.filler,
    fun j => entry Mod.pinned (Built.residues (x.mats.getD j 0))⟩
  have mem : ∀ i < x.keys.length, x.keys.getD i x.filler ∈ x.keys := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hD : Derived Mod.pinned Built.expand S Z.l := derived_rows Built.expand S (fun i hi => (hx.2.2 _ (mem i hi)).1)
    h.bm (gives x.messages h.bm) h.words fun i _ => by
      unfold gives
      rw [List.getD_eq_getElem?_getD]
      cases e : x.messages[#{o' ∈ h.bm | o' < i}]? with
      | none => simp
      | some m => exact hx.2.1 m (List.mem_of_getElem? e)
  obtain ⟨hlt, hW⟩ := table_all Mod.pinned Built.expand S Z.l _ (by decide) hD ha.1
  have bm : Z.l.bm = x.signers := hb
  refine ⟨?_, fun j hj => ⟨hlt j (bm ▸ hj), ?_⟩⟩
  · have := Built.Table.opens hW (x.mats.getD · 0) fun j _ t c u => entry_residues _ t c u
    rw [bm, show (fun i : Fin 10272 => Z.l.words i) = x.words from funext hw] at this
    exact this
  · obtain ⟨-, hb'⟩ := hx.2.2 _ (mem j (hlt j (bm ▸ hj)))
    have hA := Option.some_get hb'.choose_spec
    have := Built.Table.valid hD ha.1 (bm ▸ hj : j ∈ Z.l.bm) hA.symm (by
      rw [← Built.Std.pkDecode_fst]
      funext k m i
      exact dif_pos hb')
    have e : reach real (x.pair j).1 = hb'.choose := dif_pos hb'
    rw [signatureOf, e, show (x.pair j).2 = Z.l.msg j from by rw [Claim.pair, ← hb]; rfl]
    exact this

variable [Fintype (Cell sorts)] [Fintype sorts.Val]

theorem decodes : ∀ c ∈ classes, let g := c.pins.g₀
    PinsTie.ids₁ ⊆ range (2 ^ g.kappa) ∧ Decode.Fits (g.kappa + g.logMsg) (Decode.level g) := by
  simp only [Decode.Fits]
  decide +kernel

omit [Fintype (Cell sorts)] [Fintype sorts.Val] in
theorem Proof.decoded : Decoded := by
  simp only [Decoded, Decode.Serves, Decode.Priced]
  decide +kernel

theorem fails (h : Reads ys) : (compiled ys).Fails (2 ^ 23) fun _ D => (Fidelity.game ys doms).system.PP D := by
  refine ⟨fun _ _ => verify_calls, fun x π R D hE hW hno => by_contra fun hpp => hno ?_⟩
  have hR := rules h
  have hst : ¬ (Fidelity.game ys doms).system.ST D := fun h => hpp (.inl h)
  replace hE : Ends D (verify ys x π) True := ends_mono hE hW
  unfold verify at hE
  split_ifs at hE with hs
  swap
  · exact (hE.symm ▸ trivial : False).elim
  obtain ⟨com, h1, h2⟩ := ends_bind hE
  obtain ⟨D₀, h3, h4⟩ := ends_bind h2
  have hw := record_within h3
  obtain ⟨p1, hkind, p3, p4, p5, -, p6, p7, p8, p9, u, p10, p11⟩ : Passes ys x π com D₀ := of_eq_true h4
  obtain ⟨rfl, hwhole⟩ := ends_cap h1
  set T := x.tree with hT
  have hx : T.x ∈ classes := tree_mem x
  set st := π.chain.start with hst'
  set k := kind T.x with hk
  have hhead := Fidelity.head_eq (d := doms) hkind
  have hp : (headAt k st).pins = T.x.pins := rfl
  obtain ⟨ts, e₀⟩ : ∃ r, Mod.InnerGame.trees (Fidelity.innerReader ys doms).labels ((headAt k st).on [] 0) = shapeOf T :: r :=
    ⟨(Mod.InnerGame.trees (Fidelity.innerReader ys doms).labels ((headAt k st).on [] 0)).tail, rfl⟩
  have htrees : (Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).trees st = shapeOf T :: ts := by
    simp only [Mod.InnerGame.reading, hhead, Option.elim_some, e₀]
  have hadm : (Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).admits st := by simp [Mod.InnerGame.reading, hhead]
  have spr : Shown.Spread (shapeOf T :: ts) _ := e₀ ▸ KeyTable.spread _ _
  have words := com_words (G := Fidelity.game ys doms) (D := D) (st := st) (ts := ts) hx rfl (fun _ => rfl) (fun _ => rfl)
    (fun p => (if_pos hadm).trans (htrees ▸ rfl)) (fun e he => by
      have le : 0 + 2 ^ T.x.pins.capLog ≤ WalkGame.entries (shapeOf T :: ts) 0 :=
        spr.entries_le (j := 0) (t := shapeOf T) rfl
      show (if (Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).admits st then List.take
        (WalkGame.entries ((Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).trees st) 0)
        ((Shown.innerReader ys doms).caps st 0 st.msg) else [])[e]? = _
      rw [if_pos hadm, htrees, List.getElem?_take_of_lt (by omega)]
      have b := congrArg (List.drop 1) p3
      rw [cut, List.drop_take, List.drop_drop] at b
      simp only [Shown.innerReader, hkind, Option.elim_some, if_true, cut, b, List.drop_one, List.tail_cons]
      exact List.getElem?_append_left (by
        simp only [digests, List.length_map, List.length_range,
          Built.flat_length (fun _ => digAt_length _ _)]; omega)) hwhole p1
  have mem : ∀ p rest i, locate (shapeOf T :: ts) p = some (0, rest, i) →
      comAt D T p ∈ (Fidelity.game ys doms).words D (.first st) p := fun p rest i hl =>
    comAt_eq hl ▸ ⟨_, (words p rest i hl).2⟩
  have isC0 : ∀ (w : Pos → Set sorts.Ws) ρ, (∀ p i, locate (shapeOf T :: ts) p = some (0, [], i) →
      comAt D T p ∈ w p ∧ ∀ ws ∈ w p, ws = comAt D T p) → Mod.InnerGame.IsC0 (wordOfCell (foldReader ys))
      ((headAt k st).on ρ T.rows) ((Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).rows st w 0) := by
    intro w ρ hw
    refine isC0_any ys hx spr hp rfl fun i ⟨p, hl⟩ => ?_
    have h : ∃ ws p, locate ((Mod.InnerGame.reading (Fidelity.innerReader ys doms) (foldReader ys)).trees st) p = some (0, [], i) ∧
      ws ∈ w p := ⟨_, p, htrees ▸ hl, (hw p i hl).1⟩
    rw [Reading.rows, dif_pos h]
    obtain ⟨q, hq, e⟩ := h.choose_spec
    rw [htrees] at hq
    exact ⟨q, hq, by rw [(hw q i hq).2 _ e, comAt_eq hq, word_at hq]; rfl⟩
  have hcom : (Fidelity.game ys doms).ComIs D st (comAt D T) := fun _ =>
    ⟨Fidelity.derived_of hkind (isC0 _ [] fun p i _ => ⟨rfl, fun _ h => h⟩), fun p ⟨_, rest, i, hl⟩ => mem p rest i (htrees ▸ hl)⟩
  have hn : (Fidelity.game ys doms).Named D st [texts x.messages] := ⟨p8.1, fun i ρ h => Game.msgLists_mono_acc hw _ _ (p8.2 i ρ h)⟩
  have hh : Events.Hashed (Fidelity.game ys doms) D π.chain (π.rows.lookup ·) := fun p ws h =>
    let ⟨dg, a, b⟩ := p9 p ws h; ⟨dg, a.mono_acc hw, b⟩
  have hext := ext_of_native hR hpp (r := ⟨π.chain, [texts x.messages], default, (π.rows.lookup ·)⟩) (p6.mono_acc hw) p7 hn
    hcom hh.mem_words (hw _ _ p10) (by rw [p6.vals_eq_acc hw]; exact p11)
  obtain ⟨-, -, -, u1, u2⟩ := define_unique sorts _ nums D hR hst
  have hmsgList : msgList ((Fidelity.game ys doms).view D (.first st)) = texts x.messages := by
    have m := hn.2 0 _ rfl
    have ne : (((Fidelity.game ys doms).view D (.first st)).msgLists 0).Nonempty := ⟨_, m⟩
    rw [msgList, dif_pos ne]
    exact u2 st 0 ne.some_mem m
  have found := hext _ hhead T.rows
  rw [hmsgList] at found
  have ev : (texts x.messages).map (foldReader ys).bytes = x.messages := Shown.End.texts_val _ hs.1.2.1
  rw [ev] at found
  replace found := found (isC0 _ _ fun p i hl => ⟨mem p _ i hl, fun ws h => u1 _ p h (mem p _ i hl)⟩)
  obtain ⟨a, ha, hg⟩ := found
  obtain ⟨e0, e1⟩ := decodes _ hx
  exact holds_of_serves hs.1 p4 p5 (Decode.decode_list e0 (Proof.decoded _ hx) e1 ha hg)

theorem bounds (h : Reads ys) : Bounds (compiled ys) nums (2 ^ 23) :=
  Proof.compile _ _ _ nums _ _ _ (define_step sorts _ nums (rules h) nums_ok).1 nums_ok (fails h)

theorem extracts_classical (h : Reads ys) : (compiled ys).system.Extracts error := fun n P hP =>
  ((bounds h).1 n P hP).trans_eq (by
    simp only [error, nums, FoldGame.tableOne]
    rw [show (449 : ℕ) = 448 + 1 from rfl, pow_succ (2 : ℝ) 448]
    push_cast
    generalize (2 : ℝ) ^ 448 = z
    ring)

theorem sound_of_extracts {St : Type} {S : ProofSystem St} {ε} (h : S.Extracts ε) : S.Sound ε := fun n P hP => by
  refine le_trans ?_ (h n P hP)
  simp only [ProofSystem.cheats, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  exact wp_mono _ fun _ => wp_mono _ fun _ => ind_mono fun h => ⟨h.1, h.2 _⟩

theorem extracts_quantum (h : Reads ys) [AddCommGroup sorts.Val] {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    Quantum.QExtracts (compiled ys).system (compiled ys).extract (quantumError a e) := by
  have := (bounds h).2 a e ha he
  have eq : quantumError a e = fun q d n : ℕ => yBound nums q d (n + 2 ^ 23) ((n + (2 ^ 23 : ℕ)) * nums.κ) a e ^ 2 := by
    funext q d n
    simp only [quantumError, nums, FoldGame.tableOne]
    push_cast
    rw [mul_one_div, show (2 : ℝ) ^ 23 = 8388608 by norm_num]
  rw [eq]
  exact this

variable (ys) (b : Bound)
theorem Proof.extracts : Extracts ys := fun h =>
  ⟨extracts_classical h, sound_of_extracts (extracts_classical h), fun _ _ ha he => extracts_quantum h ha he⟩
theorem mem_pairs {x : Claim} {e} (he : e ∈ x.pairs) : ∃ j ∈ x.signers, x.pair j = e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact ⟨j, (mem_sort _).1 hj, rfl⟩
theorem extracted_faithful : (extracted ys b).Faithful := by
  intro T s lists (x : Claim) d e _ (hr : x.Holds d) he
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ x.pair j = e}) (mem_pairs he)
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  have h := (hr.2 _ this.1).2
  rw [this.2] at h
  exact h
theorem shown_faithful : (shown ys b).Faithful := by
  intro (T : Addr → Digest.Stream) s lists (x : Claim) (d : ℕ → Digest.Digits) e ⟨h1, h2, h3⟩ ⟨ho, hr⟩ he
  obtain ⟨j, hj, rfl⟩ := mem_pairs he
  have lt : ∀ i ∈ x.signers, i < x.keys.length := fun i hi => (hr i hi).1
  have key : ∀ i (hi : i ∈ x.signers), (x.pair i).1 = x.keys[i]'(lt i hi) := fun i hi => List.getD_eq_getElem _ _ _
  have idx : ∀ i ∈ x.signers, (x.keys.map addr).idxOf (addr (x.pair i).1) = i := fun i hi => by
    have := h2.idxOf_getElem i (by rw [List.length_map]; exact lt i hi)
    rwa [List.getElem_map, ← key i hi] at this
  have inj : Set.InjOn (fun i => addr (x.pair i).1) x.signers := fun i hi i' hi' e => by
    rw [← idx i hi, ← idx i' hi']
    exact congrArg (List.idxOf · (x.keys.map addr)) e
  refine ⟨mem_image_of_mem _ hj, card_image_le.trans ((card_le_card fun i hi => mem_range.2 (lt i hi)).trans
    ((card_range _).trans_le h1)), fun α => d ((x.keys.map addr).idxOf α), ⟨fun α hα => ?_, fun α hα => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    exact h3 _ (key i hi ▸ List.getElem_mem _)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    show Digest.InRange (d ((x.keys.map addr).idxOf (addr (x.pair i).1)))
    rw [idx i hi]; exact ho.1 i hi
  · obtain ⟨τ, hτ⟩ := ho.2
    have e : ∑ i ∈ x.signers, (x.keys.map fun pk => matrices T (addr pk)).getD i 0 * Digest.red (d i) =
        ∑ α ∈ x.signers.image fun i => addr (x.pair i).1, matrices T α * Digest.red (d ((x.keys.map addr).idxOf α)) := by
      refine ((sum_image inj).trans (sum_congr rfl fun i hi => ?_)).symm
      rw [idx i hi, key i hi, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt i hi), List.getElem_map]
    exact ⟨τ, fun t g hu => ⟨(hτ t g hu).1, (hτ t g hu).2.trans (congrFun (congrFun e t) g)⟩⟩
  · show ∃ b', verifyInternal ml65 real b' _ _ (signatureOf real _ _ (d ((x.keys.map addr).idxOf (addr (x.pair j).1)))) = _
    rw [idx j hj]
    exact (hr j hj).2

variable (U : ℕ)
theorem Proof.byExtraction : ByExtraction ys b U := fun h A n hA =>
  (flat _ U _ A.machine (extracted_faithful ys b)).trans
    (add_le_add_left (extraction _ _ _ _ U A n error (extracts_classical h) hA) _)
theorem shown_local : Lazy.Local (F := shown ys b) Claim.places := by
  intro (T : Addr → Digest.Stream) (T' : Addr → Digest.Stream) (x : Claim) h
  have hm : ∀ pk ∈ x.filler :: x.keys, T (addr pk) = T' (addr pk) := fun pk hk => h _ (List.mem_map_of_mem hk)
  refine ⟨fun _ => ?_, fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun pk hk => by
    rw [hm pk (List.mem_cons_of_mem _ hk)])), fun K w e _ => ?_⟩
  · exact congrArg (fun m => ({ x with mats := m } : Claim))
      (List.map_congr_left fun pk hk => by simp only [matrices, hm pk (List.mem_cons_of_mem _ hk)])
  · refine congrArg (fun G => signatureOf real e.1 e.2 (Digest.decode K G (Digest.ofWords x.words)))
      (sum_congr rfl fun β hβ => ?_)
    obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
    have : (x.pair j).1 ∈ x.filler :: x.keys := by
      rw [Claim.pair, List.getD_eq_getElem?_getD]
      cases e : x.keys[j]? with
      | none => exact List.mem_cons_self
      | some k => exact List.mem_cons_of_mem _ (List.mem_of_getElem? e)
    simp only [matrices, hm _ this]

theorem Proof.onDemand : OnDemand ys b U := by
  intro h B n t hB P aim test uf
  have s := fun aim users good u => Lazy.same Addr U P Claim.places B
    (Lazy.Proof.streams_lawful Digest.Main.moduleAgrees) (shown_local ys b) aim users good u
  have hh := fun test => (Lazy.Proof.streams_gap (Place := Addr) test).trans_le
    (Lazy.Proof.family_hides (Digest.Main.familyHides _) _)
  have one := fun u good => add_le_add ((s (aim u) (· = u) good u).1.1.trans_le (hh _)) (s (aim u) (· = u) ⊤ u).1.2.1.le
  refine ⟨(paidOnce _ _ _ _ U B.whole.machine addr (fun _ _ => rfl) ⊤ (moduleBinds Addr) (shown_faithful ys b)).trans
    (add_le_add (extraction _ _ _ _ U B.whole n error (extracts_classical h) hB) (sum_le_sum fun u _ => ?_)),
    (flatDigest _ _ _ _ U B.whole.machine addr (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤ (moduleBinds Addr)
      (shown_faithful ys b)).trans ?_, fun hR u good r =>
    (Lazy.moduleBounds Addr U real b).2.1 r _ _ ((s (aim u) (· = u) good u).2 t 4097 hR).1⟩
  · rw [wide_top, add_zero]; exact one u _
  · simp only [wide_top, add_zero]
    rw [sum_add_distrib, add_comm]
    exact add_le_add ((sum_le_sum fun u _ => soundness _ _ _ _ U B.whole n error (aim u)
      (sound_of_extracts (extracts_classical h)) hB).trans (by simp)) (sum_le_sum fun u _ => one u ⊤)

theorem Proof.byDigest : ByDigest ys b U := by
  intro h A n hA aim
  refine (flatDigest _ _ _ _ U A.machine addr (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤ (moduleBinds Addr)
    (shown_faithful ys b)).trans ?_
  simp only [wide_top, add_zero]
  rw [sum_add_distrib, add_comm]
  refine add_le_add ((sum_le_sum fun u _ => soundness _ _ _ _ U A n error (aim u)
    (sound_of_extracts (extracts_classical h)) hA).trans (by simp)) (sum_le_sum fun u _ => ?_)
  exact add_le_add_left (moduleHides Addr _) _

variable [AddCommGroup sorts.Val] (W : Type) [Fintype W] (N : ℕ)
theorem Proof.byExtractionQuantum : ByExtractionQuantum ys b U W N := fun h A q d n _ _ ha he hA =>
  Quantum.flat_claim A _ _ q d n (extracted_faithful ys b) (extracts_quantum h ha he) hA
theorem Proof.byDigestQuantum : ByDigestQuantum ys b U W N := by
  intro h A q d n a e ha he hA M aim
  refine (Quantum.flatDigest_claim A _ _ q d n addr (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤ (moduleBinds Addr)
    (shown_faithful ys b) (extracts_quantum h ha he) hA).trans (add_le_add_right (sum_le_sum fun u _ => ?_) _)
  rw [wide_top, add_zero]
  exact add_le_add_left (moduleHides Addr _) _

end Aggregate.Alone
