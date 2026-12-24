import Aggregate.Built.Proof.Digest
import Aggregate.Built.Proof.Tables
import Aggregate.Built.Proof.Three
import Aggregate.Built.Statement
import Aggregate.Inner.Proof.Game.Top
import Aggregate.Inner.Proof.Relation.Table
import Aggregate.Main
import Aggregate.Outer.Proof.Built
open Aggregate.Iop.ClaimFold Aggregate.Iop.CompileOuter Aggregate.Iop.Fidelity Aggregate.Iop.InnerGame Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity.KeyTable Aggregate.Iop.Mod.Indices Aggregate.Iop.RingPair Aggregate.Outer.Proof

/-! # The built scheme: its bound, and the layer below the outer proof -/

noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Entries (Entry Call gives)
open Aggregate.Iop.KeyLists (Lst Addr Salt SName sName addr bitsOfK Solver)
open Aggregate.Iop.Mod.Indices (classOf)
open Common (Bytes)
open Fips204 (real Bound expandA ml65 pkDecode)

theorem Proof.headline : Headline := fun F₀ sol hs b S U n A hA =>
  twoLayerBound Addr real b U n Outer.error addr (form (closedForm F₀ sol) b S) A (fun _ _ => rfl)
    (extracts_closed.2 F₀ sol hs) hA

theorem Proof.headlineQuantum : HeadlineQuantum := by
  intro F₀ sol hs b S U W _ K F i g A q d n a e ha he hA
  have ext := @extracts_quantum _ (closed.2 F₀ sol hs).1 (closed.2 F₀ sol hs).2 i g a e ha he
  refine (Quantum.twoLayer F U W K A _ _ q d n addr (fun _ _ => rfl) ext hA).trans
    (add_le_add le_rfl (sum_le_sum fun u _ => add_le_add (add_le_add (moduleHides Addr _) le_rfl) le_rfl))

/-! ## Lists and entries -/

variable {l : Lst}

theorem short (h : ¬ Mod.Scheme.Refuses l) : l.length ≤ 16128 := by_contra fun a => h (.inr (not_le.1 a))
theorem keys_nodup (h : ¬ Mod.Scheme.Refuses l) : (keys l).Nodup := by_contra fun a => h (.inl (.inr (.inr (.inl a))))
theorem addr_nodup (h : ¬ Mod.Scheme.Refuses l) : ((keys l).map addr).Nodup :=
  by_contra fun a => h (.inl (.inr (.inr (.inr (.inr (.inl a))))))
theorem keys_length : (keys l).length = l.length := List.length_map _
theorem key_eq {j : ℕ} (hj : j < l.length) : key l j = (keys l)[j]'(keys_length ▸ hj) := List.getD_eq_getElem _ _ _
theorem idx_key (h : ¬ Mod.Scheme.Refuses l) {j : ℕ} (hj : j < l.length) : (keys l).idxOf (key l j) = j := by
  rw [key_eq hj]; exact (keys_nodup h).idxOf_getElem _ _
theorem idx_addr (h : ¬ Mod.Scheme.Refuses l) {j : ℕ} (hj : j < l.length) : ((keys l).map addr).idxOf (addr (key l j)) = j := by
  have := (addr_nodup h).idxOf_getElem j (by rw [List.length_map, keys_length]; exact hj)
  rwa [List.getElem_map, ← key_eq hj] at this

theorem named_lt {s : Mod.Indices.Class} {n : ℕ} {e : Entries.Entry} (h : s.Step4 n e) {j : ℕ} (hj : j ∈ s.named e) : j < n := by
  obtain ⟨o, ho, rfl⟩ := mem_image.1 hj
  exact (Class.lt_indices.1 (h.2.1 o ho)).2

variable (F : Mod.Scheme.Fixed Nw) (T : Addr → Digest.Stream) (o : Sub)

theorem indices_claim (h : ¬ Mod.Scheme.Refuses o.list) : listSize (o.claim F T).com = o.list.length :=
  (listSize_build F (by decide) (short h) _ _).1
theorem entries_claim : (o.claim F T).entries = o.entry := by
  funext c; simp only [Outer.Claim.entries, Sub.claim, Sub.entry]
theorem bundle_claim (T' w) : (o.claim F T).bundle w = (o.claim F T').bundle w := by
  have e1 := entries_claim F T o
  have e2 := entries_claim F T' o
  simp only [Sub.claim] at e1 e2 ⊢
  simp only [Outer.Claim.bundle, Outer.Claim.acc, Outer.Claim.cls, e1, e2]
theorem names_claim (w c) : ((o.claim F T).bundle w).nm c = (o.entry c, o.messages c) := by
  simp only [Outer.Claim.bundle, entries_claim F _ o]; rfl

theorem empty_fails (x : Outer.Claim) (w) : ¬ Outer.Relation F { x with bytes := [] } w := fun h =>
  h.2.2.1.1 (by decide : table.lookup 0 = none)

/-- An asserted pair has its index in the inner proof that the scheme names for it, with its message. -/
theorem leaf_spec (h : ¬ Mod.Scheme.Refuses o.list) {w} (hr : Outer.Relation F (o.claim F T) w) {j m} (hp : (j, m) ∈ o.pairs) :
    let c := o.inner (key o.list j, m)
    shape o.cls = classOf o.list.length ∧ c < innerCount o.cls ∧ j ∈ o.indices c ∧ o.message c j = m ∧
      (classOf o.list.length).Step4 o.list.length (o.entry c) := by
  obtain ⟨-, ⟨h1, -, h4, h5⟩, ⟨-, hs, -⟩, -⟩ := hr
  rw [indices_claim F T o h] at h1 h4 hs
  rw [entries_claim F T o] at h4 h5
  have hs : shape o.cls = classOf o.list.length := hs
  change ∀ c < innerCount o.cls, (shape o.cls).Step4 _ (o.entry c) at h4
  change (shape o.cls).Step5 (innerCount o.cls) o.entry o.call at h5
  have hp' : (j, m) ∈ (shape o.cls).pairs (innerCount o.cls) o.entry o.call := by
    rw [Sub.pairs] at hp
    cases hc : o.call with
    | each pairLists => rw [hc] at hp; exact List.mem_flatten.1 hp
    | one M =>
      rw [hc] at hp
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨c, hc, hi⟩ := mem_biUnion.1 ((mem_sort _).1 hi)
      exact ⟨⟨c, mem_range.1 hc, hi⟩, rfl⟩
  rw [hs] at h4 h5 hp'
  obtain ⟨c, hc, hy⟩ := inner_all _ (short h) _ _ _ j m h1 h4 h5 hp'
  obtain ⟨a1, a2, -, a4⟩ := hy 0
  have mem : o.inner (key o.list j, m) ∈ {c | c < innerCount o.cls ∧ j ∈ o.indices c ∧ o.message c j = m} := by
    rw [Sub.inner, idx_key h (a4 j a1)]
    refine Nat.sInf_mem ⟨c, hc, ?_, ?_⟩
    · rw [Sub.indices, hs]; exact a1
    · rw [Sub.message, Sub.messages, hs]; exact a2
  exact ⟨hs, mem.1, mem.2.1, mem.2.2, h4 _ mem.1⟩

theorem pair_lt (h : ¬ Mod.Scheme.Refuses o.list) {w} (hr : Outer.Relation F (o.claim F T) w) {j m} (hp : (j, m) ∈ o.pairs) :
    j < o.list.length := by
  obtain ⟨hs, -, hj, -, h4⟩ := leaf_spec F T o h hr hp
  exact named_lt h4 (hs ▸ hj)

theorem weight_build (h : ¬ Mod.Scheme.Refuses l) (ms σ) {j} (hj : j < l.length) :
    weightOf (Mod.Scheme.build F l ms σ) j = (l.getD j ([], 0)).2 := by
  have hs := short h
  have h7 : ((chunks8 (List.ofFn σ)).map BitVec.toFin).length = 7 := by
    rw [List.length_map, chunks8_length 56 _ List.length_ofFn]
  have unit : unitOf (Mod.Scheme.build F l ms σ) ↔ ∀ x ∈ l, x.2 = 1 := by
    have e : ((Mod.Scheme.build F l ms σ).at 0).val =
        (0x7d + 2 ^ 8 * (if ∀ x ∈ l, x.2 = 1 then 1 else 0) + 2 ^ 32 * l.length) % 2 ^ 64 := rfl
    rw [unitOf, e]
    split_ifs with a
    · exact ⟨fun _ => a, fun _ => by omega⟩
    · exact ⟨fun b => by omega, fun b => (a b).elim⟩
  rw [weightOf, List.getD_eq_getElem _ _ hj]
  split_ifs with u
  · exact (unit.1 u _ (List.getElem_mem _)).symm
  · have u' := mt unit.2 u
    have lt : l[j].2 < 2 ^ 64 := lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.getElem_mem _))) (not_le.1 fun a => h (.inl (.inr (.inr (.inr (.inl (.inr a)))))))
    simp only [Mod.Scheme.build, Words.«at», if_neg u', zero_ne_one, if_false]
    generalize (chunks8 (List.ofFn σ)).map BitVec.toFin = sg at h7
    rw [List.take_of_length_le (by simp [h7, Nw]; omega), List.getD_append_right _ _ _ _ (by simp [h7]),
      List.getD_eq_getElem _ _ (by simp [h7]; omega)]
    simpa [h7, KeyLists.wd] using lt

theorem Proof.weighted : Weighted := fun F b S t m U M => Silent.tallied _ U _ M fun T s l o w ⟨_, ht, _⟩ hr => by
  change Sub at o
  have hfit : S.fits s (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hr; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation F (o.claim F T) w := by have := hr; simp only [form, if_pos hfit] at this; exact this
  have lt : ∀ j ∈ (o.pairs.map Prod.fst).toFinset, j < o.list.length ∧ ∃ m, (j, m) ∈ o.pairs := fun j hj => by
    obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact ⟨pair_lt F T o ht hr hp, m, hp⟩
  refine Silent.Proof.sum_signed (F := form F b S) o (key o.list)
    (fun i hi j hj e => by rw [← idx_key ht (lt i hi).1, e, idx_key ht (lt j hj).1]) fun j hj => ⟨?_, ?_,
      let ⟨m, hp⟩ := (lt j hj).2; ⟨_, List.mem_map.2 ⟨(j, m), hp, rfl⟩, rfl⟩⟩
  · exact ((congrArg (weightOf · j) hr.1).trans (weight_build F ht _ _ (lt j hj).1)).trans (by simp only [tally, idx_key ht (lt j hj).1])
  · show key o.list j ∈ (keys o.list).toFinset
    exact List.mem_toFinset.2 (key_eq (lt j hj).1 ▸ List.getElem_mem _)

/-! ## Fidelity -/

open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.Mod.InnerGame Aggregate.Iop.Oracle
open Aggregate.Iop.Fidelity (limbs embAlg)
open Aggregate.Iop.Fidelity.Shown (sorts System input cut texts foldReader)
open Aggregate.Iop.Fidelity.Built (asked value)
open Aggregate.Iop.Fields (E4)

attribute [local irreducible] Shown.System.whole

variable {F₀ : Mod.Scheme.Fixed Nw} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert} {sol : Solver}

theorem asked_some {A : List Input} {x u} (d : asked limbs A x = some u) : x ∈ A ∧ u = Built.value limbs x := by
  unfold asked at d
  split_ifs at d with a
  exact ⟨a, (Option.some.inj d).symm⟩

theorem clash_iff (A : List Input) : (proofs F₀ file).system.ST (asked limbs A) ↔
    (firstClash F₀ file A).1 ≠ (firstClash F₀ file A).2 ∧
      hash F₀ file (firstClash F₀ file A).1 = hash F₀ file (firstClash F₀ file A).2 := by
  unfold firstClash
  cases hf : List.find? _ (A ×ˢ A) with
  | none =>
    refine ⟨?_, fun a => (a.1 rfl).elim⟩
    rintro ⟨x, x', u, u', ne, d1, d2, lab, key'⟩
    obtain ⟨a1, rfl⟩ := asked_some d1
    obtain ⟨a2, rfl⟩ := asked_some d2
    exact absurd (decide_eq_true ⟨ne, Prod.ext lab key'⟩)
      (List.find?_eq_none.1 hf (x, x') (List.mem_product.2 ⟨a1, a2⟩))
  | some z =>
    have h1 := List.find?_some hf
    have h2 := List.mem_product.1 (List.mem_of_find?_eq_some hf)
    have h1 := of_decide_eq_true h1
    exact ⟨fun _ => h1, fun _ => ⟨z.1, z.2, _, _, h1.1, if_pos h2.1, if_pos h2.2, (Prod.ext_iff.1 h1.2).1,
      (Prod.ext_iff.1 h1.2).2⟩⟩

/-- The native runs where the outer relation holds. -/
theorem native_spec (hP : Passed file P) (hk : Set.InjOn (names F₀) {b | b ∈ bytes}) {T} {o : Sub} {w c}
    (hl : ¬ Mod.Scheme.Refuses o.list) (hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) T) w)
    (hc : c < innerCount o.cls) : ∃ p : Play Pinned.Rest, native F₀ file P sol T o w c = some p ∧
      (native F₀ file P sol 0 o w c).elim idle (·.inner) = p.inner ∧
      ((native F₀ file P sol 0 o w c).elim [] fun q => playCells q.toPlay) = playCells p.toPlay ∧
      system (names F₀) file o.cls.val = some p.y ∧ p.y.pinned.ln = (shape o.cls).ln ∧ p.u = limbs.U ∧
      p.call = regCall limbs (fixed F₀ file P sol) (keys o.list) (mats T o.list) o.salt ∧
      p.shard p.c = (o.entry c).t ∧ p.msgList p.c = texts (o.messages c) ∧
      let D := asked limbs (calls F₀ file P sol T o.list o.salt (playCells p.toPlay))
      End.Rows (pinnedSystems F₀ file) doms (fixed F₀ file P sol).eA D p (o.entry c).bm
        (fun a => bitsOfK (w ((fixed F₀ file P sol).clear o.cls c a))) ∧ Shown.Recorded doms D p.toPlay ∧
      ∀ c ∈ p.inner.prefixes ++ p.fold.prefixes, (WalkGame.lastMsg c).1 ≠ [] := by
  obtain ⟨y, hy, -, hln, hch⟩ := (instance_rows F₀ file P sol (by decide) hP hk).2 o.list (mats T o.list) o.salt _ c
    hr.2.2 hl hc
  obtain ⟨rows, hC, hlen, solid⟩ := hch idle
  have hy : system (names F₀) file o.cls.val = some y := hy
  have nm := names_claim (fixed F₀ file P sol) T o w c
  have same := bundle_claim (fixed F₀ file P sol) 0 o T w
  rw [nm] at rows
  refine ⟨_, by rw [native, hy]; rfl, ?_, ?_, hy, hln, rfl, rfl, congrArg (·.1.t) nm, congrArg (texts ·.2) nm, ?_⟩
  · rw [native, hy, same]
    generalize (o.claim (fixed F₀ file P sol) T).bundle w = z
    simp only [Option.map_some, Option.elim_some, End.play, Built.chained, regCall]
  · rw [native, hy, same]
    generalize (o.claim (fixed F₀ file P sol) T).bundle w = z
    simp only [Option.map_some, Option.elim_some, playCells, End.play, Built.chained, regCall]
  · have e := List.take_of_length_le hlen
    rw [← e] at rows hC
    exact ⟨rows, hC, solid⟩

theorem three_cases (hP : Passed file P) (hk : Set.InjOn (names F₀) {b | b ∈ bytes}) {T} {o : Sub} {w e}
    (hl : ¬ Mod.Scheme.Refuses o.list) (hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) T) w)
    (hc : o.inner e < innerCount o.cls) (hs : shape o.cls = classOf o.list.length) :
    Runs F₀ file P sol T (innerProof F₀ file P sol o w e)
      (Digest.ofWords fun i => bitsOfK (w ((fixed F₀ file P sol).clear o.cls (o.inner e) i))) ∨
    (proofs F₀ file).system.ST (asked limbs (challenge F₀ file P sol T o w e)) ∨
    let x := foldRun F₀ file P sol T o w e
    Folds F₀ file x.1 x.2.1 x.2.2 ∧ ClaimFold.Holds x.2.2.2.1 x.2.2.2.2 ∧ ∃ c ∈ x.1, ¬ ClaimFold.Holds c.2.1 c.2.2 := by
  have ok := (instance_rows F₀ file P sol (by decide) hP hk).1
  obtain ⟨p, hn, q1, q2, hy, hln, hu', hcall, hsh, hmsgList, ⟨hR, hM, hacc, hbm, hwords⟩, hC, -⟩ :=
    native_spec hP hk hl hr hc
  have hall : challenge F₀ file P sol T o w e = calls F₀ file P sol T o.list o.salt (playCells p.toPlay) := by
    rw [challenge, hn]; rfl
  rcases three ok hR hM hC with st | ⟨L, hF, i, hi⟩ | ⟨⟨opened, ha⟩, adm, salt, com, named, cuts⟩
  · exact .inr (.inl (hall ▸ st))
  · obtain ⟨had, ⟨tied, -⟩⟩ := hF.accepted ok hR hacc
    have hf := FoldGame.fold_of_admits (fold_ok_game ok).keys had
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hF.called
    obtain ⟨hQ, hlast⟩ := hF.last u hu
    have tab := FoldProof.g_congr (Shown.foldOf p.toPlay L) (R' := fun c => (p.msgList c).map Subtype.val)
      (R := FoldGame.named (foldReader (pinnedSystems F₀ file)) ((List.range p.y.pinned.k).map p.msgList)) fun c hc => by
        simp only [FoldGame.named, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]; rfl
    have unit : Shown.unit p.u = limbs := by rw [hu']; rfl
    rw [unit] at hQ hlast hacc
    refine .inr (.inr ?_)
    rw [foldRun, hn, Option.bind_some, Option.mem_def.1 hf, Option.map_some, Option.getD_some, hall]
    dsimp only
    refine ⟨⟨hF.other, ⟨tied.1, tied.2.1, tied.2.2.1, fun a => (hF.other a).elim, fun _ _ a => by cases a⟩,
      u, hu, _, had, rfl, ?_, _, hlast, ?_⟩, ?_, _, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, ?_⟩
    · apply List.eq_nil_of_length_eq_zero
      rw [Events.todo_length, hF.round, Nat.sub_self]
    · rw [← hQ]
    · rw [tab]; exact hacc
    · rw [tab]; exact hi
  · refine .inl ?_
    rw [named] at hbm hwords
    rw [hcall, hsh] at com ha
    rw [hcall] at salt
    rw [hmsgList] at ha
    simp only [innerProof, q1, q2]
    exact ⟨o.cls.val, mem_bytes hr.2.2.1.1, p.y, hy, by rw [hln, hs], adm, cuts, salt, com, hbm,
      congrArg Digest.ofWords (funext fun i => (hwords i i.2).symm), opened, ha⟩

theorem names_spec {F : Mod.Scheme.Fixed Nw} {T} {o : Sub} {w} (ht : Taken T o.list) (hr : Outer.Relation F (o.claim F T) w) {c}
    (hc : c < innerCount o.cls) (hs : shape o.cls = classOf o.list.length)
    (h4 : (classOf o.list.length).Step4 o.list.length (o.entry c)) {e} (he : o.inner e = c) (ch A) :
    Names T ⟨o.list, o.salt, o.entry c, o.messages c, ch, A⟩ ((o.indices c).image fun j => addr (key o.list j)) (o.signer e) := by
  refine ⟨ht, h4, fun m hm => (hr.2.2.2.1 c hc).2.2 m ?_, by rw [Sub.indices, hs], fun i hi => ?_⟩
  · rw [names_claim F T o]; exact hm
  · rw [Sub.signer, idx_addr ht.1 (named_lt h4 hi), he, Sub.message, hs]

theorem Proof.fidelity : Fidelity := by
  intro F₀ file P sol b S ⟨hP, hk, _⟩ h ⟨o, w, e⟩ ⟨⟨hreg, htaken⟩, hrel, hmem⟩
  dsimp only at hreg htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hs, hc, hj, hm, h4⟩ := leaf_spec _ h.table o hl hr hp
  have names := names_spec htaken hr hc hs h4 rfl
  refine ⟨mem_image.2 ⟨j, hj, rfl⟩, ?_, ?_, ?_⟩
  · refine card_image_le.trans (card_image_le.trans (h4.2.2.2.trans ?_))
    have : 2 ^ (classOf o.list.length).ln ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right two_pos (Mod.Indices.class_all.1 _ (short hl)).2.1
    show 2 ^ _ - 64 ≤ 4096
    omega
  · refine ((names idle []).2.2.2.2 j (hs ▸ hj)).trans (congrArg (Prod.mk _) ?_)
    rw [← hs]; exact hm
  · rcases three_cases hP hk hl hr hc hs with a | a | a
    · exact .inl ⟨hreg, hfit, names _ _, a⟩
    · refine .inr (.inl ?_)
      simp only [Layers.Collides, layers]
      exact (clash_iff _).1 a
    · refine .inr (.inr ?_)
      simp only [Layers.Misfolds, layers]
      exact a

theorem Proof.below : Below := fun F₀ file P sol b S Z h =>
  let s := splits _ _ _ _ _ Z (fidelity F₀ file P sol b S h)
  ⟨s.1, (s.2.2 ⊤ (moduleBinds Addr)).trans (by rw [wide_top, zero_add])⟩

theorem Proof.joined : Joined := fun F₀ file P sol b S U n A hs h hA =>
  (headline _ sol hs b S U n A hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ =>
    add_le_add le_rfl (below F₀ file P sol b S _ h).1))

theorem Proof.joinedQuantum : JoinedQuantum := by
  intro F₀ file P sol b S U W _ K F G i g A q d n a e ha he hs h hA M aim
  exact (@headlineQuantum _ sol hs b S U W _ K i g A q d n a e ha he hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ =>
    add_le_add le_rfl (below F₀ file P sol b S _ h).1))

/-! ## The three cases are the bad event -/

theorem entry_residues (G : Digest.KeyMatrix) (t : Digest.Row) (c : Fin 2) (u : Fin 256) :
    G t c u = (Mod.entry Mod.pinned (residues G) t.number c u : ℤ) := by
  have lt (x : ZMod Digest.P) : x.val % RingPair.P = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
  have back (x : ZMod Digest.P) : x = (((Fin.ofNat RingPair.P x.val).val : ℤ) : ZMod Digest.P) := by
    rw [Fin.val_ofNat, lt, Int.cast_natCast, ZMod.natCast_zmod_val]
  rcases t with t | r
  · rw [Mod.entry, if_pos (show Digest.Row.number (.inl t) < Mod.pinned.k from t.2), Mod.grid, dif_pos ⟨t.2, c.2⟩, Mod.int,
      dif_pos u.2]
    exact back _
  · have h2 : Digest.Row.number (.inr r) - Mod.pinned.k = r.val := Nat.add_sub_cancel_left ..
    rw [Mod.entry, if_neg (show ¬ Digest.Row.number (.inr r) < Mod.pinned.k from not_lt.2 (Nat.le_add_right ..)), h2,
      Mod.grid, dif_pos ⟨r.2, c.2⟩, Mod.int, dif_pos u.2]
    exact back _

theorem opens_injOn {A : Type} [DecidableEq A] {s : Finset ℕ} {f : ℕ → A} (inj : Set.InjOn f s) {M : A → Digest.KeyMatrix}
    {D X} (h : Digest.Opens (fun j => M (f j)) s D X) :
    ∃ Y, Digest.Opens M (s.image f) D Y ∧ ∀ j ∈ s, Y (f j) = X j := by
  let Y : A → Digest.Digits := fun α => if h : ∃ j ∈ s, f j = α then X h.choose else 0
  have hY : ∀ j ∈ s, Y (f j) = X j := fun j hj => by
    have h : ∃ i ∈ s, f i = f j := ⟨j, hj, rfl⟩
    simp only [Y, dif_pos h]
    rw [inj h.choose_spec.1 hj h.choose_spec.2]
  obtain ⟨hin, τ, hτ⟩ := h
  refine ⟨Y, ⟨fun α hα => ?_, τ, fun t g hu => ⟨(hτ t g hu).1, ?_⟩⟩, hY⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hα
    rw [hY j hj]; exact hin j hj
  · rw [(hτ t g hu).2, sum_image inj]
    exact congrFun (congrFun (sum_congr rfl fun j hj => by rw [hY j hj]) t) g

/-- A good table on the registered rows of an entry opens the digest over the entry's addresses, with valid signatures. -/
theorem opens_of_good {F : Mod.Scheme.Fixed Nw} (he : F.eA = expand) {T} {π : InnerProof} {places signer}
    (hn : Names T π places signer) {R words table}
    (hD : Mod.Derived Mod.pinned F.eA (shard F (keys π.list) (mats T π.list) π.entry.t)
      ⟨R, π.entry.bm, gives π.messages π.entry.bm, words⟩)
    (hG : Mod.Good Mod.pinned ⟨R, π.entry.bm, gives π.messages π.entry.bm, words⟩ table) (b : Bound) :
    ∃ X, (moduleDigest Addr).Opens T places (Digest.ofWords fun i => words i) X ∧ ∀ β ∈ places,
      Valid (mldsa65 real b) (signer β).1 (signer β).2 (signatureOf real (signer β).1 (signer β).2 (X β)) := by
  obtain ⟨⟨hl, hkeys⟩, h4, -, rfl, hsig⟩ := hn
  set s := classOf π.list.length with hs
  set t := π.entry.t
  have posn : ∀ o ∈ π.entry.bm, o < s.H ∧ s.index t o < π.list.length := fun o ho =>
    Class.lt_indices.1 (h4.2.1 o ho)
  have mem : ∀ o ∈ π.entry.bm, key π.list (s.index t o) ∈ keys π.list := fun o ho => by
    rw [key_eq (posn o ho).2]; exact List.getElem_mem _
  have pk : ∀ o ∈ π.entry.bm, (shard F (keys π.list) (mats T π.list) t).pk o = key π.list (s.index t o) := fun o ho => by
    simp only [shard, Class.reg, keys_length, ← hs]
    rw [if_pos (h4.2.1 o ho), key_eq (posn o ho).2]; exact List.getD_eq_getElem _ _ _
  have mat : ∀ o ∈ π.entry.bm, (shard F (keys π.list) (mats T π.list) t).M o =
      Mod.entry Mod.pinned (residues (matrices T (addr (key π.list (s.index t o))))) := fun o ho => by
    simp only [shard, Class.reg, keys_length, ← hs]
    rw [if_pos (h4.2.1 o ho), key_eq (posn o ho).2, List.getD_eq_getElem _ _ (by rw [mats, List.length_map, keys_length]; exact (posn o ho).2)]
    simp only [mats, List.getElem_map]
  have inj : Set.InjOn (fun o => addr (key π.list (s.index t o))) π.entry.bm := fun o ho o' ho' e =>
    index_inj s t ((idx_addr hl (posn o ho).2).symm.trans
      ((congrArg (fun β => ((keys π.list).map addr).idxOf β) e).trans (idx_addr hl (posn o' ho').2)))
  have wit := (Mod.table_all _ _ _ _ _ (show 0 < 2 by norm_num) hD hG).2
  have op := Table.opens wit (fun o => matrices T (addr (key π.list (s.index t o)))) fun o ho r c u =>
    (entry_residues _ r c u).trans (by rw [mat o ho])
  obtain ⟨Y, h1, h2⟩ := opens_injOn (M := matrices T) inj op
  rw [Class.named, image_image]
  refine ⟨Y, ⟨fun α hα => ?_, by convert h1 using 2; rfl⟩, fun β hβ => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 hα
    exact (hkeys _ (mem o ho)).1
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 hβ
    have ends := (hkeys _ (mem o ho)).2
    have := Table.valid hD hG ho (b := reach real (key π.list (s.index t o)))
      (A := (expandA ml65 real ends.choose _).get ends.choose_spec)
      (by rw [pk o ho, reach, dif_pos ends, Option.some_get])
      (by rw [pk o ho, he]; rw [← Built.Std.pkDecode_fst]; funext k m i; exact dif_pos ends)
    rw [pk o ho] at this
    simp only [Function.comp]
    rw [hsig _ (mem_image.2 ⟨o, ho, rfl⟩), h2 o ho, Class.offset_index (posn o ho).1]
    exact this

theorem bad_of_runs (hP : Passed file P) (hk : Set.InjOn (names F₀) {b | b ∈ bytes}) (he : F₀.eA = expand) {T}
    {π : InnerProof} {places signer digest} (hn : Names T π places signer) (hr : Runs F₀ file P sol T π digest) (b : Bound)
    (hno : ¬ ∃ X, (moduleDigest Addr).Opens T places digest X ∧ ∀ β ∈ places,
      Valid (mldsa65 real b) (signer β).1 (signer β).2 (signatureOf real (signer β).1 (signer β).2 (X β))) :
    Bad F₀ file (asked limbs (calls F₀ file P sol T π.list π.salt π.calls)) := by
  have ok := (systems_ok (names F₀) file P hP hk).1
  obtain ⟨c, hc, y, hy, hln, adm, -, salt, com, hbm, hdig, opened, ha⟩ := hr
  have hys : y ∈ pinnedSystems F₀ file := List.mem_filterMap.2 ⟨c, hc, hy⟩
  have hkind := Mod.Fidelity.kindOf_eq ok hys adm
  have leaf : (proofs F₀ file).inner π.chain.start := fun h => by
    change (innerReader _ doms).head _ = none at h
    rw [head_eq hkind] at h; cases h
  refine .inr ⟨_, ha, (if_pos leaf).mpr fun holds => hno ?_⟩
  obtain ⟨f1, f2, f3, -⟩ := fixed_fields F₀ file P sol
  obtain ⟨y', x', -, hx, hk', hl', -⟩ := system_parts hc hy
  have agree : ∀ c ∈ regCells limbs (fixed F₀ file P sol) (keys π.list) (mats T π.list) π.salt,
      Shown.Agrees limbs (asked limbs (calls F₀ file P sol T π.list π.salt π.calls)) c := fun c hc => by
    refine Built.agrees_asked ?_
    have := regCells_length limbs (fixed F₀ file P sol) (keys π.list) (mats T π.list) π.salt
    rw [calls, List.take_append, List.take_of_length_le (this.trans (Nat.sub_le _ _))]
    exact List.mem_append_left _ hc
  have he' := f2.trans he
  generalize asked limbs (calls F₀ file P sol T π.list π.salt π.calls) = D at *
  generalize fixed F₀ file P sol = F at *
  have C := called_of (F := F) (ms := mats T π.list) (σ := π.salt) (D := D)
    (fun i => by rw [f3, regCall_congr f1 f2]) ok hys hx hk' (hl' ▸ hln) (by decide) hn.1.1 agree
  obtain ⟨a, -, hg⟩ := holds _ (Option.mem_def.2 (head_eq hkind)) _
    ((isC0_msgList _ _ _ _ _ _).1 (C.words _ _ adm salt com).2)
  have msgList := Shown.End.texts_val _ hn.2.2.1
  have good : Mod.Good Mod.pinned ⟨_, (headAt y.kind π.chain.start).bm,
    gives ((texts π.messages).map Subtype.val) (headAt y.kind π.chain.start).bm, (headAt y.kind π.chain.start).words⟩ _ := hg.1
  rw [hbm, msgList] at good
  rw [hdig]
  exact opens_of_good he' hn (C.derived _ _ _ _ fun i _ => msgList ▸ End.gives_short _ _ _) good b

theorem bad_of_folds (hP : Passed file P) (hk : Set.InjOn (names F₀) {b | b ∈ bytes}) {cs π} {c : Evaluation}
    (h : Folds F₀ file cs π c) (hold : ClaimFold.Holds c.2.1 c.2.2) (no : ∃ c ∈ cs, ¬ ClaimFold.Holds c.2.1 c.2.2) :
    Bad F₀ file (asked limbs π.calls) := by
  have ok := (systems_ok (names F₀) file P hP hk).1
  obtain ⟨other, tied, u, hu, f, had, rfl, todo, v, hv, rfl⟩ := h
  obtain ⟨c, hc, no⟩ := no
  refine .inr ⟨⟨π.chain, π.messages, default, fun _ => none⟩,
    ⟨tied, u, hu, (if_neg other).mpr ⟨f, had, todo, v, hv, hold⟩⟩, (if_neg other).mpr ⟨f, had, ?_⟩⟩
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc
  by_contra none
  refine no ((Inner.all_true_iff ((fold_ok_game ok).systems _ had.2.1).1 _).2 (fun c hc => ⟨?_, fun i hi => ?_⟩) j)
  · by_contra h; exact none ⟨c, hc, .inl h⟩
  · by_contra h; exact none ⟨c, hc, .inr ⟨i, hi, h⟩⟩

theorem native_calls (T) {o : Sub} {w c} : ((native F₀ file P sol 0 o w c).elim [] fun q => playCells q.toPlay) =
    (native F₀ file P sol T o w c).elim [] fun q => playCells q.toPlay := by
  cases hy : system (names F₀) file o.cls.val with
  | none => simp only [native, hy, Option.map_none, Option.elim_none]
  | some y =>
    rw [native, native, hy, bundle_claim (fixed F₀ file P sol) T o 0 w]
    generalize (o.claim (fixed F₀ file P sol) 0).bundle w = z
    simp only [Option.map_some, Option.elim_some, playCells, End.play, Built.chained, regCall]

theorem Proof.events : Events := by
  intro F₀ file P sol b S ⟨hP, hk, he⟩ F L
  rintro p ⟨o, w, e⟩ x (⟨h, hno⟩ | h | h)
  · have := bad_of_runs hP hk he h.2.2.1 h.2.2.2 b hno
    exact (congrArg (fun A => Bad F₀ file (asked limbs (calls F₀ file P sol p.1 o.list o.salt A)))
      (native_calls p.1)).mp this
  · refine .inl ((clash_iff _).2 ?_)
    simp only [L, Layers.Collides, layers] at h
    exact h
  · have := bad_of_folds hP hk h.1 h.2.1 h.2.2
    obtain ⟨c, hc, -⟩ := h.2.2
    change c ∈ (foldRun F₀ file P sol p.1 o w e).1 at hc
    change Bad F₀ file (asked limbs (foldRun F₀ file P sol p.1 o w e).2.1.calls) at this
    unfold foldRun at hc this
    dsimp only at hc this
    generalize (native F₀ file P sol p.1 o w (o.inner e)) = r at hc this
    rcases r with _ | r
    · cases hc
    · rw [Option.bind_some] at hc this
      generalize (foldReader (pinnedSystems F₀ file)).fold r.fold.start = f at hc this
      rcases f with _ | f
      · cases hc
      · exact this

theorem Proof.idealHash : IdealHash := by
  intro F₀ file hP hk Mem _ _ _ k A ψ q d n hA hψ
  have ok := tested_of_tables (names F₀) file hP hk
  have h := inner_end Shown.sorts _ _ Mem (innerReader _ doms) (foldReader _) (Shown.base doms) stream_uniform
    (inner_ok ok) (fold_ok ok)
  have pos : (0 : ℚ) ≤ InnerGame.nums.κ := by simp [InnerGame.nums, FoldGame.tableOne]
  have h2 := h.2 k (fun _ _ => InnerGame.nums.κ) A ψ q d n
    ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (h.1.lines ch).2 hr.2.1⟩ hA hψ
  have luck : A.lucky ψ (fun _ _ => InnerGame.nums.κ) ≤ n / 2 ^ 218 :=
    (lucky_le_calls pos (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by
      simp [InnerGame.nums, FoldGame.tableOne]; ring))
  refine ⟨fun hq => (h2.2 hq).trans (add_le_add luck le_rfl), fun a e ha he => (h2.1 a e ha he).trans ?_⟩
  generalize A.lucky ψ (fun _ _ => InnerGame.nums.κ) = x at luck
  generalize InnerGame.nums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

end Aggregate.Built
