import Aggregate.Circuit.Proof.Fidelity.BuiltReg
import Aggregate.High.Proof.Layers
import Aggregate.RingForm.Proof.Form
import Aggregate.RingForm.Statement.Circuit
open Aggregate.Iop.Entries Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists Aggregate.RingForm.Proof

/-! # The ring form: fidelity and events, from what the circuit forces -/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Form Aggregate.Iop.KeyLists.Form Digest.Family
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked value)
open Aggregate.Iop.Entries (Entry Call gives classOf)
open Common (Bytes)
open Fips204 (real Bound expandA ml65)

variable {F₀ : Fixed Nw} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert} {sol : Solver}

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

/-! ## Lists, entries and pairs -/

variable {l : Lst}
theorem keys_nodup (h : ¬ Refuses l) : (keys l).Nodup := by_contra fun a => h (.inr (.inr (.inl a)))
theorem addr_nodup (h : ¬ Refuses l) : ((keys l).map addr).Nodup :=
  by_contra fun a => h (.inr (.inr (.inr (.inr (.inl a)))))
theorem key_eq {j : ℕ} (hj : j < l.length) : key l j = (keys l)[j]'(keys_length ▸ hj) := List.getD_eq_getElem _ _ _
theorem idx_key (h : ¬ Refuses l) {j : ℕ} (hj : j < l.length) : (keys l).idxOf (key l j) = j := by
  rw [key_eq hj]; exact (keys_nodup h).idxOf_getElem _ _
theorem idx_addr (h : ¬ Refuses l) {j : ℕ} (hj : j < l.length) : ((keys l).map addr).idxOf (addr (key l j)) = j := by
  have := (addr_nodup h).idxOf_getElem j (by rw [List.length_map, keys_length]; exact hj)
  rwa [List.getElem_map, ← key_eq hj] at this

theorem kOf_eq (F : Fixed Nw) (b : Cls) : kOf b = (KeyLists.each F).k b := rfl

variable (F : Fixed Nw) (T : Table) (o : Sub)

theorem seats_claim (h : ¬ Refuses o.list) : listSize (o.claim F T).com = o.list.length :=
  (build_reads Nw F 0x77 o.list (pairs T o.list) o.salt (by decide) (by norm_num) h).1

theorem pairList_mem {s : Shape} {k : ℕ} {es : ℕ → Entry} {call : Entries.Call} {p : ℕ × _root_.Common.Bytes}
    (h : p ∈ pairList s k es call) : p ∈ call.pairs s k es := by
  cases call with
  | each pairLists => exact List.mem_flatten.1 h
  | one M =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, hc, hi⟩ := mem_biUnion.1 ((mem_sort _).1 hi)
    exact ⟨⟨c, mem_range.1 hc, hi⟩, rfl⟩

/-- An asserted pair has its index in the inner proof that the scheme names for it, with its message. -/
theorem leaf_spec (h : ¬ Refuses o.list) {w} (hr : Outer.Relation F (o.claim F T) w) {j m} (hp : (j, m) ∈ o.pairs) :
    let c := o.leaf (key o.list j, m)
    o.shape = classOf o.list.length ∧ c < kOf o.cls ∧ j ∈ o.indices c ∧ o.message c j = m ∧
      (o.entry c).Step4 o.shape o.list.length := by
  obtain ⟨hc, ⟨h1, -, h4, h5⟩, ⟨-, hs, -⟩, -⟩ := hr
  have n := seats_claim F T o h
  have hsh : o.shape = classOf o.list.length := by rw [Sub.shape, show o.shown = _ from hc, n]
  have hsh' : (KeyLists.each F).shape o.cls = o.shape := by rw [hsh, ← n]; exact hs
  rw [n] at h1 h4 hs
  rw [← kOf_eq] at h4 h5
  change ∀ c < kOf o.cls, (o.entry c).Step4 ((KeyLists.each F).shape o.cls) o.list.length at h4
  change Call.Step5 ((KeyLists.each F).shape o.cls) (kOf o.cls) o.entry o.call at h5
  rw [hsh'] at h4 h5
  obtain ⟨c, hc, t, ht, hj, hm⟩ := index_pairs _ _ _ _ _ j m h1 h5 (pairList_mem hp)
  have hH : t < o.shape.H := (Shape.lt_indices.1 ((h4 c hc).2.1 t ht)).1
  have hjl : j < o.list.length := hj ▸ (Shape.lt_indices.1 ((h4 c hc).2.1 t ht)).2
  have mem : o.leaf (key o.list j, m) ∈ {c | c < kOf o.cls ∧ j ∈ o.indices c ∧ o.message c j = m} := by
    rw [Sub.leaf, idx_key h hjl]
    refine Nat.sInf_mem ⟨c, hc, mem_image.2 ⟨t, ht, hj⟩, ?_⟩
    rw [Sub.message, Sub.roll, ← hj, Shape.offset_index hH]; exact hm
  exact ⟨hsh, mem.1, mem.2.1, mem.2.2, h4 _ mem.1⟩

theorem Proof.weighted : Weighted := fun F b S t m U M => Silent.tallied _ U _ M fun T s l o w ⟨_, ht, _⟩ hr => by
  change Sub at o
  have hfit : S.fits s (keys o.list) o.salt := by_contra fun a =>
    empty_fails F _ w (by have := hr; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation F (o.claim F T) w := by have := hr; simp only [form, if_pos hfit] at this; exact this
  have lt : ∀ j ∈ (o.pairs.map Prod.fst).toFinset, j < o.list.length ∧ ∃ m, (j, m) ∈ o.pairs := fun j hj => by
    obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨-, -, hj, -, h4⟩ := leaf_spec F T o ht hr hp
    obtain ⟨t, ht', e⟩ := mem_image.1 hj
    exact ⟨e ▸ (Shape.lt_indices.1 (h4.2.1 t ht')).2, m, hp⟩
  refine Silent.Proof.sum_signed (F := form F b S) o (key o.list)
    (fun i hi j hj e => by rw [← idx_key ht (lt i hi).1, e, idx_key ht (lt j hj).1]) fun j hj => ⟨?_, ?_,
      let ⟨m, hp⟩ := (lt j hj).2; ⟨_, List.mem_map.2 ⟨(j, m), hp, rfl⟩, rfl⟩⟩
  · exact ((congrArg (weightOf · j) hr.1).trans (weight_build F ht _ _ (lt j hj).1)).trans (by simp only [tally, idx_key ht (lt j hj).1])
  · show key o.list j ∈ (keys o.list).toFinset
    exact List.mem_toFinset.2 (key_eq (lt j hj).1 ▸ List.getElem_mem _)

theorem names_spec {F : Fixed Nw} {T} {o : Sub} {w} (ht : Taken T o.list) (hr : Outer.Relation F (o.claim F T) w) {c}
    (hs : o.shape = classOf o.list.length) (h4 : (o.entry c).Step4 o.shape o.list.length) {e} (he : o.leaf e = c)
    (ch A) :
    Names T ⟨o.list, o.salt, o.entry c, o.roll c, ch, A⟩ ((o.indices c).image fun j => addr (key o.list j))
      (o.signer e) := by
  refine ⟨ht, hs ▸ h4, fun m hm => Outer.roll_short hr.2.1.2.1 _ _ m hm, by rw [Sub.indices, hs], fun j hj => ?_⟩
  have hj' : j < o.list.length := by
    rw [← hs] at hj
    obtain ⟨t, ht', rfl⟩ := mem_image.1 hj
    exact (Shape.lt_indices.1 (h4.2.1 t ht')).2
  rw [Sub.signer, idx_addr ht.1 hj', he, Sub.message, hs]

theorem chained_congr {β : Type} {p p' : Shown.Play β} (hy : p.y = p'.y) (hc : p.c = p'.c)
    (hs : p.call.salt = p'.call.salt) (hσ : p.σ = p'.σ) (hu : p.u = p'.u) (hl : p.inner = p'.inner)
    (hr : p.msgList = p'.msgList) :
    (Built.chained p).inner = (Built.chained p').inner ∧
      Built.playCells (Built.chained p) = Built.playCells (Built.chained p') := by
  simp only [Built.chained, Built.playCells, hy, hc, hs, hσ, hu, hl, hr]
  exact ⟨trivial, trivial⟩

theorem entries_claim (F : Fixed Nw) (T : Table) (o : Sub) : (o.claim F T).entries = o.entry := by
  funext c; simp only [Outer.Claim.entries, Sub.claim, Sub.entry]

theorem bundle_claim (F : Fixed Nw) (T T' : Table) (o : Sub) (w) :
    (o.claim F T).bundle F w = (o.claim F T').bundle F w := by
  rw [Outer.Claim.bundle, Outer.Claim.bundle, Outer.Claim.names, Outer.Claim.names, entries_claim, entries_claim]
  simp only [Outer.Claim.cls, Outer.Claim.acc, Sub.claim]

theorem innerProof_any (T T' : Table) (o : Sub) (w e) :
    innerProof F₀ file P sol T o w e = innerProof F₀ file P sol T' o w e := by
  simp only [innerProof, native, bundle_claim (fixed F₀ file P sol) T T' o w]
  generalize (o.claim (fixed F₀ file P sol) T').bundle _ w = z
  cases Pinned.system (Pinned.names F₀) file o.cls.val with
  | none => simp only [Option.map_none, Option.elim_none]
  | some y =>
    obtain ⟨a1, a2⟩ := chained_congr (β := Pinned.Rest) (p := Shown.play (fixed F₀ file P sol) o.list
        (pairs T o.list) (o.claim (fixed F₀ file P sol) T).com z (o.leaf e)
        ⟨none, 0, 0⟩ y (Tie.placement (P o.cls.val) y.whole.2)
        (Built.regCall limbs F₀ (keys o.list) (pairs T o.list) o.salt)
        (fun t => (Built.tree F₀ (keys o.list) (pairs T o.list) o.salt t).rows) idle idle)
      (p' := Shown.play (fixed F₀ file P sol) o.list
        (pairs T' o.list) (o.claim (fixed F₀ file P sol) T').com z (o.leaf e)
        ⟨none, 0, 0⟩ y (Tie.placement (P o.cls.val) y.whole.2)
        (Built.regCall limbs F₀ (keys o.list) (pairs T' o.list) o.salt)
        (fun t => (Built.tree F₀ (keys o.list) (pairs T' o.list) o.salt t).rows) idle idle)
      (by simp only [Shown.play]) (by simp only [Shown.play])
      (by simp only [Built.regCall, Shown.play]) (by simp only [Shown.play])
      (by simp only [Shown.play]) (by simp only [Shown.play]) (by simp only [Shown.play])
    simp only [Option.map_some, Option.elim_some, a1, a2]

theorem fidelity_of (hF : Forces) : Fidelity := by
  intro F₀ file P sol b S hP h ⟨o, w, e⟩ ⟨⟨hreg, htaken⟩, hrel, hmem⟩
  dsimp only at hreg htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hs, hc, hj, hm, h4⟩ := leaf_spec _ h.table o hl hr hp
  have names := names_spec htaken hr hs h4 rfl
  refine ⟨mem_image.2 ⟨j, hj, rfl⟩, ?_, ?_, ?_⟩
  · refine card_image_le.trans (card_image_le.trans (h4.2.2.2.trans ?_))
    have : 2 ^ (classOf o.list.length).ln ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right two_pos (index_class.1 _ (short hl)).2.1
    rw [hs]
    show 2 ^ _ - 16 ≤ 4096
    omega
  · exact ((names idle []).2.2.2.2 j (hs ▸ hj)).trans (congrArg (Prod.mk _) (by rw [← hs]; exact hm))
  · rcases hF F₀ file P sol hP h.table o w (key o.list j, m) htaken hr hc with a | a | a
    · refine .inl ⟨hreg, hfit, names _ _, ?_⟩
      show Runs F₀ file h.table (innerProof F₀ file P sol anyTable o w (key o.list j, m))
        (Ring.read (shownWords (fixed F₀ file P sol) o.cls w (o.leaf (key o.list j, m))))
      rw [show innerProof F₀ file P sol anyTable o w (key o.list j, m) =
        innerProof F₀ file P sol h.table o w (key o.list j, m) from innerProof_any _ _ _ _ _]
      exact a
    · refine .inr (.inl ?_)
      simp only [Layers.Collides, layers]
      exact (clash_iff _).1 a
    · refine .inr (.inr ?_)
      simp only [Layers.Misfolds, layers]
      exact a

theorem below_of (hF : Forces) : Below := fun F₀ file P sol b S Z h =>
  let s := splits _ _ _ _ _ Z (fidelity_of hF F₀ file P sol b S h)
  ⟨s.1, (s.2.2 _ decodes.1).trans (add_le_add decodes.2 le_rfl)⟩

theorem joined_of (hF : Forces) : Joined := fun F₀ file P sol b S U n A hs h hA =>
  (headline _ sol hs b S U n A hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl
    (below_of hF F₀ file P sol b S _ h).1))

/-! ## A good table opens the digest -/

theorem half_values (G : KeyMatrix (ring 4096)) {x : ℕ} (hx : x < 4096) :
    KeyLists.half (values G) 0 x = Ring.upper G x ∧ KeyLists.half (values G) 4096 x = Ring.lower G x := High.half_values G hx

/-- A good table on the registered rows of an entry opens the digest over the entry's addresses, with valid signatures. -/
theorem opens_of_good (he : F₀.eA = Aggregate.Built.expand) {T} {π : InnerProof} {places signer}
    (hn : Names T π places signer) {R clear table}
    (hD : Decode.Derived F₀.eA (Built.shard F₀ (keys π.list) (pairs T π.list) π.entry.t)
      ⟨R, π.entry.bm, gives π.roll π.entry.bm, clear⟩)
    (hG : Decode.InnerStmt.Good ⟨R, π.entry.bm, gives π.roll π.entry.bm, clear⟩ table) (b : Bound) :
    ∃ X, digest.Opens T places (Ring.read (limit := 4096) clear) X ∧ ∀ β ∈ places,
      Valid (mldsa65 real b) (signer β).1 (signer β).2
        (signatureOf real (signer β).1 (signer β).2 (spread (limit := 4096) (X β))) := by
  obtain ⟨⟨hl, hkeys⟩, h4, -, rfl, hsig⟩ := hn
  rw [keys, Built.shard_eq (F := F₀) rfl] at hD
  set s := classOf π.list.length with hs
  set t := π.entry.t
  have posn : ∀ o ∈ π.entry.bm, o < s.H ∧ s.index t o < π.list.length := fun o ho =>
    Shape.lt_indices.1 (h4.2.1 o ho)
  have mem : ∀ o ∈ π.entry.bm, key π.list (s.index t o) ∈ keys π.list := fun o ho => by
    rw [key_eq (posn o ho).2]; exact List.getElem_mem _
  have pr : ∀ o ∈ π.entry.bm, (pairs T π.list).getD (s.index t o) 0 =
      values (Streams.matrices source T (addr (key π.list (s.index t o)))) := fun o ho => by
    rw [key_eq (posn o ho).2, List.getD_eq_getElem _ _ (by rw [pairs, List.length_map, keys_length]; exact (posn o ho).2)]
    simp only [pairs, List.getElem_map]
  have row : ∀ o ∈ π.entry.bm, let S := (roster F₀ π.list (pairs T π.list)).reg s t
      S.pk o = key π.list (s.index t o) ∧ S.a o = KeyLists.half ((pairs T π.list).getD (s.index t o) 0) 0 ∧
        S.b o = KeyLists.half ((pairs T π.list).getD (s.index t o) 0) 4096 := fun o ho =>
    ⟨if_pos (h4.2.1 o ho), if_pos (h4.2.1 o ho), if_pos (h4.2.1 o ho)⟩
  have inj : Set.InjOn (fun o => addr (key π.list (s.index t o))) π.entry.bm := fun o ho o' ho' e => by
    have := (idx_addr hl (posn o ho).2).symm.trans
      ((congrArg (fun β => ((keys π.list).map addr).idxOf β) e).trans (idx_addr hl (posn o' ho').2))
    rw [← Shape.offset_index (t := t) (posn o ho).1, this, Shape.offset_index (posn o' ho').1]
  have op := Ring.opens_read π.entry.bm (fun o => Streams.matrices source T (addr (key π.list (s.index t o))))
    (fun o => Decode.blk (table (Decode.InnerStmt.slot ⟨R, π.entry.bm, gives π.roll π.entry.bm, clear⟩ o)))
    (fun k => Decode.blk (table k)) clear R
    (fun h hh j hj k hk u hu => by
      have := hD.pairs h hh j hj k hk u hu
      have e := half_values (Streams.matrices source T (addr (key π.list (s.index t j)))) (x := 16 * u + k) (by omega)
      simp only [Decode.part, (row j hj).2.1, (row j hj).2.2, pr j hj] at this
      exact ⟨this.1.trans (congrArg (· % _) e.1), this.2.trans (congrArg (· % _) e.2)⟩) hG.2.1 hG.2.2
  obtain ⟨Y, h1, h2⟩ := High.opens_image (M := Streams.matrices source T) inj op
  rw [Entry.indices, image_image]
  refine ⟨Y, ⟨fun α hα => ?_, by convert h1 using 2; rfl⟩, fun β hβ => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 hα
    exact (hkeys _ (mem o ho)).1
  · obtain ⟨o, ho, rfl⟩ := mem_image.1 hβ
    have ends := (hkeys _ (mem o ho)).2
    have := High.valid hD hG ho (b := reach real (key π.list (s.index t o)))
      (A := (expandA ml65 real ends.choose _).get ends.choose_spec)
      (by rw [(row o ho).1, reach, dif_pos ends, Option.some_get])
      (by rw [(row o ho).1, he]; rw [← Built.Std.pkDecode_fst]; funext k m i; exact dif_pos ends)
    rw [(row o ho).1] at this
    simp only [Function.comp]
    rw [hsig _ (mem_image.2 ⟨o, ho, rfl⟩), h2 o ho, Shape.offset_index (posn o ho).1, Ring.spread_digits]
    exact this

theorem events_of (hO : Outside) : Events := by
  intro F₀ file P sol b S hP F L
  have hT : Tabled F₀ file := ⟨fun b hb => (hP.1 b hb).2.1, hP.2.1⟩
  rintro p ⟨o, w, e⟩ x (⟨h, hno⟩ | h | h)
  · by_contra no
    have same : (innerProof F₀ file P sol anyTable o w e).calls = (innerProof F₀ file P sol p.1 o w e).calls :=
      congrArg InnerProof.calls (innerProof_any _ _ _ _ _)
    obtain ⟨clear, table, hD, hG, hd⟩ := (hO F₀ file hT).1 _ _ _ h.2.2.1.1 h.2.2.1.2.2.1 h.2.2.2 fun a => no
      ((congrArg (fun A => Bad F₀ file (asked limbs (calls F₀ p.1 o.list o.salt A))) same).mp a)
    refine hno ?_
    rw [show x.digest = Ring.read (limit := 4096) clear from hd]
    exact opens_of_good hP.2.2 h.2.2.1 hD hG b
  · refine .inl ((clash_iff _).2 ?_)
    simp only [L, Layers.Collides, layers] at h
    exact h
  · have := _root_.mt ((hO F₀ file hT).2 _ _ _ h.1 h.2.1) fun all => h.2.2.elim fun c hc => hc.2 (all c hc.1)
    rw [not_not] at this
    obtain ⟨c, hc, -⟩ := h.2.2
    change c ∈ (foldRun F₀ file P sol p.1 o w e).1 at hc
    change Bad F₀ file (asked limbs (foldRun F₀ file P sol p.1 o w e).2.1.calls) at this
    unfold foldRun at hc this
    dsimp only at hc this
    generalize (native F₀ file P sol p.1 o w (o.leaf e)) = r at hc this
    rcases r with _ | r
    · cases hc
    · rw [Option.bind_some] at hc this
      generalize (Shown.foldReader (systems' F₀ file)).fold r.fold.start = f at hc this
      rcases f with _ | f
      · cases hc
      · exact this

end Aggregate.RingForm
