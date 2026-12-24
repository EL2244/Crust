import Gyre.Party.Proof.NamingDefs
import Gyre.Party.Proof.HonestStartTest
import Gyre.Party.Proof.HonestParts
/-! # Naming: the dealing of an honest party, with objections in the list -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
variable {O : Oracles} {K : Cast} {i l : ℕ}

/-- The batch has its form, and all keys of its list are valid. -/
structure Fit (O : Oracles) (K : Cast) : Prop where
  (whole : Whole O) (sane : Sane K.B) (links : ∀ l ∈ K.L, O.validKey (K.x.who.linkKey l))
  (spare : ∀ l ∈ K.L, O.validKey (K.B.spare.getD (K.L.idxOf l) []))
def sealOf (O : Oracles) (K : Cast) (i l : ℕ) : Bytes := if (l, i) ∈ K.B.objections then K.B.fresh O (K.seed O i) i l else K.sealed O i l
def parcelOf (O : Oracles) (K : Cast) (i l : ℕ) : Bytes := if l = i then [] else sealOf O K i l ++ O.keyName (K.key O i l) K.B.sid i l ++
  if l ∈ K.B.seeded i then [] else pack (List.zipWith (· - ·) (K.point O i l) (K.stream O i l))
def digestsOf (O : Oracles) (K : Cast) (i : ℕ) : Bytes := K.L.flatMap fun l => O.digest 16 (parcelOf O K i l)
def sumsOf (O : Oracles) (K : Cast) (i : ℕ) : List Fq :=
  (K.B.seeded i).flatMap fun l => List.ofFn (total (K.B.gamma O i (digestsOf O K i)) (K.stream O i l))
theorem parcels_eq (i : ℕ) : (K.deal O i).parcels = K.L.map (parcelOf O K i) := by
  simp only [Cast.deal, Batch.deal, Batch.seals, ← List.map_prod_left_eq_zip, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  by_cases e : l = i
  · simp [e, parcelOf]
  · simp only [Function.comp, e, if_false, parcelOf]; rfl
theorem header_eq (i : ℕ) : (K.deal O i).header = digestsOf O K i ++ pack (sumsOf O K i) := by
  have : (K.deal O i).parcels.flatMap (O.digest 16) = digestsOf O K i := by rw [parcels_eq, List.flatMap_map]; rfl
  rw [sumsOf, ← this]
  simp only [Cast.deal, Batch.deal, List.flatMap_map, Cast.stream, Cast.key]
namespace Fit
variable (h : Fit O K)
include h
theorem seeded (hi : i ∈ K.L) : (K.B.seeded i).length = K.B.f + 1 :=
  seeded_length h.sane.nodup (by have := h.sane.many; have := h.sane.f; omega) hi
theorem nodes (i : ℕ) : Points (K.B.seeded i) := points_of_le (h.sane.nodup.sublist (seeded_sublist ..)) fun a ha => by
  have := (h.sane.range a ((seeded_sublist ..).subset ha)).2; omega
theorem key (i l : ℕ) : (K.key O i l).length = 32 := (h.whole.short.2.2.2.2.2.1 ..).1
theorem name (k : Bytes) (i l : ℕ) : (O.keyName k K.B.sid i l).length = 64 := (h.whole.short.2.2.2.2.2.1 ..).2.1
theorem mask (a k s i l y c) : (O.keyMask a k s i l y c).length = 32 := h.whole.short.2.2.2.2.2.2.1 ..
theorem sealed (hl : l ∈ K.L) : (sealOf O K i l).length = sealBytes := by
  have (b k coins) (hk : O.validKey k) (hn : List.length coins = 32) : (K.B.seal O b (K.seed O i) i l (O.encapsulate k coins)).length = sealBytes := by
    obtain ⟨ct, s, e, hc⟩ := h.whole.wraps k coins hk hn
    have := h.key i l
    simp only [e, Batch.seal, xor, List.length_append, List.length_zipWith, hc, h.mask]
    rw [show (O.dealtKey _ _ _ _).length = 32 from this]; rfl
  unfold sealOf; split
  exacts [this _ _ _ (h.spare l hl) (h.whole.short.2.2.2.2.2.1 ..).2.2.1, this _ _ _ (h.links l hl) (h.whole.short.1 ..)]
theorem parcel (hl : l ∈ K.L) : (parcelOf O K i l).length = K.B.parcelLen i l := by
  unfold parcelOf Batch.parcelLen
  by_cases e : l = i
  · simp [e]
  · rw [if_neg e, if_neg (Ne.symm e)]
    split_ifs <;> simp [h.sealed hl, h.name, pack_length, point_length, stream_length, ← add_assoc]
theorem digests (i : ℕ) : (digestsOf O K i).length = 64 * K.L.length := by
  rw [digestsOf, length_flat fun l _ => h.whole.long.1 .., mul_comm]
theorem sums (hi : i ∈ K.L) : (sumsOf O K i).length = 16 * (K.B.f + 1) := by simp [sumsOf, List.length_flatMap, h.seeded hi, mul_comm]
theorem header (hi : i ∈ K.L) : (K.deal O i).header.length = K.B.headerLen := by
  rw [header_eq, List.length_append, h.digests, pack_length, h.sums hi]; rfl
theorem header_sums (hi : i ∈ K.L) : unpack (K.deal O i).header (64 * K.B.listed.length) (16 * (K.B.f + 1)) = some (sumsOf O K i) := by
  have := unpack_pack (digestsOf O K i) [] (sumsOf O K i)
  rwa [List.append_nil, h.digests, h.sums hi, ← header_eq] at this
theorem item (hl : l ∈ K.L) (ne : l ≠ i) (hs : l ∉ K.B.seeded i) :
    unpack (parcelOf O K i l) parcelHead K.B.len = some (List.zipWith (· - ·) (K.point O i l) (K.stream O i l)) := by
  have := unpack_pack (sealOf O K i l ++ O.keyName (K.key O i l) K.B.sid i l) [] (List.zipWith (· - ·) (K.point O i l) (K.stream O i l))
  rw [List.append_nil, List.length_append, h.sealed hl, h.name, List.length_zipWith, point_length, stream_length, min_self] at this
  rw [parcelOf, if_neg ne, if_neg hs]; exact this
theorem named (hl : l ∈ K.L) (ne : l ≠ i) : cut (parcelOf O K i l) sealBytes 64 = O.keyName (K.key O i l) K.B.sid i l := by
  rw [parcelOf, if_neg ne]; exact cut_mid _ _ _ (h.sealed hl).symm (h.name ..).symm
theorem fits (hi : i ∈ K.L) (hl : l ∈ K.L) (ne : l ≠ i) : K.B.Fits O i l (K.deal O i).header (parcelOf O K i l) := by
  refine ⟨h.header hi, by rw [h.header_sums hi]; rfl, h.parcel hl, ?_, fun hs => by rw [h.item hl ne hs]; rfl⟩
  have := cut_block (fun l => O.digest 16 (parcelOf O K i l)) [] (pack (sumsOf O K i)) K.L (fun l _ => h.whole.long.1 ..)
    (List.idxOf_lt_length_of_mem hl) (i := 64 * K.B.listed.idxOf l) (by simp [mul_comm])
  rw [header_eq, digestsOf, ← List.nil_append (List.flatMap _ _), this, List.getElem_idxOf]
theorem opens (hl : l ∈ K.L) (ne : l ≠ i) (no : (l, i) ∉ K.B.objections)
    (link : ∀ a ∈ linkTo O (K.link i) (K.x.who.linkKey l), O.decapsulate (O.linkKemSeed (K.link l)) a.1 = some a.2) :
    K.B.unseal O false i l (O.linkKemSeed (K.link l)) ((parcelOf O K i l).take sealBytes) (cut (parcelOf O K i l) sealBytes 64) =
      some (K.key O i l) := by
  obtain ⟨ct, s, e0, h1⟩ := h.whole.wraps _ (O.linkCoins (K.link i) (O.digest 9 (K.x.who.linkKey l))) (h.links l hl) (h.whole.short.1 ..)
  have h2 := link _ e0
  have e : sealOf O K i l = ct ++ xor (K.key O i l) (O.keyMask false s K.B.sid i l (O.keyName (K.key O i l) K.B.sid i l) ct) := by
    simp only [sealOf, if_neg no, Cast.sealed, linkTo, e0, Batch.seal, Cast.key]
  have e1 : (parcelOf O K i l).take sealBytes = sealOf O K i l := by rw [parcelOf, if_neg ne, List.append_assoc, List.take_left' (h.sealed hl)]
  have e2 : (sealOf O K i l).take kemBytes = ct := by rw [e, List.take_left' h1]
  have e3 : cut (sealOf O K i l) kemBytes 32 =
      xor (K.key O i l) (O.keyMask false s K.B.sid i l (O.keyName (K.key O i l) K.B.sid i l) ct) := by
    rw [e, ← List.append_nil (ct ++ _)]; exact cut_mid _ _ _ h1.symm (by simp [xor, h.key, h.mask])
  simp only [Batch.unseal, e1, e2, e3, h2, h.named hl ne, Option.bind_eq_bind, Option.bind_some,
    xor_xor ((h.key i l).trans (h.mask ..).symm), if_true]
/-- Under the dealt key the points that pass are the dealt points. -/
theorem receive (hl : l ∈ K.L) (ne : l ≠ i) (hd : Bytes) : ∀ v ∈ K.B.receive O i l hd (parcelOf O K i l) (K.key O i l), v = K.point O i l := by
  have v : (if l ∈ K.B.seeded i then K.B.stream O (K.key O i l) i l else List.zipWith (· + ·) (K.B.stream O (K.key O i l) i l)
      ((unpack (parcelOf O K i l) parcelHead K.B.len).getD [])) = K.point O i l := by
    split_ifs with hs
    · exact (through_node (h.nodes i) _ (fun a _ => stream_length i a) hs).symm
    · rw [h.item hl ne hs, Option.getD_some]
      refine List.ext_getElem (by simp [point_length, stream_length, Batch.stream]) fun c h1 h2 => ?_
      simp [Cast.stream]
  intro u hu
  simp only [Batch.receive, v, Option.mem_def] at hu
  split at hu
  exacts [(Option.some.inj hu).symm, nomatch hu]
theorem curve (hi : i ∈ K.L) (t : ℕ) : ∃ Q : Fq[X], Q.natDegree ≤ K.B.f ∧ ∀ l : ℕ, (K.point O i l).getD t 0 = Q.eval (l : Fq) := by
  refine ⟨_, ?_, fun l => through_eval (h.nodes i).1 _ (fun a _ => stream_length i a) l t⟩
  have := Lagrange.degree_interpolate_lt (s := (K.B.seeded i).toFinset) (v := (Nat.cast : ℕ → Fq))
    (fun a => (entry (K.B.seeded i) ((K.B.seeded i).map (K.stream O i)) a).getD t 0) (h.nodes i).injOn
  rw [List.toFinset_card_of_nodup (h.nodes i).1, h.seeded hi] at this
  exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))
/-- The parts of an honest dealing. -/
theorem dealing {c : Lead} (hb : c.batch = K.B) (hi : i ∈ K.L) {σ : Bytes} (hσ : σ.length = sigBytes) :
    let b := 1 :: (K.deal O i).header ++ σ ++ (K.deal O i).parcels.flatten
    cut b 1 K.B.headerLen = (K.deal O i).header ∧ cut b (1 + K.B.headerLen) sigBytes = σ ∧ b.length = c.parcelAt i K.L.length ∧
      ∀ l ∈ K.L, c.parcel i b l = parcelOf O K i l := by
  intro b
  have e : b = ([1] ++ (K.deal O i).header ++ σ) ++ K.L.flatMap (parcelOf O K i) ++ [] := by
    simp only [b, parcels_eq, List.flatMap_def]; simp
  have len (k) : ((K.L.take k).map fun l => (parcelOf O K i l).length).sum = ((K.L.take k).map (K.B.parcelLen i)).sum :=
    congrArg _ (List.map_congr_left fun l hl => h.parcel (List.mem_of_mem_take hl))
  have l0 : ([1] ++ (K.deal O i).header ++ σ).length = 1 + K.B.headerLen + sigBytes := by simp [h.header hi, hσ]; omega
  refine ⟨?_, ?_, ?_, fun l hl => ?_⟩
  · rw [e, List.append_assoc, List.append_assoc]; exact cut_mid _ _ _ rfl (h.header hi).symm
  · rw [e, List.append_assoc]; exact cut_mid _ _ _ (by simp [h.header hi, add_comm]) hσ.symm
  · have := len K.L.length
    rw [List.take_length] at this
    rw [e, List.append_nil, List.length_append, l0, List.length_flatMap, this, Lead.parcelAt, hb, List.take_length]
  · have := cut_flatMap_at (parcelOf O K i) ([1] ++ (K.deal O i).header ++ σ) [] K.L (List.idxOf_lt_length_of_mem hl)
      (i := c.parcelAt i (c.place l)) (n := c.batch.parcelLen i l) (by rw [l0, len, Lead.parcelAt, Lead.place, hb])
      (by rw [List.getElem_idxOf, h.parcel hl, hb])
    rw [Lead.parcel, e, this, List.getElem_idxOf]
end Fit
/-- What a list that parses gives. -/
theorem batchOf_facts {x : Task} {b : Bytes} {B : Batch} (hv : x.Valid O) (h : batchOf O x b = some B) :
    parties b 0 x.who.all = some B.listed ∧ objections O x.who B.listed b (1 + B.listed.length * (1 + (helloHead + sigBytes))) = some B.objections ∧
    (x.who.T ≤ B.listed.length ∧ B.listed.length ≤ x.who.T + x.who.f) ∧ B.f = x.who.f ∧ B.len = x.rows B.listed.length + 16 ∧ Sane B ∧
    ∀ l ∈ B.listed, B.spare.getD (B.listed.idxOf l) [] =
      cut (cut b (1 + B.listed.length + B.listed.idxOf l * (helloHead + sigBytes)) (helloHead + sigBytes)) 64 kemBytes ∧
      O.validKey (B.spare.getD (B.listed.idxOf l) []) := by
  simp only [batchOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, h1, objs, h2, h⟩ := h
  split at h
  swap; · cases h
  rename_i hc
  cases h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some h1
  obtain ⟨f1, f2, -, f4, -⟩ := hv.1
  refine ⟨h1, h2, ⟨hc.1, hc.2.1⟩, rfl, rfl, ⟨rise, fun i hi => ⟨(mem i hi).1, (mem_upTo.1 (mem i hi).2.2).2.trans f4⟩, f1, f2.trans hc.1⟩,
    fun l hl => ?_⟩
  have hk := List.idxOf_lt_length_of_mem hl
  dsimp only at hk ⊢
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  exact ⟨rfl, (hc.2.2 _ hk).1⟩
theorem fit_of {w : World} (hw : w.Fine) {b B} (hv : w.x.Valid w.O) (h : batchOf w.O w.x b = some B) : Fit w.O (w.cast B) :=
  let ⟨h1, _, _, _, _, h6, h7⟩ := batchOf_facts hv h
  ⟨hw.whole, h6, fun l hl => (hv.1.2.2.2.2.2.2.2 l ((parties_some h1).2.2.2.2 l hl).2.2).2.2.1, fun l hl => (h7 l hl).2⟩
theorem request_read (a : Bytes) {r : Request} {D : List ℕ} {f : ℕ} (h1 : Among r.active D) (h2 : Among r.blocks (upTo D.length))
    (few : D.length ≤ 128) (small : ∀ j ∈ D, 1 ≤ j ∧ j ≤ 128) (many : 2 * f < r.active.length) : request (a ++ r.bytes) a.length D f = some r := by
  have l1 := h1.length_le; have l2 := h2.length_le
  rw [upTo, List.length_range'] at l2
  have p1 : parties (a ++ r.bytes) a.length D = some r.active := by
    rw [Request.bytes, ← List.append_assoc]
    exact parties_putParties _ _ (by omega) h1.1 fun x hx => have := small x (h1.2 x hx); ⟨this.1, by omega, h1.2 x hx⟩
  have p2 : parties (a ++ r.bytes) (a.length + 1 + r.active.length) (upTo D.length) = some r.blocks := by
    have := parties_putParties (a ++ putParties r.active) [] (within := upTo D.length) (l := r.blocks) (by omega) h2.1
      fun x hx => have := mem_upTo.1 (h2.2 x hx); ⟨this.1, by omega, h2.2 x hx⟩
    rwa [List.append_nil, List.append_assoc, List.length_append, length_putParties, ← add_assoc] at this
  simp only [request, p1, p2, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨many, by simp [Request.bytes, length_putParties]; omega⟩]
end Gyre.Party.Naming
