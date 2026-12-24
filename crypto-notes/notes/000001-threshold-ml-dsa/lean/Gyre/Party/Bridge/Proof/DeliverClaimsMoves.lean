import Gyre.Party.Bridge.Proof.DeliverClaims
/-! # Openings, parts, answers and approvals on bytes are those of the typed process -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Seeds Book start)
open Gyre.Keyed.Typed (In Node Record Code valid checked sharing allowed place)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {bk : Book p.N (prims κ)}
  {x : Member} {w : Drawn.Wallet p} {sign : Seed → Seed32} {t : TProc p κ} {B : TBatch p κ} {r : Run} {D : Finset (Party p)}

/-! ## Openings -/
theorem interp_eq {P : List ℕ} {u : List (List Fq)} (h : Points P) (full : P.length = p.f + 1) (n : ℕ) :
    interp (p := p) P u n = poly p P u n := by
  have at' {k} (hk : k < P.length) : entry P u (P.getD k 0) = u.getD k [] := by
    rw [List.getD_eq_getElem _ _ hk, entry, h.1.idxOf_getElem]
  have spec := epsilon_spec (p := fun q : Poly p => ∀ k < P.length, ∑ e, q e * (P.getD k 0 : Fq) ^ e.val = (u.getD k []).getD n 0)
    ⟨poly p P u n, fun k hk => by rw [poly_point h full.le n (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk), at' hk]⟩
  refine poly_unique h full fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [← List.getD_eq_getElem _ 0 hk, at' hk]; exact spec k hk
theorem mapM_length {α β : Type} {g : α → Option β} : ∀ {l : List α} {u}, l.mapM g = some u → u.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, hu, rfl⟩ := h
    rw [List.length_cons, mapM_length hu, List.length_cons]
/-- The polynomials through f other vectors and the member's own. -/
def polys (p : Setup) (base : List ℕ) (me : ℕ) (u : List (List Fq)) (own : List Fq) : List (Poly p) :=
  (List.range own.length).map fun n => interp (base ++ [me]) (u ++ [own]) n
theorem polys_spec (hN : p.N < 256) {m : Bytes} {base u} {j : Party p} (hb : parties m 0 (Party.rising D) = some base)
    (len : base.length = p.f) (new : num j ∉ base) (hu : u.length = p.f) (own : List Fq) :
    (∀ i, through (base ++ [num j]) (u ++ [own]) (num i) own.length = (polys p base (num j) u own).map (·.at i)) ∧
      through (base ++ [num j]) (u ++ [own]) 0 own.length = (polys p base (num j) u own).map (· 0) ∧
      (polys p base (num j) u own).map (·.at j) = own := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hb
  have pts : Points (base ++ [num j]) := points_of_le (List.nodup_append.2 ⟨rise.imp ne_of_lt, List.nodup_singleton _,
    fun a ha _ e k => new (by rw [← List.mem_singleton.1 e, ← k]; exact ha)⟩) fun a ha =>
      (List.mem_append.1 ha).elim (fun k => (mem a k).2.1) fun k => List.mem_singleton.1 k ▸ num_lt hN j
  have full : (base ++ [num j]).length = p.f + 1 := by simp [len]
  have same : (u ++ [own]).length = (base ++ [num j]).length := by simp [len, hu]
  simp only [polys, interp_eq pts full, List.map_map]
  refine ⟨fun i => through_num pts same full.le i _, through_zero pts same full.le _, List.ext_getElem (by simp) fun k _ hk => ?_⟩
  rw [List.getElem_map, List.getElem_range, Function.comp, poly_at pts full.le k (by simp [Party.num, num]), entry,
    show Party.num j = num j from rfl, List.idxOf_append_of_notMem new, List.getD_append_right _ _ _ _ (by omega)]
  simp [len, hu, hk]
/-- An opening passes on bytes when the message parses and the typed process counts 2f + 1 members. -/
theorem opened_iff (hN : p.N < 256) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) (h : Dealt gt x w t B)
    (members : r.members = Party.rising D) (sub : D ⊆ Bridge.members B) {V} (view : r.view = digestBytes V) (few : r.shown ≤ 3)
    {own : List Fq} (short : own.length ≤ 2 ^ 24) (m : Bytes) (o) :
    x.opened (ora κ gt gp c v x w sign) r (Member.showKind r) own m = some o ↔
      ∃ base ∈ parties m 0 r.members, base.length = p.f ∧ x.me ∉ base ∧ ∃ l ∈ proofsOf r.members m (1 + p.f + p.f * packedLen own.length),
        ∃ u ∈ (List.range p.f).mapM fun k => unpack m (1 + p.f + k * packedLen own.length) own.length,
          2 * p.f + 1 ≤ #(insert t.party (evC gt z bk (valid enc t B
            (fun i => evC gt z bk (sharing r.locked r.shown B.sid V ((polys p base x.me u own).map (·.at i)))) (proofsIn κ l)))) ∧
          o = (polys p base x.me u own).map (· 0) := by
  simp only [Member.opened, b.task.1, g.sizes.2.2.1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.mem_def]
  refine exists_congr fun base => and_congr_right fun hb => ?_
  by_cases bad : base.length ≠ p.f ∨ x.me ∈ base
  · simp only [if_pos bad, Option.bind_none, reduceCtorEq, false_iff]; tauto
  rw [if_neg bad]
  push Not at bad
  simp only [bad.1, bad.2, not_false_eq_true, true_and, Option.bind_eq_some_iff]
  refine exists_congr fun l => and_congr_right fun hl => exists_congr fun u => and_congr_right fun hu => ?_
  obtain ⟨nd, mem⟩ := proofsOf_some (D := D) (by rw [← members]; exact hl)
  obtain ⟨pt, zero, -⟩ := polys_spec hN (members ▸ hb) bad.1 (b.me.1 ▸ bad.2) (by simpa using mapM_length hu) own
  rw [← b.me.1] at pt zero
  rw [← count_valid hN g b h sub nd mem (Y := fun a => x.statement (ora κ gt gp c v x w sign) r (Member.showKind r)
    ((ora κ gt gp c v x w sign).digest 19 (pack (through (base ++ [x.me]) (u ++ [own]) a own.length)))) fun i _ => ?_,
    Option.ite_none_right_eq_some, zero, Option.some.injEq, eq_comm]
  have k7 : Member.showKind r ≠ 7 := by unfold Member.showKind; split_ifs <;> omega
  rw [pt, show (ora κ gt gp c v x w sign).digest 19 _ = _ from seen_body hN (by simpa [polys] using short),
    h.statement hN (by unfold Member.showKind; split_ifs <;> omega) fun _ => view, if_neg k7]
  rfl

/-! ## Approvals -/
theorem allowed_caller (hN : p.N < 256) (b : Base gt gp c x t) {m : Bytes} (len : m.length < 2 ^ 63) {k}
    (ok : x.approved = some ((seen κ gt gp).digest 20 m)) : evC gt z bk (allowed enc t.approved k m none) := by
  obtain ⟨e, he, same⟩ := b.approved _ ok
  rw [seen_message hN len, digestBytes_inj] at same
  exact he.trans (congrArg some same.symm)
/-- The signatures in a row after a list of parties, by party. -/
def sigsIn (κ : Fixed) (l : List ℕ) (m : Bytes) : Keyed.Sigs p (prims κ) := fun i =>
  if num i ∈ l then some (show (prims κ).sig.Sig from cut m (1 + l.length + l.idxOf (num i) * sigBytes) sigBytes) else none
theorem allSigned_iff (hN : p.N < 256) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) {s} (hs : x.task.sharing = some s) {m l}
    (hl : parties m 0 c.all = some l) (count : l.length = c.T) {u : Bytes} (len : u.length < 2 ^ 63) :
    c.allSigned (ora κ gt gp c v x w sign) l "gyre/approval" ((ora κ gt gp c v x w sign).digest 21
      (c.name (ora κ gt gp c v x w sign) ++ keyName (ora κ gt gp c v x w sign) s.rho s.t ++ u)) m (1 + l.length) ↔
      evC gt z bk (allowed enc t.approved (c₀.name, t.key.2.2) u (some (sigsIn κ l m))) := by
  rw [Committee.all, g.sizes.1, ← rising_univ] at hl
  have nd : l.Nodup := (parties_some hl).2.2.2.1.imp ne_of_lt
  have card : #(Party.setOf p l) = l.length := by rw [← length_rising, (parties_rising hl).1]
  have digest : (ora κ gt gp c v x w sign).digest 21 (c.name (ora κ gt gp c v x w sign) ++ keyName (ora κ gt gp c v x w sign) s.rho s.t ++ u) =
      digestBytes (gt (.hash (.approval (c₀.name, t.key.2.2) u))) :=
    (congrArg₂ (fun a k => (seen κ gt gp).digest 21 (a ++ k ++ _)) g.name (b.key.2 s hs).2.2.1).trans (seen_approval hN _ _ len)
  simp only [Committee.allSigned, digest, allowed, evC_bind, evC_hash, evC_map, evC_each]
  set A : Finset (Party p) := {i | evC gt z bk (checked enc i .approval (gt (.hash (.approval (c₀.name, t.key.2.2) u))) (sigsIn κ l m i))}
  have mem : ∀ i, i ∈ A ↔ num i ∈ l ∧ c.signed (ora κ gt gp c v x w sign) (num i) "gyre/approval"
      (digestBytes (gt (.hash (.approval (c₀.name, t.key.2.2) u)))) (cut m (1 + l.length + l.idxOf (num i) * sigBytes) sigBytes) := fun i => by
    simp only [A, mem_filter, mem_univ, true_and, sigsIn]
    split_ifs with k
    · exact (g.signed i .approval _ _).symm.trans (and_iff_right k).symm
    · exact iff_of_false id fun a => k a.1
  have sub : A ⊆ Party.setOf p l := fun i hi => mem_setOf.2 ((mem i).1 hi).1
  rw [← g.sizes.2.1, ← count]
  refine ⟨fun all => card.ge.trans (card_le_card fun i hi => (mem i).2 ⟨mem_setOf.1 hi, ?_⟩), fun many k hk => ?_⟩
  · have hk := List.idxOf_lt_length_iff.2 (mem_setOf.1 hi)
    have := all _ hk
    rwa [List.getD_eq_getElem _ _ hk, List.getElem_idxOf] at this
  · obtain ⟨i, -, e'⟩ := of_mem_rising ((parties_some hl).2.2.2.2 _ (List.getElem_mem hk)).2.2
    have := ((mem i).1 (eq_of_subset_of_card_le sub (card.trans_le many) ▸ mem_setOf.2 (e' ▸ List.getElem_mem hk : num i ∈ l))).2
    rwa [e', nd.idxOf_getElem, ← List.getD_eq_getElem _ 0 hk] at this

theorem approvals_iff (hN : p.N < 256) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) {m : Bytes} (len : m.length < 2 ^ 63) (stop) :
    x.approvals (ora κ gt gp c v x w sign) m = some stop ↔ x.task.sharing.isSome ∧ ∃ l ∈ parties m 0 c.all,
      stop = 1 + l.length * (1 + sigBytes) ∧ l.length = c.T ∧ stop < m.length ∧ Member.IsRequest (m.drop stop) ∧
        evC gt z bk (allowed enc t.approved (c₀.name, t.key.2.2) (m.drop stop) (some (sigsIn κ l m))) := by
  rcases hs : x.task.sharing with _ | s
  · simp [Member.approvals, hs]
  simp only [Member.approvals, hs, b.task.1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.isSome_some, true_and,
    Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rw [and_comm, eq_comm]
  exact and_congr_right fun e => e ▸ and_congr_right fun count => and_congr_right' (and_congr_right'
    (allSigned_iff hN g b hs hl count (by simp; omega)))

/-! ## Parts -/
theorem evC_foldlM {α β : Type} (f : α → β → Code p (prims κ) α) (l : List β) (a : α) :
    evC gt z bk (l.foldlM f a) = l.foldl (fun a i => evC gt z bk (f a i)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, evC_bind, ih, List.foldl_cons]
/-- The values of block k in a move for parts. -/
def blockOut (gt : (x : In p (prims κ)) → x.Out) (z : Seeds p.N (prims κ)) (bk : Book p.N (prims κ)) (t : TProc p κ) (sid V : Digest)
    (m : ℕ) (g : ℕ → Option (Finset (Party p))) (u : List Fq) (k : ℕ) : List Fq :=
  let a := (u.take (start u.length m (k + 1))).drop (start u.length m k)
  match g k with
  | some G => if t.party ∈ G then evC gt z bk (Keyed.Typed.part t sid (gt (.hash (.group V G))) G k a) else a.map fun _ => 0
  | none => a.map fun _ => 0
theorem evC_parts {H E n rest V g s u k locked} (live : t.halted = false) (seen : t.seen = some ⟨D, rest, V⟩)
    (node : place su H E t = (.sum u k, locked)) (short : u.length ≤ 2 ^ 24) (ok : ∀ i < #D, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * p.f + 1) :
    evC gt z bk (Keyed.Typed.step enc (mat E) su H E c₀ n t B (.parts n g) s) =
      ({ values := ((List.range #D).map (blockOut gt z bk t B.sid V #D g u)).flatten }, s) := by
  simp only [Keyed.Typed.step, node, live, seen, evC_bind, evC_mapM, if_neg (not_not_intro (And.intro short ok)), evC_pure]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [blockOut, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rcases g i with _ | G
  · rfl
  · dsimp only; split_ifs <;> rfl
theorem evC_part (sid d : Digest) (G : Finset (Party p)) (k : ℕ) (a : List Fq) : evC gt z bk (Keyed.Typed.part t sid d G k a) =
    (G.erase t.party).toList.foldl (fun a i => a.mapIdx fun n u =>
      let y := nth (gt (.pad (gt (.half (t.out i) sid t.party i) + gt (.half ((t.keys i).getD 0) sid i t.party)) sid
        (min i t.party) (max i t.party) d k)) n
      if t.party < i then u + y else u - y) (a.map (Engine.weight G t.party * ·)) := by
  rw [Keyed.Typed.part, evC_foldlM]; rfl
theorem length_blockOut {sid V m g u k} (hk : k < m) :
    (blockOut gt z bk t sid V m g u k).length = start u.length m (k + 1) - start u.length m k := by
  have : ((u.take (start u.length m (k + 1))).drop (start u.length m k)).length = start u.length m (k + 1) - start u.length m k := by
    rw [block_slice hk]; simp [start]
  unfold blockOut
  rcases g k with _ | G <;> dsimp only
  · rwa [List.length_map]
  split_ifs
  · rwa [evC_part, foldl_pads (t.party < ·), List.length_mapIdx, List.length_map]
  · rwa [List.length_map]
theorem slice_flatten {α : Type} {L : ℕ → List α} {s : ℕ → ℕ} (s0 : s 0 = 0) (mono : Monotone s) {m : ℕ}
    (len : ∀ k < m, (L k).length = s (k + 1) - s k) {k : ℕ} (hk : k < m) :
    (((List.range m).map L).flatten.take (s (k + 1))).drop (s k) = L k := by
  have upto : ∀ n ≤ m, ((List.range n).map L).flatten.length = s n := fun n hn => by
    induction n with
    | zero => exact s0.symm
    | succ n ih =>
      have : s n ≤ s (n + 1) := mono n.le_succ
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih (Nat.le_of_succ_le hn)]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, len n (by omega)]; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 = k + 1 + d by omega, List.range_add, List.map_append, List.flatten_append, ← upto (k + 1) (by omega),
    List.take_left, List.range_succ, List.map_append, List.flatten_append, ← upto k (by omega), List.drop_left]
  simp
/-- The parts on bytes are the slices of the typed values at the wanted blocks whose group holds the member. -/
theorem parts_eq (hN : p.N < 256) (b : Base gt gp c x t) (h : Dealt gt x w t B) (members : r.members = Party.rising D)
    (got : ∀ l ∈ D, l ≠ t.party → r.got.getD (r.members.idxOf (num l)) [] = (t.keys l).elim (zeros 32) bytesOf)
    {V} (view : r.view = digestBytes V) {m i req} (asked : request m i r.members p.f = some req) (u : List Fq) :
    x.parts (ora κ gt gp c v x w sign) r u req = 2 :: pack (req.blocks.flatMap fun k => if x.me ∈ req.group p.f k then
      (((List.range #D).map (blockOut gt z bk t B.sid V #D (groupsOf req) u)).flatten.take (k * u.length / r.members.length)).drop
        ((k - 1) * u.length / r.members.length) else []) := by
  rw [members] at asked
  simp only [Member.parts, h.size.1, members, length_rising]
  refine congrArg (2 :: pack ·) (List.flatMap_congr fun k hk => ?_)
  split_ifs with mine
  swap; · rfl
  have range := mem_upTo.1 ((parties_some (request_some asked).2.1).2.2.2.2 k hk).2.2
  rw [length_rising] at range
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨rise, sub, -⟩ := group_spec asked (k + 1)
  set G := Party.setOf p (req.group p.f (k + 1))
  have slice := slice_flatten (L := blockOut gt z bk t B.sid V #D (groupsOf req) u) (s := start u.length #D) (by simp [start])
    (fun _ _ e => Nat.div_le_div_right (Nat.mul_le_mul_right _ e)) (fun _ => length_blockOut) (show k < #D by omega)
  have pad (l : Party p) (hl : l ∈ G.erase t.party) : (ora κ gt gp c v x w sign).pads (xor ((ora κ gt gp c v x w sign).padHalf
        (x.made (ora κ gt gp c v x w sign) (num l)) x.batch.sid x.me (num l)) ((ora κ gt gp c v x w sign).padHalf
        (r.got.getD ((Party.rising D).idxOf (num l)) []) x.batch.sid (num l) x.me)) x.batch.sid (min x.me (num l)) (max x.me (num l))
        ((ora κ gt gp c v x w sign).digest 18 (r.view ++ putParties (Party.rising G))) (k + 1) =
      nth (gt (.pad (gt (.half (t.out l) B.sid t.party l) + gt (.half ((t.keys l).getD 0) B.sid l t.party)) B.sid
        (min l t.party) (max l t.party) (gt (.hash (.group V G))) k)) := by
    have mono : Monotone (num (p := p)) := fun _ _ e => Nat.succ_le_succ e
    rw [← seen_pads (gp := gp) hN _ _ _ _ _ (show k + 1 < 2 ^ 32 by have := card_le_univ D; simp at this; omega), ← xor_bytesOf,
      ← seen_half (gp := gp) hN, ← seen_half (gp := gp) hN, ← seen_group (gp := gp) hN, mono.map_min, mono.map_max, min_comm, max_comm,
      h.made, ← members, got l (sub (mem_of_mem_erase hl)) (ne_of_mem_erase hl), h.sid, view, b.me.1]
    cases t.keys l
    · rw [Option.getD_none, bytesOf_zero]; rfl
    · rfl
  rw [Nat.add_sub_cancel, show (k + 1) * u.length / #D = start u.length #D (k + 1) from rfl,
    show k * u.length / #D = start u.length #D k from rfl, slice, blockOut, show groupsOf req k = some G from if_pos hk]
  simp only [if_pos (show t.party ∈ G from mem_setOf.2 (b.me.1 ▸ mine : num t.party ∈ _)), evC_part, block_slice (show k < #D by omega)]
  rw [foldl_pads (t.party < ·), ← rise, b.me.1]
  refine List.ext_getElem (by simp [start]) fun n _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, start]
  rw [show num t.party = Party.num t.party from rfl, weight_eq, ← rising_erase, sum_rising, sum_map_toList]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  have := pad l hl
  rw [b.me.1] at this
  simp only [num_lt_num, ← this]; rfl

/-! ## Answers -/
theorem objections_some {O : Oracles} {within m l} (h : objections O c within m 0 = some l) {a} (ha : a ∈ l) :
    a.1 ≠ a.2 ∧ a.1 ∈ within ∧ c.signed O a.1 "gyre/objection" (objectionText O c a.1 a.2)
      ((cut m (l.idxOf a * (2 + sigBytes)) (2 + sigBytes)).drop 2) := by
  simp only [objections, Option.ite_none_right_eq_some, Option.some.injEq, Nat.zero_add] at h
  obtain ⟨⟨-, -, rise, all⟩, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [List.Nodup.idxOf_getElem (List.Nodup.of_map (fun a : ℕ × ℕ => 256 * a.1 + a.2) (by
    rw [List.map_map]; exact rise.imp ne_of_lt))]
  simp only [List.getElem_map, List.getElem_range]
  have := all _ (List.mem_map_of_mem (List.mem_range.2 (by simpa using hk)))
  exact ⟨this.1, this.2.1, this.2.2.2⟩
/-- The answer to an objection against the member is the sealed key that the typed process sends. -/
theorem answer_eq (hN : p.N < 256) (S : Sizes κ) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) (h : Dealt gt x w t B) {m l}
    (ok : objections (ora κ gt gp c v x w sign) c x.batch.listed m 0 = some l) {a} (ha : a ∈ l) (mine : a.2 = x.me) (H E n s) :
    ∃ j, Drawn.party p a.1 = some j ∧ ∃ ct : Bytes, ∃ k : Key, evC gt z bk (Keyed.Typed.step enc (mat E) su H E c₀ n t B
        (.answer n j (show (prims κ).sig.Sig from (cut m (l.idxOf a * (2 + sigBytes)) (2 + sigBytes)).drop 2)) s) =
        ({ ct := some ct, keys := [k] }, s) ∧ x.batch.fresh (ora κ gt gp c v x w sign) x.seed x.me a.1 = ct ++ bytesOf k := by
  obtain ⟨ne, mem, sig⟩ := objections_some ok ha
  obtain ⟨j, hj, e⟩ := of_mem_rising (h.listed.1 ▸ mem)
  rw [mine, ← e, b.me.1] at ne sig
  obtain ⟨hd, u, own, all⟩ := h.own
  obtain ⟨parcel, hp⟩ := Option.isSome_iff_exists.1 ((all j).1.2 ⟨hj, num_inj.not.1 ne⟩)
  obtain ⟨mj, hm⟩ := Option.isSome_iff_exists.1 (show (B.M j).isSome by simpa [members] using hj)
  obtain ⟨spare, fine, -⟩ := h.spare j mj hm
  obtain ⟨⟨ct, secret⟩, wrap, len, len'⟩ := S.wraps _ (bytesOf (t.coins j)) (length_bytesOf _) fine
  have text : objectionText (ora κ gt gp c v x w sign) c (num j) (num t.party) =
      digestBytes (gt (.hash (.objection (c₀.keys j).2 (c₀.keys t.party).1))) := by
    obtain ⟨-, k2, -, l2, -⟩ := g.keys j
    obtain ⟨k1, -, l1, -⟩ := g.keys t.party
    exact seen_digest hN (by rw [k1, k2]; rfl) (by rw [k1, k2]; exact ⟨l2, l1⟩) (by
      rw [List.length_append, l2, show (c.keys.getD (num t.party - 1) []).length = _ from l1]; norm_num)
  rw [text] at sig
  have wrapped : (prims κ).wrap mj.2 (t.coins j) = (ct, keyOf secret) := congrArg
    (fun o : Option (Bytes × Bytes) => ((o.getD (zeros kemBytes, zeros 32)).1, keyOf (o.getD (zeros kemBytes, zeros 32)).2)) wrap
  refine ⟨j, e ▸ party_num j, ct, t.out j + gt (.mask true (keyOf secret) ct B.sid t.party j parcel.kappa), ?_, ?_⟩
  · simp only [Keyed.Typed.step, own, Option.bind_some, hp, hm, Keyed.Typed.signedBy, evC_bind, evC_hash,
      if_neg (not_not_intro ((g.signed j .objection _ _).1 sig)), wrapped]
    rfl
  · have coins : (ora κ gt gp c v x w sign).spareCoins x.seed x.batch.sid x.me (num j) = bytesOf (t.coins j) := by
      rw [h.keys.2.2, bytesOf_bitsOf]
      show List.ofFn ((Drawn.party p (num j)).elim 0 w.coins) = _
      rw [party_num]; rfl
    rw [← e, Batch.fresh, spare, coins, show (ora κ gt gp c v x w sign).encapsulate _ _ = _ from wrap, Batch.seal,
      show (ora κ gt gp c v x w sign).dealtKey _ _ _ _ = _ from h.made j, ← xor_bytesOf, (all j).2 parcel hp,
      ← seen_mask (gp := gp) hN _ _ _ _ _ _ len, ← seen_kappa (gp := gp) hN, bytesOf_keyOf len', h.sid, b.me.1]
    rfl
end Gyre.Party.Bridge
