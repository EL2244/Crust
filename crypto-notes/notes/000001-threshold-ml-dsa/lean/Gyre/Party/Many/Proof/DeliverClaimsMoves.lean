import Gyre.Party.Many.Proof.DeliverClaims
import Gyre.Party.Bridge.Proof.DeliverClaimsMoves
/-! # Openings, parts, answers and approvals on bytes are those of the typed process -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest start)
open Gyre.Records (Book Public Sigs)
open Gyre.Records.Typed (In Node Record Code valid checked sharing allowed numbers member mem_numbers numbers_length member_of num_same)
open Gyre.Party.Bridge (Width wd su mat Sizes Seed32 bitsOf bytesOf keyOf digestOf digestBytes proofsOf bytesOf_bitsOf length_digestBytes
  length_bytesOf digestBytes_inj)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (mapM_length slice_flatten objections_some)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}
  {z : Ring p (primitives p κ K)} {v : Locks p K} {c : Committee} {a : ℕ} {bk : Book p.N (primitives p κ K)} {pub : Public p.N (primitives p κ K)}
  {x : Member} {w : Wallet p} {sign : Seed → Seed32} {t : TProc p κ K} {B : TBatch p κ K} {r : Run} {D : Finset (Party p)}

/-! ## Openings -/
/-- The polynomials through f other vectors and the member's own. -/
def polys (com : Reshare.Committee p) (f : ℕ) (base : List ℕ) (me : ℕ) (u : List (List Fq)) (own : List Fq) : List (Poly p) :=
  (List.range own.length).map fun n => com.cut (within f (base ++ [me]) (u ++ [own]) n)
omit [Width] in
theorem polys_spec {com : Reshare.Committee p} (ok : com.Ok) {m : Bytes} {P base u} {j : Party p} (hb : parties m 0 P = some base)
    (len : base.length = com.f) (new : num com j ∉ base) (hu : u.length = com.f) (own : List Fq) :
    (∀ i, through (base ++ [num com j]) (u ++ [own]) (num com i) own.length = (polys com com.f base (num com j) u own).map (com.at · i)) ∧
      through (base ++ [num com j]) (u ++ [own]) 0 own.length = (polys com com.f base (num com j) u own).map (· 0) ∧
      (polys com com.f base (num com j) u own).map (com.at · j) = own ∧ ∀ y ∈ polys com com.f base (num com j) u own, com.cut y = y := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hb
  have pts : Points (base ++ [num com j]) := ⟨List.nodup_append.2 ⟨rise.imp ne_of_lt, List.nodup_singleton _,
    fun n hn _ e k => new (by rw [← List.mem_singleton.1 e, ← k]; exact hn)⟩, fun n hn =>
      (List.mem_append.1 hn).elim (fun k => (mem n k).2.1.trans (by norm_num)) fun k => List.mem_singleton.1 k ▸ ZMod.val_lt _⟩
  have full : (base ++ [num com j]).length = com.f + 1 := by simp [len]
  have few : (base ++ [num com j]).length ≤ p.f + 1 := full.trans_le (Nat.succ_le_succ ok.2.2.2.1)
  have same : (u ++ [own]).length = (base ++ [num com j]).length := by simp [len, hu]
  simp only [polys, within_eq pts full ok.2.2.2.1, cut_poly pts full, List.map_map, List.forall_mem_map]
  refine ⟨fun i => through_member pts same few i _, through_zero pts same few _, List.ext_getElem (by simp) fun k _ hk => ?_,
    fun _ _ => trivial⟩
  rw [List.getElem_map, List.getElem_range, Function.comp, Reshare.Committee.at, ← cast_num, poly_point pts few k (by simp), entry,
    List.idxOf_append_of_notMem new, List.getD_append_right _ _ _ _ (by omega)]
  simp [len, hu, hk]
/-- An opening passes on bytes when the message parses and the typed process counts 2f + 1 members. -/
theorem opened_iff (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (h : Dealt gt x w t B) (s : Holds r t B D)
    {V} (view : r.view = digestBytes V) (few : r.shown ≤ 3) {own : List Fq} (short : own.length ≤ 2 ^ 24) (m : Bytes) (o) :
    x.opened (ora κ gt gp v c a w sign) r (Member.showKind r) own m = some o ↔
      ∃ base ∈ parties m 0 r.members, base.length = t.com.f ∧ x.me ∉ base ∧ ∃ l ∈ proofsOf r.members m (1 + t.com.f + t.com.f * packedLen own.length),
        ∃ u ∈ (List.range t.com.f).mapM fun k => unpack m (1 + t.com.f + k * packedLen own.length) own.length,
          2 * t.com.f + 1 ≤ #(insert t.party (evC gt z bk (valid enc t B (fun i => evC gt z bk (sharing r.locked r.shown B.sid V
            ((polys t.com t.com.f base x.me u own).map (t.com.at · i)))) (proofsIn κ K t.com l)))) ∧
          o = (polys t.com t.com.f base x.me u own).map (· 0) := by
  simp only [Member.opened, b.task.1, ← b.who.f, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.mem_def]
  refine exists_congr fun base => and_congr_right fun hb => ?_
  by_cases bad : base.length ≠ t.com.f ∨ x.me ∈ base
  · simp only [if_pos bad, Option.bind_none, reduceCtorEq, false_iff]; tauto
  rw [if_neg bad]
  push Not at bad
  simp only [bad.1, bad.2, not_false_eq_true, true_and, Option.bind_eq_some_iff]
  refine exists_congr fun l => and_congr_right fun hl => exists_congr fun u => and_congr_right fun hu => ?_
  obtain ⟨nd, mem⟩ := proofsOf_some (show proofsOf r.members m _ = some l from hl)
  obtain ⟨pt, zero, -⟩ := polys_spec b.ok hb bad.1 (b.me.1 ▸ bad.2) (by simpa using mapM_length hu) own
  rw [← b.me.1] at pt zero
  rw [← count_valid R b h s.members.2.1 nd (s.members.1 ▸ mem) (Y := fun n => x.statement (ora κ gt gp v c a w sign) r (Member.showKind r)
    ((ora κ gt gp v c a w sign).digest 19 (pack (through (base ++ [x.me]) (u ++ [own]) n own.length)))) fun i _ => ?_,
    Option.ite_none_right_eq_some, zero, Option.some.injEq, eq_comm]
  have k7 : Member.showKind r ≠ 7 := by unfold Member.showKind; split_ifs <;> omega
  rw [pt, show (ora κ gt gp v c a w sign).digest 19 _ = _ from seen_body (by simpa [polys] using short),
    h.statement (by unfold Member.showKind; split_ifs <;> omega) fun _ => view, if_neg k7]
  rfl

/-! ## Approvals -/
theorem allowed_caller (b : Base gt gp pub c a x t) {m : Bytes} (len : m.length < 2 ^ 63) {k}
    (ok : x.approved = some ((seen κ gt gp).digest 20 m)) : evC gt z bk (allowed enc t.duty.who t.approved k m none) := by
  obtain ⟨e, he, same⟩ := b.approved _ ok
  rw [seen_message len, digestBytes_inj] at same
  exact he.trans (congrArg some same.symm)
/-- The signatures in a row after a list of parties, by party. -/
def sigsIn (κ : Fixed) (K : ℕ) (com : Reshare.Committee p) (l : List ℕ) (m : Bytes) : Sigs p (primitives p κ K) := fun i =>
  if num com i ∈ l then some (show (primitives p κ K).sig.Sig from cut m (1 + l.length + l.idxOf (num com i) * sigBytes) sigBytes) else none
theorem allSigned_iff (b : Base gt gp z.public c a x t) {s} (hs : x.task.sharing = some s) {m l}
    (hl : parties m 0 c.all = some l) (count : l.length = c.T) {u : Bytes} (len : u.length < 2 ^ 63) :
    c.allSigned (ora κ gt gp v c a w sign) l "gyre/approval" ((ora κ gt gp v c a w sign).digest 21
      (c.name (ora κ gt gp v c a w sign) ++ keyName (ora κ gt gp v c a w sign) s.rho s.t ++ u)) m (1 + l.length) ↔
      evC gt z bk (allowed enc t.duty.who t.approved (t.duty.committee, t.duty.key.2.2) u (some (sigsIn κ K t.com l m))) := by
  rw [← b.who.numbers] at hl
  have nd : l.Nodup := (parties_some hl).2.2.2.1.imp ne_of_lt
  have card : #(setOf t.com l) = l.length := by rw [← numbers_length t.com, (parties_numbers b.ok subset_rfl hl).1]
  have digest : (ora κ gt gp v c a w sign).digest 21 (c.name (ora κ gt gp v c a w sign) ++ keyName (ora κ gt gp v c a w sign) s.rho s.t ++ u) =
      digestBytes (gt (.hash (.approval (t.duty.committee, t.duty.key.2.2) u))) :=
    (congrArg₂ (fun n k => (seen κ gt gp).digest 21 (n ++ k ++ _)) b.name.2.2 (b.key s hs).2.2.1).trans (seen_approval _ _ len)
  simp only [Committee.allSigned, digest, allowed, evC_bind, evC_hash, evC_map, evC_each]
  set A : Finset (Party p) := {i ∈ t.duty.who.com.members | evC gt z bk (checked enc t.duty.who i .approval
    (gt (.hash (.approval (t.duty.committee, t.duty.key.2.2) u))) (sigsIn κ K t.com l m i))}
  have mem : ∀ i, i ∈ A ↔ i ∈ t.com.members ∧ num t.com i ∈ l ∧ c.signed (ora κ gt gp v c a w sign) (num t.com i) "gyre/approval"
      (digestBytes (gt (.hash (.approval (t.duty.committee, t.duty.key.2.2) u))))
      (cut m (1 + l.length + l.idxOf (num t.com i) * sigBytes) sigBytes) := fun i => by
    simp only [A, mem_filter, sigsIn]
    refine and_congr_right fun hi => ?_
    split_ifs with k
    · exact (b.who.signed hi .approval _ _).symm.trans (and_iff_right k).symm
    · exact iff_of_false id fun e => k e.1
  have sub : A ⊆ setOf t.com l := fun i hi => mem_setOf.2 ⟨((mem i).1 hi).1, ((mem i).1 hi).2.1⟩
  rw [b.who.T, ← count]
  refine ⟨fun all => card.ge.trans (card_le_card fun i hi => (mem i).2 ⟨(mem_setOf.1 hi).1, (mem_setOf.1 hi).2, ?_⟩), fun many k hk => ?_⟩
  · have hk := List.idxOf_lt_length_iff.2 (mem_setOf.1 hi).2
    have := all _ hk
    rwa [List.getD_eq_getElem _ _ hk, List.getElem_idxOf] at this
  · obtain ⟨i, hi, e'⟩ := mem_numbers.1 ((parties_some hl).2.2.2.2 _ (List.getElem_mem hk)).2.2
    have := ((mem i).1 (eq_of_subset_of_card_le sub (card.trans_le many) ▸ mem_setOf.2 ⟨hi, (e' ▸ List.getElem_mem hk : num t.com i ∈ l)⟩)).2.2
    rwa [e', nd.idxOf_getElem, ← List.getD_eq_getElem _ 0 hk] at this
theorem approvals_iff (b : Base gt gp z.public c a x t) {m : Bytes} (len : m.length < 2 ^ 63) (stop) :
    x.approvals (ora κ gt gp v c a w sign) m = some stop ↔ x.task.sharing.isSome ∧ ∃ l ∈ parties m 0 c.all,
      stop = 1 + l.length * (1 + sigBytes) ∧ l.length = c.T ∧ stop < m.length ∧ Member.IsRequest (m.drop stop) ∧
        evC gt z bk (allowed enc t.duty.who t.approved (t.duty.committee, t.duty.key.2.2) (m.drop stop) (some (sigsIn κ K t.com l m))) := by
  rcases hs : x.task.sharing with _ | s
  · simp [Member.approvals, hs]
  simp only [Member.approvals, hs, b.task.1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.isSome_some, true_and,
    Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rw [and_comm, eq_comm]
  exact and_congr_right fun e => e ▸ and_congr_right fun count => and_congr_right' (and_congr_right'
    (allSigned_iff b hs hl count (by simp; omega)))

/-! ## Parts -/
theorem evC_foldlM {α β : Type} (f : α → β → Code p (primitives p κ K) α) (l : List β) (u : α) :
    evC gt z bk (l.foldlM f u) = l.foldl (fun u i => evC gt z bk (f u i)) u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, evC_bind, ih, List.foldl_cons]
/-- The values of block k in a move for parts. -/
def blockOut (gt : (x : In p (primitives p κ K)) → x.Out) (z : Ring p (primitives p κ K)) (bk : Book p.N (primitives p κ K)) (t : TProc p κ K) (sid V : Digest)
    (m : ℕ) (g : ℕ → Option (Finset (Party p))) (u : List Fq) (k : ℕ) : List Fq :=
  let o := (u.take (start u.length m (k + 1))).drop (start u.length m k)
  match g k with
  | some G => if t.party ∈ G then evC gt z bk (Records.Typed.part t sid (gt (.hash (.group V (numbers t.com G)))) G k o) else o.map fun _ => 0
  | none => o.map fun _ => 0
theorem evC_parts {H E n rest V g s u k locked} (live : t.halted = false) (seen : t.seen = some ⟨D, rest, V⟩)
    (node : Records.Typed.place su H E t = (.sum u k, locked)) (short : u.length ≤ 2 ^ 24) (ok : ∀ i < #D, ∀ G ∈ g i, G ⊆ D ∧ #G = 2 * t.com.f + 1) :
    evC gt z bk (Records.Typed.step enc (mat E) su H E n t B (.parts n g) s) =
      ({ values := ((List.range #D).map (blockOut gt z bk t B.sid V #D g u)).flatten }, s) := by
  simp only [Records.Typed.step, node, live, seen, evC_bind, evC_mapM, if_neg (not_not_intro (And.intro short ok)), evC_pure]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [blockOut, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rcases g i with _ | G
  · rfl
  · dsimp only; split_ifs <;> rfl
theorem evC_part (sid d : Digest) (G : Finset (Party p)) (k : ℕ) (u : List Fq) : evC gt z bk (Records.Typed.part t sid d G k u) =
    (G.erase t.party).toList.foldl (fun u i => u.mapIdx fun n e =>
      let y := nth (gt (.pad (gt (.half (t.out i) sid (num t.com t.party) (num t.com i)) +
        gt (.half ((t.keys i).getD 0) sid (num t.com i) (num t.com t.party))) sid
        (min (num t.com i) (num t.com t.party)) (max (num t.com i) (num t.com t.party)) d k)) n
      if num t.com t.party < num t.com i then e + y else e - y) (u.map (t.com.weight G t.party * ·)) := by
  rw [Records.Typed.part, evC_foldlM]; rfl
theorem length_blockOut {sid V m g u k} (hk : k < m) :
    (blockOut gt z bk t sid V m g u k).length = start u.length m (k + 1) - start u.length m k := by
  have : ((u.take (start u.length m (k + 1))).drop (start u.length m k)).length = start u.length m (k + 1) - start u.length m k := by
    rw [block_slice hk]; simp [start]
  unfold blockOut
  rcases g k with _ | G <;> dsimp only
  · rwa [List.length_map]
  split_ifs
  · rwa [evC_part, foldl_pads (num t.com t.party < num t.com ·), List.length_mapIdx, List.length_map]
  · rwa [List.length_map]
/-- The groups of a request are sets of 2f + 1 dealers. -/
theorem groupsOf_spec (b : Base gt gp pub c a x t) (h : Dealt gt x w t B) (s : Holds r t B D) {y : Shade p} (hb : y.batch = x.batch)
    (hc : y.com = t.com) {m i req} (asked : request m i r.members t.com.f = some req) (k) :
    ∀ G ∈ groupsOf y req k, G ⊆ D ∧ #G = 2 * t.com.f + 1 := by
  intro G hG
  rw [groupsOf, hb, hc, h.size.1] at hG
  split_ifs at hG
  · cases hG; exact (group_numbers b.ok (s.members.2.1.trans h.listed.2.1) (s.members.1 ▸ asked) _).2
  · cases hG
/-- The parts on bytes are the slices of the typed values at the wanted blocks whose group holds the member. -/
theorem parts_eq (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (h : Dealt gt x w t B) (s : Holds r t B D) {y : Shade p}
    (hb : y.batch = x.batch) (hc : y.com = t.com) {V} (view : r.view = digestBytes V) {m i req}
    (asked : request m i r.members t.com.f = some req) (u : List Fq) :
    x.parts (ora κ gt gp v c a w sign) r u req = 2 :: pack (req.blocks.flatMap fun k => if x.me ∈ req.group t.com.f k then
      (((List.range #D).map (blockOut gt z bk t B.sid V #D (groupsOf y req) u)).flatten.take (k * u.length / r.members.length)).drop
        ((k - 1) * u.length / r.members.length) else []) := by
  obtain ⟨⟨members, all, -⟩, -, got, -⟩ := s
  replace all := all.trans h.listed.2.1
  rw [members] at asked
  simp only [Member.parts, h.size.1, members, numbers_length]
  refine congrArg (2 :: pack ·) (List.flatMap_congr fun k hk => ?_)
  split_ifs with mine
  swap; · rfl
  have range := mem_upTo.1 ((parties_some (request_some asked).2.1).2.2.2.2 k hk).2.2
  rw [numbers_length] at range
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨rise, sub, -⟩ := group_numbers b.ok all asked (k + 1)
  have groups : groupsOf y req k = some (setOf t.com (req.group t.com.f (k + 1))) := by rw [groupsOf, if_pos hk, hb, hc, h.size.1]
  set G := setOf t.com (req.group t.com.f (k + 1))
  have few := b.who.few all
  have slice := slice_flatten (L := blockOut gt z bk t B.sid V #D (groupsOf y req) u) (s := start u.length #D) (by simp [start])
    (fun _ _ e => Nat.div_le_div_right (Nat.mul_le_mul_right _ e)) (fun _ => length_blockOut) (show k < #D by omega)
  have pad (l : Party p) (hl : l ∈ G.erase t.party) : (ora κ gt gp v c a w sign).pads (xor ((ora κ gt gp v c a w sign).padHalf
        (x.made (ora κ gt gp v c a w sign) (num t.com l)) x.batch.sid x.me (num t.com l)) ((ora κ gt gp v c a w sign).padHalf
        (r.got.getD ((numbers t.com D).idxOf (num t.com l)) []) x.batch.sid (num t.com l) x.me)) x.batch.sid (min x.me (num t.com l))
        (max x.me (num t.com l)) ((ora κ gt gp v c a w sign).digest 18 (r.view ++ putParties (numbers t.com G))) (k + 1) =
      nth (gt (.pad (gt (.half (t.out l) B.sid (num t.com t.party) (num t.com l)) +
        gt (.half ((t.keys l).getD 0) B.sid (num t.com l) (num t.com t.party))) B.sid
        (min (num t.com l) (num t.com t.party)) (max (num t.com l) (num t.com t.party)) (gt (.hash (.group V (numbers t.com G)))) k)) := by
    have l₁ := b.who.lt l
    have l₂ := b.who.lt t.party
    rw [← seen_pads (gp := gp) _ _ (min_lt_iff.2 (.inl l₁)) (max_lt l₁ l₂) _ (show k + 1 < 2 ^ 32 by omega), ← xor_bytesOf,
      ← seen_half (gp := gp) _ _ l₂ l₁, ← seen_half (gp := gp) _ _ l₁ l₂, ← seen_group (gp := gp) _ (by
        rw [numbers_length]; exact (b.who.few (sub.trans all)).trans_lt (by norm_num)) (fun n hn => by
        obtain ⟨j, -, rfl⟩ := mem_numbers.1 hn; exact b.who.lt j), min_comm, max_comm,
      h.made R b (all (sub (mem_of_mem_erase hl))), ← members, got l (sub (mem_of_mem_erase hl)) (ne_of_mem_erase hl), h.sid, view, b.me.1]
    cases t.keys l
    · rw [Option.getD_none, bytesOf_zero]; rfl
    · rfl
  rw [Nat.add_sub_cancel, show (k + 1) * u.length / #D = start u.length #D (k + 1) from rfl,
    show k * u.length / #D = start u.length #D k from rfl, slice, blockOut, groups]
  simp only [if_pos (show t.party ∈ G from mem_setOf.2 ⟨b.me.2.2.1, b.me.1 ▸ mine⟩), evC_part, block_slice (show k < #D by omega)]
  rw [foldl_pads (num t.com t.party < num t.com ·), ← rise, b.me.1]
  refine List.ext_getElem (by simp [start]) fun n _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx, start]
  rw [weight_numbers b.ok (sub.trans all) b.me.2.2.1, ← numbers_erase b.ok (sub.trans all) b.me.2.2.1, sum_numbers, sum_map_toList]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  have := pad l hl
  rw [b.me.1] at this
  simp only [← this]

/-! ## Answers -/
/-- The text of an objection between two members. -/
theorem Seated.objection {c₀ : Record p (primitives p κ K)} (S : Seated gt gp pub c c₀) {j i : Party p} (hj : j ∈ c₀.com.members) (hi : i ∈ c₀.com.members) :
    objectionText (seen κ gt gp) c (num c₀.com j) (num c₀.com i) = digestBytes (gt (.hash (.objection (c₀.keys j) (c₀.vk i)))) := by
  have l₁ := (S.sizes (S.mem.1 hj)).2.1
  have l₂ := (S.sizes (S.mem.1 hi)).1
  rw [S.keys hj, S.vk hi]
  exact seen_digest rfl ⟨l₁, fun _ e => Option.some.inj e ▸ l₂⟩ (by rw [List.length_append, l₁, l₂]; norm_num)
/-- The answer to an objection against the member is the sealed key that the typed process sends. -/
theorem answer_eq (S : Sizes κ) (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (h : Dealt gt x w t B) {m l}
    (ok : objections (ora κ gt gp v c a w sign) c x.batch.listed m 0 = some l) {u} (hu : u ∈ l) (mine : u.2 = x.me) (H E n s) :
    ∃ j, member t.com u.1 = some j ∧ ∃ ct : Bytes, ∃ k : Key, evC gt z bk (Records.Typed.step enc (mat E) su H E n t B
        (.answer n j (show (primitives p κ K).sig.Sig from (cut m (l.idxOf u * (2 + sigBytes)) (2 + sigBytes)).drop 2)) s) =
        ({ ct := some ct, keys := [k] }, s) ∧ x.batch.fresh (ora κ gt gp v c a w sign) x.seed x.me u.1 = ct ++ bytesOf k := by
  obtain ⟨ne, mem, sig⟩ := objections_some ok hu
  obtain ⟨j, hj, e⟩ := mem_numbers.1 (h.listed.1 ▸ mem)
  have hm := h.listed.2.1 hj
  rw [mine, ← e, b.me.1] at ne sig
  obtain ⟨hd, o, own, all⟩ := h.own
  obtain ⟨parcel, hp⟩ := Option.isSome_iff_exists.1 ((all j).1.2 ⟨hj, fun k => ne (k ▸ rfl)⟩)
  obtain ⟨mj, hM⟩ := Option.isSome_iff_exists.1 (show (B.M j).isSome by simpa [members] using hj)
  obtain ⟨spare, fine, -⟩ := h.spare j mj hM
  obtain ⟨⟨ct, secret⟩, wrap, len, len'⟩ := S.wraps _ (bytesOf (t.coins j)) (length_bytesOf _) fine
  rw [show objectionText (ora κ gt gp v c a w sign) c _ _ = _ from b.who.objection hm b.me.2.2.1] at sig
  have wrapped : (primitives p κ K).wrap mj.2 (t.coins j) = (ct, keyOf secret) := congrArg
    (fun o : Option (Bytes × Bytes) => ((o.getD (zeros kemBytes, zeros 32)).1, keyOf (o.getD (zeros kemBytes, zeros 32)).2)) wrap
  refine ⟨j, e ▸ member_of b.ok hm, ct, t.out j + gt (.mask true (keyOf secret) ct B.sid (num t.com t.party) (num t.com j) parcel.kappa), ?_, ?_⟩
  · simp only [Records.Typed.step, own, Option.bind_some, hp, hM, Records.Typed.signedBy, evC_bind, evC_hash,
      if_neg (not_not_intro ((b.who.signed hm .objection _ _).1 sig)), wrapped]
    rfl
  · have coins : (ora κ gt gp v c a w sign).spareCoins x.seed x.batch.sid x.me (num t.com j) = bytesOf (t.coins j) := by
      rw [h.keys.2.2, bytesOf_bitsOf]
      show List.ofFn ((party κ (publics κ v.ids) c (num t.com j)).elim 0 w.coins) = _
      rw [b.who.party R hm]; rfl
    rw [← e, Batch.fresh, spare, coins, show (ora κ gt gp v c a w sign).encapsulate _ _ = _ from wrap, Batch.seal,
      show (ora κ gt gp v c a w sign).dealtKey _ _ _ _ = _ from h.made R b hm, ← xor_bytesOf, (all j).2 parcel hp,
      ← seen_mask (gp := gp) _ _ (b.who.lt _) (b.who.lt _) _ _ len, ← seen_kappa (gp := gp) _ _ (b.who.lt _) (b.who.lt _), bytesOf_keyOf len',
      h.sid, b.me.1]
    rfl
end Gyre.Party.Many
