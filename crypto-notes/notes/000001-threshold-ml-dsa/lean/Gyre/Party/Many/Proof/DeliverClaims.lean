import Gyre.Party.Many.Proof.DeliverDefs
import Gyre.Party.Bridge.Proof.DeliverClaims
/-! # Digests, tags and quorums on bytes are those of the typed process -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Book Public)
open Gyre.Records.Typed (In Node Record tagsOn valid checked numbers member mem_numbers numbers_length member_of num_same)
open Gyre.Party.Bridge (Width wd Seed32 bitsOf bytesOf keyOf digestOf digestBytes events proofsOf bytesOf_bitsOf length_digestBytes length_bytesOf)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (digestBytes_zero bytesOf_zero bytesOf_keyOf eq_bytesOf xor_bytesOf zip_idx)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}

/-! ## Digests -/
theorem seen_statement {k : ℕ} (hk : k < 256) (sid V y : Digest) :
    (seen κ gt gp).digest 17 (byte k :: digestBytes sid ++ digestBytes V ++ digestBytes y) = digestBytes (gt (.hash (.statement k sid V y))) :=
  seen_digest rfl hk (by simp)
theorem seen_next (V : Digest) {e : Event p} {k b} (h : events e = some (k, b)) (len : b.length < 2 ^ 63) :
    (seen κ gt gp).view (digestBytes V) k b = digestBytes (gt (.hash (.next V e))) :=
  seen_view (by simp only [raw, h, Option.map_some]) trivial (by simp; omega)
theorem seen_body {v : List Fq} (len : v.length ≤ 2 ^ 24) : (seen κ gt gp).digest 19 (pack v) = digestBytes (gt (.hash (.body v))) :=
  seen_digest rfl trivial (by rw [pack_length, packedLen]; omega)
theorem seen_group (V : Digest) {G : List ℕ} (len : G.length < 256) (small : ∀ i ∈ G, i < 256) :
    (seen κ gt gp).digest 18 (digestBytes V ++ putParties G) = digestBytes (gt (.hash (.group V G))) :=
  seen_digest rfl ⟨len, small⟩ (by simp [length_putParties]; omega)
theorem seen_message {m : Bytes} (len : m.length < 2 ^ 63) : (seen κ gt gp).digest 20 m = digestBytes (gt (.hash (.message m))) :=
  seen_digest rfl trivial (by omega)
theorem seen_approval (a k : Digest) {m : Bytes} (len : m.length < 2 ^ 63) :
    (seen κ gt gp).digest 21 (digestBytes a ++ digestBytes k ++ m) = digestBytes (gt (.hash (.approval (a, k) m))) :=
  seen_digest rfl trivial (by simp; omega)
theorem seen_key (rho : Rho) (t : Vec 6 Fq) : keyName (seen κ gt gp) rho t = digestBytes (gt (.hash (.key rho t))) :=
  seen_digest rfl trivial (by simp only [List.length_append, List.length_ofFn, pack_length, packedLen]; norm_num)
theorem seen_name (sid V : Digest) (rho : Rho) (t : Vec 6 Fq) : (made (seen κ gt gp) (digestBytes sid) (digestBytes V) rho t).name =
    digestBytes (gt (.hash (.name sid V (gt (.hash (.key rho t)))))) := by
  rw [made, seen_key]; exact seen_digest rfl trivial (by simp)

variable {z : Ring p (primitives p κ K)} {v : Locks p K} {c : Committee} {a : ℕ} {bk : Book p.N (primitives p κ K)} {pub : Public p.N (primitives p κ K)}
  {x : Member} {w : Wallet p} {sign : Seed → Seed32} {t : TProc p κ K} {B : TBatch p κ K} {r : Run} {D : Finset (Party p)}
  {c₀ : Record p (primitives p κ K)} {l : Party p}
theorem Seated.lt (S : Seated gt gp pub c c₀) (j : Party p) : num c₀.com j < 256 := (S.small j).trans_lt (by norm_num)
/-- All members, by number. -/
theorem Seated.numbers (S : Seated gt gp pub c c₀) : numbers c₀.com c₀.com.members = c.all := S.all
theorem Seated.few (S : Seated gt gp pub c c₀) (h : D ⊆ c₀.com.members) : #D ≤ 128 :=
  (card_le_card h).trans (S.card.trans_le S.seatable.short)
/-- The number of a member names it. -/
theorem Seated.party (S : Seated gt gp z.public c c₀) (R : Rooted gt gp v z) (hl : l ∈ c₀.com.members) :
    party κ (publics κ v.ids) c (num c₀.com l) = some l := by
  rw [R.publics, ← S.member, member_of S.ok hl]
/-- A signature under the key of a member, on bytes and in the typed process. -/
theorem Seated.signed' (S : Seated gt gp z.public c c₀) (hl : l ∈ c₀.com.members) (u) (y : Digest) (σ : Bytes) :
    c.signed (seen κ gt gp) (num c₀.com l) (useText u) (digestBytes y) σ ↔ evC gt z bk (checked enc c₀ l u y (some σ)) := by
  refine (and_iff_right (by cases u <;> decide)).trans ?_
  simp only [checked, Option.elim_some]
  split_ifs with h
  · rw [S.vk hl]; exact ⟨fun k => ⟨_, rfl, k⟩, fun ⟨_, e, k⟩ => Option.some.inj e ▸ k⟩
  · rw [S.honest hl h]; exact (iff_of_eq (if_neg h)).symm
theorem Seated.signed (S : Seated gt gp z.public c c₀) (hl : l ∈ c₀.com.members) (u) (y : Digest) (σ : Bytes) {c' : Committee} :
    c.signed (ora κ gt gp v c' a w sign) (num c₀.com l) (useText u) (digestBytes y) σ ↔ evC gt z bk (checked enc c₀ l u y (some σ)) :=
  S.signed' hl u y σ
theorem Dealt.made (h : Dealt gt x w t B) (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (hl : l ∈ t.com.members) :
    x.made (ora κ gt gp v c a w sign) (num t.com l) = bytesOf (t.out l) := by
  rw [h.keys.2.1, bytesOf_bitsOf]
  show List.ofFn ((party κ (publics κ v.ids) c (num t.com l)).elim 0 w.keys) = _
  rw [b.who.party R hl]; rfl
theorem Dealt.statement (h : Dealt gt x w t B) {kind : ℕ} (hk : kind < 256) {V : Digest}
    (view : kind ≠ 7 → r.view = digestBytes V) (y : Digest) : x.statement (ora κ gt gp v c a w sign) r kind (digestBytes y) =
      digestBytes (gt (.hash (.statement kind B.sid (if kind = 7 then 0 else V) y))) := by
  rw [← seen_statement (gp := gp) hk, Member.statement, h.sid]
  split_ifs with e
  · rw [digestBytes_zero]; rfl
  · rw [view e]; rfl
theorem ora_tag (k : Key) (sid : Digest) {i l : ℕ} (hi : i < 256) (hl : l < 256) (y : Digest) :
    (ora κ gt gp v c a w sign).tag ((ora κ gt gp v c a w sign).tagKey (bytesOf k) (digestBytes sid) i l) (digestBytes sid)
      l i (digestBytes y) = bytesOf (gt (.tag (gt (.tagKey k sid i l)) sid i l y)) := by
  rw [← seen_tag (gp := gp) _ _ hi hl, ← seen_tagKey (gp := gp) _ _ hi hl]; rfl

/-! ## Tags -/
theorem evC_tagsOn (sid y : Digest) : evC gt z bk (tagsOn t sid y) = fun l => (t.keys l).map fun k =>
    gt (.tag (gt (.tagKey k sid (num t.com l) (num t.com t.party))) sid (num t.com l) (num t.com t.party) y) := by
  rw [tagsOn, evC_each]; funext l; cases t.keys l <;> rfl
/-- The tags of a statement, one for each other dealer, under the zero key where no key was accepted. -/
theorem vouch_tags' (b : Base gt gp pub c a x t) (h : Dealt gt x w t B) (s : Holds r t B D)
    (y : Digest) : (((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun (l, k) => (ora κ gt gp v c a w sign).tag
      ((ora κ gt gp v c a w sign).tagKey k x.batch.sid l x.me) x.batch.sid x.me l (digestBytes y)) =
    ((r.members.filter (· ≠ x.me)).map fun l => match (member t.com l).bind (evC gt z bk (tagsOn t B.sid y)) with
      | some k => bytesOf k
      | none => (seen κ gt gp).tag ((seen κ gt gp).tagKey (zeros 32) x.batch.sid l x.me) x.batch.sid x.me l (digestBytes y)).flatten := by
  obtain ⟨⟨members, sub, -⟩, len, got, -⟩ := s
  replace sub := sub.trans h.listed.2.1
  rw [zip_idx [] (members ▸ numbers_nodup b.ok sub) (by rw [len, members, numbers_length]), List.filter_map, List.flatMap_map, List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun n hn => ?_)
  obtain ⟨mem, ne⟩ := List.mem_filter.1 hn
  obtain ⟨l, hl, rfl⟩ := mem_numbers.1 (members ▸ mem)
  have ne : l ≠ t.party := fun e => by simp [b.me.1, e] at ne
  simp only [got l hl ne, member_of b.ok (sub hl), Option.bind_some, evC_tagsOn]
  rcases t.keys l with _ | k
  · rfl
  · rw [h.sid, b.me.1]; exact ora_tag k B.sid (b.who.lt l) (b.who.lt t.party) y

/-! ## Quorums -/
omit [Width] in
theorem proofsOf_some {P : List ℕ} {b : Bytes} {i : ℕ} {l} (h : proofsOf P b i = some l) : (l.map (·.1)).Nodup ∧ ∀ u ∈ l, u.1 ∈ P := by
  simp only [proofsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨k, hk, _, -, rfl⟩ := h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hk
  have e (g : ℕ → Bytes) : (k.mapIdx fun n j => (j, g n)).map (·.1) = k := List.ext_getElem (by simp) fun _ _ _ => by simp
  exact ⟨by rw [e]; exact rise.imp ne_of_lt, fun a ha => (mem _ (e _ ▸ List.mem_map_of_mem (f := (·.1)) ha)).2.2⟩
theorem mem_valid {y : Party p → Digest} {τ j} : j ∈ evC gt z bk (valid enc t B y τ) ↔ (B.M j).isSome ∧ match τ j with
    | some (.inl u) => u = gt (.tag (gt (.tagKey (t.out j) B.sid (num t.com t.party) (num t.com j))) B.sid (num t.com t.party) (num t.com j) (y j))
    | some (.inr s) => evC gt z bk (checked enc t.duty.who j .statement (y j) (some s))
    | none => False := by
  simp only [valid, evC_map, evC_each, mem_filter, mem_univ, true_and]
  refine and_congr_right fun h => ?_
  rw [if_neg (by simpa using Option.isSome_iff_ne_none.1 h)]
  rcases τ j with _ | _ | _ <;> rfl
/-- The member and the senders whose proofs hold are the members that the typed process counts. -/
theorem count_valid (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (h : Dealt gt x w t B) (sub : D ⊆ members B)
    {l : List (ℕ × Bytes)} (nd : (l.map (·.1)).Nodup) (mem : ∀ u ∈ l, u.1 ∈ numbers t.com D) {Y : ℕ → Bytes} {y : Party p → Digest}
    (hY : ∀ j ∈ D, Y (num t.com j) = digestBytes (y j)) :
    1 + (l.countP fun u => decide (x.Vouched (ora κ gt gp v c a w sign) u.1 u.2 (Y u.1))) =
      #(insert t.party (evC gt z bk (valid enc t B y (proofsIn κ K t.com l)))) := by
  have all := h.listed.2.1
  have one : ∀ j, j ∈ (evC gt z bk (valid enc t B y (proofsIn κ K t.com l))).erase t.party ↔
      j ∈ t.com.members ∧ ∃ u ∈ l, u.1 = num t.com j ∧ x.Vouched (ora κ gt gp v c a w sign) u.1 u.2 (Y u.1) := fun j => by
    rw [mem_erase, mem_valid]
    by_cases hm : j ∈ t.com.members
    swap; · exact iff_of_false (fun k => hm (all (mem_filter.2 ⟨mem_univ _, k.2.1⟩))) fun k => hm k.1
    rw [and_iff_right hm]
    rcases e : l.find? (·.1 = num t.com j) with _ | ⟨n, s⟩
    · rw [show proofsIn κ K t.com l j = none from congrArg (Option.map _) e]
      exact iff_of_false (fun k => k.2.2) fun ⟨u, hu, e', _⟩ => by simpa [e'] using List.find?_eq_none.1 e u hu
    obtain rfl : n = num t.com j := by simpa using List.find?_some e
    have here := List.mem_of_find?_eq_some e
    have hj : j ∈ D := (num_mem_numbers b.ok (sub.trans all) hm).1 (mem _ here)
    have listed : (B.M j).isSome := by simpa [members] using sub hj
    have only : (∃ u ∈ l, u.1 = num t.com j ∧ x.Vouched (ora κ gt gp v c a w sign) u.1 u.2 (Y u.1)) ↔
        x.Vouched (ora κ gt gp v c a w sign) (num t.com j) s (Y (num t.com j)) :=
      ⟨fun ⟨u, hu, e', k⟩ => by rwa [List.inj_on_of_nodup_map nd hu here e'] at k, fun k => ⟨_, here, rfl, k⟩⟩
    rw [only, Member.Vouched, hY j hj, h.made R b hm, h.sid, b.task.1, b.me.1, ora_tag _ _ (b.who.lt _) (b.who.lt _)]
    refine and_congr (num_iff b.ok hm b.me.2.2.1).not.symm ((and_iff_right listed).trans ?_)
    by_cases len : s.length = 32
    · rw [if_pos len, eq_bytesOf len, show proofsIn κ K t.com l j = some (.inl (keyOf s)) from
        (congrArg (Option.map _) e).trans (congrArg some (if_pos len))]
    · rw [if_neg len, show proofsIn κ K t.com l j = some (.inr s) from (congrArg (Option.map _) e).trans (congrArg some (if_neg len))]
      exact (b.who.signed hm .statement (y j) s).symm
  rw [show ∀ A : Finset (Party p), insert t.party A = insert t.party (A.erase t.party) from fun A => by ext; simp,
    card_insert_of_notMem (notMem_erase _ _), add_comm,
    ← card_image_of_injOn (f := num t.com) fun i hi j hj => num_same b.ok ((one i).1 hi).1 ((one j).1 hj).1,
    List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _))]
  congr 2
  ext n
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_image, one]
  exact ⟨fun ⟨u, ⟨hu, k⟩, e⟩ => let ⟨j, hj, e'⟩ := mem_numbers.1 (mem u hu); ⟨j, ⟨all (sub hj), u, hu, e'.symm, k⟩, e'.trans e⟩,
    fun ⟨j, ⟨_, u, hu, e', k⟩, e⟩ => ⟨u, ⟨hu, k⟩, e'.trans e⟩⟩
theorem quorum_iff (R : Rooted gt gp v z) (b : Base gt gp z.public c a x t) (h : Dealt gt x w t B) (s : Holds r t B D) {kind y}
    (hy : x.statement (ora κ gt gp v c a w sign) r kind (zeros 64) = digestBytes y) (m : Bytes) :
    x.Quorum (ora κ gt gp v c a w sign) r kind m ↔ ∃ l ∈ proofsOf r.members m 0,
      t.com.T ≤ #(insert t.party (evC gt z bk (valid enc t B (fun _ => y) (proofsIn κ K t.com l)))) := by
  refine exists_congr fun l => and_congr_right fun hl => ?_
  obtain ⟨nd, mem⟩ := proofsOf_some (show proofsOf r.members m 0 = some l from hl)
  rw [← count_valid R b h s.members.2.1 nd (s.members.1 ▸ mem) (Y := fun _ => digestBytes y) fun _ _ => rfl, hy, b.task.1, b.who.T]
end Gyre.Party.Many
