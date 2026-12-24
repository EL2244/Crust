import Gyre.Party.Bridge.Proof.DeliverDefs
import Gyre.Party.Proof.AlgebraTyped
/-! # Digests, tags and quorums on bytes are those of the typed process -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Seeds Book)
open Gyre.Keyed.Typed (In Node Record tagsOn valid checked)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}

/-! ## Bytes of keys and numbers of parties -/
theorem digestBytes_zero : digestBytes 0 = zeros 64 := by decide +kernel
theorem bytesOf_zero : bytesOf 0 = zeros 32 := by decide +kernel
theorem bytesOf_keyOf {b : Bytes} (h : b.length = 32) : bytesOf (keyOf b) = b :=
  (bytesOf_bitsOf _).trans (List.ext_getElem (by simp [h]) fun i _ h' => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h'])
theorem eq_bytesOf {b : Bytes} (h : b.length = 32) {k : Key} : b = bytesOf k ↔ keyOf b = k :=
  ⟨fun e => e ▸ keyOf_bytesOf k, fun e => e ▸ (bytesOf_keyOf h).symm⟩
theorem xor_bytesOf (a b : Key) : xor (bytesOf a) (bytesOf b) = bytesOf (a + b) := by
  have bit (m n : Fin 256) (t : ℕ) : (((m ^^^ n).val / 2 ^ t : ℕ) : ZMod 2) = (m.val / 2 ^ t : ℕ) + (n.val / 2 ^ t : ℕ) := by
    rw [Fin.xor_val_of_two_pow (w := 8), Nat.xor_div_two_pow, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.xor_mod_two_eq]
  refine (eq_bytesOf (by simp [xor])).2 (funext fun j => ?_)
  have hj : j.val / 8 < 32 := by omega
  conv_rhs => rw [← keyOf_bytesOf a, ← keyOf_bytesOf b]
  simp only [keyOf, bitsOf, Pi.add_apply, xor]
  rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa),
    List.getElem_zipWith, bit]
@[simp] theorem party_num (j : Party p) : Drawn.party p (num j) = some j := by
  have := j.isLt
  rw [Drawn.party, dif_pos ⟨Nat.succ_pos _, this⟩]; rfl
theorem num_inj {i j : Party p} : num i = num j ↔ i = j := Party.num_injective.eq_iff
theorem rising_mem {G : Finset (Party p)} {j} : num j ∈ Party.rising G ↔ j ∈ G := Party.num_mem_rising
theorem of_mem_rising {G : Finset (Party p)} {a} (h : a ∈ Party.rising G) : ∃ j ∈ G, num j = a := Party.mem_rising.1 h
theorem zip_idx {α : Type} {P : List ℕ} {v : List α} (d : α) (nd : P.Nodup) (len : v.length = P.length) :
    P.zip v = P.map fun a => (a, v.getD (P.idxOf a) d) :=
  List.ext_getElem (by simp [len]) fun k h h' => by
    have hk : k < P.length := by simpa using h'
    simp [nd.idxOf_getElem k hk, len ▸ hk]

/-! ## Digests -/
section Digests
variable (hN : p.N < 256)
include hN
theorem seen_statement {k : ℕ} (hk : k < 256) (sid V y : Digest) :
    (seen κ gt gp).digest 17 (byte k :: digestBytes sid ++ digestBytes V ++ digestBytes y) = digestBytes (gt (.hash (.statement k sid V y))) :=
  seen_digest hN rfl hk (by simp)
theorem seen_next (V : Digest) {e : Event p} {k b} (h : events e = some (k, b)) (len : b.length < 2 ^ 63) :
    (seen κ gt gp).view (digestBytes V) k b = digestBytes (gt (.hash (.next V e))) :=
  seen_view hN (by simp only [raw, h, Option.map_some]) trivial (by simp; omega)
theorem seen_body {v : List Fq} (len : v.length ≤ 2 ^ 24) : (seen κ gt gp).digest 19 (pack v) = digestBytes (gt (.hash (.body v))) :=
  seen_digest hN rfl trivial (by rw [pack_length, packedLen]; omega)
theorem seen_group (V : Digest) (G : Finset (Party p)) :
    (seen κ gt gp).digest 18 (digestBytes V ++ putParties (Party.rising G)) = digestBytes (gt (.hash (.group V G))) := by
  have := card_le_univ G
  refine seen_digest hN ?_ trivial (by simp [length_putParties] at this ⊢; omega)
  simp only [raw, putParties, Party.rising, List.map_map, List.length_map, length_sort]; rfl
theorem seen_message {m : Bytes} (len : m.length < 2 ^ 63) : (seen κ gt gp).digest 20 m = digestBytes (gt (.hash (.message m))) :=
  seen_digest hN rfl trivial (by omega)
theorem seen_approval (a k : Digest) {m : Bytes} (len : m.length < 2 ^ 63) :
    (seen κ gt gp).digest 21 (digestBytes a ++ digestBytes k ++ m) = digestBytes (gt (.hash (.approval (a, k) m))) :=
  seen_digest hN rfl trivial (by simp; omega)
theorem seen_key (rho : Rho) (t : Vec 6 Fq) : keyName (seen κ gt gp) rho t = digestBytes (gt (.hash (.key rho t))) :=
  seen_digest hN rfl trivial (by simp only [List.length_append, List.length_ofFn, pack_length, packedLen]; norm_num)
theorem seen_name (sid V : Digest) (rho : Rho) (t : Vec 6 Fq) : (made (seen κ gt gp) (digestBytes sid) (digestBytes V) rho t).name =
    digestBytes (gt (.hash (.name sid V (gt (.hash (.key rho t)))))) := by
  rw [made, seen_key hN]; exact seen_digest hN rfl trivial (by simp)
end Digests

variable (κ gt gp) in
/-- The oracles of a member on drawn secrets, over the glued table. -/
abbrev ora (c : Committee) (v : Drawn.Vault p) (x : Member) (w : Drawn.Wallet p) (sign : Seed → Seed32) : Oracles :=
  Drawn.oracles κ (glued κ wd gt gp) c v x.me w sign
variable {z : Seeds p.N (prims κ)} {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {bk : Book p.N (prims κ)}
  {x : Member} {w : Drawn.Wallet p} {sign : Seed → Seed32} {t : TProc p κ} {B : TBatch p κ} {r : Run} {D : Finset (Party p)}
theorem Dealt.made (h : Dealt gt x w t B) (l : Party p) : x.made (ora κ gt gp c v x w sign) (num l) = bytesOf (t.out l) := by
  rw [h.keys.2.1, bytesOf_bitsOf]
  show List.ofFn ((Drawn.party p (num l)).elim 0 w.keys) = _
  rw [party_num]; rfl
theorem Dealt.statement (hN : p.N < 256) (h : Dealt gt x w t B) {kind : ℕ} (hk : kind < 256) {V : Digest}
    (view : kind ≠ 7 → r.view = digestBytes V) (y : Digest) : x.statement (ora κ gt gp c v x w sign) r kind (digestBytes y) =
      digestBytes (gt (.hash (.statement kind B.sid (if kind = 7 then 0 else V) y))) := by
  rw [← seen_statement (gp := gp) hN hk, Member.statement, h.sid]
  split_ifs with e
  · rw [digestBytes_zero]; rfl
  · rw [view e]; rfl
theorem Ground.signed (g : Ground gt gp z v c c₀ bk) (i : Party p) (u) (y : Digest) (σ : Bytes) :
    c.signed (ora κ gt gp c v x w sign) (num i) (useText u) (digestBytes y) σ ↔ evC gt z bk (checked enc i u y (some σ)) :=
  (and_iff_right (by cases u <;> decide)).trans (g.verify i (enc (u, y)) σ).symm
theorem ora_tag (hN : p.N < 256) (k : Key) (sid : Digest) (i l : Party p) (y : Digest) :
    (ora κ gt gp c v x w sign).tag ((ora κ gt gp c v x w sign).tagKey (bytesOf k) (digestBytes sid) (num i) (num l)) (digestBytes sid)
      (num l) (num i) (digestBytes y) = bytesOf (gt (.tag (gt (.tagKey k sid i l)) sid i l y)) := by
  rw [← seen_tag (gp := gp) hN, ← seen_tagKey (gp := gp) hN]; rfl

/-! ## Tags -/
theorem evC_tagsOn (sid y : Digest) : evC gt z bk (tagsOn t sid y) =
    fun l => (t.keys l).map fun k => gt (.tag (gt (.tagKey k sid l t.party)) sid l t.party y) := by
  rw [tagsOn, evC_each]; funext l; cases t.keys l <;> rfl
/-- The tags of a statement, one for each other dealer, under the zero key where no key was accepted. -/
theorem vouch_tags' (hN : p.N < 256) (b : Base gt gp c x t) (h : Dealt gt x w t B) (members : r.members = Party.rising D)
    (len : r.got.length = #D) (got : ∀ l ∈ D, l ≠ t.party → r.got.getD (r.members.idxOf (num l)) [] = (t.keys l).elim (zeros 32) bytesOf)
    (y : Digest) : (((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun (l, k) => (ora κ gt gp c v x w sign).tag
      ((ora κ gt gp c v x w sign).tagKey k x.batch.sid l x.me) x.batch.sid x.me l (digestBytes y)) =
    ((r.members.filter (· ≠ x.me)).map fun l => match (Drawn.party p l).bind (evC gt z bk (tagsOn t B.sid y)) with
      | some k => bytesOf k
      | none => (seen κ gt gp).tag ((seen κ gt gp).tagKey (zeros 32) x.batch.sid l x.me) x.batch.sid x.me l (digestBytes y)).flatten := by
  rw [zip_idx [] (members ▸ rising_nodup D) (by rw [len, members, length_rising]), List.filter_map, List.flatMap_map, List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  obtain ⟨mem, ne⟩ := List.mem_filter.1 ha
  obtain ⟨l, hl, rfl⟩ := of_mem_rising (members ▸ mem)
  have ne : l ≠ t.party := fun e => by simp [b.me.1, e] at ne
  simp only [got l hl ne, party_num, Option.bind_some, evC_tagsOn]
  rcases t.keys l with _ | k
  · rfl
  · rw [h.sid, b.me.1]; exact ora_tag hN k B.sid l t.party y
theorem vouch_tags (hN : p.N < 256) (b : Base gt gp c x t) (h : Dealt gt x w t B) (members : r.members = Party.rising D)
    (len : r.got.length = #D) (got : ∀ l ∈ D, l ≠ t.party → r.got.getD (r.members.idxOf (num l)) [] = (t.keys l).elim (zeros 32) bytesOf)
    {kind body y} (hy : x.statement (ora κ gt gp c v x w sign) r kind body = digestBytes y) :
    (x.vouch (ora κ gt gp c v x w sign) r kind body).1 = ((r.members.filter (· ≠ x.me)).map fun l =>
      match (Drawn.party p l).bind (evC gt z bk (tagsOn t B.sid y)) with
      | some k => bytesOf k
      | none => (seen κ gt gp).tag ((seen κ gt gp).tagKey (zeros 32) x.batch.sid l x.me) x.batch.sid x.me l (digestBytes y)).flatten := by
  simp only [Member.vouch, hy]; exact vouch_tags' hN b h members len got y

/-! ## Quorums -/
theorem proofsOf_some {b : Bytes} {i : ℕ} {l} (h : proofsOf (Party.rising D) b i = some l) :
    (l.map (·.1)).Nodup ∧ ∀ a ∈ l, ∃ j ∈ D, num j = a.1 := by
  simp only [proofsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨k, hk, _, -, rfl⟩ := h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hk
  have e (g : ℕ → Bytes) : (k.mapIdx fun n j => (j, g n)).map (·.1) = k := List.ext_getElem (by simp) fun _ _ _ => by simp
  exact ⟨by rw [e]; exact rise.imp ne_of_lt, fun a ha => of_mem_rising (mem _ (e _ ▸ List.mem_map_of_mem (f := (·.1)) ha)).2.2⟩
theorem find_own {l : List (ℕ × Bytes)} (nd : (l.map (·.1)).Nodup) {a} (ha : a ∈ l) : l.find? (·.1 = a.1) = some a := by
  obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun u => decide (u.1 = a.1)).2 ⟨a, ha, by simp⟩)
  rw [e, List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some e) ha (by simpa using List.find?_some e)]
theorem mem_valid {y : Party p → Digest} {τ j} : j ∈ evC gt z bk (valid enc t B y τ) ↔ (B.M j).isSome ∧ match τ j with
    | some (.inl a) => a = gt (.tag (gt (.tagKey (t.out j) B.sid t.party j)) B.sid t.party j (y j))
    | some (.inr s) => evC gt z bk (checked enc j .statement (y j) (some s))
    | none => False := by
  simp only [valid, evC_map, evC_each, mem_filter, mem_univ, true_and]
  rcases τ j with _ | _ | _ <;> rfl
/-- The member and the senders whose proofs hold are the members that the typed process counts. -/
theorem count_valid (hN : p.N < 256) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) (h : Dealt gt x w t B) (sub : D ⊆ members B)
    {l : List (ℕ × Bytes)} (nd : (l.map (·.1)).Nodup) (mem : ∀ a ∈ l, ∃ j ∈ D, num j = a.1) {Y : ℕ → Bytes} {y : Party p → Digest}
    (hY : ∀ j ∈ D, Y (num j) = digestBytes (y j)) :
    1 + (l.countP fun a => decide (x.Vouched (ora κ gt gp c v x w sign) a.1 a.2 (Y a.1))) =
      #(insert t.party (evC gt z bk (valid enc t B y (proofsIn κ l)))) := by
  have one : ∀ j, j ∈ (evC gt z bk (valid enc t B y (proofsIn κ l))).erase t.party ↔
      ∃ a ∈ l, a.1 = num j ∧ x.Vouched (ora κ gt gp c v x w sign) a.1 a.2 (Y a.1) := fun j => by
    rw [mem_erase, mem_valid]
    rcases e : l.find? (·.1 = num j) with _ | ⟨n, s⟩
    · rw [show proofsIn κ l j = none from congrArg (Option.map _) e]
      exact iff_of_false (fun k => k.2.2) fun ⟨a, ha, e', _⟩ => by simpa [e'] using List.find?_eq_none.1 e a ha
    obtain rfl : n = num j := by simpa using List.find?_some e
    have here := List.mem_of_find?_eq_some e
    have hj : j ∈ D := let ⟨_, hi, e'⟩ := mem _ here; num_inj.1 e' ▸ hi
    have listed : (B.M j).isSome := by simpa [members] using sub hj
    have only : (∃ a ∈ l, a.1 = num j ∧ x.Vouched (ora κ gt gp c v x w sign) a.1 a.2 (Y a.1)) ↔
        x.Vouched (ora κ gt gp c v x w sign) (num j) s (Y (num j)) :=
      ⟨fun ⟨a, ha, e', k⟩ => by rwa [List.inj_on_of_nodup_map nd ha here e'] at k, fun k => ⟨_, here, rfl, k⟩⟩
    rw [only, Member.Vouched, hY j hj, h.made, h.sid, b.task.1, b.me.1, ora_tag hN]
    refine and_congr num_inj.not.symm ((and_iff_right listed).trans ?_)
    by_cases len : s.length = 32
    · rw [if_pos len, eq_bytesOf len, show proofsIn κ l j = some (.inl (keyOf s)) from
        (congrArg (Option.map _) e).trans (congrArg some (if_pos len))]
    · rw [if_neg len, show proofsIn κ l j = some (.inr s) from (congrArg (Option.map _) e).trans (congrArg some (if_neg len))]
      exact (g.signed j .statement (y j) s).symm
  rw [show ∀ A : Finset (Party p), insert t.party A = insert t.party (A.erase t.party) from fun A => by ext; simp,
    card_insert_of_notMem (notMem_erase _ _), add_comm, ← card_image_of_injective _ Party.num_injective,
    List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _))]
  congr 2
  ext a
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_image, one]
  exact ⟨fun ⟨u, ⟨hu, k⟩, e⟩ => let ⟨j, _, e'⟩ := mem u hu; ⟨j, ⟨u, hu, e'.symm, k⟩, e'.trans e⟩,
    fun ⟨j, ⟨u, hu, e', k⟩, e⟩ => ⟨u, ⟨hu, k⟩, e'.trans e⟩⟩
theorem quorum_iff (hN : p.N < 256) (g : Ground gt gp z v c c₀ bk) (b : Base gt gp c x t) (h : Dealt gt x w t B)
    (members : r.members = Party.rising D) (sub : D ⊆ Bridge.members B) {kind y}
    (hy : x.statement (ora κ gt gp c v x w sign) r kind (zeros 64) = digestBytes y) (m : Bytes) :
    x.Quorum (ora κ gt gp c v x w sign) r kind m ↔ ∃ l ∈ proofsOf r.members m 0,
      p.T ≤ #(insert t.party (evC gt z bk (valid enc t B (fun _ => y) (proofsIn κ l)))) := by
  refine exists_congr fun l => and_congr_right fun hl => ?_
  obtain ⟨nd, mem⟩ := proofsOf_some (members ▸ hl : proofsOf (Party.rising D) m 0 = some l)
  rw [← count_valid hN g b h sub nd mem (Y := fun _ => digestBytes y) fun _ _ => rfl, hy, b.task.1, g.sizes.2.1]
end Gyre.Party.Bridge
