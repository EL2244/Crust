import Refine.Seed.Witness.PlayBatchPlan

/-! # A member reads the posts of the round before -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Common Finset Refine.Seed.Batch Refine.Seed.BatchTop Refine.Seed.BatchTop.Proof
open Refine.Seed.BatchTop.Proof.Cells hiding stepAt
open _root_.Seed.Phase (Low Member Step Post Part Slot Ctx Got parts view context colAt slices)
open Session (parties present rising following packF unpackF)
open SessionTop (Block Posts Vk Msg ofBlock ctBytes ringOf tabled)
open Session.Proof (setup_sizes parties_length cast_val val_cast)
open Batch.Proof (mem_committee' committee_eq)
open Goes (stepAt)
attribute [local irreducible] rising

variable {st : setup.Setup} {G : BatchTop.Given st}
variable {y : Y G} {T : Posts} {Nm : Names st} {sd : Holder → Key} {k : ℕ} {i j : F} {m : Member F (τ G)}
  {K : List (Part F (τ G))} {bs : List (List ℕ)}

variable (y T) in
abbrev head (k : ℕ) (i : F) : List ℕ := BatchTop.headOf y.2.2.1 T [] (σ y k) i (σ y (k + 1)) ((goes y).postAt k i)
variable (y T Nm) in
/-- The digest that i signs in round k + 1. -/
def idAt (k : ℕ) (i : F) : Dig :=
  (reading y.2.2.1 T [] (σ y k)).S.post (ctxDig Nm ((goes y).postAt k i).1) i.val (head y T k i)
variable (y T Nm) in
abbrev signAt (k : ℕ) (i : F) := toSign y.2.2.1 T Nm [] (σ y k) i (σ y (k + 1)) ((goes y).postAt k i)

theorem party_iff {l : F} : l ∈ committee st ↔ l ∈ parties st := List.mem_toFinset
theorem post_same (K K' a b) : (reading y.2.2.1 T K (σ y a)).S.post = (reading y.2.2.1 T K' (σ y b)).S.post := by
  funext c i u
  simp only [reading, postIn, Batch.Proof.bodyOf_congr (m := bare (σ y a)) (m' := bare (σ y b)) rfl (s := .deal) rfl]
theorem mem_made (ok : Ok G) (K) : ∀ l, ∀ p ∈ dealt y i l, p ∈ made ((goes y).postAt 1 i) ++ K := fun l p e =>
  List.mem_append_left _ (List.mem_filterMap.2 ⟨l, party_iff.1 (by have := (dealt_shape ok e).1; simp only [Goes.A, mem_sdiff] at this; exact this.1), e⟩)
theorem signAt_eq (hk : k < 10) : signAt y T Nm k i =
    ((i, decide (k = 9)), (Log.context, Log.bytesOf (idAt y T Nm k i)), G.hedge i 0 (number (stepAt k))) := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) rfl)
  · interval_cases k <;> rfl
  · unfold idAt; rw [← ctxDig_eq Nm (σ y k)]; rfl

variable (ok : Ok G) (hd : Distinct y) (hr : ranks (st := st) (goes y).y ≠ [])
include ok hd hr
theorem head_eq (hk : k < 10) (hi : i ∈ committee st) (hK : Dealt y K) (hp : k = 1 → ∀ l, ∀ p ∈ dealt y i l, p ∈ K) {n}
    (hn : n = k ∨ n = k + 1) :
    Log.headOf (reading y.2.2.1 T K (σ y n)).S.toCalls (number (stepAt k)) (body y k i) (pieces y k i) = head y T k i := by
  have a := digests_eq (i := i) (T := T) ok hd hr hk hK hp hn
  have b := digests_eq (i := i) (T := T) ok hd hr hk (Dealt.made (K := []) nofun hk hi) (by rintro rfl; exact mem_made ok _) (.inl rfl)
  show _ = Log.headOf _ (number (stepAt k)) (body y k i) (pieces y k i)
  rw [Log.Proof.headOf_eq, Log.Proof.headOf_eq]
  exact congrArg (fun d : List Dig => [_, _] ++ d.flatMap Log.bytesOf ++ _) (a.trans b.symm)
/-- What a party writes in a round of the run. -/
theorem writes (hk : k < 10) (hi : i ∈ committee st) (hK : Dealt y K) {m' : Member F (τ G)} (h : Like y k m)
    (h' : Like y (k + 1) m') : BatchTop.headOf y.2.2.1 T K m i m' ((goes y).postAt k i) = head y T k i ∧
      partsOf m' ((goes y).postAt k i) = pieces y k i ∧ toSign y.2.2.1 T Nm K m i m' ((goes y).postAt k i) = signAt y T Nm k i := by
  obtain ⟨b1, b2, b3⟩ := h'.bytes (BatchTop.proc G i) ((goes y).postAt k i)
  have e : BatchTop.headOf y.2.2.1 T K m i m' ((goes y).postAt k i) = head y T k i := by
    rw [BatchTop.headOf, h.reads, b1, b2, b3]
    exact head_eq ok hd hr hk hi (hK.made hk hi) (by rintro rfl; exact mem_made ok _) (.inl rfl)
  refine ⟨e, b2, ?_⟩
  unfold signAt toSign
  rw [e, h.reads, b3, h.batch, post_same K [] k k, ctxDig_eq, ctxDig_eq]
  rfl
omit hd hr

theorem ring_signed {H : Session.Calls} {L : List F} (hL : L.length ≤ 3329) {x : F → Option mldsa.verify.PublicKey}
    (hx : ∀ l ∈ L, (x l).isSome) (hi : i ∈ L) {v} (hv : x i = some v) (c u s) :
    Log.signedBy H.toCalls (ringOf (present L x)) i.val c u s = H.verify v c u s := by
  have : Nonempty mldsa.verify.PublicKey := ⟨v⟩
  choose! w hw using fun l h => Option.isSome_iff_exists.1 (hx l h)
  have big : L.length ≤ Usize.max := hL.trans ((by norm_num : 3329 ≤ 2 ^ 63).trans ok.1)
  rw [Session.Proof.present_total L x w hw, lookup (l := L) (v := w) ?_ ?_ hi, Option.some.inj ((hw i hi).symm.trans hv)]
  · show Rust.nats (SessionTop.vec _).val = _
    rw [SessionTop.Proof.Machine.vec_val (by simpa using big), List.map_map, Rust.nats, List.map_map]
    exact List.map_congr_left fun l _ => SessionTop.Proof.Wrap.word_val l
  · show (SessionTop.vec _).val = _
    rw [SessionTop.Proof.Machine.vec_val (by simpa using big), List.map_map]; rfl

/-- A signature of the phase passes under the keys of each carry. -/
theorem phase_signed (h0 : G.first = ∅) (hp : Passes G) (hk : Keyed G (keysOf G sd)) (hi : i ∈ committee st) {u c s}
    (hs : s ∈ signWith G sd ((i, false), u, c)) (K m) : s.length < 2 ^ 16 ∧
      Log.signedBy (reading y.2.2.1 T K m).S.toCalls (carryOf G (keysOf G sd) j).keys i.val u.1 u.2 s := by
  obtain ⟨sk, h1, h2⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨v, hv, h3⟩ := hp.2 _ a ha
  refine ⟨ok.2.2.2.2.1.2.2.2.1 _ _ _ _ s h2, ?_⟩
  have mem : ∀ {l}, l ∈ rising (committee st \ G.first) ↔ l ∈ committee st \ G.first := Session.Proof.mem_rising
  refine (ring_signed ok (H := (reading y.2.2.1 T K m).S) (v := v) ?_ (fun l hl => ?_) (mem.2 (by rwa [h0, sdiff_empty])) ?_ ..).trans
    (h3 _ _ _ s h2)
  · rw [Session.Proof.rising_length]; exact (card_le_univ _).trans_eq (ZMod.card 3329)
  · obtain ⟨w, hw, -, e⟩ := hk l (mem.1 hl)
    rw [show (keysOf G sd (l, false)).getRight? = some w from hw]; exact e
  · show (Sum.inr (((G.base.S.phasePair (sd (i, false))).map (·.2)).getD []) : Vk).getRight?.bind _ = _
    rw [show G.base.S.phasePair (sd (i, false)) = some a from ha]; exact hv
/-- A signature of a lasting key passes under the setup's keys. -/
theorem lasting_signed (hp : Passes G) (hi : i ∈ committee st) {u c s} (hs : s ∈ signWith G sd ((i, true), u, c)) :
    s.length = 3309 ∧ Log.signedBy (testing G T).S.toCalls (lastingRing st (keysOf G sd)) i.val u.1 u.2 s := by
  obtain ⟨h1, h2⟩ := hp.1 _ _ _ _ s hs
  refine ⟨h1, (ring_signed ok (H := (testing G T).S) (v := (G.lasting (sd (i, true))).2) ?_ (fun l _ => rfl)
    (party_iff.1 hi) rfl ..).trans h2⟩
  rw [parties_length]; have := ok.2.1.2.1; omega

omit ok in
variable (y T Nm sd) in
/-- The replies bs are the posts of round k + 1, and they read back. -/
structure Wrote (k : ℕ) (bs : List (List ℕ)) : Prop where
  length : bs.length = st.n.val
  bytes : ∀ b ∈ bs, ∀ x ∈ b, x < 256
  reply : ∀ i ∈ committee st, ∃ s ∈ signWith G sd (signAt y T Nm k i),
    bs[i.val - 1]? = some (Log.replyOf (head y T k i) s (pieces y k i))
  back : ∀ i ∈ committee st, Back y.2.2.1 T [] (σ y k) i (σ y (k + 1)) ((goes y).postAt k i) (stepAt k)

theorem head_small (hk : k < 10) (i : F) : (head y T k i).length < 2 ^ 31 := by
  obtain ⟨a, b, -⟩ := small (y := y) ok hk i
  have := ok.2.1.2.1
  show (Log.headOf _ _ (body y k i) (pieces y k i)).length < _
  rw [Log.Proof.headOf_eq, List.length_append, List.length_append, Log.Proof.flat_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega
theorem sig_small {r s} (hs : s ∈ signWith G sd r) : s.length < 2 ^ 16 := by
  obtain ⟨sk, -, h2⟩ := Option.bind_eq_some_iff.1 hs
  exact ok.2.2.2.2.1.2.2.2.1 _ _ _ _ s h2

/-- Each entry of the delivery is that of a party's post. -/
theorem Wrote.items (g : Wrote y T Nm sd k bs) (hk : k < 10) (hj : j ∈ committee st) {e} (he : e ∈ Log.passed bs j.val) :
    ∃ i ∈ committee st, ∃ s, s.length < 2 ^ 16 ∧ e = (i.val, head y T k i, s, (pieces y k i).getD (j.val - 1) []) := by
  have hn := ok.2.1.2.1
  obtain ⟨a, b, h1, h2⟩ := Log.Proof.mem_passed.1 he
  have lt : a < st.n.val := g.length ▸ (List.getElem?_eq_some_iff.1 h1).1
  have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
  have hi : ((a + 1 : ℕ) : F) ∈ committee st := (mem_committee' hn).2 (by omega)
  obtain ⟨s, hs, e⟩ := g.reply _ hi
  rw [ev, Nat.add_sub_cancel, h1] at e
  have := Log.Proof.pieces_reply (r := j.val) ((head_small (T := T) ok hk _).trans (by norm_num))
    ((sig_small ok hs).trans (by norm_num)) (fun p hp => ((small ok hk _).2.2 p hp).trans (by norm_num))
    ((mem_committee' hn).1 hj).1 b (Option.some.inj e)
  obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 this
  rw [hx, Option.map_some] at h2
  refine ⟨_, hi, s, sig_small ok hs, ?_⟩
  rw [← Option.some.inj h2, ev, ← h3]

/-- The delivery fits in memory. -/
theorem Wrote.fits (g : Wrote y T Nm sd k bs) (hk : k < 10) (hj : j ∈ committee st) :
    (Log.delivered bs j.val).length ≤ Usize.max := by
  have hn := ok.2.1.2.1
  have l : (Log.passed bs j.val).length ≤ 128 := (List.length_filterMap_le ..).trans (by rw [List.length_zipIdx, g.length]; exact hn)
  rw [Log.delivered, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2 ^ 33) fun x hx => ?_).trans (le_trans ?_ ok.1)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, -, s, h1, rfl⟩ := g.items ok hk hj he
    have h2 := head_small (y := y) (T := T) ok hk i
    have h3 : ((pieces y k i).getD (j.val - 1) []).length < 2 ^ 30 := by
      rw [List.getD_eq_getElem?_getD]
      rcases e : (pieces y k i)[j.val - 1]? with _ | p
      · simp
      · exact (small ok hk i).2.2 p (List.mem_of_getElem? e)
    simp only [Log.itemBytes, Log.frame, List.length_cons, List.length_append, List.length_nil]
    omega
  · rw [List.length_map, smul_eq_mul]; omega

theorem plain_none {H : Calls} {π r s x} (h1 : s ≠ .spread) (h2 : s ≠ .spreadKeys) : (bodyOf H st π r s i x).2.2 = none := by
  cases s <;> simp only [bodyOf] <;> (try split) <;> (try split) <;> first | rfl | contradiction | skip
  all_goals cases Session.unpackF x.body (keys st * 44) <;> rfl

include hd hr
variable (h0 : G.first = ∅) (hp : Passes G) (hkey : Keyed G (keysOf G sd))
include h0 hp hkey
/-- The post that the member finds for each party. -/
theorem Wrote.post (g : Wrote y T Nm sd k bs) (hk : k < 9) (hj : j ∈ committee st) (h : (goes y).Has (k + 1) j m)
    (hK : Dealt y K) (hall : k = 1 → ∀ i ∈ committee st, ∀ l, ∀ p ∈ dealt y i l, p ∈ K) (hi : i ∈ committee st) :
    ∃ s, postAt y.2.2.1 T Nm (keysOf G sd) K m j (Log.delivered bs j.val) (context (host y).plan m (stepAt k)) (stepAt k) i =
      some ⟨idAt y T Nm k i, digests y k i, body y k i, s, (pieces y k i)[j.val - 1]?, false⟩ := by
  have hn := ok.2.1.2.1
  obtain ⟨j1, j2⟩ := (mem_committee' hn).1 hj
  obtain ⟨i1, i2⟩ := (mem_committee' hn).1 hi
  have lk := like_has h
  have cx : contextOf st (ctxDown Nm m (context (host y).plan m (stepAt k))) = ctxDig Nm ((goes y).postAt k i).1 := by
    rw [ctxDig_eq, ← planAt_eq (y := y) 0, h.under (by omega) i]
  obtain ⟨ps, hps, trip⟩ := Log.Proof.round_trip (reading y.2.2.1 T K (σ y (k + 1))).S.toCalls st.n.val
    (carryOf G (keysOf G sd) j).keys (ctxDig Nm ((goes y).postAt k i).1) (number (stepAt k)) j.val bs (by omega) g.length.le j1 j2
    g.bytes
  obtain ⟨s, hs, e⟩ := g.reply i hi
  obtain ⟨-, s2, s3⟩ := small (y := y) ok (k := k) (by omega) i
  have he := head_eq (T := T) ok hd hr (k := k) (by omega) hi hK (fun c => hall c i hi) (.inr rfl)
  have id : Log.idOf (reading y.2.2.1 T K (σ y (k + 1))).S.toCalls (ctxDig Nm ((goes y).postAt k i).1) i.val
      (number (stepAt k)) (body y k i) (pieces y k i) = idAt y T Nm k i := by
    rw [Log.idOf, he, Nat.mod_eq_of_lt (by omega)]
    exact congrFun (congrFun (congrFun (post_same K [] (k + 1) k) _) _) _
  rw [signAt_eq (by omega), decide_eq_false (by omega)] at hs
  obtain ⟨t1, t2⟩ := phase_signed (y := y) (T := T) (j := j) ok h0 hp hkey hi hs K (σ y (k + 1))
  have := trip (i.val - 1) (body y k i) s (pieces y k i) (by rw [he]; exact e) s2
    (by rw [he]; exact (head_small ok (by omega) i).trans (by norm_num)) (t1.trans (by norm_num))
    (fun p hp => (s3 p hp).trans (by norm_num)) (by rw [Nat.sub_add_cancel i1, id]; exact t2)
  rw [Nat.sub_add_cancel i1, cast_val, id,
    show List.map _ (pieces y k i) = _ from digests_eq ok hd hr (by omega) hK (fun c => hall c i hi) (.inr rfl)] at this
  refine ⟨s, ?_⟩
  rw [postAt, if_pos ⟨_, h.last, .inl rfl⟩, postOf, if_pos (show i ∈ activeOf st (bare m) from (act_eq h0 h.out).ge hi), cx,
    lk.reads, show Log.posts _ _ _ _ _ (BatchTop.proc G j).me _ = _ from hps, Option.bind_some, this, Option.map_some, if_neg]
  rintro ⟨a, b⟩
  refine b ?_
  interval_cases k <;> first | rfl | exact absurd (by decide) a

/-- The member reads the posts of the round before. -/
theorem Wrote.gets (g : Wrote y T Nm sd k bs) (hk : k < 9) (hj : j ∈ committee st) (h : (goes y).Has (k + 1) j m)
    (hK : Dealt y K) (hall : k = 1 → ∀ i ∈ committee st, ∀ l, ∀ p ∈ dealt y i l, p ∈ K) (t) :
    (goes y).Gets k j (view (host y).plan m (inbox T Nm (keysOf G sd) K m t j (Log.delivered bs j.val) y)).1 := by
  intro i hi
  rw [A_eq h0] at hi
  have hn := ok.2.1.2.1
  have hl : m.last = some (stepAt k) := h.last
  have nr : m.last ≠ some .reveal := by rw [hl]; interval_cases k <;> nofun
  obtain ⟨s, e⟩ := g.post ok hd hr h0 hp hkey hk hj h hK hall hi
  have lk := like_has h
  generalize hx : (⟨idAt y T Nm k i, digests y k i, body y k i, s, (pieces y k i)[j.val - 1]?, false⟩ : Log.Message) = x at e
  have v : (view (host y).plan m (inbox T Nm (keysOf G sd) K m t j (Log.delivered bs j.val) y)).1 (stepAt k) i =
      some (gotUp y.2.2.1 T K m j (stepAt k) i x) := by
    simp only [view, _root_.Seed.Phase.under, inbox, BatchTop.inboxAt, BatchTop.contexts, if_pos nr, e]
    simp
  have he := head_eq (T := T) ok hd hr (k := k) (by omega) hi hK (fun c => hall c i hi) (.inr rfl)
  have de := digests_eq (T := T) (i := i) ok hd hr (k := k) (by omega) hK (fun c => hall c i hi) (.inr rfl)
  rw [Log.Proof.headOf_eq, show List.map _ (pieces y k i) = _ from de] at he
  have dl : (digests y k i).length = (pieces y k i).length := by rw [← de, List.length_map]
  have pl : (pieces y k i).length % 256 = (digests y k i).length := by
    rw [dl]; rcases (small (y := y) ok (k := k) (by omega) i).2.1 with c | c <;> omega
  rw [pl] at he
  have u : (gotUp y.2.2.1 T K m j (stepAt k) i x).1 = ((goes y).postAt k i).2.1 := by
    rw [Cells.gotUp_fst]
    refine (g.back i hi).2.2.2.2.2 m x (fun _ => lk.out) (fun _ => congrArg (·.getD 0) lk.squares) ?_ ?_
    · show _ = Log.digestsIn (head y T k i) ((head y T k i).getD 1 0)
      rw [← he, ← hx]; exact (Log.Proof.digestsIn_flat ..).symm
    · show _ = (head y T k i).drop (2 + 48 * (head y T k i).getD 1 0)
      rw [← he, ← hx]
      exact (List.drop_left' (by rw [List.length_append, Log.Proof.flat_length]; rfl)).symm
  have me : ((BatchTop.proc G j).me : F) = j := cast_val j
  have at' : ∀ {α : Type} (f : F → α), ((parties st).map f)[j.val - 1]? = some (f j) := fun f => by
    rw [List.getElem?_map, Session.Proof.Params.parties_getElem? ok.2.1 (party_iff.1 hj)]; rfl
  have jA : j ∈ (goes y).A := by rw [A_eq h0]; exact hj
  have u' := u
  rw [Twins.gotUp_fst] at u'
  rw [v]
  suffices w : (gotUp y.2.2.1 T K m j (stepAt k) i x).2.2 = ((goes y).postAt k i).2.2.2 j ∧
      (k = 1 → (gotUp y.2.2.1 T K m j (stepAt k) i x).2.1 = ((goes y).postAt k i).2.2.1 j) from
    ⟨_, congrArg some (Prod.ext u (Prod.ext rfl w.1)), w.2⟩
  unfold gotUp
  dsimp only
  rw [if_neg (not_not.2 hl), u']
  have plain : k ≠ 3 → k ≠ 7 → (bodyOf (reading y.2.2.1 T K m) st (BatchTop.proc G j) (bare m) (stepAt k) i x).2.2 = none :=
    fun a b => plain_none ok (by interval_cases k <;> first | omega | (intro c; cases c))
      (by interval_cases k <;> first | omega | (intro c; cases c))
  interval_cases k
  · exact ⟨plain nofun nofun, nofun⟩
  · refine ⟨rfl, fun _ => ?_⟩
    have xp : x.part = some (partBytes #(committee st \ G.first) ((dealt y i j).map fun p => (ctBytes p.1, p.2))) := by
      rw [← hx]; exact at' _
    have b : (bodyOf (reading y.2.2.1 T K m) st (BatchTop.proc G j) (bare m) .deal i x).2.1 = partOf st #(committee st \ m.out)
        (fun κ => ((BatchTop.proc G j).me : F) ∈ shownAt st (committee st \ m.out) i κ)
        (partBytes #(committee st \ G.first) ((dealt y i j).map fun p => (ctBytes p.1, p.2))) := by
      revert u'
      simp only [stepAt, bodyOf]
      split
      · intro _; rw [xp]; rfl
      · nofun
    show partUp K _ (partBytes _ (bodyOf _ _ _ _ .deal i x).2.1) = dealt y i j
    have lt : ∀ v ∈ partBytes #(committee st \ G.first) ((dealt y i j).map fun p => (ctBytes p.1, p.2)), v < 256 :=
      pieces_lt (y := y) ok (k := 1) (by omega) i _ (List.mem_of_getElem? (at' _))
    rw [b, Batch.Proof.partBytes_partOf _ _ lt, lk.out]
    exact part_up ok hd hK _ (hall rfl i hi j)
  · exact ⟨plain nofun nofun, nofun⟩
  · refine ⟨?_, nofun⟩
    have xp : x.part = some (sliceBytes (width st) (some (colAt ((goes y).masked i) j))) := by
      rw [← hx]; exact (at' _).trans (congrArg (fun z => some (sliceBytes (width st) z)) (Goes.slices_on _ jA))
    have b : (bodyOf (reading y.2.2.1 T K m) st (BatchTop.proc G j) (bare m) .spread i x).2.2 =
        some (colAt ((goes y).masked i) j) := by
      simp only [bodyOf]
      rw [if_neg (not_not.2 (by rw [← hx]; exact dl.trans ((List.length_map _).trans parties_length))), xp, Option.map_some,
        Batch.Proof.unpack_sliceBytes le_rfl]
      exact congrArg some (Batch.Proof.columns_take _ fun c k => absurd c.isLt (not_lt.2 k))
    show (if _ ∧ (bodyOf _ _ _ _ .spread i x).2.2 = none ∧ _ then _ else (bodyOf _ _ _ _ .spread i x).2.2) = slices _ _ j
    exact (if_neg fun c => by cases b.symm.trans c.2.1).trans (b.trans (Goes.slices_on _ jA).symm)
  · exact ⟨plain nofun nofun, nofun⟩
  · exact ⟨plain nofun nofun, nofun⟩
  · exact ⟨plain nofun nofun, nofun⟩
  · refine ⟨?_, nofun⟩
    have sq : (bare m).squares.getD 0 = (goes y).y := congrArg (·.getD 0) lk.squares
    have xp : x.part = some (sliceBytes (keysWidth (st := st) (goes y).y) (slices (goes y).A ((goes y).keys i) j)) := by
      rw [← hx]; exact at' _
    show (x.part.bind (unpackF · (keysWidth ((bare m).squares.getD 0)))).map (columns st) =
      slices (τ := τ G) (goes y).A ((goes y).keys i) j
    rw [sq, xp, Option.bind_some]
    exact Batch.Proof.slice_back (Nat.div_pos (by have := List.length_pos_iff.2 hr; omega) (by omega))
      (Batch.Proof.keysWidth_le _) _ (Batch.Proof.keys_zero (H := G.base) (γ := ground G) 0 0 _ _ _ _ j)
  · exact ⟨plain nofun nofun, nofun⟩

omit h0 hp hkey in
/-- Each signature that passes in the delivery is that of a party's post. -/
theorem Wrote.passed (g : Wrote y T Nm sd k bs) (hk : k < 9) (hj : j ∈ committee st) (h : (goes y).Has (k + 1) j m) (t) :
    ∀ o ∈ passed T Nm (keysOf G sd) K m t j (Log.delivered bs j.val) y,
      ∃ i ∈ committee st, (o.1, o.2.1) = ((i, false), Log.context, Log.bytesOf (idAt y T Nm k i)) := by
  intro o ho
  have hn := ok.2.1.2.1
  have nr : m.last ≠ some .reveal := by rw [show m.last = some (stepAt k) from h.last]; interval_cases k <;> nofun
  obtain ⟨s, -, ho⟩ := List.mem_flatMap.1 ho
  obtain ⟨e, he, ho⟩ := List.mem_filterMap.1 ho
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨hb, es, h1, h2⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) g.length.le g.bytes rfl
  rw [show Log.entriesFrom _ 0 = some es from h1, Option.getD_some] at he
  obtain ⟨i, hi, u, -, w⟩ := g.items ok (by omega) hj (h2 ▸ List.mem_map_of_mem he)
  obtain ⟨w1, w2, -⟩ := Prod.mk.inj w |>.imp_right Prod.mk.inj
  obtain ⟨-, a2, ⟨-, a3⟩, -⟩ := Log.Proof.accept_some hb hp
  rw [w2] at a2 a3
  obtain rfl : stepAt k = s := number_inj a3
  refine ⟨i, hi, ?_⟩
  have := ((mem_committee' hn).1 hi).2
  rw [a2, w1, cast_val, Nat.mod_eq_of_lt (by omega), BatchTop.contexts, if_pos nr, ctxDig_eq, ← planAt_eq (y := y) 0, h.under (by omega) i,
    (like_has h).reads]
  exact congrArg (fun f : Dig → ℕ → List ℕ → Dig => ((i, false), Log.context, Log.bytesOf (f _ _ _))) (post_same K [] (k + 1) k)

end Refine.Seed.Witness.PlayBatch
