import Refine.Seed.Witness.Plan
import Refine.Seed.Witness.Deliver

/-! # An honest batch of the code

All n parties make a member from their tables and carries, and the coordinator delivers each round's replies. After ten
rounds each member finishes with keys under one root and a proof that certifies it. -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Batch Refine.Seed.Batch.Proof Classical Finset
open _root_.Seed.Phase (Low Member Step Slot colAt view context)
open _root_.Refine.Seed.Session (rising parties present following packF unpackF words octets numbers)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came round new finish tells reads_back
  one_plan plan_fits one_to_one stops claim
open Goes (stepAt)
attribute [local irreducible] rising

section Code
variable [varve_keys.Ext] (st : setup.Setup) (id : ℕ → setup.Identity) (tb : ℕ → table.Table) (cs : ℕ → session.Carry)
/-- One round. Each member takes its delivery of the replies bs and gives its reply in bs', which the log takes. -/
def Turn (r : ℕ → varve_keys.batch.Member) (bs : Slice (alloc.vec.Vec U8)) (r' : ℕ → varve_keys.batch.Member)
    (bs' : Slice (alloc.vec.Vec U8)) : Prop :=
  bs'.length = st.n.val ∧ ∀ j, Of st j → ∃ d, ∃ b ∈ bs'.val[j.val - 1]?, log.deliver bs j = ok d ∧
    varve_keys.batch.Member.round (r j.val) st (id j.val) d.slice = ok (.Ok b, r' j.val) ∧ log.whole b.slice = ok true
/-- The members, made from the tables tb and the carries cs, and their replies after k rounds. -/
inductive Ran : ℕ → (ℕ → varve_keys.batch.Member) → Slice (alloc.vec.Vec U8) → Prop
  | start {r bs} : bs.val = [] →
      (∀ j, Of st j → varve_keys.batch.Member.new st j (tb j.val) (cs j.val) = ok (.Ok (r j.val))) → Ran 0 r bs
  | turn {k r bs r' bs'} : Ran k r bs → Turn st id r bs r' bs' → Ran (k + 1) r' bs'
/-- Each member finishes with the keys ks, which hold a key, under one root, and with a proof that certifies that root
with the root of the table. -/
def Done (r : ℕ → varve_keys.batch.Member) (bs : Slice (alloc.vec.Vec U8)) (ks : ℕ → varve_keys.key.Keys) : Prop :=
  ∃ root top, ∀ j, Of st j → ∃ d p r', log.deliver bs j = ok d ∧
    varve_keys.batch.Member.finish (r j.val) st d.slice = ok (.Ok (.Keys (ks j.val) p), r') ∧
    (∃ x ∈ (ks j.val).keys.val, x.isSome) ∧ table.Table.root (tb j.val) = ok root ∧
    varve_keys.key.Keys.root (ks j.val) = ok top ∧ varve_keys.batch.certified st root top p.slice = ok true
end Code

variable (H : Calls) (st : setup.Setup) (G : Given) (id : ℕ → setup.Identity) (tb : ℕ → table.Table)
  (cs : ℕ → session.Carry)
/-- What the bytes of a post read of the state after k rounds. -/
def σ (k : ℕ) : Member F (types st) :=
  { batch := (goes H st G).b, out := (goes H st G).X, last := if k = 0 then none else some (stepAt (k - 1)),
    squares := if 6 ≤ k then some (goes H st G).y else none }
/-- The reply of i in round k + 1, with its body and parts. -/
abbrev replyAt (sg : ext.SigningKey) (k : ℕ) (i : F) :=
  reply H st G.γ (proc G i) (σ H st G (k + 1)) (id i.val).signing sg ((goes H st G).postAt k i)
abbrev body (k : ℕ) (i : F) := bodyBytes st (proc G i) (σ H st G (k + 1)) ((goes H st G).postAt k i).2.1
abbrev pieces (k : ℕ) (i : F) := partsBytes st (σ H st G (k + 1)) ((goes H st G).postAt k i)

/-- What the batch needs: the carries and tables come from one session, with points of the tails on polynomials of
degree f; each signature passes under the key that its party listed or joined with; each ciphertext of the dealings
decapsulates; a view gets a key; and ML-DSA gives the 10n signatures. -/
structure Smooth [varve_keys.Ext] (sg : F → ext.SigningKey) : Prop where
  ready : Ready H st
  batch : 1 ≤ G.batch ∧ G.batch ≤ st.f.val + 1
  keyed : keys st ≠ 0
  fits : ∀ j ∈ party st, Fits st (proc G j) (cs j.val)
  carry : ∀ j ∈ party st, (cs j.val).batch.val = G.batch ∧ (cs j.val).faulty.val = [] ∧ dig (cs j.val).run = G.γ.run ∧
    ∀ i ∈ party st, i.val ∈ words (cs j.val).keys.parties
  table : ∀ j ∈ party st, table.Table.root (tb j.val) ⦃ d => dig d = G.γ.root ⦄ ∧ (tb j.val).head.sid = st.sid ∧
    dig (tb j.val).head.run = G.γ.run
  tails : ∀ j ∈ party st, G.tails j ≠ []
  low : Low st.f.val (goes H st G).T
  signer : ∀ j ∈ party st, signer H st (proc G j) = some (sg j)
  lasting : ∀ j ∈ party st, Log.SigningOk (id j.val).signing ∧ ∀ c m r, ∀ s ∈ H.S.sign (id j.val).signing c m r,
    s.length = 3309 ∧ Log.signedBy H.S.toCalls st.keys j.val c m s
  phase : ∀ i ∈ party st, ∀ j ∈ party st, ∀ c m r, ∀ s ∈ H.S.sign (sg i) c m r,
    Log.signedBy H.S.toCalls (cs j.val).keys i.val c m s
  exact : (goes H st G).Exact
  some : ranks (goes H st G).y ≠ []
  signs : ∀ k < 10, ∀ j ∈ party st, (replyAt H st G id (sg j) k j).isSome

/-- The members, their states and trails, and the replies after k rounds. -/
structure Stage (sg : F → ext.SigningKey) (k : ℕ) (m : F → Member F (types st)) (t : F → Trail)
    (r : ℕ → varve_keys.batch.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop where
  has : ∀ j ∈ party st, (goes H st G).Has k j (m j)
  reached : ∀ j ∈ party st, Reached H st G.γ (proc G j) (cs j.val) (m j) (t j)
  holds : ∀ j ∈ party st, Holds H st G.γ (proc G j) (m j) (cs j.val) (t j) (r j.val)
  first : ∀ j ∈ party st, ∀ s, k ≤ s.rank → ∀ i, (t j).first s i = none
  length : bs.length = if k = 0 then 0 else st.n.val
  before : k ≠ 0 → ∀ j ∈ party st, ∃ m₀ t₀ b, Reached H st G.γ (proc G j) (cs j.val) m₀ t₀ ∧
    next H st G.γ (proc G j) m₀ (cs j.val) t₀ b = some (m j, some ((goes H st G).postAt (k - 1) j))
  replies : k ≠ 0 → ∀ j ∈ party st, (Log.strings bs)[j.val - 1]? = replyAt H st G id (sg j) (k - 1) j

variable {H st G id tb cs} {sg : F → ext.SigningKey} {k : ℕ} {i j : F} {m : F → Member F (types st)} {t : F → Trail}
  {r : ℕ → varve_keys.batch.Member} {bs : Slice (alloc.vec.Vec U8)}

theorem like {π : Process} {x : Member F (types st)} (h : (goes H st G).Has k j x) :
    bodyBytes st π x = bodyBytes st π (σ H st G k) ∧ partsBytes st x = partsBytes st (σ H st G k) ∧
      reply H st G.γ π x = reply H st G.γ π (σ H st G k) := by
  have h4 : x.squares = (σ H st G k).squares := by
    by_cases c : 6 ≤ k
    · exact (h.squares c).trans (if_pos c).symm
    · exact (h.idle (by omega)).trans (if_neg c).symm
  have h1 : x.batch = (σ H st G k).batch := h.batch
  have h2 : x.out = (σ H st G k).out := h.out
  have h3 : x.last = (σ H st G k).last := h.last
  generalize σ H st G k = z at h1 h2 h3 h4
  cases x; cases z
  subst h1 h2 h3 h4
  exact ⟨rfl, rfl, rfl⟩
theorem last_at (k : ℕ) : last st (σ H st G (k + 1)) = number (stepAt k) := rfl
theorem show_at (hk : k < 10) : number (stepAt k) = 27 ↔ k = 9 := by interval_cases k <;> decide

theorem of_A (hs : SetupOk st) : j ∈ (goes H st G).A ↔ j ∈ party st := by rw [mem_A hs, mem_committee hs.2.1]
theorem slice_small (hs : SetupOk st) (w z) : (sliceBytes (st := st) w z).length < 2 ^ 30 := by
  have h1 : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have h2 : width st ≤ keys st * 8224 + st.f.val := Nat.div_le_self _ _
  have := (setup_sizes hs).2.2.1
  cases z with
  | none => simp [sliceBytes]
  | some z =>
    rw [sliceBytes, Option.map_some, Option.getD_some, packF_length, List.length_take, List.length_ofFn]
    unfold packedLen; omega

theorem part_small (hs : SetupOk st) (a : ℕ) {c : List ℕ} (r) (l : c.length = 1568) :
    (partBytes (st := st) a (some (c, r))).length < 2 ^ 30 := by
  have h1 : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  rw [partBytes, if_pos l, List.length_append, l]
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, piece_length]
  have a := And.intro (len_le (st := st) false a) (len_le (st := st) true a)
  unfold packedLen
  split_ifs <;> omega

/-- A dealer reads no part in its own dealing. -/
theorem own_part {π : Process} {x : Member F (types st)} {a p b s d}
    (h : (bodyOf H st π x .deal i ⟨a, p, b, s, some [], false⟩).1 = .deal d) :
    (bodyOf H st π x .deal i ⟨a, p, b, s, some [], false⟩).2.1 = none := by
  unfold bodyOf at h ⊢
  dsimp only at h ⊢
  generalize (if p.length = st.n.val then unpackF b ((3 * st.f.val + 1) * 36) else none) = u at h ⊢
  cases u
  · cases h
  · rfl

variable [varve_keys.Ext] (h : Smooth H st G id tb cs sg)
include h
theorem Smooth.ok : SetupOk st := h.ready.2.1
theorem Smooth.admits (hj : j ∈ party st) : Admits st G.γ (proc G j) (cs j.val) := by
  obtain ⟨a, b, c, d⟩ := h.carry j hj
  obtain ⟨j1, j2⟩ := (mem_committee h.ok.2.1).1 hj
  refine ⟨a ▸ h.batch.1, a ▸ h.batch.2, by simp [b], by simp [alloc.vec.Vec.length, b], by simp [b], j1, j2,
    by simp [Session.words, b, nats], c, fun x hx => ?_, h.keyed⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact d i ((committee_eq h.ok.2.1).le (active_sub _ (mem_rising.1 hi)))
theorem Smooth.plan : (goes H st G).Fits {z | ∀ c : Columns st, keysWidth (goes H st G).y ≤ c.val → z c = 0} :=
  Keyed.fits h.ok h.batch.2 (fun j hj => h.tails j ((of_A h.ok).1 hj)) h.low

/-- The bodies and parts of the batch are short. -/
theorem Smooth.small (hk : k < 10) (i : F) : (body H st G k i).length < 2 ^ 30 ∧
    ((pieces H st G k i).length = 0 ∨ (pieces H st G k i).length = st.n.val) ∧ ∀ p ∈ pieces H st G k i, p.length < 2 ^ 30 := by
  have hs := h.ok
  have hL := h.ready.2.2.2.1
  obtain ⟨hn, -, hf, -⟩ := setup_sizes hs
  have h1 : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have none : ∀ p ∈ ([] : List (List ℕ)), p.length < 2 ^ 30 := fun _ hp => by cases hp
  have all : ∀ g : F → List ℕ, ((parties st).map g).length = st.n.val := fun g => (List.length_map _).trans parties_length
  interval_cases k
  · exact ⟨(hL.1 _).1.trans_lt (by norm_num), .inl rfl, none⟩
  · refine ⟨?_, .inr (all _), fun p hp => ?_⟩
    · show (packF (responses _ _ _).flatten).length < _
      rw [packF_length, responses_length]; unfold packedLen; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      show (partBytes _ (_root_.Seed.Phase.parts _ _ _ _ _ j)).length < _
      unfold _root_.Seed.Phase.parts
      split_ifs with c
      · rw [_root_.Seed.Phase.capsule, show (goes H st G).fr.joins j = _ from Goes.on_pos _ (by simp only [mem_erase] at c; exact c.2),
          Option.map_some, Option.map_some]
        exact part_small hs _ _ (hL.2.1 _ _ (hL.1 _).2)
      · simp [partBytes]
  · refine ⟨?_, .inl rfl, none⟩
    show (List.flatMap _ _).length < _
    rw [flatMap_const _ _ 49 fun i _ => by split <;> simp [bytesOf_length], rising_length,
      active_eq' (H := H) (G := G) rfl, card_A hs]
    omega
  · refine ⟨by show ([] : List ℕ).length < _; simp, .inr (all _), fun p hp => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact slice_small hs _ _
  · refine ⟨?_, .inl rfl, none⟩
    have h2 : width st ≤ keys st * 8224 + st.f.val := Nat.div_le_self _ _
    show (Log.bytesOf _ ++ packF _).length < _
    rw [List.length_append, bytesOf_length, packF_length, List.length_take, List.length_ofFn]
    unfold packedLen; omega
  · exact ⟨(bytesOf_length _).trans_lt (by norm_num), .inl rfl, none⟩
  · refine ⟨?_, .inl rfl, none⟩
    show (packF _).length < _
    rw [packF_length, List.length_ofFn]; unfold packedLen; omega
  · refine ⟨by show ([] : List ℕ).length < _; simp, .inr (all _), fun p hp => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact slice_small hs _ _
  · exact ⟨slice_small hs _ _, .inl rfl, none⟩
  · exact ⟨(bytesOf_length _).trans_lt (by norm_num), .inl rfl, none⟩

/-- The replies of round k + 1 are the posts, each signed with the key of its step. -/
theorem Stage.written (g : Stage H st G id cs sg (k + 1) m t r bs) (hk : k < 10) :
    Written H.S.toCalls st (number (stepAt k)) (body H st G k) (pieces H st G k) (fun i s => ∃ c,
      s ∈ H.S.sign (if number (stepAt k) = 27 then (id i.val).signing else sg i) Log.context (Log.bytesOf (Log.idOf H.S.toCalls
        (contextOf st ((goes H st G).postAt k 0).1) i.val (number (stepAt k)) (body H st G k i) (pieces H st G k i))) c) bs := by
  refine ⟨g.length.trans (if_neg (by omega)), fun i _ => h.small hk i, fun i hi => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.signs k hk i hi)
  have e := (g.replies (by omega) i hi).trans hb
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hb
  refine ⟨s, h.ready.2.2.2.1.2.2.2.1 _ _ _ _ s hs, ?_, e⟩
  rw [Goes.context_eq hk 0 i]
  exact ⟨_, hs⟩

/-- A member's delivery holds its own last post. -/
theorem Stage.own (g : Stage H st G id cs sg (k + 1) m t r bs) (hk : k < 9) (hj : j ∈ party st) :
    ¬ Early H st G.γ (proc G j) (m j) (cs j.val) (Log.delivered (Log.strings bs) j.val) := by
  rintro ⟨-, ⟨u, a, -, -, -, c⟩, -⟩
  have hs := h.ok
  obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 hj
  have has := g.has j hj
  obtain rfl : stepAt k = u := Option.some.inj ((has.last : (m j).last = _).symm.trans a)
  obtain ⟨-, -, ps, hp, on⟩ := (g.written h (by omega)).reads hs j1 j2 (keys := (cs j.val).keys)
    fun i hi s ⟨c, a⟩ => h.phase i hi j hj _ _ c s (by rwa [if_neg (by rw [show_at (by omega)]; omega)] at a)
  obtain ⟨s, -, e⟩ := on j hj
  rw [show (((proc G j).me : ℕ) : F) = j from cast_val j, postOf, if_pos (active_eq' has.out ▸ (of_A hs).2 hj), planOf_eq has,
    has.under (by omega) 0, show Log.posts _ _ _ _ _ (proc G j).me _ = _ from hp, Option.bind_some, e] at c
  cases c

/-- A member reads the posts of the round before, and finds no collision. -/
theorem Stage.gets (g : Stage H st G id cs sg (k + 1) m t r bs) (hk : k < 9) (hj : j ∈ party st) :
    let d := Log.delivered (Log.strings bs) j.val
    (Log.entriesFrom d 0).isSome ∧ ¬ Clashes H st G.γ (proc G j) (m j) (cs j.val) (t j) d ∧
    ¬ Repeats H st G.γ (proc G j) (m j) (cs j.val) (t j) d ∧
    (goes H st G).Gets k j (view ((goes H st G).planAt (k + 1)) (m j) (inboxOf H st G.γ (proc G j) (m j) (cs j.val) (t j) d)).1 := by
  intro d
  have hs := h.ok
  obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 hj
  have has := g.has j hj
  have hl : (m j).last = some (stepAt k) := has.last
  have nr : (m j).last ≠ some .reveal := by rw [hl]; interval_cases k <;> nofun
  obtain ⟨framed, clash, ps, hp, on⟩ := (g.written h (by omega)).reads hs j1 j2 (keys := (cs j.val).keys)
    fun i hi s ⟨c, a⟩ => h.phase i hi j hj _ _ c s (by rwa [if_neg (by rw [show_at (by omega)]; omega)] at a)
  refine ⟨framed, fun ⟨_, _, _, _, _, _, _, c⟩ => clash _ _ _ c, fun ⟨s, i, a, _, _, x, hx, _⟩ => ?_, fun i hi => ?_⟩
  · obtain rfl : stepAt k = s := Option.some.inj (hl.symm.trans (a.resolve_right nr))
    rw [g.first j hj _ (Goes.rank_at (by omega)).ge] at hx
    cases hx
  have hi' := (of_A hs).1 hi
  obtain ⟨s, -, e⟩ := on i hi'
  obtain ⟨m₀, t₀, b, b1, b2⟩ := g.before (by omega) i hi'
  have hi2 := g.has i hi'
  have back := Batch.Proof.reads_back H st G.γ (proc G i) (proc G j) _ m₀ t₀ b _ _ (m j) (Log.idOf H.S.toCalls
    (contextOf st ((goes H st G).postAt k 0).1) i.val (number (stepAt k)) (body H st G k i) (pieces H st G k i)) s h.ready
    (h.fits i hi') (h.admits hi') b1 b2 (has.out.trans hi2.out.symm)
    (fun c => by have := hi2.went.1 c; rw [has.squares (by omega), hi2.squares (by omega)])
    (by rw [active_eq' hi2.out]; exact (cast_val j).symm ▸ (of_A hs).2 hj) j2 (stepAt k) hi2.last
    fun c => by rw [hi2.squares (by interval_cases k <;> first | omega | cases c)]; exact h.some
  rw [(like hi2).1, (like (π := proc G i) hi2).2.1] at back
  simp only [proc, cast_val, Nat.add_sub_cancel] at back
  have post : postOf H st (proc G j) (m j) (cs j.val) d (context (planOf H st G.γ (m j)) (m j) (stepAt k)) (stepAt k) i =
      some ⟨Log.idOf H.S.toCalls (contextOf st ((goes H st G).postAt k 0).1) i.val (number (stepAt k)) (body H st G k i)
        (pieces H st G k i), (pieces H st G k i).map H.S.part, body H st G k i, s, (pieces H st G k i)[j.val - 1]?, false⟩ := by
    rw [postOf, if_pos (active_eq' has.out ▸ hi), planOf_eq has, has.under (by omega) 0, show Log.posts _ _ _ _ _ (proc G j).me d = _ from hp,
      Option.bind_some, e, Option.map_some, if_neg]
    rintro ⟨a, b⟩
    refine b ?_
    interval_cases k <;> first | rfl | exact absurd (by decide) a
  rw [← planOf_eq has, view_heard nr, heard, post, Option.map_some]
  refine ⟨_, congrArg some (Prod.ext back.1 (Prod.ext rfl back.2.1)), fun c => ?_⟩
  subst c
  by_cases c : i = j
  · subst c
    have own : ((goes H st G).postAt 1 i).2.2.1 i = none := if_neg (by simp only [mem_erase]; exact fun c => c.1 rfl)
    have empty : (pieces H st G 1 i)[i.val - 1]? = some [] := by
      have := part_at (π' := proc G i) (m' := m i) hs (by rw [active_eq' has.out]; exact (cast_val i).symm ▸ hi) j2
        fun j => partBytes #(activeOf st (σ H st G 2)) (((goes H st G).postAt 1 i).2.2.1 j)
      simp only [proc, cast_val] at this
      rw [own] at this
      exact this
    rw [own, empty]
    exact own_part (d := (goes H st G).dl i) (empty ▸ back.1 :)
  · exact back.2.2 fun e => c (ZMod.val_injective 3329 e).symm

theorem Stage.fits (g : Stage H st G id cs sg k m t r bs) (hk : k ≤ 10) :
    bs.length < 2 ^ 16 ∧ (bs.val.map fun x => x.length + 5).sum ≤ Usize.max := by
  obtain _ | k := k
  · have e : bs.val = [] := List.eq_nil_of_length_eq_zero g.length
    simp [Slice.length, e]
  · exact (g.written h (by omega)).fits h.ok h.ready.1

omit h in
theorem of_pt (hs : SetupOk st) {j : U16} (hj : Of st j) : pt j ∈ party st ∧ (pt j).val = j.val := by
  have := hs.2.1
  have e : (pt j).val = j.val := val_cast (by have := hj.2; omega)
  exact ⟨(mem_committee this).2 (e ▸ hj), e⟩

variable (hH : CallsAre H)
include hH
/-- One member's round. -/
theorem Stage.one (g : Stage H st G id cs sg k m t r bs) (hk : k < 10) (hj : j ∈ party st) {d : alloc.vec.Vec U8}
    (hd : nats d.val = Log.delivered (Log.strings bs) j.val) : ∃ b r' m',
    varve_keys.batch.Member.round (r j.val) st (id j.val) d.slice = ok (.Ok b, r') ∧
    some (octets b) = replyAt H st G id (sg j) k j ∧ (goes H st G).Has (k + 1) j m' ∧
    next H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val) = some (m', some ((goes H st G).postAt k j)) ∧
    ((m j).last = none ∨ (Log.entriesFrom (nats d.val) 0).isSome) ∧
    Holds H st G.γ (proc G j) m' (cs j.val) (trailTo H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val) m') r' := by
  have has := g.has j hj
  have a : ((m j).last = none ∨ (Log.entriesFrom (nats d.val) 0).isSome) ∧
      ¬ Clashes H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val) ∧
      ¬ Repeats H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val) ∧ (k ≠ 0 → (goes H st G).Gets (k - 1) j
        (view ((goes H st G).planAt k) (m j) (inboxOf H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val))).1) := by
    obtain _ | k := k
    · have e : (m j).last = none := has.last
      exact ⟨.inl e, fun ⟨s, c, _⟩ => by simp [e] at c, fun ⟨s, _, c, _⟩ => by simp [e] at c, fun c => absurd rfl c⟩
    · obtain ⟨a, b, c, e⟩ := g.gets h (by omega) hj
      rw [hd]
      exact ⟨.inr a, b, c, fun _ => e⟩
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨m', en, has'⟩ := Goes.rounds h.plan ((of_A h.ok).2 hj) h.exact k hk has a4
  replace en : next H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.val) =
      some (m', some ((goes H st G).postAt k j)) := by rw [next, planOf_eq has]; exact en
  obtain ⟨one, two⟩ := Batch.Proof.round H st _ _ (id j.val) _ _ _ _ d.slice _ hH h.ready
    (h.fits j hj) (h.admits hj) (h.signer j hj) (h.lasting j hj).1 (g.reached j hj) (g.holds j hj)
    (by rw [has.last]; interval_cases k <;> nofun) (by rw [has.last]; interval_cases k <;> nofun)
  obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists one
  rw [← (two.trans (if_neg ?late))] at eo
  case late =>
    obtain _ | k := k
    · exact fun ⟨_, ⟨_, a, _⟩, _⟩ => by rw [show (m j).last = none from has.last] at a; cases a
    · exact (show nats d.slice.val = _ from hd) ▸ g.own h (by omega) hj
  replace ho := (ho.resolve_left a2).resolve_left a3
  rw [if_neg fun c => a1.elim c.1 fun e => by simp [show Log.entriesFrom (nats d.val) 0 = none from c.2] at e,
    show next H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats d.slice.val) = _ from en] at ho
  obtain ⟨h1, h2⟩ := ho
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.signs k hk j hj)
  dsimp only at h2
  rw [(like has').2.2, show reply H st G.γ (proc G j) (σ H st G (k + 1)) _ _ _ = _ from hb] at h2
  rcases o with v | _ <;> cases h2
  exact ⟨v, r', m', eo, hb.symm, has', en, a1, h1⟩

/-- One round of the code. -/
theorem Stage.turn (g : Stage H st G id cs sg k m t r bs) (hk : k < 10) :
    ∃ m' t' r' bs', Turn st id r bs r' bs' ∧ Stage H st G id cs sg (k + 1) m' t' r' bs' := by
  have hs := h.ok
  have hn := hs.2.1
  obtain ⟨f1, f2⟩ := g.fits h hk.le
  have del : ∀ j : F, ∃ d : alloc.vec.Vec U8, nats d.val = Log.delivered (Log.strings bs) j.val ∧
      ∀ x : U16, x.val = j.val → log.deliver bs x = ok d := fun j => by
    have ea : (⟨BitVec.ofNat 16 j.val⟩ : U16).val = j.val := by
      have := j.val_lt
      show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs ⟨BitVec.ofNat 16 j.val⟩ f1 f2)
    exact ⟨d, hd.trans (by rw [ea]), fun x e => by rw [UScalar.eq_of_val_eq (e.trans ea.symm)]; exact ed⟩
  choose D hD using del
  have : Nonempty (alloc.vec.Vec U8) := ⟨.new _⟩
  have : Nonempty varve_keys.batch.Member := ⟨r 0⟩
  have : Nonempty (Member F (types st)) := ⟨m 0⟩
  choose! B R M hB using fun j hj => g.one h hH hk (j := j) hj (hD j).1
  have big := usize_big
  have get : ∀ j ∈ party st, ((List.range' 1 st.n.val).map fun a : ℕ => B a)[j.val - 1]? = some (B j) := fun j hj => by
    obtain ⟨j1, j2⟩ := (mem_committee hn).1 hj
    rw [List.getElem?_map, List.getElem?_range' (by omega), Option.map_some, show 1 + 1 * (j.val - 1) = j.val by omega, cast_val]
  let bs' : Slice (alloc.vec.Vec U8) := .from ((List.range' 1 st.n.val).map fun a : ℕ => B a) (by simp; omega)
  have eb : bs'.val = (List.range' 1 st.n.val).map fun a : ℕ => B a := by simp [bs']
  have g' : Stage H st G id cs sg (k + 1) M (fun j => trailTo H st G.γ (proc G j) (m j) (cs j.val) (t j) (nats (D j).val) (M j))
      (fun a => R a) bs' := by
    refine ⟨fun j hj => (hB j hj).2.2.1, fun j hj => .step (D j).slice (g.reached j hj) (hB j hj).2.2.2.2.1 (hB j hj).2.2.2.1
      (by rw [(hB j hj).2.2.1.last]; nofun), fun j hj => by simpa only [cast_val] using (hB j hj).2.2.2.2.2,
      fun j hj s a i => ?_, by simp [bs'], fun _ j hj => ⟨_, _, _, g.reached j hj, (hB j hj).2.2.2.1⟩, fun _ j hj => ?_⟩
    · show ((t j).first s i <|> _) = none
      rw [g.first j hj s (by omega), (hB j hj).2.2.1.seen s a]; rfl
    · rw [Log.strings, List.getElem?_map, eb, get j hj]
      exact (hB j hj).2.1
  refine ⟨_, _, _, bs', ⟨by simp [bs'], fun j hj => ?_⟩, g'⟩
  obtain ⟨p, e⟩ := of_pt hs hj
  refine ⟨D (pt j), B (pt j), by rw [eb, ← e]; exact get _ p, (hD _).2 j e.symm, by have := (hB _ p).1; rwa [e] at this,
    (g'.written h hk).whole hs hH.1.1 p (by rw [eb]; exact get _ p)⟩

/-- The end: each member finishes with the keys of the batch. -/
theorem Stage.done (g : Stage H st G id cs sg 10 m t r bs) :
    ∃ ks, Done st tb r bs ks ∧ ∀ j ∈ party st, KeysAre H st G.γ (m j) (ks j.val) := by
  have hs := h.ok
  have hn := hs.2.1
  obtain ⟨root, hroot⟩ : ∃ a, dig a = G.γ.root := ⟨_, Refine.Seed.Proof.Games.dig_digArr _⟩
  obtain ⟨top, htop⟩ : ∃ a, dig a = H.keysRoot (dig st.sid) G.γ.run
    (nodeAt H.S.node (keyLeaves H G.γ.run (goes H st G).y (goes H st G).ω (goes H st G).opened) 1) :=
    ⟨_, Refine.Seed.Proof.Games.dig_digArr _⟩
  have own : ∀ j ∈ party st, ∃ x ∈ (r j.val).keys, KeysAre H st G.γ (m j) x := fun j hj => by
    have := (g.holds j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rwa [if_pos (show last st (m j) = 27 from last_some (g.has j hj).last)] at this
  have : Nonempty varve_keys.key.Keys := ⟨(own 1 ((mem_committee hn).2 (by have := hs.1; exact ⟨le_rfl, by show 1 ≤ _; omega⟩))).choose⟩
  choose! ks hks using own
  refine ⟨fun a => ks a, ⟨root, top, fun j hj => ?_⟩, fun j hj => by simpa only [cast_val] using (hks j hj).2⟩
  obtain ⟨p, e⟩ := of_pt hs hj
  have has := g.has _ p
  obtain ⟨f1, f2⟩ := g.fits h le_rfl
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs j f1 f2)
  obtain ⟨-, -, ps, hp, on⟩ := (g.written h (k := 9) (by omega)).reads hs hj.1 hj.2 (keys := st.keys)
    fun i hi s ⟨c, a⟩ => ((h.lasting i hi).2 _ _ c s a).2
  rw [← hd] at hp on
  obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists (Batch.Proof.finish H st _ _ _ _ _ _ d.slice hH h.ready (h.fits _ p).2.2.2.2 (h.admits p)
    (g.reached _ p) (g.holds _ p) has.last)
  obtain ⟨z, -, hz, wz⟩ := spec_imp_exists (Log.Proof.read_spec H.S.toCalls st.n st.keys st.sid 27#u8 j d.slice hH.1.1
    h.ready.2.2.1 (by omega))
  replace hp : Log.posts H.S.toCalls st.n.val st.keys (dig st.sid) 27 j.val (nats d.slice.val) = some ps := hp
  rw [if_pos (show 1 ≤ j.val ∧ j.val ≤ st.n.val from hj), show (27#u8 : U8).val = 27 from rfl, hp] at hz
  rcases z with z | _ <;> cases hz
  simp only [show (proc G (pt j)).me = j.val from e, hp, has.squares (by omega), has.digits (by omega), has.opened le_rfl,
    Option.getD_some] at ho
  rw [if_neg (not_lt.2 ?_)] at ho
  · obtain ⟨x, pr, eo', t1, ka, -, pf⟩ := ho
    cases eo'
    obtain rfl : x = ks (pt j) := Option.some.inj (t1.symm.trans (hks _ p).1)
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (h.table _ p).1
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (root_model hH ka)
    rw [has.squares (by omega), has.digits (by omega), has.opened le_rfl] at hb
    obtain ⟨c, ec, hc⟩ := spec_imp_exists ((Batch.Proof.tells H st hH hs h.ready.2.2.1).1 root top pr.slice)
    refine ⟨d, pr, _, ed, e ▸ eo, ?_, dig_inj (ha.trans hroot.symm) ▸ e ▸ ea, dig_inj (hb.trans htop.symm) ▸ eb,
      hc.2 (hroot ▸ htop ▸ pf) ▸ ec⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h.some
    have lt : u < keys st := List.mem_range.1 (List.mem_filter.1 hu).1
    have k3 := congrArg (·[u]?) ka.2.2.1
    simp only [List.getElem?_map, List.getElem?_range lt, Option.map_some, has.squares (by omega), Option.getD_some,
      Option.map_eq_some_iff] at k3
    obtain ⟨y, hy, k3⟩ := k3
    refine ⟨y, List.mem_of_getElem? hy, ?_⟩
    have := congrArg Option.isSome k3
    simp only [Option.isSome_map, Batch.keyAt] at this
    exact this.trans (List.isSome_idxOf?.2 hu)
  · refine (sizes hs).2.1.trans ?_
    rw [← List.length_map (f := fun q => (q.sender : F))]
    refine (card_le_card fun i hi => List.mem_toFinset.2 ?_).trans (List.toFinset_card_le _)
    obtain ⟨s, ⟨c, hs'⟩, ei⟩ := on i hi
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.1 ei
    have mem := List.mem_of_find?_eq_some hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
    simp only [Log.Message.mk.injEq] at eq
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true ⟨eq.2.1, ?_, eq.2.2.1⟩⟩, by simpa using List.find?_some hq⟩
    have l := congrArg List.length eq.2.2.2.1
    rw [((h.lasting i hi).2 _ _ _ s hs').1] at l
    exact (span_length (wz z rfl w hw).2.1).symm.trans ((congrArg List.length (span_eq _ _).symm).trans l)

/-- A smooth batch of the code goes through its ten rounds. -/
theorem stages : ∃ m t r bs, Ran st id tb cs 10 r bs ∧ Stage H st G id cs sg 10 m t r bs := by
  have hs := h.ok
  have hn := hs.2.1
  have start' : ∀ j ∈ party st, ∃ x, (∀ a : U16, a.val = j.val →
      varve_keys.batch.Member.new st a (tb j.val) (cs j.val) = ok (.Ok x)) ∧
      Holds H st G.γ (proc G j) (start st (cs j.val)) (cs j.val) {} x := fun j hj => by
    have ea : (⟨BitVec.ofNat 16 j.val⟩ : U16).val = j.val := by
      have := j.val_lt
      show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
    obtain ⟨o, e, ho⟩ := spec_imp_exists (Batch.Proof.new H st G.γ (proc G j) ⟨BitVec.ofNat 16 j.val⟩ _ _ hH hs (h.table j hj).1
      (h.table j hj).2 ea (h.fits j hj) (by simp [alloc.vec.Vec.length, (h.carry j hj).2.1]))
    rw [if_pos ⟨h.admits hj, by rw [h.signer j hj]; rfl⟩] at ho
    obtain ⟨x, rfl, hx⟩ := ho
    exact ⟨x, fun a c => by rw [UScalar.eq_of_val_eq (c.trans ea.symm)]; exact e, hx⟩
  have : Nonempty varve_keys.batch.Member :=
    ⟨(start' 1 ((mem_committee hn).2 (by have := hs.1; exact ⟨le_rfl, by show 1 ≤ _; omega⟩))).choose⟩
  choose! r0 h0 using start'
  have all : ∀ k ≤ 10, ∃ m t r bs, Ran st id tb cs k r bs ∧ Stage H st G id cs sg k m t r bs := fun k hk => by
    induction k with
    | zero =>
      refine ⟨fun j => start st (cs j.val), fun _ => {}, fun a => r0 a, (alloc.vec.Vec.new _).slice, .start rfl fun j hj => ?_,
        fun j hj => ⟨?_, ?_, rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, by simp [start], fun _ _ _ => rfl,
          fun _ => rfl⟩, fun _ _ => .start, fun j hj => by simpa only [cast_val] using (h0 j hj).2, fun _ _ _ _ _ => rfl, rfl,
        fun c => absurd rfl c, fun c => absurd rfl c⟩
      · obtain ⟨p, e⟩ := of_pt hs hj
        have := (h0 _ p).1 j e.symm
        rwa [e] at this
      · show Fin.ofNat _ _ = Fin.ofNat _ _
        rw [(h.carry j hj).1]
      · show pts _ = ∅
        rw [(h.carry j hj).2.1]; rfl
    | succ k ih =>
      obtain ⟨m, t, r, bs, a, g⟩ := ih (by omega)
      obtain ⟨m', t', r', bs', x, g'⟩ := g.turn h hH (by omega)
      exact ⟨m', t', r', bs', a.turn x, g'⟩
  exact all 10 le_rfl

end Refine.Seed.Witness.Keyed
