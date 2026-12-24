import Refine.SeedEngineFirm.Proof.Honest.Round.State
import Refine.SeedEngineFirm.Proof.Honest.Round.Draw
import Refine.SeedEngineFirm.Proof.Crew.Sets
import Refine.SeedEngineFirm.Proof.Plans.OnFirm
/-! # Pads, covers and words cancel -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
variable {P : Plan} {r p : ℕ} {setup g kid : Bytes} {seed : ℕ → Bytes} {k : ℕ → keys.Keys} {z : ℕ → Member} {R : Type} [CommRing R]
  {ring : Batch.Ring}

/-- No sender holds a crew, or all hold crews under one kid. -/
def Crewed (P : Plan) (k : ℕ → keys.Keys) (z : ℕ → Member) : Prop := (∀ j ∈ members (preparers P), (z j).crew = none) ∨
  ∃ kid, ∀ j ∈ members (preparers P), ∃ c ∈ (z j).crew, IsCrew (k j) kid (preparers P) c
theorem sender_mem (h : Framed P) (hp : p < P.steps.val.length) {j} (hj : j ∈ members (step P p).senders.val) : j ∈ members (preparers P) :=
  mem_members.2 ⟨(mem_members.1 hj).1, h.sender_prepares hp (mem_members.1 hj).2⟩
theorem senders_lt (h : Framed P) (hp : p < P.steps.val.length) : (step P p).senders.val < 2 ^ P.terms.n.val :=
  lt_of_le_of_lt ((h.steps p hp).2.2.2.2.2.2.1 ▸ Nat.and_le_right) h.preparers_lt

/-! ## Pads -/
theorem pair_key (O : OneSetup P.terms setup seed (preparers P) k) {j l c} (hj : j ∈ members (preparers P)) (hl : l ∈ members (preparers P))
    (ne : l ≠ j) (C : IsCrew (k j) kid (preparers P) c) : (keyList c.pairs)[l]! = kBytes (wholeKey P.terms setup kid seed (2 ^ j + 2 ^ l)) := by
  obtain ⟨-, e1, e2, -⟩ := O.2 j hj
  have a := lt_of_member O.1 hj
  have b := lt_of_member O.1 hl
  have or : 2 ^ j + 2 ^ l = 2 ^ j ||| 2 ^ l := add_of_disjoint _ _ (by rw [Nat.two_pow_and, Nat.testBit_two_pow_of_ne ne]; rfl)
  rw [C.pairs, byPair, getElem!_pos _ l (by simpa [e1] using b), List.getElem_map, List.getElem_range, e2, if_pos ⟨(mem_members.1 hl).2, ne⟩]
  refine (keysShared _ _ _ _ _ kid O _ ?_).2 j hj (by simp [or])
  rw [or]
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a) (Nat.pow_lt_pow_right (by decide) b)
theorem pads (h : FirmOk P) (O : OneSetup P.terms setup seed (preparers P) k) (C : Crewed P k z)
    (ready : ∀ j ∈ members (preparers P), Ready P r setup g (z j) j) (hp : p < P.steps.val.length) (L : Lens P (step P p).ring R)
    (parts : ∀ j ∈ members (step P p).senders.val, Wide.Told (deg P) (step P p).ring (step P p).count.val ((z j).part p)) (all i) :
    (∀ j ∈ members (step P p).senders.val, Wide.Told (deg P) (step P p).ring (step P p).count.val ((z j).padded all i p)) ∧
      ∀ a, ∑ j ∈ members (step P p).senders.val, L.at' ((z j).padded all i p) a = ∑ j ∈ members (step P p).senders.val, L.at' ((z j).part p) a := by
  have hm := h.toFramed.degree
  have mem := fun j => sender_mem (j := j) h.toFramed hp
  rcases C with C | ⟨kid, C⟩
  · have e (j) (hj : j ∈ members (step P p).senders.val) : (z j).padded all i p = (z j).part p := by rw [Member.padded, C j (mem j hj)]; rfl
    exact ⟨fun j hj => e j hj ▸ parts j hj, fun a => sum_congr rfl fun j hj => by rw [e j hj]⟩
  let pad (B : ℕ) := padOf (kBytes (wholeKey P.terms setup kid seed B)) (padInput setup r g (classAt (step P p).ring) B) (step P p).ring
    (step P p).count.val (padAt all i B)
  have told (B) : Wide.Told (deg P) (step P p).ring (step P p).count.val (pad B) := Pair.told_pad (Pair.placed h hp) ..
  let f (j l : ℕ) := if j < l then pad (2 ^ j + 2 ^ l) else (pad (2 ^ j + 2 ^ l)).neg
  have ft (j l) : Wide.Told (deg P) (step P p).ring (step P p).count.val (f j l) := by
    unfold f; split
    exacts [told _, (told _).neg]
  have e (j) (hj : j ∈ members (step P p).senders.val) : (z j).padded all i p =
      (besides (step P p).senders.val j).foldl (fun v l => Vec.add v (f j l)) ((z j).part p) := by
    obtain ⟨c, ec, hc⟩ := C j (mem j hj)
    obtain ⟨a1, a2, a3, a4, a5⟩ := ready j (mem j hj)
    simp only [Member.padded, Option.mem_def.1 ec, Option.elim_some, a1, a2, a3, a4, a5]
    refine List.foldl_ext _ _ _ fun v l hl => ?_
    obtain ⟨ne, hl⟩ := (List.Nodup.mem_erase_iff (listed_nodup _)).1 hl
    rw [pair_key O (mem j hj) (mem l (listed_toFinset _ ▸ List.mem_toFinset.2 hl)) ne hc]
    by_cases c : j < l <;> simp only [Vec.move, Vec.sub, f, c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, pad]
  refine ⟨fun j hj => e j hj ▸ (Wide.fold_add hm (parts j hj) fun l _ => ft j l).1, fun a => ?_⟩
  have zero := Pads.cancel (members (step P p).senders.val) (fun j l => L.at' (pad (2 ^ j + 2 ^ l)) a) fun j _ l _ _ => by rw [Nat.add_comm]
  rw [← add_zero (∑ j ∈ _, L.at' ((z j).part p) a), ← zero, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [e j hj, (L.fold ((parts j hj).has hm) fun l _ => (ft j l).has hm).2, ← List.sum_toFinset _ (show (besides _ j).Nodup from (listed_nodup _).erase _),
    show (besides (step P p).senders.val j).toFinset = (members (step P p).senders.val).erase j by
      ext l; simp [Batch.Proof.besides_eq, (listed_nodup _).mem_erase_iff, mem_listed, mem_members]]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  unfold f
  split
  exacts [rfl, L.at_neg ((told _).has hm) a]
theorem crewed {aes x m} (A : AllSend aes P k r x z m) (e : ∀ j ∈ members (preparers P), (z j).crew = (x j).crew) : Crewed P k z :=
  A.crews.imp (fun c j hj => (e j hj).trans (c j hj)) fun ⟨kid, c⟩ => ⟨kid, fun j hj => e j hj ▸ c j hj⟩
theorem pads_cancel : PadsCancel := fun aes P k r x z m A p hp parts i => by
  obtain ⟨h1, h2, setup, seed, g, label, O, F⟩ := facts A
  have h := A.plan
  have lp := ((h.toFramed.mem_places h1 h2).1 hp).1
  have hm := h.toFramed.degree
  obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h.terms (Pair.placed h lp)
  have told := fun j hj => Values.told (m := deg P) (parts j hj) (h.toFramed.sized lp).ring
  obtain ⟨a, b⟩ := pads h O (crewed A fun j hj => (F j hj).2.1) (fun j hj => (F j hj).1) lp L told (loads P r) i
  obtain ⟨c1, c2⟩ := L.total fun j hj => (a j hj).has hm
  obtain ⟨d1, d2⟩ := L.total fun j hj => (told j hj).has hm
  exact L.ext c1 d1 fun i _ => (c2 i).trans ((b i).trans (d2 i).symm)

/-! ## Covers -/
theorem crew_set {t : keys.Terms} {U B : ℕ} (hU : U < 2 ^ t.n.val) (h : B ∈ crewSets t U) :
    B < 2 ^ t.n.val ∧ #(members (U.ldiff B)) + (#(members U) - 2 * t.f.val + 1) ≤ #(members U) := by
  have st : Staffed t U := by
    by_contra c
    rw [show crewSets t U = [] from if_neg c] at h
    cases h
  rw [Crew.crewSets_eq st] at h
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, -, i, h2, h3⟩ := mem_covers.1 hA
  rw [Crew.ranks_n] at h1
  have sl : (Crew.ranks t U).slots.val = #(members U) - 2 * t.f.val := usize_mk_val _ (by have := members_le U; have := @usize_big; omega)
  have card : #(members A) = #(members U) - 2 * t.f.val + 1 := by
    have c := h3.1
    have := card_pos.2 ⟨i, h2⟩
    rw [card_erase_of_mem h2, sl] at c
    omega
  have sub (j) (hj : (Crew.byRank U A).testBit j) : j ∈ members U := by
    obtain ⟨q, hq, rfl⟩ := (Crew.testBit_byRank h1 j).1 hj
    have := lt_of_member h1 hq
    rw [getElem!_pos _ q this, ← listed_toFinset]
    exact List.mem_toFinset.2 (List.getElem_mem this)
  refine ⟨Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun c => absurd (lt_of_member hU (sub j c)) (by omega), ?_⟩
  have img : members (U.ldiff (Crew.byRank U A)) = members U \ (members A).image fun q => (listed U)[q]! := by
    ext j
    simp only [mem_members, Nat.testBit_ldiff, Bool.and_eq_true, Bool.not_eq_true', mem_sdiff, mem_image, ← Bool.not_eq_true,
      Crew.testBit_byRank h1, and_assoc]
  have inj : #((members A).image fun q => (listed U)[q]!) = #(members A) := card_image_of_injOn fun a ha b hb e => by
    rcases lt_trichotomy a b with c | c | c
    exacts [absurd e (Crew.listed_lt (lt_of_member h1 hb) c).ne, c, absurd e (Crew.listed_lt (lt_of_member h1 ha) c).ne']
  have ss : ((members A).image fun q => (listed U)[q]!) ⊆ members U := fun j hj => sub j ((Crew.testBit_byRank h1 j).2 (mem_image.1 hj))
  have := card_le_card ss
  rw [img, card_sdiff_of_subset ss]
  omega
theorem Lens.zeros (L : Lens P ring R) (σ but U a) : L.ρ (zerosAt P.terms σ but U a) =
    (∏ s ∈ (Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ but), (L.ρ a - L.sl s)) * ∏ u ∈ members U, (L.ρ a - L.pt u) := by
  simp only [zerosAt, L.mul, L.prod, L.sub]
  rfl
theorem cover_curve (h : FirmOk P) (O : OneSetup P.terms setup seed (preparers P) k) {c : ℕ → firm.crew.Crew}
    (C : ∀ j ∈ members (preparers P), IsCrew (k j) kid (preparers P) (c j)) {l : Load} (L : Lens P l.ring R) (len : l.slots.2 ≤ span P) (a : ℕ)
    {s i : ℕ} (h1 : l.slots.1 ≤ s) (h2 : s < l.slots.1 + l.slots.2) (hi : i < l.count) :
    Batch.OnCurve L.pt (L.sl s) (preparers P) (#(members (preparers P)) - 1) (fun j => L.at' (coverOf P (c j) setup r g l a j) i) 0 := by
  let W (B : ℕ) := L.at' (coverRow P l a (padValue (kBytes (wholeKey P.terms setup kid seed B)) (padInput setup r g (classAt l.ring) B)
    (classAt l.ring))) i
  let f (B j : ℕ) := L.ρ (zerosAt P.terms l.slots none ((preparers P).ldiff B) (holderAt (deg P) j)) * W B
  have cd : span P + 2 * P.terms.f.val = #(members (preparers P)) := h.senders.2.2.2.2.1
  have := OnCurve.list_sum (x := L.pt) (a := L.sl s) (S := preparers P) (d := #(members (preparers P)) - 1) (crewSets P.terms (preparers P))
    (f := f) (e := fun _ => 0) fun B hB => by
      have c := (crew_set O.1 hB).2
      have a1 := OnCurve.prod ((Ico l.slots.1 (l.slots.1 + l.slots.2)).filter (some · ≠ none)) fun u _ =>
        OnCurve.line L.pt (L.sl s) (preparers P) (L.sl u) 1
      have a2 := OnCurve.prod (members ((preparers P).ldiff B)) fun u _ => OnCurve.line L.pt (L.sl s) (preparers P) (L.pt u) 1
      have := card_filter_le (Ico l.slots.1 (l.slots.1 + l.slots.2)) (some · ≠ none)
      rw [Nat.card_Ico] at this
      refine (((a1.mul a2).mono (by omega)).mul_right (W B)).congr (fun j _ => by simp only [f, L.zeros, mul_one]) ?_
      rw [prod_eq_zero (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, nofun⟩) (by rw [sub_self, zero_mul]), zero_mul, zero_mul]
  refine this.congr (fun j hj => ?_) (by simp)
  obtain ⟨-, e1, e2, -⟩ := O.2 j hj
  have sets := (C j hj).sets
  rw [e1, e2] at sets
  rw [← sum_filter_zero _ (·.testBit j) _ fun B _ c => by
    simp only [f, L.zeros]
    rw [prod_eq_zero (s := members _) (i := j) (by simpa [mem_members, Nat.testBit_ldiff, c] using hj) (sub_self _), mul_zero, zero_mul],
    ← sets, ← sum_places, nats_length, coverOf, Lens.at', L.lane hi]
  refine sum_congr rfl fun b hb => ?_
  have lt : b < (nats (c j).sets.val).length := by simpa using hb
  have mem : (nats (c j).sets.val)[b]! ∈ nats (c j).sets.val := getElem!_pos (nats (c j).sets.val) b lt ▸ List.getElem_mem lt
  obtain ⟨m1, m2⟩ := List.mem_filter.1 ((congrArg ((nats (c j).sets.val)[b]! ∈ ·) sets).mp mem)
  rw [(C j hj).covers, (C j hj).names.1, getElem!_pos (List.map _ _) b (by simpa using hb), List.getElem_map, ← getElem!_pos (nats (c j).sets.val) b lt,
    (keysShared _ _ _ _ _ kid O _ (crew_set O.1 m1).1).2 j hj m2]
theorem placed_points {m : ℕ} {l : Load} (hp : Vectors.Pointed m l) : Pair.Placed l.ring := by
  rcases hp.ring with (e | e | e) | e
  exacts [.inr (.inl e), .inl (.inl e), .inl (.inr (.inr (.inr (.inl (.inl e))))), .inr (.inr e)]
theorem covers_vanish : CoversVanish := fun P setup seed k kid c r g h O C h1 h2 l hl pk a s s1 s2 => by
  obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h.terms (placed_points (Vectors.pointed h.carried h1 h2 hl (.inl pk)))
  have := h.toFramed.preparers_card
  refine L.ext (L.comb_has ..) (Vec.has_zero ..) fun i hi => ?_
  rw [Lens.at', L.lane hi, Lens.at', L.lane_zero]
  exact L.interp O.1 (cover_curve h O C L (Plans.load_slots h h1 h2 hl).2.2.2 a s1 s2 hi) (by omega)

/-! ## Words -/
theorem worded_load (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {l : Load} (hl : l ∈ loads P r) {a : ℕ} (e : l.word = some a) :
    P.run = true ∧ l.senders = preparers P ∧ a < (worded P r).length ∧ askRing (asks P r)[a]! = unitRing (classOf l.ring) ∧
      (asks P r)[a]!.count.val = l.count ∧ (asks P r)[a]!.slots.1.val = l.slots.1 ∧ askSpan (asks P r)[a]! = l.slots.2 := by
  have both : P.run = true ∧ l.senders = preparers P := by
    rcases Message.mem_loads hl with c | ⟨p, hp, w, rfl⟩
    · obtain ⟨_, _, b, -⟩ := Message.bundle_is h h1 h2 c
      exact ⟨by rw [← Message.bundles_word c, e]; rfl, b.senders⟩
    have lp := (Message.mem_unpacked h h1 h2 hp).2.1
    by_cases li : IsList (step P p)
    · rw [(Message.single_list li).2.1] at e; cases e
    by_cases b : IsBare P p
    · rw [(Message.single_bare li b).2] at e; cases e
    cases run : P.run
    · rw [(Message.single_batch li b run).2.1] at e; cases e
    have := ((h.online run).places p lp).1.2.2.2
    rw [if_neg b] at this
    exact ⟨rfl, Message.single_fields.2.trans (congrArg (·.val) this.1)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [← getElem!_pos (loads P r) i hi] at *
  obtain ⟨la, ea⟩ := Message.worded_at h1 hi e
  have sl := Plans.load_slots h h1 h2 hl
  have := h.toFramed.slots_bounds
  have small := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := (·.count + 8)) hl)).trans_lt
    ((Plans.words_le (Vectors.spaced h.laid) both.1 h1 h2).trans_lt (h.online both.1).sizes.1)
  rw [show (asks P r)[a]! = (worded P r)[a]! by
    rw [asks, getElem!_pos _ a (by rw [List.length_append]; omega), List.getElem_append_left la, getElem!_pos _ a la], ea]
  exact ⟨both.1, both.2, la, by rw [askRing, Plans.classNo_ask], word_val (by omega), word_val (by omega), word_val (by omega)⟩
theorem combine_congr {ι : Type} {c : ℕ} {I : Finset ι} {w : ι → Weights} {y y' : ι → Vec} (h : ∀ j ∈ I, y j = y' j) :
    combine ring c I w y = combine ring c I w y' := by
  cases ring <;> unfold combine <;> first
    | exact congrArg (Vec.two _) (List.map_congr_left fun _ _ => sum_congr rfl fun j hj => by simp only [h j hj])
    | exact congrArg _ (List.map_congr_left fun _ _ => sum_congr rfl fun j hj => by simp only [h j hj])
theorem words_vanish : WordsVanish := fun aes P k r x z m A l hl a e s s1 s2 => by
  obtain ⟨h1, h2, setup, seed, g, label, O, F⟩ := facts A
  obtain ⟨-, a2, a3, a4, a5, a6, a7⟩ := worded_load A.plan h1 h2 hl e
  have := (wordsCancel aes _ _ _ _ k label _ _ A.plan.terms O (Plans.asks_ok A.plan h2) a (by rw [asks, List.length_append]; omega)).2
    (Subset.refl _) s (a6 ▸ s1) (a6 ▸ a7 ▸ s2)
  rw [a4, a5] at this
  rw [a2, ← this]
  exact combine_congr fun j hj => (F j hj).2.2.1 a a3

end Refine.SeedEngineFirm.Honest.Round
