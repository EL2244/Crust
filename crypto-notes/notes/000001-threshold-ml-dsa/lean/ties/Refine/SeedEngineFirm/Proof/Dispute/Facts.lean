import Refine.SeedEngineFirm.Proof.Dispute.Places
import Refine.SeedEngineFirm.Proof.Dispute.Sites
/-! # What the rules of a firm batch give to the search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Vectors (sum_nodup)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan}

theorem line_mem {i : ℕ} (h : i < P.lines.val.length) : line P i ∈ P.lines.val := by
  rw [line, getElem!_pos P.lines.val _ h]; exact List.getElem_mem _
theorem step_mem {p : ℕ} (h : p < P.steps.val.length) : step P p ∈ P.steps.val := by
  rw [step, getElem!_pos P.steps.val _ h]; exact List.getElem_mem _
theorem preparers_lt (h : Framed P) : preparers P < 2 ^ P.terms.n.val := Nat.left_le_or.trans_lt h.parties.1
/-- A place of a line has its ring and its count. -/
theorem place_fits (h : Framed P) {i p} (hl : Slots.LineOk P (line P i)) (hp : placeOf P i = some p) :
    (step P p).ring = (line P i).ring ∧ (step P p).count = (line P i).count := by
  have lt := placeOf_lt hp
  obtain ⟨-, -, -, k⟩ := hl
  rw [placeOf_eq] at hp
  split at hp
  · next w hw =>
    obtain ⟨-, a, ha, e⟩ := lastWith_mem hp
    have k1 := e ▸ (masked_facts h lt ha).2.1
    split at k
    · have k2 := k.2.2.2.1 w hw
      exact ⟨k1.2.1.symm.trans k2.2.1, UScalar.eq_of_val_eq (k1.2.2.symm.trans k2.2.2)⟩
    · rw [hw] at k; cases k.2.2.2.1
  · next u hw hu =>
    obtain ⟨u', e, e'⟩ := Option.map_eq_some_iff.1 (lastWith_mem hp).2.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -⟩ := h.steps _ lt
    have k1 := e' ▸ (pub u' e).1
    split at k
    · have k2 := k.2.2.2.2 u hu
      exact ⟨k1.2.1.symm.trans k2.2.1, UScalar.eq_of_val_eq (k1.2.2.1.symm.trans k2.2.2)⟩
    · rw [hu] at k; cases k.2.2.2.2.1
  · cases hp
/-- The reply of a place that has one is a public vector of the plan. -/
theorem reply_there (h : Framed P) {x : Mem} (hx : ∀ u < P.publics.val.length, (x.publics u).There) {p kind ring count}
    (hp : IsPlace P p kind ring count) (hk : kind = .Open ∨ (∃ j, kind = .Input j) ∨ ∃ j, kind = .Note j) : (replyAt P x p).There := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -, -, -, k⟩ := h.steps _ hp.1
  have : (step P p).public.isSome := by
    rcases hk with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp only [hp.2.1] at k
    · exact k.1.2.2
    · obtain ⟨-, -, -, _, _, _, -, -, e, -⟩ := k; simp [e]
    · exact k.2.2.2.2.2.2
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 this
  rw [replyAt, e]
  exact hx _ (pub u e).1.1
theorem dealer_lt (h : Framed P) {d} (hd : DealerOk P d) : d.owner.val < P.terms.n.val := by
  obtain ⟨-, -, -, -, -, -, s, -, -, -, -, -, -, -, -, -, -, -, k⟩ := h.steps _ hd.list.1
  simp only [hd.list.2.1] at k
  have := (s ▸ Nat.and_le_right : (step P d.list.val).senders.val ≤ preparers P).trans_lt (preparers_lt h)
  rw [k.2.1] at this
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
theorem foldl_or {α : Type} (f : α → ℕ) {a : ℕ} : ∀ {l : List α} {U}, (∀ x ∈ l, f x = a) → U = a ∨ U = 0 ∧ l ≠ [] →
    l.foldl (fun U x => U ||| f x) U = a
  | [], _, _, h => by simpa using h
  | x :: l, U, h, h' => foldl_or f (l := l) (U := U ||| f x) (fun y hy => h y (by simp [hy])) (.inl (by
    rw [h x (by simp)]; rcases h' with e | ⟨e, -⟩ <;> simp [e]))

theorem Rules.facts {b len} (h : Rules b len) (hs : Shown b) : Facts b len := by
  obtain ⟨F, run, hlen, total⟩ := h.plan
  have B : BatchOk b.P := by simpa [run] using F.mode
  have G := F.toFramed
  have S := B.search
  have link := B.link
  have seen := h.link
  have linked (k : b.P.link.isSome) : LinkOk b.P := by rw [if_pos k] at link; exact link.1
  have numbers : ∀ x ∈ b.P.numbers.val, x.owner.val < b.P.terms.n.val := fun x hx => by
    by_cases k : b.P.link.isSome
    · obtain ⟨d, hd, e⟩ := B.dealers.2.1 x hx
      exact e ▸ dealer_lt G ((linked k).dealers d hd)
    · rw [if_neg k] at link; simp [link.2] at hx
  have rings (p) (hp : p < b.P.steps.val.length) := (F.places _ (step_mem hp)).1
  refine ⟨⟨F.laid, run, ⟨G.terms, F.senders.1, F.senders.2.1, preparers_lt G, G.parties.2.2.1⟩, ?_, hlen, F⟩,
    ⟨F.rings.1, total, F.kind.2.2.2.1, F.rings.2⟩, fun i hi => ?_, hs, h.values, ?_, fun i hi => ⟨(S.ties i hi).1, fun ring hd => ?_⟩,
    ⟨?_, fun a ha => ?_⟩, fun E hE a ha => ?_, numbers, fun i hi => ?_, rings,
    fun p i U hp c hc => site_bounded F.laid run F.rings.1 (rings p hp.1) S.reach hp hc _ _ _, h.reads⟩
  · obtain ⟨c, e, -, -, k, -⟩ := B.tally
    simp [revealIn, commitIn, e, ← k]
  · obtain ⟨k1, k2, k3, -, k4⟩ := F.lines _ (line_mem hi)
    exact ⟨k1, k2, S.plain.2.1 _ (line_mem hi), fun e => by rw [k3 e]; trivial, k4, fun p hp => place_fits G k1 hp⟩
  · split
    · next e =>
      simp only [e, Option.isSome_none, Bool.false_eq_true, if_false] at link seen
      exact ⟨seen, link.1, link.2, List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa [link.1] using (S.sums.2.2.1 a ha).1⟩
    · next L e =>
      have K := linked (by simp [e])
      simp only [e, Option.isSome_some, if_true] at seen
      refine ⟨⟨⟨G, K, fun n hn => ?_⟩, fun i hi => reply_there G hs (K.link.2 i hi) (.inl rfl), fun d hd => ⟨reply_there G hs
        (K.dealers d hd).list (.inr (.inl ⟨_, rfl⟩)), fun u hu => reply_there G hs ((K.dealers d hd).sums u hu).2.1 (.inr (.inr ⟨_, rfl⟩))⟩⟩,
        seen.1, seen.2, ?_⟩
      · have := (K.numbers n hn).2.2.2.2.2
        split at this
        · exact ⟨_, _, ‹_›⟩
        · simp [S.plain.1] at this
      · have := (B.flow.link L e).1
        have := B.flow.weighed.2
        omega
  · obtain ⟨a, ha, e⟩ | ⟨j, ⟨x, hx, rfl, k⟩, one⟩ := (S.ties i hi).2
    · exact absurd e (hd.2 a ha)
    refine ⟨_, numbers x hx, foldl_or (fun n : Numbers => 2 ^ n.owner.val) (fun y hy => ?_) (.inr ⟨rfl, List.ne_nil_of_mem
      (List.mem_filter.2 ⟨hx, decide_eq_true k⟩)⟩)⟩
    obtain ⟨k1, k2⟩ := List.mem_filter.1 hy
    rw [one _ ⟨y, k1, rfl, of_decide_eq_true k2⟩]
  · have k : ((summed b.P).map (·.tie.val)).Nodup := by
      have := S.sums.1.map (f := fun a : Tie => a.val) fun _ _ => UScalar.eq_of_val_eq
      rwa [List.map_map] at this
    have := sum_nodup (fun _ => 1) k (n := b.P.ties.val.length) (by simpa using fun a ha => (S.sums.2.2.1 a ha).1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range, List.length_map] at this
    refine this.trans_lt ?_
    by_cases k : b.P.link.isSome
    · exact (linked k).lengths.2.2.1
    · rw [if_neg k] at link; simp [link.1, cap]
  · obtain ⟨k1, k2, -, k3, -, -, w, k4, k5, -⟩ := S.sums.2.2.1 a ha
    exact ⟨k1, k2.1, k2.2.1, B.alone.2.1 _, k3, w, k4, k5⟩
  · obtain ⟨l, e, -, k⟩ := B.owners
    have m : (a.1.val, a.2.val) ∈ owned b.P := by rw [owned, show b.P.firm = some E from hE]; exact List.mem_map_of_mem ha
    rw [e] at m
    rcases List.mem_append.1 m with m | m
    · exact ((k _ m _).2 rfl).1
    · obtain ⟨⟨d, n⟩, hd, m⟩ := List.mem_flatMap.1 m
      have hd : d ∈ dealers b.P := List.fst_mem_of_mem_zipIdx hd
      have K := linked (by by_contra c; simp [dealers, Option.not_isSome_iff_eq_none.1 c] at hd)
      have := dealer_lt G (K.dealers d hd)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
      omega
  · have k := (F.lines _ (line_mem hi)).1.2.2.1
    cases e : (line b.P i).parts.val with
    | nil => simp [cap]
    | cons a l => have := (k a (by simp [e])).2.2; rw [e] at this; exact this.trans (by simp [cap])

/-- A test keeps the rules of its own ring. -/
theorem Known.test (h : Known P C) {c t} (k : TestIn P c t) (e : t.ring = C.whole) : Slots.TestOk C.toField P t := by
  cases h
  case l w =>
    rcases k.rules with k | k | k | ⟨-, k⟩
    iterate 3 cases e.symm.trans k.ring
    rwa [w] at k
  all_goals rcases k.rules with k | k | k | ⟨-, k⟩ <;> first | exact k | cases e.symm.trans k.ring

theorem Tested.facts {I : field.Whole T} {v : View R} {len} (L : Laws C v.P I) (h : Rules v.toSeen len) (t : Tested C v) : TestFacts C v len := by
  obtain ⟨F, run, hlen, -⟩ := h.plan
  have B : BatchOk v.P := by simpa [run] using F.mode
  have G := F.toFramed
  obtain ⟨c, e, -⟩ := B.tally
  have hc : c ∈ tallies v.P := by simp [e]
  have ht : v.t ∈ c.tests.val := by
    have := t.1
    simp only [View.t, e, List.getElem!_cons_zero] at this ⊢
    rw [getElem!_pos c.tests.val _ this]; exact List.getElem_mem _
  have K := F.tallies.2 c hc
  have k := K.tests _ ht
  have ok := L.known.test k t.2.1
  have len' := ok.levels.1
  have bare {p} (hp : p < v.P.steps.val.length) (f : (step v.P p).form = none) : (step v.P p).packed = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pk, -⟩ := G.steps _ hp
    cases e : (step v.P p).packed with
    | none => rfl
    | some a => simpa [f] using (pk a e).2.2.2.1
  refine ⟨⟨t.1, ok, ?_⟩, t.2.2, ⟨fun r o => r (k.blinds.1.1.2 (by simp [o])), fun l r => ?_, fun g => ?_⟩, ⟨L.bits, ?_⟩, fun l hl => ?_, fun a ha => ?_⟩
  · have := k.weighed.1; have := K.rounds.2; omega
  · have l' : v.t.blocks.val ≠ [] := fun e => l (List.eq_nil_of_length_eq_zero (by rw [len', e]; rfl))
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (k.order.2 l')
    exact k.blinds.1.1.1 r 0 ⟨i, hi, .inr ⟨rfl, l'⟩⟩
  · obtain ⟨s, i, hi, -⟩ : ∃ s, GapPart v.P v.t.ring s := by by_contra n; exact g (k.blinds.2.1.1.2 (not_exists.1 n))
    have link := B.link
    have seen := h.link
    split at link
    · next s => rw [if_pos s] at seen; exact seen.1
    · simpa [link.1] using hi.1
  · refine (sum_nodup _ k.order.1 (n := v.P.lines.val.length) fun i hi => ?_).trans_lt (Eq.trans_lt (congrArg List.sum ?_) F.size.1)
    · exact (List.mem_append.1 hi).elim (fun m => (ok.small i m).1) fun m => (ok.whole i m).1
    · refine List.ext_getElem (by simp) fun i _ hi => ?_
      simp only [List.getElem_map, List.getElem_range, line]
      rw [getElem!_pos v.P.lines.val]
  · obtain ⟨⟨k1, k2, k3, -⟩, -⟩ := k.levels l (len' ▸ hl)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, m, -, pub, -, -, -, kind⟩ := G.steps _ k1.1
    simp only [k1.2.1] at kind
    obtain ⟨⟨a, -, u, ea, -, eu, -⟩, -⟩ := kind
    rw [k1.2.2.1, k1.2.2.2, t.2.1] at m pub
    exact ⟨t.2.1 ▸ k1, by rw [k2, preparers], bare k1.1 k3, ⟨a, ea, (m a ea).1⟩, u, eu, (pub u eu).1⟩
  · obtain ⟨⟨k1, -, k3, -⟩, -⟩ := k.lasts a ha
    exact ⟨t.2.1 ▸ k1, bare k1.1 k3⟩

end Refine.SeedEngineFirm.Dispute
