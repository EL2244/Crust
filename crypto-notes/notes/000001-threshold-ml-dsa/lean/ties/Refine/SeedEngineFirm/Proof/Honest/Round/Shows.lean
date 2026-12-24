import Refine.SeedEngineFirm.Proof.Honest.Round.Points
/-! # The coordinator shows the values -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (sole partAt repliesAt shownAt sendersAt)
variable {aes : Cipher} {P : Plan} {k : ℕ → keys.Keys} {r i p : ℕ} {setup g label : Bytes} {seed : ℕ → Bytes} {z : ℕ → Member}
  {ws : ℕ → List Vec} {l : Load} {e : ℕ → Vec} {m : ℕ → Bytes}

theorem decoded_lt (h : Framed P) (hp : p < P.steps.val.length) (pk : (step P p).packed = none) :
    decoded P (step P p) < #(members (step P p).senders.val) := by
  have := card_pos' h hp
  rw [decoded, pk, if_neg (by simp)]
  omega
section
variable (C : Crowd aes P k r setup seed g label z ws) (hi : i < (loads P r).length) (el : (loads P r)[i]! = l)
include C hi el
theorem Crowd.bare (ec : l.carry = .bare p) (w : ∀ a ∈ l.places P, Worth P z a.1 (e a.1)) : Opens P z ws r i l e := by
  have h := C.plan
  have hm := h.toFramed.degree
  obtain ⟨h1, h2⟩ := C.round
  have mem : l ∈ loads P r := el ▸ Desk.load_mem hi
  obtain ⟨S, er, cnt, -⟩ := Vectors.bare_is h.carried h1 h2 mem ec
  have lp := S.place.1
  have b : IsBare P p := by
    obtain ⟨-, -, w, e⟩ := S.place
    by_contra b
    have nl : ¬ IsList (step P p) := fun d => by rw [e, (Message.single_list d).1] at ec; cases ec
    cases run : P.run
    · rw [e, (Message.single_batch nl b run).1] at ec; cases ec
    · rw [e, (Message.single_run nl b run).1] at ec; cases ec
  have run : P.run = true := by
    by_contra c
    exact (h.batch (Bool.eq_false_iff.2 c)).alone.2.1 p b
  obtain ⟨-, kind, -, -, -, parts, -⟩ := (h.online run).bare p b
  have w := w _ (S.places ▸ List.mem_singleton_self _)
  have told := worth_told h lp w
  have a := worth_lone (.inr kind) (h.carried.bare p lp b).2 parts w
  rw [← S.ring, ← cnt] at a told
  obtain ⟨R, _, ⟨L⟩⟩ := exists_plane (P := P) h.terms (ring := l.ring) (.inl (.inr (.inl er)))
  have has := fun j => L.points_have (j := j) (fun n c => nomatch er.symm.trans c) (cnt ▸ (h.toFramed.sized lp).pos) a
  have one : L.D = 1 := by rw [L.basis.2.2, if_neg (by simp [er])]
  rw [Opens, S.senders]
  refine ⟨_, fun j hj => ⟨?_, L.take l rfl (Vectors.pointed h.carried h1 h2 mem (.inr (.inl ⟨p, ec⟩))) _ (has j hj)
    ((L.shared _ _ _ _ _ _ a).1 j hj).2⟩, fun u hu => ?_⟩
  · have ready := C.ready j (sender_mem h.toFramed lp hj)
    simp only [Member.vector, el, ready.plan, ready.me, S.senders, (mem_members.1 hj).2, if_true, ec]
  · obtain rfl := List.mem_singleton.1 (S.places ▸ hu)
    refine L.opens (cnt ▸ told.has hm) (f := L.at' (e p)) (L.val_at (L.told _ _ told)) (fun t ht => ?_) (by rw [one, cnt]; simp) fun t _ => by simp
    rw [Lens.at', L.lane ht, one, sum_range_one, pow_zero, one_mul, zero_mul, zero_add,
      ← L.interp (senders_lt h.toFramed lp) (L.curve (told.has hm) a t) (decoded_lt h.toFramed lp S.place.2.1)]
    exact sum_congr rfl fun j _ => by rw [if_neg fun ⟨_, c⟩ => nomatch ec.symm.trans c]
theorem Crowd.bits (pl : l.Plain) (run : P.run = true) (er : l.ring = .Bit) (w : ∀ a ∈ l.places P, Worth P z a.1 (e a.1)) : Opens P z ws r i l e := by
  have h := C.plan
  have hm := h.toFramed.degree
  obtain ⟨h1, h2⟩ := C.round
  have mem : l ∈ loads P r := el ▸ Desk.load_mem hi
  obtain ⟨p, S, ec, cnt, -⟩ := Vectors.plain_is (Vectors.spaced h.laid) h1 h2 mem pl run er
  have lp := S.place.1
  obtain ⟨-, -, -, nl, nb, a, ea⟩ := Message.plain_not_list mem ec
  have ew : l.word = some a := (congrArg Load.word ea).trans (Message.single_run nl nb run).2.1
  obtain ⟨⟨-, all⟩, has, ask, zero⟩ := C.worded mem ew
  have kind := ((h.online run).places p lp).1.1
  have w := w _ (S.places ▸ List.mem_singleton_self _)
  have told := worth_told h lp w
  have form : (step P p).form.isSome := by
    have st := (h.steps _ lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases kind with c | c <;> simp only [c] at st <;> exact Option.isSome_iff_ne_none.2 fun n => st.2 n (S.ring.symm.trans er)
  simp only [Worth, if_pos kind, masked_form form] at w
  obtain ⟨v, V, a1, a2, ee⟩ := w
  have hd := decoded_lt h.toFramed lp S.place.2.1
  rw [← S.ring, ← S.senders, all] at a1 a2
  rw [← S.ring] at told
  rw [← S.senders, all] at hd
  obtain ⟨R, _, ⟨L⟩⟩ := exists_plane (P := P) h.terms (ring := l.ring) (.inl (.inl er))
  have ok : RingOk l.ring := er ▸ okBit
  have unit : unitRing (classOf l.ring) = l.ring := by rw [er]; rfl
  let T (s : ℕ) (y : Vec) (j : ℕ) := (laid (deg P) l.ring l.count y).scale (weightsAt P.terms (preparers P) j s)
  have laidHas (y) : (laid (deg P) l.ring l.count y).Has l.ring l.count := by rw [er]; exact ⟨rfl, by simp [laid, Vec.ks]⟩
  have one {s y v} (a : Shared P l.ring (step P p).count.val s (preparers P) (decoded P (step P p)) y v) {t} (ht : t < l.count) :
      (∀ j ∈ members (preparers P), L.at' (T s (y j) j) t ∈ L.S) ∧
        ∑ j ∈ members (preparers P), L.at' (T s (y j) j) t = ∑ b ∈ range L.D, L.z ^ b * L.at' v (b * l.count + t) := by
    refine ⟨fun j hj => by
      rw [L.at_scale (laidHas _)]; exact mul_mem (L.weight_in ..) (L.laid_in ((L.shared _ _ _ _ _ _ a).1 j hj).2 ht), ?_⟩
    rw [← L.interp C.keys.1 (OnCurve.sum (range L.D) fun b _ => (L.curve ((Values.told (m := deg P) a.1 ok).has hm) a (b * l.count + t)).mul_left (L.z ^ b)) hd]
    exact sum_congr rfl fun j _ => by rw [L.at_scale (laidHas _), Lens.at', L.laid _ _ _ ht]
  have fold (j) := L.fold (f := fun a : Wire => T (node P a.val).slot.val ((z j).mem.points a.val) j) (l := (step P p).parts.val)
    (z := T (step P p).slot.val (masked (z j).mem.points (step P p) .none) j) ((laidHas _).scale _) fun _ _ => (laidHas _).scale _
  have hid (j) (hj : j ∈ members (preparers P)) : ((z j).hidden (ws j) (loads P r) i).Has l.ring l.count ∧ ∀ t, L.at' ((z j).hidden (ws j) (loads P r) i) t =
      L.at' (T (step P p).slot.val (masked (z j).mem.points (step P p) .none) j) t +
        ((step P p).parts.val.map fun a => L.at' (T (node P a.val).slot.val ((z j).mem.points a.val) j) t).sum +
        L.ρ (weightsAt P.terms (preparers P) j 0) * L.at' (ws j)[a]! t := by
    have wh : (ws j)[a]!.Has l.ring l.count := unit ▸ (has j hj).1
    simp only [Member.hidden, el, ew, Option.elim_some, (C.ready j hj).plan, (C.ready j hj).me, if_pos pl, termOf, ec, ← S.senders, all]
    exact ⟨(fold j).1.add (wh.scale _), fun t => by rw [L.at_add (fold j).1 (wh.scale _), (fold j).2, L.at_scale wh]⟩
  rw [Opens, all]
  refine ⟨fun j => (z j).hidden (ws j) (loads P r) i, fun j hj => ⟨?_, L.take l rfl (Vectors.pointed h.carried h1 h2 mem (.inr (.inr ⟨pl, run, er⟩))) _
    (hid j hj).1 (L.in_of (hid j hj).1 fun t ht => ?_)⟩, fun u hu => ?_⟩
  · simp only [Member.vector, el, (C.ready j hj).plan, (C.ready j hj).me, all, (mem_members.1 hj).2, if_true, ec]
    exact if_pos ⟨run, er⟩
  · rw [(hid j hj).2]
    refine add_mem (add_mem ((one a1 ht).1 j hj) (list_sum_mem fun y hy => ?_)) (mul_mem (L.weight_in ..)
      (L.at_in ((has j hj).2 ▸ L.word_in _ _ _ _ _ _ _ (C.keys.2 j hj).2.1 ask) t))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact (one (a2 u hu) ht).1 j hj
  obtain rfl := List.mem_singleton.1 (S.places ▸ hu)
  refine L.opens (told.has hm) (f := L.at' (e p)) (L.val_at (L.told _ _ told)) (fun t ht => ?_) ?_ fun t _ => by simp
  · have val := (L.fold (l := (step P p).parts.val) ((Values.told (m := deg P) a1.1 ok).has hm)
      fun u hu => (Values.told (m := deg P) (a2 u hu).1 ok).has hm).2
    rw [Lens.at', L.lane ht]
    simp only [if_pos pl, L.one, one_mul, ee, val, mul_add, sum_add_distrib, ← List.sum_map_mul_left, sum_list]
    rw [sum_congr rfl fun j hj => (hid j hj).2 t, sum_add_distrib, sum_add_distrib, sum_list, (one a1 ht).2,
      L.word_zero _ _ _ _ C.keys.1 (zero 0 (by rw [S.slots]) (by rw [S.slots]; decide)) t ht, add_zero, List.map_congr_left fun u hu => (one (a2 u hu) ht).2]
  · rw [L.basis.2.2, if_pos (.inl er), cnt, zero_add]
    exact (Vectors.upto_le (by have := h.toFramed.deg_bounds; omega)).1
theorem Crowd.opens (n : InPoints P l) (w : ∀ a ∈ l.places P, Worth P z a.1 (e a.1)) : Opens P z ws r i l e := by
  rcases n with n | ⟨p, n⟩ | ⟨a, b, c⟩
  exacts [C.packed hi el n w, C.bare hi el n w, C.bits hi el a b c w]
/-- A vector has its length if its places have values. -/
theorem Crowd.length (w : ∀ a ∈ l.places P, Worth P z a.1 (e a.1)) {j} (hj : j ∈ members l.senders) :
    ((z j).vector (ws j) (loads P r) i).length = l.bytes := by
  by_cases n : InPoints P l
  · obtain ⟨y, a, -⟩ := C.opens hi el n w
    exact (a j hj).1 ▸ (a j hj).2.1
  · obtain ⟨S, -, b⟩ := Desk.summed_single C.plan.carried C.round.1 C.round.2 (el ▸ Desk.load_mem hi) n
    obtain ⟨y, a, -⟩ := C.summed hi el n (w _ (S.places ▸ List.mem_singleton_self _))
    rw [(a j hj).1, b]
    exact ((a j hj).2.has C.plan.toFramed.degree).encode_length (a j hj).2.ok
end

theorem combine_listed {ring c U} (h : Valid P.terms) (hr : Pair.Placed ring) (w : ℕ → Weights) (y : ℕ → Vec) :
    combine ring c (range (listed U).length) (fun i => w (listed U)[i]!) (((listed U).map y)[·]!) = combine ring c (members U) w y := by
  obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h hr
  rw [L.comb, L.comb]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  rw [← Wide.sum_listed, ← sum_places]
  exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]
/-- **One vector.** If all vectors of the messages have their lengths and the places of vector i have values, then vector i is well formed
and its places show these values. -/
theorem Crowd.shows (C : Crowd aes P k r setup seed g label z ws)
    (body : ∀ j ∈ members (preparers P), ∃ rest, m j = (List.range (loads P r).length).flatMap ((z j).vector (ws j) (loads P r)) ++ rest)
    (len : ∀ j ∈ members (preparers P), ∀ i < (loads P r).length, (loads P r)[i]!.senders.testBit j →
      ((z j).vector (ws j) (loads P r) i).length = (loads P r)[i]!.bytes)
    (hi : i < (loads P r).length) (w : ∀ a ∈ (loads P r)[i]!.places P, Worth P z a.1 (e a.1)) : let M := (listed (preparers P)).map m
    (∀ j ∈ sendersAt P r i, (partAt P M r i j).isSome) ∧
      ∀ p ∈ Desk.keys P (loads P r)[i]!, decode (step P p).ring (step P p).count.val (shownAt P M r p) = some (e p) := by
  intro M
  have h := C.plan
  have hm := h.toFramed.degree
  obtain ⟨h1, h2⟩ := C.round
  have mem := Desk.load_mem hi
  have rank (v) (hv : v ∈ sendersAt P r i) : holder P v ∈ members (loads P r)[i]!.senders ∧
      piece M[v]! (loadAt (loads P r) i (holder P v)) (loads P r)[i]!.bytes = (z (holder P v)).vector (ws (holder P v)) (loads P r) i := by
    obtain ⟨a, b⟩ := Desk.mem_sendersAt.1 hv
    have lt : v < (listed (preparers P)).length := by rwa [ranks, List.mem_range, h.targets] at a
    have eh : holder P v = (listed (preparers P))[v] := by rw [holder, h.targets, getElem!_pos (listed (preparers P)) v lt]
    have hj : holder P v ∈ members (preparers P) := eh ▸ listed_toFinset _ ▸ List.mem_toFinset.2 (List.getElem_mem lt)
    obtain ⟨rest, e⟩ := body _ hj
    refine ⟨mem_members.2 ⟨(mem_members.1 hj).1, b⟩, ?_⟩
    rw [getElem!_pos M v (by simpa [M] using lt), List.getElem_map, ← eh, e]
    refine Pair.cut_eq (fun i hi => ?_) rest hi b
    split <;> rename_i s
    · exact len _ hj i hi s
    · unfold Member.vector
      rw [(C.ready _ hj).me]
      exact congrArg List.length (if_neg s)
  have close {y : ℕ → Vec} (part : ∀ v ∈ sendersAt P r i, partAt P M r i v = some (y (holder P v))) :
      (sendersAt P r i).filterMap (partAt P M r i) = (listed (loads P r)[i]!.senders).map y := by
    rw [← Desk.senders_listed h.carried h1 h2 hi, List.map_map, ← List.filterMap_eq_map']
    exact List.filterMap_congr part
  have told (a) (ha : a ∈ (loads P r)[i]!.places P) : decode (step P a.1).ring (step P a.1).count.val (encode (deg P) (loads P r)[i]!.ring (e a.1)) =
      some (e a.1) := by
    obtain ⟨lp, er, -⟩ := Desk.place_facts h.carried h1 h2 mem a ha
    rw [← er]
    exact (worth_told h lp (w a ha)).reads hm
  by_cases n : InPoints P (loads P r)[i]!
  · obtain ⟨y, a, b⟩ := C.opens hi rfl n w
    have part (v) (hv : v ∈ sendersAt P r i) : partAt P M r i v = some (y (holder P v)) := by
      simp only [partAt, if_pos n, (rank v hv).2, (a _ (rank v hv).1).1, (a _ (rank v hv).1).2.2]
    refine ⟨fun v hv => by rw [part v hv]; rfl, fun p hp => ?_⟩
    have this := Desk.shown_mem (m := M) h.carried h1 h2 hi hp
    simp only [repliesAt, if_pos n, close part, openedOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, decide_eq_true_eq] at this
    obtain ⟨s, -, u, ⟨hu, rfl⟩, rfl, e⟩ := this
    rw [← e, combine_listed h.terms (placed_points (Vectors.pointed h.carried h1 h2 mem n)) fun j => if (loads P r)[i]!.Plain then 1 else weightsAt P.terms (loads P r)[i]!.senders j u.2.1, b u hu]
    exact told u hu
  · obtain ⟨S, keys, -⟩ := Desk.summed_single h.carried h1 h2 mem n
    have here := S.places ▸ List.mem_singleton_self _
    have worth := w _ here
    obtain ⟨y, a, b⟩ := C.summed hi rfl n worth
    have part (v) (hv : v ∈ sendersAt P r i) : partAt P M r i v = some (y (holder P v)) := by
      simp only [partAt, if_neg n, (rank v hv).2, (a _ (rank v hv).1).1, (a _ (rank v hv).1).2.reads hm]
    refine ⟨fun v hv => by rw [part v hv]; rfl, fun p hp => ?_⟩
    have this := Desk.shown_mem (m := M) h.carried h1 h2 hi hp
    simp only [repliesAt, if_neg n, close part, List.mem_singleton, Prod.mk.injEq, List.foldl_map, b] at this
    rw [this.2, this.1]
    have := told _ here
    exact this
/-- The same from AllSend, for one place that has a vector of its own. -/
theorem place_shows {x} {v : Vec} (A : AllSend aes P k r x z m) (hp : p ∈ places P r) (pk : (step P p).packed = none) (w : Worth P z p v)
    (len : ∀ j ∈ members (preparers P), ∀ i < (loads P r).length, (loads P r)[i]!.senders.testBit j →
      ((z j).vector ((x j).words aes (k j) r) (loads P r) i).length = (loads P r)[i]!.bytes) :
    decode (step P p).ring (step P p).count.val (shownAt P ((listed (preparers P)).map m) r p) = some v := by
  obtain ⟨setup, seed, g, label, C, body⟩ := crowd A
  obtain ⟨i, hi, hk⟩ := Desk.home_exists C.plan.laid C.round.1 C.round.2 hp
  refine (C.shows (e := fun _ => v) body len hi fun a ha => ?_).2 p hk
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
  rcases Vectors.load_cases (Vectors.spaced C.plan.laid) C.round.1 C.round.2 (Desk.load_mem hi) with ⟨s, _, B⟩ | ⟨q, S⟩
  · rw [Load.places, B.carry] at hu
    simpa [pk] using (B.places u hu).2.2.1
  · rw [S.places, List.mem_singleton] at hu ha
    rwa [ha, ← show u.1 = q from congrArg (·.1) hu]
theorem round_shows : RoundShows := fun aes P k r x z m e A w => by
  obtain ⟨setup, seed, g, label, C, body⟩ := crowd A
  obtain ⟨h1, h2⟩ := C.round
  have each (i) (hi : i < (loads P r).length) : ∀ a ∈ (loads P r)[i]!.places P, Worth P z a.1 (e a.1) := fun a ha => w _ (by
    rcases Message.mem_loads (Desk.load_mem hi) with c | ⟨p, hp, u, c⟩
    · obtain ⟨-, s, ec, -, b⟩ := Message.bundles_places c
      rw [Load.places, ec] at ha
      exact b a ha
    · obtain ⟨b1, b2, b3⟩ := Message.mem_unpacked C.plan h1 h2 hp
      rw [c, (Vectors.single_is b2 b3).places, List.mem_singleton] at ha
      exact ha ▸ b1)
  have one := fun i hi => C.shows body (fun j hj i hi s => C.length hi rfl (each i hi) (mem_members.2 ⟨(mem_members.1 hj).1, s⟩)) hi (each i hi)
  refine ⟨fun i hi => (one i hi).1, fun p hp => ?_⟩
  obtain ⟨i, hi, hk⟩ := Desk.home_exists C.plan.laid h1 h2 hp
  exact (one i hi).2 p hk

end Refine.SeedEngineFirm.Honest.Round
