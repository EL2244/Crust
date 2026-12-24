import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
import Refine.SeedEngineFirm.Proof.Party.Send
import Refine.SeedEngineFirm.Proof.Desk.Chain
import Refine.SeedEngineFirm.Proof.Safe
/-! # The vectors of a message are well formed -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes Vectors Message Gather
open Refine.SeedEngineFirm.Desk (sole)
variable {m c : ℕ} {ring : Batch.Ring} {v w : Vec} {P : Plan}

/-! ## Points of the Galois ring -/
theorem inside_iff (hm : Degree m) {n : ℕ} (p : 1 ≤ n) {y : Lam n} : (∃ f, y = along (zetaL m n) m f) ↔ y ∈ (embedL hm p).range :=
  ⟨fun ⟨f, e⟩ => ⟨_, (embedL_along hm p f).trans e.symm⟩, fun ⟨g, e⟩ => ⟨_, e.symm.trans (embedL_eq hm p g)⟩⟩
theorem combine_has {ι : Type} (ring : Batch.Ring) (c : ℕ) (I : Finset ι) (a y) (hr : ring ≠ .P ∧ ring ≠ .Six := by simp) :
    (combine ring c I a y).Has ring c := by
  cases ring <;> first | exact (hr.1 rfl).elim | exact (hr.2 rfl).elim | exact two_has _ (by simp) | exact ⟨rfl, (List.length_map _).trans List.length_range⟩
theorem getD_in {R : Type} [CommRing R] (S : Subring R) {l : List R} (h : ∀ y ∈ l, y ∈ S) (i : ℕ) : l.getD i 0 ∈ S := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (not_lt.1 c)]; exact S.zero_mem
theorem combine_points (hm : Degree m) {n : Usize} (p : 1 ≤ n.val) {ι : Type} {I : Finset ι} {a : ι → Weights} {y : ι → Vec}
    (ha : ∀ i ∈ I, (a i).l n.val ∈ (embedL hm p).range) (hy : ∀ i ∈ I, (y i).Points m n.val) : (combine (.Z n) c I a y).Points m n.val := by
  intro u hu
  simp only [combine, Vec.ls_two, List.mem_map] at hu
  obtain ⟨l, -, rfl⟩ := hu
  exact (inside_iff hm p).2 (sum_mem fun i hi => mul_mem (ha i hi) (getD_in _ (fun z hz => (inside_iff hm p).1 (hy i hi z hz)) l))
theorem zeros_in {t : keys.Terms} (hm : Degree (degreeOf t)) {n : ℕ} (p : 1 ≤ n) (σ but U j) :
    (zerosAt t σ but U (holderAt (degreeOf t) j)).l n ∈ (embedL hm p).range := by
  have d (a : ℕ) : digits (zetaL (degreeOf t) n) a ∈ (embedL hm p).range := ⟨_, embedL_digits hm p a⟩
  show (∏ s ∈ (Finset.Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ but), (pointZ (degreeOf t) n j - slotZ t n s)) *
    (∏ u ∈ members U, (pointZ (degreeOf t) n j - pointZ (degreeOf t) n u)) ∈ (embedL hm p).range
  refine mul_mem (prod_mem fun s _ => sub_mem (d _) ?_) (prod_mem fun u _ => sub_mem (d _) (d _))
  unfold slotZ
  split
  exacts [zero_mem _, d _]
theorem Pts.add (hm : Degree m) (hr : ∀ n, ring = .Z n → 1 ≤ n.val) (h : Pts m ring c v) (h' : Pts m ring c w) : Pts m ring c (v.add w) := by
  refine ⟨h.1.add h'.1, ?_⟩
  rintro n rfl y hy
  rw [h.1.1, h'.1.1, Vec.add, Vec.ls_two, map_readAt_self] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_zip hy
  have p := hr n rfl
  exact (inside_iff hm p).2 (add_mem ((inside_iff hm p).1 (h.2 n rfl a ha)) ((inside_iff hm p).1 (h'.2 n rfl b hb)))
theorem pts_of_points {d} (h : IsPoints m ring c d v) : Pts m ring c v := by
  by_cases z : ∃ n, ring = .Z n
  · obtain ⟨n, rfl⟩ := z
    obtain ⟨x, -, -, rfl⟩ := h
    refine ⟨two_has _ (pointsZ_length ..), fun k e y hy => ?_⟩
    cases e
    rw [Vec.ls_two] at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, rfl⟩
  · have : IsVec m m ring c d v ∧ v.There := by cases ring <;> first | exact h | exact (z ⟨_, rfl⟩).elim
    exact ⟨(this.1.has this.2 (.inr fun n e => z ⟨n, e⟩)).2, fun n e => (z ⟨n, e⟩).elim⟩
theorem cover_pts (h : Framed P) {l : Load} (hp : Pointed (deg P) l) (k setup r g a j) :
    Pts (deg P) l.ring l.count (coverOf P k setup r g l a j) := by
  refine ⟨combine_has _ _ _ _ _ (by rcases hp.ring with (e | e | e) | ⟨n, e, -⟩ <;> simp [e]), fun n e => ?_⟩
  have p : 1 ≤ n.val := by rcases hp.ring with (d | d | d) | ⟨k, d, p, -⟩ <;> rw [e] at d <;> cases d; exact p
  unfold coverOf
  rw [e]
  refine combine_points h.degree p (fun i _ => zeros_in h.degree p ..) fun i _ y hy => ?_
  simp only [coverRow, e, Vec.ls_two, List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact ⟨_, rfl⟩
theorem placed (h : FirmOk P) {p : ℕ} (hp : p < P.steps.val.length) : Placed (step P p).ring := by
  have := h.rings.1
  rcases (step_eq hp ▸ (h.places _ (List.getElem_mem hp)).1 : FirmRing _ (step P p).ring) with (c | c | c | c) | c | ⟨n, p, ⟨c, d⟩ | ⟨c, d⟩⟩
  exacts [.inr (.inl c), .inl (.inl c), .inl (.inr (.inl c)), .inl (.inr (.inr (.inl c))), .inl (.inr (.inr (.inr (.inl c)))),
    .inr (.inr ⟨n, c, p, by omega⟩), .inl (.inr (.inr (.inr (.inr ⟨n, c, p, by omega⟩))))]
theorem told_pad (hr : Placed ring) (key x a) : Wide.Told m ring c (padOf key x ring c a) := by
  rcases hr with hr | rfl | ⟨n, rfl, h1, h2⟩
  · refine told_of_has hr ?_
    rcases hr with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, -⟩
    · simp [padOf, residuesOf_eq, Vec.Has, Vec.qs]
    · simp [padOf, wholeK, Vec.Has, Vec.ks]
    · simp [padOf, wholeF, Vec.Has, Vec.fs]
    · exact ⟨rfl, by simp [padOf, Vec.ss, ← List.map_eq_flatMap]⟩
    · simp [padOf, pList, Vec.Has, Vec.ts]
    · exact two_has _ (by simp [wholeL])
  · exact told_bits _
  · exact told_numbers h1 h2 (by simp)
theorem whole_has (hr : Free ring) {d u} (h : IsVec m m (unitRing (classOf ring)) (wordCount m ring c) d u) (t : u.There) :
    (narrowed ring (wholeOf m ring c u)).Has ring c := by
  rcases hr with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, -⟩
  · exact (h.has t (.inr nofun)).2
  · simp [narrowed, wholeOf, Vec.Has, Vec.ks]
  · simp [narrowed, wholeOf, wholeF, Vec.Has, Vec.fs]
  · exact (h.has t (.inr nofun)).2
  · simp [narrowed, wholeOf, pList, Vec.Has, Vec.ts]
  · exact two_has _ (by simp [wholeOf, Vec.ls])

/-! ## One vector -/
/-- The bytes b are a well-formed vector l. -/
def Reads (P : Plan) (l : Load) (b : Bytes) : Prop := b.length = l.bytes ∧
  (if InPoints P l then takeBundle (deg P) l b else decode l.ring (step P (sole P l)).count.val b) ≠ none
section
variable {r : run.Run} {x : Member} (W : Words64) (B : Below) (h : FirmOk x.plan) (R : Acts r x) (hd : x.done < rounds x.plan)
  (need : Message.Needs x.toParty) (lt : x.mem.stars.length < 2 ^ 57) (owed : ∀ p ∈ places x.plan (x.done + 1), x.Owed p)
include W B h R hd need lt owed
theorem part_told {p : ℕ} (hp : p ∈ x.parted) (nb : Valued (step x.plan p)) :
    Wide.Told (deg x.plan) (step x.plan p).ring (step x.plan p).count.val (x.part p) := by
  obtain ⟨z, -, hz⟩ := spec_imp_exists (powers_spec W B h R)
  have C := R.core h
  obtain ⟨p1, c⟩ := List.mem_filter.1 hp
  obtain ⟨sd, pk, -⟩ := of_decide_eq_true c
  have lp := ((h.toFramed.mem_places (by omega) hd).1 p1).1
  obtain ⟨q, rfl⟩ := Safe.some_word _ lp
  obtain ⟨⟨o, r'⟩, -, -, g⟩ := spec_imp_exists (take_part W (r := { r with z }) (L := []) h
    (by simpa [cleared] using (⟨C.fixed, C.view, C.store, C.panels, C.me⟩ : Core { r with z } x.toParty)) hz hd need q
    (List.mem_filter.2 ⟨p1, decide_eq_true pk⟩) nofun sd nb (by simp; omega))
  rw [if_pos (((owed_iff h hd).1 owed).2 _ (mem_parted.1 hp))] at g
  obtain ⟨⟨u, -, hu⟩, -⟩ := g
  exact told_of_part (placed h lp) hu
omit W B lt in
theorem read_bare {l : Load} (hl : l ∈ loads x.plan (x.done + 1)) (hi : InPoints x.plan l) (sd : l.senders.testBit x.me) :
    ∀ e ∈ l.places x.plan, Readable { x.mem with stars := [] } (step x.plan e.1) := fun e he =>
  let Q := (places x.plan (x.done + 1)).filter fun p => (step x.plan p).packed.isSome
  have := readable (y := more x.toParty (starsOf x.toParty Q)) h hd (R.core h).me ((owed_iff h hd).1 owed).1
    ⟨x.mem.stars, Q, rfl, fun _ hq => ((h.toFramed.mem_places (by omega) hd).1 (List.mem_of_mem_filter hq)).1,
      fun _ hp c => List.mem_filter.2 ⟨hp, c⟩⟩ (fun p hp s => (need p hp s).2) hl hi sd e he
  ⟨this.1, this.2.1, fun _ _ => nofun⟩
omit W B h hd need lt owed in
theorem stands_bare : Stands x.plan { r.store with stars := .new _ } { x.mem with stars := [] } :=
  ⟨R.store.points, R.store.values, R.store.publics, R.store.handed, .nil, R.store.held⟩
omit R need lt owed in
theorem is_load {i : ℕ} (hi : i < (loads x.plan (x.done + 1)).length) : ∃ z, IsLoad z (loads x.plan (x.done + 1))[i]! := by
  have := h.kind.2.2.2.2.2
  have e := word_val (n := x.done + 1) (by omega)
  obtain ⟨a, -, F⟩ := spec_imp_exists ((B.loads W _ h.laid).2.2 _ (by omega) (by omega : (Build.word (x.done + 1)).val ≤ _)).1
  rw [e] at F
  rw [getElem!_pos (loads x.plan (x.done + 1)) i hi]
  exact ⟨_, (List.forall₂_iff_get.1 F).2 i (F.length_eq ▸ hi) hi⟩
variable {d : List store.Data} {ws : List Vec} (H : HoldWords x.plan (x.done + 1) d ws) {i : ℕ} (hi : i < (loads x.plan (x.done + 1)).length)
  {l : Load} (el : (loads x.plan (x.done + 1))[i]! = l) (sd : l.senders.testBit x.me)
include H hi el sd
omit lt in
theorem hidden_pts (kind : l.Packed ∨ l.Plain ∧ x.plan.run ∧ l.ring = .Bit) :
    Pts (deg x.plan) l.ring l.count (x.hidden ws (loads x.plan (x.done + 1)) i) := by
  have mem : l ∈ loads x.plan (x.done + 1) := el ▸ Desk.load_mem hi
  obtain ⟨z, hz⟩ := is_load W B h hd hi
  have word := fun {a} => word_at (a := a) H (by omega) hi hz
  rw [el] at hz word
  have hp := pointed h.carried (by omega) hd mem (kind.imp_right .inr)
  have one (n) (e : l.ring = .Z n) : 1 ≤ n.val := by rcases hp.ring with (d | d | d) | ⟨k, d, p, -⟩ <;> rw [e] at d <;> cases d; exact p
  obtain ⟨t, -, ht⟩ := spec_imp_exists (((B.vectors W _ h.carried (x.done + 1) (by omega) hd).1 z l mem hz (kind.imp_right .inr)).1 _ _ r.me
    (stands_bare R) (R.fixed.2.1 ▸ me_lt h.toFramed R.remains) (kind.imp_right (·.1)) (read_bare h R hd need owed mem (kind.imp_right .inr) sd))
  have T := pts_of_points ht
  rw [R.fixed.2.1] at T
  unfold Member.hidden
  simp only [el]
  cases ew : l.word with
  | none =>
    cases x.crew
    exacts [T, T.add h.toFramed.degree one (cover_pts h.toFramed hp ..)]
  | some a =>
    obtain ⟨_, v1, v2, v3⟩ := word ew
    rcases hp.ring with lane | ⟨n, e, p, -⟩
    · refine T.add h.toFramed.degree one ⟨.scale ?_ _, fun n e => by rcases lane with c | c | c <;> rw [e] at c <;> cases c⟩
      rcases lane with c | c | c <;> rw [c] at v1 ⊢ <;> exact (v1.has v2 (.inr nofun)).2
    · have k32 := narrow h (by omega) hd mem e
      obtain ⟨S, eS⟩ := kind.resolve_right fun c => by simp [e] at c
      rw [e] at v1 T ⊢
      obtain ⟨u, j, -, ev, ⟨-, j1, -⟩, lu, -⟩ := IsVec.z (n := 32#usize) v1 v2
      have : (termOf x.plan x.mem.points l x.me).add (ws[a]!.scale 1) =
          (termOf x.plan x.mem.points l x.me).add (.two n.val (pointsZ (deg x.plan) n.val (deg x.plan) l.count u.val)) := by
        rw [T.1.1, ev, ← map_pointsZ h.toFramed.degree p (show n.val ≤ j from k32.trans j1)]
        simp only [Vec.scale, Vec.add, show (1 : Weights).l j = 1 from rfl, one_mul, List.map_id', map_readAt_self]
      rw [Option.elim_some, if_neg (fun ⟨_, c⟩ => by rw [eS] at c; cases c), this]
      exact T.add h.toFramed.degree (fun _ c => by cases c; exact p) (pts_of_points (d := .Wide u) ⟨u, rfl, lu, rfl⟩)
theorem vector_reads : Reads x.plan l (x.vector ws (loads x.plan (x.done + 1)) i) := by
  have mem : l ∈ loads x.plan (x.done + 1) := el ▸ Desk.load_mem hi
  have hm := h.toFramed.degree
  have pts (hi : InPoints x.plan l) {v} (T : Pts (deg x.plan) l.ring l.count v) : Reads x.plan l (putPoints (deg x.plan) l.ring v) :=
    have := points_read hm (pointed h.carried (by omega) hd mem hi) T
    ⟨this.1, by rw [if_pos hi]; exact Option.isSome_iff_ne_none.1 this.2⟩
  have sum (n : ¬ InPoints x.plan l) {v} (T : Wide.Told (deg x.plan) l.ring (step x.plan (sole x.plan l)).count.val v) :
      Reads x.plan l (encode (deg x.plan) l.ring v) :=
    ⟨(Desk.summed_single h.carried (by omega) hd mem n).2.2 ▸ (T.has hm).encode_length T.ok, by rw [if_neg n, T.reads hm]; nofun⟩
  unfold Member.vector
  simp only [el, if_pos sd]
  cases ec : l.carry with
  | packed s => exact pts (.inl ⟨s, ec⟩) (hidden_pts W B h R hd need owed H hi el sd (.inl ⟨s, ec⟩))
  | bare p =>
    obtain ⟨S, er, ec', -⟩ := bare_is h.carried (by omega) hd mem ec
    have rd := read_bare h R hd need owed mem (.inr (.inl ⟨_, ec⟩)) sd _ (S.places ▸ List.mem_singleton_self _)
    have fs := (h.carried.bare p S.place.1 (by
      obtain ⟨-, -, w, e⟩ := S.place
      by_contra b
      have nl : ¬ IsList (step x.plan p) := fun d => by rw [e, (single_list d).1] at ec; cases ec
      cases run : x.plan.run
      · rw [e, (single_batch nl b run).1] at ec; cases ec
      · rw [e, (single_run nl b run).1] at ec; cases ec)).2
    obtain ⟨t, -, ht⟩ := spec_imp_exists (B.parts W _ _ _ h.carried (stands_bare R) _ S.place.1 fs (.inl (.inr (.inl (S.ring ▸ er)))) rd)
    rw [← S.ring, ← ec', er] at ht
    exact pts (.inr (.inl ⟨_, ec⟩)) (er ▸ pts_of_points ht)
  | list p =>
    obtain ⟨p1, w, ew⟩ := of_one mem (show p ∈ one l by simp [one, ec])
    obtain ⟨p2, lp, pk⟩ := mem_unpacked h (by omega) hd p1
    have li := (list_iff.1 (ew ▸ ec)).1
    have s : Sends (step x.plan p) x.me := by rw [Sends, ← single_fields.2, ← ew]; exact sd
    refine sum (Desk.list_summed ec) ?_
    rw [show sole x.plan l = p by rw [sole, Load.places, ec]; rfl, show l.ring = _ from ew ▸ single_fields.1]
    by_cases lock : IsLock (step x.plan p)
    · obtain ⟨j, k⟩ := lock.2
      simp only [Party.part, k]
      exact told_of_vec hm (R.store.hand lp) ((need p p2 s).1 lock)
    · exact part_told W B h R hd need lt owed (List.mem_filter.2 ⟨p2, decide_eq_true ⟨s, pk, by rwa [if_pos li]⟩⟩) fun j k c => lock ⟨c, j, k⟩
  | plain p =>
    dsimp only
    split <;> rename_i c
    · exact pts (.inr (.inr ⟨⟨p, ec⟩, c⟩)) (hidden_pts W B h R hd need owed H hi el sd (.inr ⟨⟨p, ec⟩, c⟩))
    obtain ⟨p1, er, es, nl, nb, w, ew⟩ := plain_not_list mem ec
    obtain ⟨p2, lp, pk⟩ := mem_unpacked h (by omega) hd p1
    refine sum (fun g => by
      rcases g with ⟨_, g⟩ | ⟨_, g⟩ | g
      exacts [(nomatch ec.symm.trans g), (nomatch ec.symm.trans g), c g.2]) ?_
    rw [show sole x.plan l = p by rw [sole, Load.places, ec]; rfl]
    have T : Wide.Told (deg x.plan) l.ring (step x.plan p).count.val (x.padded (loads x.plan (x.done + 1)) i p) := by
      have := part_told W B h R hd need lt owed (List.mem_filter.2 ⟨p2, decide_eq_true ⟨by rw [Sends, ← es]; exact sd, pk, by
        rw [if_neg nl, ← er]; exact ⟨nb, c⟩⟩⟩) fun j k _ => nl ⟨j, .inr k⟩
      unfold Member.padded
      rw [er]
      cases x.crew with
      | none => exact this
      | some k => exact List.foldlRecOn _ _ this fun v t l _ => told_move hm _ t (told_pad (placed h lp) ..)
    cases ek : l.word with
    | none => exact T
    | some a =>
      have run : x.plan.run = true := by
        by_contra g
        rw [(plain_batch h (by omega) hd (Bool.eq_false_iff.2 g) mem ec).2.1] at ek; cases ek
      obtain ⟨z, hz⟩ := is_load W B h hd hi
      obtain ⟨_, v1, v2, -⟩ := word_at H (by omega) hi hz (el ▸ ek)
      rw [el, show l.count = wordCount (deg x.plan) l.ring (step x.plan p).count.val by rw [er, ew]; exact (single_run nl nb run).2.2.1] at v1
      have free : Free l.ring := (er ▸ placed h lp : Placed l.ring).resolve_right fun g => g.elim (fun g => c ⟨run, g⟩) fun ⟨n, g, _⟩ => by
        simpa [pk] using (((h.online run).places _ lp).2 n (er ▸ g)).1
      exact T.add hm (told_of_has free ((whole_has free v1 v2).scale _))
end

end Refine.SeedEngineFirm.Honest.Pair
