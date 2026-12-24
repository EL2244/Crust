import Refine.SeedEngineFirm.Proof.Honest.Rows.Shorts
/-! # The rows of all rounds -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Prove (Rows Book Grid)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem bang bang_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {mg : ℕ → Bytes} {check : Option ℕ}
  {w w' v v' : Making} {s : List Fs} {d r i : ℕ}

/-- The rows of a vector, once the word or the message v is read. -/
def rowsBy (c : Scene) (l : Load) (v : Vec) : Rowing Unit :=
  let lin := v.add (c.linear l)
  match l.ring with
  | .Bit => modify fun w => { w with book.k := c.bitRows l lin.ks w.book.k }
  | .Residue => modify fun w => { w with book.f := rowsOn w.book.f (lin.qs.map inF) }
  | .Short => c.shortRows l lin.ss
  | .Z _ => modify fun w => { w with book.stars := w.book.stars ++ [c.star l (v.ls 17)] }
  | _ =>
    let p := ((l.places c.P).headD default).1
    if p ∈ c.whole then modify fun w => { w with rest := Function.update w.rest p v } else throw .Order
theorem vector_pair (C : Ctx aes k x G H vs d) (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hd : r ≤ d) (hi : i < (loads x.plan r).length) {l}
    (el : (loads x.plan r)[i]! = l) (sd : l.senders.testBit x.me) (tg : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (G.points u).There)
    (I : Inv x w v s) (e1 : Gets ((hold aes k x G vs mg check).vector r i) w () w') (e2 : Gets ((shade x H vs check).vector r i) v () v') :
    (∃ s, Inv x w' v' s) ∧ (w'.ends = w.ends ∧ v'.ends = v.ends) ∧ ∀ p, Rest x p (w.rest p) (v.rest p) ∨
      (IsWholeRing l.ring ∧ ∃ a ∈ l.places x.plan, a.1 = p) → Rest x p (w'.rest p) (v'.rest p) := by
  obtain ⟨a, w1, p1, p2⟩ := gets_bind e1
  obtain ⟨b, v1, q1, q2⟩ := gets_bind e2
  replace p2 : Gets (rowsBy (hold aes k x G vs mg check) l a) w1 () w' := el ▸ p2
  replace q2 : Gets (rowsBy (shade x H vs check) l b) v1 () v' := el ▸ q2
  have hl : l ∈ loads x.plan r := el ▸ bang_mem hi
  have hm := C.L.firm.toFramed.degree
  obtain ⟨P, I⟩ := I
  by_cases n : IsWholeRing l.ring
  · obtain ⟨rfl, rfl, p, sl, pl, R⟩ := C.whole_other h1 h2 hd hi el sd n p1 q1
    have fin {c : Scene} {u y y'} (e : Gets (rowsBy c l u) y () y') : y' = { y with rest := Function.update y.rest ((l.places c.P).headD default).1 u } := by
      unfold rowsBy at e
      generalize l.ring = q at *
      cases q <;> first | (simp [IsWholeRing] at n; done) | (dsimp only at e; split at e; exacts [gets_modify e, (gets_throw e).elim])
    rw [fin p2, fin q2]
    refine ⟨⟨s, P, I⟩, ⟨rfl, rfl⟩, fun q c => ?_⟩
    simp only [hold, shade, pl, List.headD_cons]
    by_cases z : q = p
    · subst z; simpa using R
    · rw [update_of_ne z, update_of_ne z]
      exact c.resolve_right fun ⟨_, a, ha, c⟩ => z (by rw [pl, List.mem_singleton] at ha; rw [← c, ha])
  suffices (∃ s, Inv x w' v' s) ∧ (w'.rest = w.rest ∧ w'.ends = w.ends) ∧ v'.rest = v.rest ∧ v'.ends = v.ends from
    ⟨this.1, ⟨this.2.1.2, this.2.2.2⟩, fun p c => by rw [this.2.1.1, this.2.2.1]; exact c.resolve_right fun c => n c.1⟩
  obtain ⟨pt, z⟩ := pointed_run C.L.firm C.L.run h1 h2 hl n
  obtain ⟨ca, ring, se, co, sl, wo, by'⟩ := l
  rcases pt.ring with (rfl | rfl | rfl) | ⟨u, rfl, -⟩
  · obtain ⟨rfl, rfl, T, f, g, a1, a2, h⟩ := C.lin h1 h2 hd hi el sd tg (onK hm) n nofun p1 q1
    rw [gets_modify p2, gets_modify q2]
    refine ⟨⟨s, ⟨P.short, bit_rows C.L.firm rfl T (fun a ha => (load_places C.L.firm C.L.run h1 h2 hl ha).2.1) P.k fun i hi => ?_, P.f, P.p, P.two, P.b', P.g,
      P.stars, P.grids⟩, I⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact (congrArg (· + _) (congrArg₂ _ ((a1.get i).trans (if_pos hi)) ((a2.get i).trans (if_pos hi)))).trans (h i)
  · obtain ⟨rfl, rfl, T, f, g, a1, a2, h⟩ := C.lin h1 h2 hd hi el sd tg (onQ hm) n nofun p1 q1
    rw [gets_modify p2, gets_modify q2, show Vec.qs _ = _ from a1.un, show Vec.qs _ = _ from a2.un]
    refine ⟨⟨s, ⟨P.short, P.k, residue_rows P.f fun i => ?_, P.p, P.two, P.b', P.g, P.stars, P.grids⟩, I⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    have := h i
    rwa [spread_congr (N := fun _ _ => 0) (fun a ha n _ => by
      simp [dotOf, Option.eq_none_iff_forall_not_mem.2 fun d hd => by simpa using ((T a ha).1.dot d hd).1]), show spread _ _ _ _ _ (fun _ _ => (0 : Fq)) i = 0 by
      simp [spread, inRange], add_zero] at this
  · obtain ⟨rfl, rfl, T, f, g, a1, a2, h⟩ := C.lin h1 h2 hd hi el sd tg (onS hm) n nofun p1 q1
    unfold rowsBy at p2 q2
    dsimp only at p2 q2
    rw [show Vec.ss _ = _ from a1.un] at p2
    rw [show Vec.ss _ = _ from a2.un] at q2
    exact short_rows C h1 h2 hl sd rfl T h ⟨P, I⟩ p2 q2
  · obtain rfl : u = 17#usize := UScalar.eq_of_val_eq (z u rfl).1
    obtain ⟨rfl, rfl, t, V, a1, a2⟩ := C.flat_other h1 h2 hd hi el sd (onZ hm 17#usize (by decide) (by decide)) n p1 q1
    rw [gets_modify p2, gets_modify q2]
    refine ⟨⟨s, P.star (star_rows C.L.firm C.L.run h1 h2 hl rfl (C.thrice h1 h2 hi el tg n t) (a1.has.2.trans a2.has.2.symm) fun i hi => ?_), I⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact (congrArg (· + _) (congrArg₂ _ ((a1.get i).trans (if_pos hi)) ((a2.get i).trans (if_pos hi)))).trans
      ((fun _ _ => by ring : ∀ a b : Lam 17, a + -(b + a) + b = 0) _ _)
/-- What waits for the tally of check c: both parts add up to the weighted word less the own element. -/
def Owes (x : Member) (c : ℕ) (a b : List Vec) : Prop := ∀ i < (ringsOf x.plan c).length, let t := testAt x.plan c i
  Slots.BlindsThere x.plan t x.mem ∧ ∃ σ y, Trk x.plan x.mem x.views c i t.blocks.val.length σ ∧
    a[i]! = weighedWord x.plan.terms t.ring 1 (preparers x.plan) x.me y ∧
    b[i]! = (σ.total x.plan t x.mem x.me .none (wholeOf (deg x.plan) t.ring 1 y)).neg
theorem ends_pair (C : Ctx aes k x G H vs d) (h1 : 1 ≤ r) (hd : r ≤ d) (hc : ∀ c ∈ check, c < (tallies x.plan).length)
    (e1 : Gets ((hold aes k x G vs mg check).ends r) w () w') (e2 : Gets ((shade x H vs check).ends r) v () v') :
    (w'.book = w.book ∧ w'.inner = w.inner ∧ w'.rest = w.rest) ∧ (v'.book = v.book ∧ v'.inner = v.inner ∧ v'.rest = v.rest) ∧ ∀ c ∈ check,
      Owes x c w.ends v.ends ∨ r = (tallies x.plan)[c]!.commit.val → Owes x c w'.ends v'.ends := by
  unfold Scene.ends at e1 e2
  split at e2 <;> rename_i q
  swap
  · rw [if_neg (by exact q)] at e1
    obtain ⟨-, rfl⟩ := gets_pure e1
    obtain ⟨-, rfl⟩ := gets_pure e2
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun c m z => z.resolve_right fun z => q (by obtain rfl : check = some c := m; exact ⟨rfl, z⟩)⟩
  rw [if_pos (by exact q)] at e1
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 q.1
  obtain rfl : r = (tallies x.plan)[c]!.commit.val := q.2
  have lt := hc c rfl
  have T := (Safe.tally_ok C.L.firm lt).rounds.2
  have ci : commitIn x.plan (tallies x.plan)[c]!.commit.val = some c := by
    cases e : commitIn x.plan (tallies x.plan)[c]!.commit.val with
    | none => exact absurd rfl (Safe.commit_none e lt)
    | some c' => rw [Safe.commit_once C.L.firm (Safe.commit_some e).1 lt (Safe.commit_some e).2]
  clear q
  generalize (tallies x.plan)[c]!.commit.val = r at *
  obtain ⟨a, w1, p1, p2⟩ := gets_bind e1
  obtain ⟨rfl, rfl⟩ := gets_pure p1
  obtain ⟨y, v1, q1, q2⟩ := gets_bind e2
  obtain ⟨b, v2, q3, q4⟩ := gets_bind q2
  obtain ⟨z, q5, rfl⟩ := gets_map q3
  obtain ⟨q6, rfl⟩ := gets_except q5
  rw [gets_modify p2, gets_modify q4]
  unfold Scene.bytesIn at q1
  split at q1
  swap
  · exact (gets_throw q1).elim
  rename_i len
  obtain ⟨rfl, rfl⟩ := gets_pure q1
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro _ ⟨⟩ -
  have rv : revealIn x.plan (r + 1) = some c := by simpa [revealIn] using ci
  have hr : r + 1 < x.sent.length := by
    by_contra n
    simp only [shade, List.getD_eq_default _ _ (not_lt.1 n), sentFirm, tails, rv, List.length_nil] at len
    omega
  obtain ⟨hd', rest, cut, -, E⟩ := C.message (by omega) T hr
  obtain ⟨u, salt, rfl, e2, e3, h⟩ := E c rv
  have ring {i} (hi : i < (ringsOf x.plan c).length) : (ringsOf x.plan c)[i] = (testAt x.plan c i).ring := by
    rw [testAt, bang (by simpa [ringsOf] using hi)]; exact List.getElem_map _
  have each : Pair.Each (ringsOf x.plan c) u := List.forall₂_iff_get.2 ⟨e3.symm, fun i a b => by
    obtain ⟨-, σ, t, q⟩ := h i a
    have o := told_test C.L.firm t.1
    simp only [List.get_eq_getElem, ring a, ← bang b, q]
    exact ⟨o.free, (aft_has o t.2.2.2.2.2 _).2.2 _ _⟩⟩
  simp only [shade] at q6
  rw [cut _ le_rfl, List.drop_length, List.flatMap_nil, List.nil_append, List.take_of_length_le (by
    have := congrArg List.length (cut _ le_rfl); rw [List.length_drop] at this; rw [this]; simp)] at q6
  obtain rfl := Option.some.inj (q6.symm.trans (Pair.entry_opens each e2))
  intro i hi
  obtain ⟨B, σ, t, q⟩ := h i hi
  have cm : committed x.plan r = ringsOf x.plan c := by simp [committed, ci]
  have la : (worded x.plan r).length + i < (asks x.plan r).length := by simpa [asks, cm] using hi
  refine ⟨B, σ, wordOf aes k (wordLabel x.views[0]! r x.views[r - 1]!) (preparers x.plan) (asks x.plan r) ((worded x.plan r).length + i) x.me, t, ?_, ?_⟩
  · show (List.mapIdx _ (ringsOf x.plan c))[i]! = _
    rw [bang (by simpa using hi), List.getElem_mapIdx, ring hi]
    simp only [hold, C.view (Nat.zero_le d), C.view (show r - 1 ≤ d by omega)]
  · rw [bang (by simpa [e3] using hi), List.getElem_map, ← bang, q]
    simp [wordsAt, la, cm, hi, ring hi]
theorem load_single {P : Plan} {p} (hp : p ∈ places P r) (h : (step P p).packed = none) : ∃ n < (loads P r).length, ∃ y, (loads P r)[n]! = single P p y := by
  suffices ∀ (L : List ℕ) (out : List Load), (∃ y, single P p y ∈ out) ∨ p ∈ L →
      ∃ y, single P p y ∈ L.foldl (fun out p => out ++ [single P p (out.filter (·.word.isSome)).length]) out by
    obtain ⟨y, m⟩ : ∃ y, single P p y ∈ loads P r := by
      refine this _ (bundles P r) (.inr (List.mem_filter.2 ⟨hp, ?_⟩))
      simp [h]
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem m
    exact ⟨n, hn, y, (bang hn).trans e⟩
  intro L
  induction L with
  | nil => exact fun _ h => h.resolve_right nofun
  | cons q L ih =>
    refine fun out h => ih _ ?_
    rcases h with ⟨y, m⟩ | h
    · exact .inl ⟨y, List.mem_append_left _ m⟩
    · exact (List.mem_cons.1 h).imp_left fun e => ⟨_, List.mem_append_right _ (by rw [e]; exact List.mem_singleton_self _)⟩
/-- All rounds up to the last one. -/
theorem rounds_pair (C : Ctx aes k x G H vs d) {lines last} (hl : last ≤ d ∧ last ≤ rounds x.plan) (hc : ∀ c ∈ check, c < (tallies x.plan).length ∧
    (tallies x.plan)[c]!.commit.val ≤ last) (tg : ∀ u ∈ (shade x H vs check).wanted lines last, (G.points u).There) (I : Inv x w v s)
    (e1 : Gets ((List.range' 1 last).forM fun r => do ((hold aes k x G vs mg check).taken lines r).forM ((hold aes k x G vs mg check).vector r); (hold aes k x G vs mg check).ends r) w () w')
    (e2 : Gets ((List.range' 1 last).forM fun r => do ((shade x H vs check).taken lines r).forM ((shade x H vs check).vector r); (shade x H vs check).ends r) v () v') :
    (∃ s, Inv x w' v' s) ∧ ∀ c ∈ check, Owes x c w'.ends v'.ends ∧ ∀ p ∈ (shade x H vs check).whole, Rest x p (w'.rest p) (v'.rest p) := by
  let Q (b : Option ℕ) (w v : Making) : Prop := b.elim (∀ c ∈ check, Owes x c w.ends v.ends) fun p => Rest x p (w.rest p) (v.rest p)
  let T (r i : ℕ) (b : Option ℕ) : Prop := ∃ p ∈ b, IsWholeRing (loads x.plan r)[i]!.ring ∧ ∃ a ∈ (loads x.plan r)[i]!.places x.plan, a.1 = p
  obtain ⟨i, q⟩ := pair_loop (I := fun w v => ∃ s, Inv x w v s) (Q := Q) (T := fun r b => (∃ i ∈ (shade x H vs check).taken lines r, T r i b) ∨
    b = none ∧ ∀ c ∈ check, r = (tallies x.plan)[c]!.commit.val) _ (fun r hr w v w' v' I e1 e2 => by
      have hr := List.mem_range'_1.1 hr
      obtain ⟨_, w1, p1, p2⟩ := gets_bind e1
      obtain ⟨_, v1, q1, q2⟩ := gets_bind e2
      obtain ⟨⟨s, i⟩, q⟩ := pair_loop (I := fun w v => ∃ s, Inv x w v s) (Q := Q) (T := T r) _ (fun i hi w v w' v' ⟨s, I⟩ e1 e2 => by
        obtain ⟨a, b⟩ := List.mem_filter.1 hi
        obtain ⟨i1, ⟨i2, i3⟩, i4⟩ := vector_pair C hr.1 (by omega) (by omega) (List.mem_range.1 a) rfl (of_decide_eq_true b).1 (fun u hu y hy => tg y
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 hr, List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨u, hu, hy⟩⟩⟩))) I e1 e2
        refine ⟨i1, fun b c => ?_⟩
        cases b with
        | none => simp only [Q, Option.elim, i2, i3]; exact c.resolve_right (by simp [T])
        | some p => exact i4 p (c.imp_right (by simp [T]))) I p1 q1
      obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, e⟩ := ends_pair C hr.1 (by omega) (fun c m => (hc c m).1) p2 q2
      refine ⟨⟨s, by rwa [Inv, a1, a2, b1, b2]⟩, fun b c => ?_⟩
      cases b with
      | none => exact fun u hu => e u hu (c.elim (fun c => .inl (q none (.inl c) u hu)) fun c => c.elim (by simp [T]) fun c => .inr (c.2 u hu))
      | some p => simp only [Q, Option.elim, a3, b3]; exact q (some p) (c.imp_right fun c => c.resolve_right (by simp))) ⟨s, I⟩ e1 e2
  refine ⟨i, ?_⟩
  rintro c rfl
  obtain ⟨lt, le⟩ := hc c rfl
  have one := (Safe.tally_ok C.L.firm lt).rounds.1
  refine ⟨q none (.inr ⟨_, List.mem_range'_1.2 ⟨one, by omega⟩, .inr ⟨rfl, by rintro _ ⟨⟩; rfl⟩⟩) c rfl, fun p hp => q (some p) (.inr ?_)⟩
  obtain ⟨t, ht, m⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show t ∈ (tallies x.plan)[c]!.tests.val from ht)
  have R : IsRing x.plan (c, j) := ⟨lt, by rwa [ringsOf, List.length_map]⟩
  obtain ⟨a1, -, a2, a3, a4, -, -, -, a5⟩ := whole_place C.L.firm C.L.run R (p := p) (by rwa [testAt, bang hj])
  have rd := Safe.round_in (C.L.firm.steps p a1)
  have pl := (C.L.firm.mem_places rd.1 rd.2).2 ⟨a1, rfl⟩
  obtain ⟨n, hn, y, e⟩ := load_single pl a4
  have b1 : (p, (step x.plan p).slot.val, 0) ∈ (loads x.plan (step x.plan p).round.val)[n]!.places x.plan := by
    rw [e, Load.places, single]; dsimp only; split_ifs <;> exact List.mem_singleton_self _
  refine ⟨_, List.mem_range'_1.2 ⟨rd.1, by dsimp only at a5; omega⟩, .inl ⟨n, List.mem_filter.2 ⟨List.mem_range.2 hn, decide_eq_true ⟨?_, _, b1, .inl hp⟩⟩,
    p, rfl, ?_, _, b1, rfl⟩⟩
  · show Nat.testBit (loads x.plan _)[n]!.senders x.me
    rw [e, Message.single_fields.2, a2]; exact C.L.me.2.2
  · rw [e, Message.single_fields.1, a3]; exact (told_test C.L.firm R).whole

end Refine.SeedEngineFirm.Honest.Rows
