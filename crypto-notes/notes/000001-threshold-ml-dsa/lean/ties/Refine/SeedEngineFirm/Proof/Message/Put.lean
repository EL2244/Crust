import Refine.SeedEngineFirm.Proof.Message.Hide
import Refine.SeedEngine.Proof.Run.Write
/-! # The bytes of the vectors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors Gather
variable {r : run.Run} {y : Party} {x : Member} {a : Slice program.firm.Load}

theorem put_own_spec (W : Words64) (h : FirmOk y.plan) {L : List ℕ} (R : Core r (cleared y L)) (hz : Powers y.plan r.z.val)
    (hd : y.done < rounds y.plan) (need : Needs y) (p : Usize) (hp : p.val ∈ unpacked y.plan (y.done + 1)) (new : p.val ∉ L)
    (sd : Sends (step y.plan p.val) y.me) (lt : y.mem.stars.length + L.length < 2 ^ 60) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59) :
    let s := step y.plan p.val; let b := encode (deg y.plan) s.ring (y.part p.val)
    run.firm.Run.put_own r p s.ring out ⦃ o r' u => Frame r r' ∧ if ¬ IsLock s → Own y.mem s (y.mem.handed p.val) then
      o = .Ok () ∧ bytes u.val = bytes out.val ++ b ∧ b.length = size s ∧ Core r' (cleared y (L ++ if IsLock s then [] else [p.val]))
      else o = .Err .Order ∧ Lost r' y ⦄ := by
  intro s b
  obtain ⟨p1, p2, -⟩ := mem_unpacked h (by omega) hd hp
  have z := h.toFramed.sized p2
  have hc := z.count
  have part (nl : ¬ IsLock s) : (do
      let (o, r1) ← run.Run.part r p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch o
      match cf with
      | .Continue v => do
        let t ← cell r1.plan.steps p
        let u ← run.put out v s.ring t.count
        ok (core.result.Result.Ok (), r1, u)
      | .Break e => do
        let o' ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) e
        ok (o', r1, out)) ⦃ o r' u => Frame r r' ∧ if ¬ IsLock s → Own y.mem s (y.mem.handed p.val) then
          o = .Ok () ∧ bytes u.val = bytes out.val ++ b ∧ b.length = size s ∧ Core r' (cleared y (L ++ if IsLock s then [] else [p.val]))
          else o = .Err .Order ∧ Lost r' y ⦄ := by
    refine spec_bind (take_part W h R hz hd need p hp new sd (fun j k c => nl ⟨c, j, k⟩) lt) ?_
    rintro ⟨o, r1⟩ ⟨f, g⟩
    by_cases c : Own y.mem s (y.mem.handed p.val)
    · rw [if_pos c] at g
      obtain ⟨⟨v, rfl, hv⟩, C⟩ := g
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, show r1.plan = y.plan from C.fixed.1]
      refine spec_bind (step_at p p2) ?_
      rintro _ rfl
      refine spec_bind ((putsParts_holds W _ _ v _ hc hv).2 (deg y.plan) out h.toFramed.degree z.pos ho) fun u hu => (spec_ok _).2 ⟨f, ?_⟩
      rw [if_pos fun _ => c, if_neg nl]
      exact ⟨rfl, hu, by rw [size_eq (no_cut h p2)]; exact (Write.has_of_part hv).encode_length z.ring, C⟩
    · rw [if_neg c] at g
      obtain ⟨rfl, C⟩ := g
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
      exact (spec_ok _).2 ⟨f, by rw [if_neg fun d => c (d nl)]; exact ⟨rfl, C⟩⟩
  unfold run.firm.Run.put_own
  have sa : cell r.plan.steps p ⦃ t => t = s ⦄ := by rw [show r.plan = y.plan from R.fixed.1]; exact step_at p p2
  refine spec_bind sa ?_
  rintro _ rfl
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ ∃ j, s.kind = .Note j) (by cases s.kind <;> simp) fun note hn => ?_
  refine ite_spec (fun c => ?_) fun c => part fun d => c (hn.2 d.2)
  rw [ringEq_eq, bind_tc_ok]
  refine ite_spec (fun d => ?_) fun d => part fun g => d (decide_eq_true g.1)
  have lock : IsLock s := ⟨of_decide_eq_true d, hn.1 c⟩
  have l : p.val < r.store.handed.val.length := R.store.handed.1 ▸ p2
  have hv := R.store.handed.2 _ l
  rw [show (cleared y L).mem.handed p.val = y.mem.handed p.val from if_neg new, show (step (cleared y L).plan p.val).ring = .Bit from lock.1] at hv
  obtain ⟨w, ew, ev, pl⟩ := hv.bit ((need _ p1 sd).1 lock)
  obtain ⟨j, k⟩ := lock.2
  have eb : b = le ((s.count.val + 7) / 8) (wide w.val) := by
    refine Eq.trans ?_ (pl.encode h.toFramed.degree le_rfl (by have := h.toFramed.deg_bounds; change 1 ≤ deg y.plan; omega))
    simp only [b, Party.part, show (step y.plan p.val).kind = _ from k, lock.1, ← ev]
  have lw := pl.words
  rw [cap_eq] at hc
  step as ⟨d1, hd1⟩
  step as ⟨t, ht⟩
  replace ht : t.val = w.val := by rw [ht, hd1, ew]; rfl
  refine spec_bind sa ?_
  rintro _ rfl
  refine spec_bind (put_bits_spec W out t s.count (by omega) (by rw [ht, lw]; change _ ≤ 64 * (1 * ((s.count.val + 63) / 64)); omega)
    (by change (step y.plan p.val).count.val < _; omega)) fun u hu => (spec_ok _).2 ⟨.refl _, ?_⟩
  rw [if_pos fun g => (g lock).elim, if_pos lock, List.append_nil, eb, ← ht]
  exact ⟨rfl, hu, by rw [le_length, size_eq (no_cut h p2), lock.1]; rfl, R⟩

theorem put_list_spec (W : Words64) (h : FirmOk y.plan) {L : List ℕ} (R : Core r (cleared y L)) (hz : Powers y.plan r.z.val)
    (hd : y.done < rounds y.plan) (need : Needs y) (p : Usize) (hp : p.val ∈ unpacked y.plan (y.done + 1)) (new : p.val ∉ L)
    (sd : Sends (step y.plan p.val) y.me) (lt : y.mem.stars.length + L.length < 2 ^ 60) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59)
    (hl : y.lists.length < 2 ^ 59) : let s := step y.plan p.val; let b := encode (deg y.plan) s.ring (y.part p.val)
    run.firm.Run.put_list r p s.ring out ⦃ o r' u => Frame r r' ∧ if ¬ IsLock s → Own y.mem s (y.mem.handed p.val) then
      o = .Ok () ∧ bytes u.val = bytes out.val ++ b ∧ b.length = size s ∧
        Core r' (cleared { y with lists := y.lists ++ b } (L ++ if IsLock s then [] else [p.val]))
      else o = .Err .Order ∧ Lost r' y ⦄ := by
  intro s b
  have um := umax W
  have z := h.toFramed.sized (mem_unpacked h (by omega) hd hp).2.1
  have := z.size_le
  have := z.count
  rw [cap_eq] at this
  unfold run.firm.Run.put_list
  refine spec_bind (put_own_spec W h R hz hd need p hp new sd lt out ho) ?_
  rintro ⟨o, r1, u⟩ ⟨f, g⟩
  by_cases c : ¬ IsLock s → Own y.mem s (y.mem.handed p.val)
  · rw [if_pos c] at g
    obtain ⟨rfl, e, len, C⟩ := g
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with Write.tail_spec out u e as ⟨t, ht⟩
    step
    step with Write.tail_spec out u e as ⟨t', ht'⟩
    have l1 : t'.val.length = size (step y.plan p.val) := by rw [← len, ← ht', bytes_length]
    have l2 : r1.lists.val.length = y.lists.length := by rw [← show bytes r1.lists.val = y.lists from C.view.2.2, bytes_length]
    step as ⟨v, hv⟩
    rw [if_pos c]
    exact ⟨f.trans rfl, e, len, C.fixed, ⟨C.view.1, C.view.2.1, by rw [hv, bytes_append, ht', show bytes r1.lists.val = y.lists from C.view.2.2]; rfl⟩,
      C.store, C.panels, C.me⟩
  · rw [if_neg c] at g
    obtain ⟨rfl, C⟩ := g
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
    exact (spec_ok _).2 ⟨f, by rw [if_neg c]; exact ⟨rfl, C⟩⟩

/-- The place of a list that the party sends as a part. -/
def owes (y : Party) (l : Load) : List ℕ := if (∃ p, l.carry = .list p ∧ ¬ IsLock (step y.plan p)) ∧ l.senders.testBit y.me then one l else []
theorem owes_sub (l : Load) : owes y l ⊆ one l := by unfold owes; split <;> simp
theorem owes_le (l : Load) : (owes y l).length ≤ 1 := by unfold owes; split; exacts [one_le l, by simp]
theorem Starred.cleared (K : Starred y) {L : List ℕ} (hL : ∀ p ∈ L, p < y.plan.steps.val.length) (b : Bytes) :
    Starred (cleared { y with lists := b } L) := by
  obtain ⟨S, Q, e, lt, mem⟩ := K
  exact ⟨S, Q ++ L, by simp [Gather.cleared, e, starsOf, List.flatMap_map], fun q hq => (List.mem_append.1 hq).elim (lt q) (hL q),
    fun p hp c => List.mem_append_left _ (mem p hp c)⟩

theorem put_load_spec (W : Words64) (B : Below) (h : FirmOk x.plan) {L : List ℕ} {b : Bytes} (R : Core r (cleared { x.toParty with lists := b } L))
    (hz : Powers x.plan r.z.val) {s} (e : r.firm = some s) (ec : s.crew = x.crew) (hc : ∀ c ∈ x.crew, Manned x.plan.terms c ∧ x.plan.run = false)
    (n : Usize) (hn : n.val = x.done + 1) (hd : x.done < rounds x.plan) (need : Needs x.toParty) (M : Masked x.toParty) (K : Starred x.toParty)
    {i : ℕ} (hi : i < (loads x.plan (x.done + 1)).length) {z l} (el : (loads x.plan (x.done + 1))[i]! = l) (hl : IsLoad z l)
    (new : ∀ p, l.carry = .list p → p ∉ L) (hL : ∀ p ∈ L, p < x.plan.steps.val.length) (lt : x.mem.stars.length + L.length < 2 ^ 60)
    (part : Option terms.Part) (hp : if Owns x.toParty l then ∃ u, part = some u ∧ IsPart l.ring (countAt x.plan (x.done + 1) i) u
      (x.padded (loads x.plan (x.done + 1)) i ((one l).headD 0)) else part = none)
    (words : Slice store.Data) {ws} (H : HoldWords x.plan (x.done + 1) words.val ws) (cover : Slice U64) {o}
    (C : Covered x.toParty x.crew (loads x.plan (x.done + 1)) o) (hcover : cover.val = wideOf o[i]!) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 59) (hb : b.length < 2 ^ 59) : let v := x.vector ws (loads x.plan (x.done + 1)) i
    run.firm.Run.put_load r (n, z) part (words, cover) out ⦃ o r' _ u => Frame r r' ∧
      if ∀ p ∈ owes x.toParty l, Own x.mem (step x.plan p) (x.mem.handed p) then o = .Ok () ∧ bytes u.val = bytes out.val ++ v ∧
        v.length = (if l.senders.testBit x.me then l.bytes else 0) ∧
        Core r' (cleared { x.toParty with lists := b ++ if ∃ p, l.carry = .list p then v else [] } (L ++ owes x.toParty l))
      else o = .Err .Order ∧ Lost r' x.toParty ⦄ := by
  intro v
  have mem : l ∈ loads x.plan (x.done + 1) := by rw [← el, getElem!_pos _ i hi]; exact List.getElem_mem hi
  obtain ⟨f1, f2, f3, -, f5, -⟩ := fields hl
  have ep : r.plan = x.plan := R.fixed.1
  have quiet {r' : run.Run} {q : Option terms.Part} {u : alloc.vec.Vec U8} (nl : (∀ p, l.carry ≠ .list p) ∨ ¬ l.senders.testBit x.me) (f : Frame r r')
      (R' : Core r' (cleared { x.toParty with lists := b } L)) (e1 : bytes u.val = bytes out.val ++ v)
      (e2 : v.length = if l.senders.testBit x.me then l.bytes else 0) : ok (core.result.Result.Ok (), r', q, u) ⦃ o r' _ u => Frame r r' ∧
        if ∀ p ∈ owes x.toParty l, Own x.mem (step x.plan p) (x.mem.handed p) then o = .Ok () ∧ bytes u.val = bytes out.val ++ v ∧
          v.length = (if l.senders.testBit x.me then l.bytes else 0) ∧
          Core r' (cleared { x.toParty with lists := b ++ if ∃ p, l.carry = .list p then v else [] } (L ++ owes x.toParty l))
        else o = .Err Abort.Order ∧ Lost r' x.toParty ⦄ := by
    have e3 : owes x.toParty l = [] := if_neg fun ⟨⟨p, c, _⟩, d⟩ => nl.elim (· p c) (· d)
    have e4 : (if ∃ p, l.carry = .list p then v else []) = [] := ite_eq_right_iff.2 fun ⟨p, c⟩ =>
      nl.elim (fun g => (g p c).elim) fun g => List.eq_nil_of_length_eq_zero (e2.trans (if_neg g))
    refine (spec_ok _).2 ⟨f, ?_⟩
    rw [e3, if_pos nofun, e4, List.append_nil, List.append_nil]
    exact ⟨rfl, e1, e2, R'⟩
  unfold run.firm.Run.put_load
  refine sends_spec _ _ (Core.me_lt32 (x := cleared { x.toParty with lists := b } L) h.toFramed R) fun t _ ht => ?_
  rw [f3, show r.me.val = x.me from R.fixed.2.1] at ht
  refine ite_spec (fun c => ?_) fun c => ?_
  · have ev : v = [] := by simp only [v, Member.vector, el]; exact if_neg (ht.1 c)
    exact quiet (.inr (ht.1 c)) (.refl _) R (by rw [ev, List.append_nil]) (by rw [ev, if_neg (ht.1 c)]; rfl)
  have sd : l.senders.testBit x.me := not_not.1 fun g => c (ht.2 g)
  have read := fun hi => readable (y := cleared { x.toParty with lists := b } L) h hd R.me M (K.cleared hL b) (fun p hp s => (need p hp s).2) mem hi sd
  have term (q : Option terms.Part) (kind : l.Packed ∨ l.Plain ∧ x.plan.run ∧ l.ring = .Bit) := spec_bind (put_term_spec W B
    (x := x.on (cleared { x.toParty with lists := b } L)) h R e ec hc n hn hd hi el hl kind (read (kind.imp_right .inr)) words H cover C hcover out ho)
      fun u hu => have ev : v = putPoints (deg x.plan) l.ring (x.hidden ws (loads x.plan (x.done + 1)) i) := (by
        simp only [v, Member.vector, el, if_pos sd]
        rcases kind with ⟨S, c⟩ | ⟨⟨p, c⟩, d⟩ <;> rw [c]
        exact if_pos d)
      quiet (q := q) (.inl fun p c => by rcases kind with ⟨S, d⟩ | ⟨⟨_, d⟩, -⟩ <;> rw [d] at c <;> cases c) (.refl _) R (ev ▸ hu.1)
        (by rw [ev, if_pos sd]; exact hu.2)
  cases ez : z.carry <;> rw [ez] at f1
  · rw [if_neg fun ⟨⟨p, c⟩, _⟩ => by rw [c] at f1; cases f1] at hp
    subst hp
    exact term _ (.inl ⟨_, f1.symm⟩)
  · rename_i p
    by_cases own : Owns x.toParty l
    swap
    · rw [if_neg own] at hp
      subst hp
      exact term _ (.inr ⟨⟨_, f1.symm⟩, not_not.1 fun g => own ⟨⟨_, f1.symm⟩, sd, g⟩⟩)
    rw [if_pos own] at hp
    obtain ⟨u, rfl, hu⟩ := hp
    obtain ⟨p1, p2, p3, p4, p5, w, ew⟩ := plain_not_list mem f1.symm
    have lp := (mem_unpacked h (by omega) hd p1).2.1
    have z' := h.toFramed.sized lp
    have eo : one l = [p.val] := by rw [one, ← f1]; rfl
    rw [countAt, el, eo, List.headD_cons] at hu
    have eb : l.bytes = size (step x.plan p.val) := by
      cases run : x.plan.run
      · rw [ew]; exact (single_batch p4 p5 run).2.2.1
      · rw [ew, (single_run p4 p5 run).2.2.2, if_neg fun g => own.2.2 ⟨run, p2.trans g⟩]
    dsimp only
    refine spec_bind (Pₘ := fun (g : run.Run × terms.Part) => Frame r g.1 ∧ Core g.1 (cleared { x.toParty with lists := b } L) ∧
      ∃ v', IsPart l.ring (step x.plan p.val).count.val g.2 v' ∧ v = encode (deg x.plan) l.ring v') ?_ ?_
    · simp only [v, Member.vector, el, if_pos sd, ← f1, carryOf, if_neg own.2.2, ← f5]
      cases ek : z.word with
      | none => exact (spec_ok _).2 ⟨.refl _, R, _, hu, rfl⟩
      | some k =>
        have ek' : l.word = some k.val := by rw [← f5, ek]; rfl
        have run : x.plan.run = true := by
          by_contra g
          rw [(plain_batch h (by omega) hd (Bool.eq_false_iff.2 g) mem f1.symm).2.1] at ek'; cases ek'
        obtain ⟨lk, v1, v2, v3⟩ := word_at H (by omega) hi (el ▸ hl) (el ▸ ek')
        rw [el, show l.count = wordCount (deg x.plan) l.ring (step x.plan p.val).count.val by rw [p2, ew]; exact (single_run p4 p5 run).2.2.1] at v1
        have nz (j : Usize) : l.ring ≠ .Z j := fun g => by
          simpa [(mem_unpacked h (by omega) hd p1).2.2] using (((h.online run).places _ lp).2 j (p2 ▸ g)).1
        step as ⟨d, hd1⟩
        subst hd1
        refine spec_bind (copy_spec ?_) ?_
        · rcases p2 ▸ padded h lp with (g | g | g | g) | (g | g) | ⟨j, g | g, -⟩ <;> rw [g] at v1
          exacts [.inl ⟨_, (v1.bit v2).choose_spec.1⟩, .inr (.inl ⟨_, (v1.residue v2).choose_spec.1⟩), .inl ⟨_, (v1.bit v2).choose_spec.1⟩,
            .inr (.inl ⟨_, (v1.residue v2).choose_spec.1⟩), .inr (.inl ⟨_, (v1.ten v2).choose_spec.1⟩), .inr (.inl ⟨_, (v1.ten v2).choose_spec.1⟩),
            (nz _ g).elim, .inr (.inr ⟨_, (v1.z v2).choose_spec.choose_spec.1⟩)]
        rintro _ rfl
        refine spec_mono (add_words_spec W B (y := cleared { x.toParty with lists := b } L) h R hz hl lp f1.symm p2 p3
          (fun g => own.2.2 ⟨run, g⟩) nz v1 v2 v3 hu) ?_
        rintro ⟨r1, u1⟩ ⟨g1, g2, g3⟩
        exact ⟨g1, g2, _, g3, rfl⟩
    rintro ⟨r1, u1⟩ ⟨g1, g2, v', g3, ev⟩
    simp only [Std.uncurry_apply_pair, show r1.plan = x.plan from g2.fixed.1, f2]
    refine spec_bind (step_at p lp) ?_
    rintro _ rfl
    refine spec_bind ((putsParts_holds W _ _ u1 _ z'.count g3).2 (deg x.plan) out h.toFramed.degree z'.pos ho) fun o' ho' =>
      quiet (.inl fun q c => by rw [c] at f1; cases f1) g1 g2 (ev ▸ ho') ?_
    rw [ev, if_pos sd, eb, size_eq (no_cut h lp), ← p2]
    exact (Write.has_of_part g3).encode_length (p2 ▸ z'.ring)
  · rename_i p
    rw [if_neg fun ⟨⟨q, c⟩, _⟩ => by rw [c] at f1; cases f1] at hp
    subst hp
    obtain ⟨S, er, ec', -⟩ := bare_is h.carried (by omega) hd mem f1.symm
    have rd := read (.inr (.inl ⟨_, f1.symm⟩)) _ (S.places ▸ List.mem_singleton_self _)
    have lp := S.place.1
    dsimp only
    rw [ep]
    refine spec_bind (step_at p lp) ?_
    rintro _ rfl
    have fs : (step x.plan p.val).form.isSome := Option.isSome_iff_ne_none.2 fun g => by
      have t : (step x.plan p.val).form.elim Vec.none.There _ := rd.1.2
      rw [g] at t
      exact t rfl
    refine spec_bind (B.parts W _ _ _ h.carried R.store _ lp fs (.inl (.inr (.inl (S.ring ▸ er)))) rd) fun d hd1 => ?_
    have hd2 : IsPoints (deg x.plan) l.ring l.count d (masked x.mem.points (step x.plan p.val) .none) := by
      rw [ec', er]
      have : (step x.plan p.val).ring = .Residue := S.ring ▸ er
      rw [this] at hd1
      exact hd1
    refine spec_bind (((B.vectors W _ h.carried (x.done + 1) (by omega) hd).1 z l mem hl (.inr (.inl ⟨_, f1.symm⟩))).2.2.1 d _ out hd2 ho) fun u hu => ?_
    have ev : v = putPoints (deg x.plan) l.ring (masked x.mem.points (step x.plan p.val) .none) := by
      simp only [v, Member.vector, el, if_pos sd, ← f1, carryOf]
    exact quiet (.inl fun q c => by rw [c] at f1; cases f1) (.refl _) R (ev ▸ hu.1) (by rw [ev, if_pos sd]; exact hu.2)
  · rename_i p
    rw [if_neg fun ⟨⟨q, c⟩, _⟩ => by rw [c] at f1; cases f1] at hp
    subst hp
    have eo : one l = [p.val] := by rw [one, ← f1]; rfl
    obtain ⟨p1, w, ew⟩ := of_one mem (show p.val ∈ one l by simp [eo])
    have er : l.ring = (step x.plan p.val).ring := by rw [ew]; exact single_fields.1
    have es : l.senders = (step x.plan p.val).senders.val := by rw [ew]; exact single_fields.2
    have eb : l.bytes = size (step x.plan p.val) := by
      rw [ew] at f1 ⊢
      unfold single at f1 ⊢
      dsimp only at f1 ⊢
      split_ifs at f1 ⊢ <;> first | rfl | cases f1
    have ev : v = encode (deg x.plan) (step x.plan p.val).ring (x.part p.val) := by simp only [v, Member.vector, el, if_pos sd, ← f1, carryOf, er]
    have eow : owes x.toParty l = if IsLock (step x.plan p.val) then [] else [p.val] := by simp [owes, ← f1, carryOf, sd, eo]
    dsimp only
    rw [f2, er]
    refine spec_bind (put_list_spec W (y := { x.toParty with lists := b }) h R hz hd need p p1 (new _ f1.symm) (by rw [Sends, ← es]; exact sd) lt out ho hb) ?_
    rintro ⟨o, r1, u⟩ ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨g1, ?_⟩
    have iff : (∀ q ∈ owes x.toParty l, Own x.mem (step x.plan q) (x.mem.handed q)) ↔
        (¬ IsLock (step x.plan p.val) → Own x.mem (step x.plan p.val) (x.mem.handed p.val)) := by rw [eow]; split <;> simp [*]
    by_cases c : ∀ q ∈ owes x.toParty l, Own x.mem (step x.plan q) (x.mem.handed q)
    · rw [if_pos (iff.1 c)] at g2
      rw [if_pos c, if_pos sd, if_pos ⟨_, f1.symm⟩, eow, ev, eb]
      exact g2
    · rw [if_neg fun g => c (iff.2 g)] at g2
      rw [if_neg c]
      exact g2

/-- The bytes of vector l in the own lists. -/
def listBytes (me : ℕ) (l : Load) : ℕ := if (∃ p, l.carry = .list p) ∧ l.senders.testBit me then l.bytes else 0
theorem put_all_spec (W : Words64) (B : Below) (h : FirmOk x.plan) {T : List ℕ} (R : Core r (cleared { x.toParty with lists := [] } T))
    (hz : Powers x.plan r.z.val) {s} (e : r.firm = some s) (ec : s.crew = x.crew) (hc : ∀ c ∈ x.crew, Manned x.plan.terms c ∧ x.plan.run = false)
    (n : Usize) (hn : n.val = x.done + 1) (hd : x.done < rounds x.plan) (need : Needs x.toParty) (M : Masked x.toParty) (K : Starred x.toParty)
    (F : List.Forall₂ IsLoad a.val (loads x.plan (x.done + 1))) (hT : T = (loads x.plan (x.done + 1)).flatMap (takes x.toParty))
    (lt : x.mem.stars.length < 2 ^ 58) (parts : Slice (Option terms.Part)) (hp : Parted (loads x.plan (x.done + 1))
      (fun i => Owns x.toParty (loads x.plan (x.done + 1))[i]!) (countAt x.plan (x.done + 1)) parts.val fun i =>
        x.padded (loads x.plan (x.done + 1)) i ((one (loads x.plan (x.done + 1))[i]!).headD 0))
    (words : Slice store.Data) {ws} (H : HoldWords x.plan (x.done + 1) words.val ws) (covers : Slice store.Data)
    (C : Covered x.toParty x.crew (loads x.plan (x.done + 1)) covers.val) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    let all := loads x.plan (x.done + 1)
    let own := (List.range all.length).flatMap fun i => if ∃ p, all[i]!.carry = .list p then x.vector ws all i else []
    run.firm.Run.put_all r (n, a) parts (words, covers) out ⦃ o r' _ u => Frame r r' ∧
      if ∀ p ∈ all.flatMap (owes x.toParty), Own x.mem (step x.plan p) (x.mem.handed p) then o = .Ok () ∧
        bytes u.val = (List.range all.length).flatMap (x.vector ws all) ∧ u.val.length < 2 ^ 57 ∧ own.length = (all.map (listBytes x.me)).sum ∧
        Core r' (cleared { x.toParty with lists := own } (T ++ all.flatMap (owes x.toParty)))
      else o = .Err .Order ∧ Lost r' x.toParty ⦄ := by
  intro all own
  have la : a.val.length = all.length := F.length_eq
  obtain ⟨top, len⟩ : (all.map (·.bytes)).sum < 2 ^ 57 ∧ all.length < 2 ^ 33 := bytes_lt h (by omega) hd
  have lT : T.length ≤ all.length := hT ▸ flat_le _ takes_le _
  have below {g : Load → List ℕ} (hg : ∀ l, g l ⊆ one l) {S : List Load} (hS : S ⊆ all) : ∀ p ∈ S.flatMap g, p < x.plan.steps.val.length := fun p hp => by
    obtain ⟨l, hl, c⟩ := List.mem_flatMap.1 hp
    exact (mem_unpacked h (by omega) hd (of_one (hS hl) (hg l c)).1).2.1
  unfold run.firm.Run.put_all run.firm.Run.put_all_loop
  refine span_loop stepsSize _ (fun k (t : run.Run × Slice (Option terms.Part) × alloc.vec.Vec U8) =>
    let b := (List.range k).flatMap fun i => if ∃ p, all[i]!.carry = .list p then x.vector ws all i else []
    Frame r t.1 ∧ (∀ p ∈ (all.take k).flatMap (owes x.toParty), Own x.mem (step x.plan p) (x.mem.handed p)) ∧
    Core t.1 (cleared { x.toParty with lists := b } (T ++ (all.take k).flatMap (owes x.toParty))) ∧
    bytes t.2.2.val = (List.range k).flatMap (x.vector ws all) ∧ b.length = ((all.take k).map (listBytes x.me)).sum ∧
    t.2.2.val.length ≤ ((all.take k).map (·.bytes)).sum ∧ t.2.1.val.length = all.length ∧ ∀ j, k ≤ j → t.2.1.val[j]? = parts.val[j]?) _ _ _ _
    ⟨.refl _, by simp, by simpa using R, by simp [ho], by simp, by simp [ho], hp.1, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨r1, q, u⟩ - hi e' ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩
    have hi : i.val < all.length := by simpa [la] using hi
    have mem : all[i.val]! ∈ all := by rw [getElem!_pos all _ hi]; exact List.getElem_mem hi
    have tk : all.take (i.val + 1) = all.take i.val ++ [all[i.val]!] := by rw [List.take_succ_eq_append_getElem hi, getElem!_pos all _ hi]
    have s1 : ((all.take i.val).map (·.bytes)).sum ≤ (all.map (·.bytes)).sum := ((List.take_sublist ..).map _).sum_le_sum fun _ _ => Nat.zero_le _
    have s2 : ((all.take i.val).map (listBytes x.me)).sum ≤ ((all.take i.val).map (·.bytes)).sum :=
      List.sum_le_sum fun l _ => by unfold listBytes; split <;> omega
    have s3 := flat_le _ (owes_le (y := x.toParty)) (all.take i.val)
    dsimp only at I1 I3 I4 I6 I7 I8
    simp only [run.firm.Run.put_all_loop.body, e', bind_tc_ok]
    refine spec_bind (Pₘ := fun c : Slice U64 => c.val = wideOf covers.val[i.val]!) (ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_) fun cover hcover => ?_
    · have c : i.val < covers.val.length := by simpa using c
      step as ⟨d, hd'⟩
      exact spec_mono (wide_spec d) fun t ht => by rw [ht, hd', getElem!_pos covers.val _ c]
    · rw [getElem!_neg covers.val _ (by simpa using c)]; rfl
    refine spec_bind (load_at F i hi) fun z hz' => ?_
    step as ⟨o, back, ho', hback⟩
    have cell := hp.2 i.val (hp.1 ▸ hi)
    rw [show parts.val[i.val]'(hp.1 ▸ hi) = o by
      have := I8 _ le_rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (hp.1 ▸ hi)] at this
      exact ho' ▸ (Option.some.inj this).symm] at cell
    refine spec_bind (put_load_spec W B h I3 ((frame_z I1).1 ▸ hz) ((frame_z I1).2 ▸ e) ec hc n hn hd need M K hi rfl hz' (fun p c g => ?_)
      (fun p g => (List.mem_append.1 g).elim (hT ▸ below takes_sub (List.Subset.refl _) p) (below owes_sub (List.take_subset ..) p))
      (by rw [List.length_append, List.length_take] at *; omega) o cell words H cover C hcover u (by omega) (by omega)) ?_
    · have ip : p ∈ one all[i.val]! := by rw [one, c]; exact List.mem_singleton_self p
      rcases List.mem_append.1 g with g | g
      · obtain ⟨l, hl, g⟩ := List.mem_flatMap.1 (hT ▸ g)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        obtain rfl := apart h (by omega) hd hj hi (by rw [getElem!_pos _ j hj]; exact takes_sub _ g) ip
        unfold takes at g
        split at g
        · obtain ⟨⟨_, d⟩, -⟩ := ‹Owns _ _›
          rw [getElem!_pos all _ hi, show all[i.val].carry = _ from d] at c; cases c
        · cases g
      · exact fresh _ owes_sub hi (fun j hj d => apart h (by omega) hd hj hi d ip) g
    rintro ⟨o', r2, o2, u'⟩ ⟨g1, g2⟩
    by_cases c : ∀ p ∈ owes x.toParty all[i.val]!, Own x.mem (step x.plan p) (x.mem.handed p)
    · rw [if_pos c] at g2
      obtain ⟨rfl, g3, g4, g5⟩ := g2
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      simp only [tk, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.length_append, ← List.append_assoc]
      refine ⟨I1.trans g1, fun p hp => (List.mem_append.1 hp).elim (I2 p) (c p), g5, by rw [g3, I4], ?_, ?_, by simp [hback, I7], fun j hj => ?_⟩
      · rw [I5, listBytes]
        by_cases d : ∃ p, all[i.val]!.carry = .list p
        · simp only [d, if_true, true_and]; exact congrArg _ g4
        · simp only [d, if_false, false_and]; rfl
      · have := congrArg List.length g3
        rw [List.length_append, bytes_length, bytes_length, g4] at this
        exact this ▸ Nat.add_le_add I6 (by split; exacts [le_rfl, Nat.zero_le _])
      · rw [hback, Slice.set_val_eq, List.getElem?_set_ne (by omega)]; exact I8 j (by omega)
    · rw [if_neg c] at g2
      obtain ⟨rfl, C⟩ := g2
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
      refine (spec_ok _).2 (.inr ⟨_, rfl, I1.trans g1, ?_⟩)
      rw [if_neg fun g => c fun p hp => g p (List.mem_flatMap.2 ⟨_, mem, hp⟩)]
      exact ⟨rfl, C⟩
  · rintro it it' ⟨r1, q, u⟩ e' ⟨I1, I2, I3, I4, I5, I6, -⟩
    simp only [run.firm.Run.put_all_loop.body, e', bind_tc_ok]
    have : max (0#usize).val a.len.val = all.length := by simp [la]
    rw [this, List.take_length] at I2 I3 I5 I6
    rw [this] at I4
    exact (spec_ok _).2 ⟨_, rfl, I1, by rw [if_pos I2]; exact ⟨rfl, I4, I6.trans_lt top, I5, I3⟩⟩

end Refine.SeedEngineFirm.Proof.Message
