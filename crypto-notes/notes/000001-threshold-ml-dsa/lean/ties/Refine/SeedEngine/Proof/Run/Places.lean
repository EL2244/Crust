import Refine.SeedEngine.Proof.Run.Read
/-! # A run: all places of a reply -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.Mldsa (Gives read)
variable {r : run.Run} {x : Party}

namespace Places
/-- The bytes that some pieces take from the own lists, or from the reply. -/
def used (c : Bool) (l : List (Bool × ℕ × Bool)) : ℕ := (l.map fun x => if x.1 = c then x.2.1 else 0).sum
theorem used_append (c l l') : used c (l ++ l') = used c l + used c l' := by simp [used]
theorem rebuild_append (l l' : List (Bool × ℕ × Bool)) (reply own : Bytes) :
    rebuild (l ++ l') reply own = rebuild l reply own ++ rebuild l' (reply.drop (used false l)) (own.drop (used true l)) := by
  induction l generalizing reply own with
  | nil => simp [rebuild, used]
  | cons a l ih =>
    obtain ⟨_ | _, n, c⟩ := a <;> simp [rebuild, ih, used]
theorem used_portions {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {v : ℕ} (hv : v < 32) :
    used false (portions (step P p) v) = replied (step P p) v ∧ used true (portions (step P p) v) = ownBytes (step P p) v := by
  have hs := Refine.SeedEngine.Batch.Proof.Relay.sent_of_kind h hp
  have ok := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold portions replied ownBytes Sends
  cases e : (step P p).kind <;> rw [e] at hs ok <;> dsimp only at ok ⊢
  case Input j | Note j =>
    rw [ok.2.1, Nat.testBit_two_pow, hs nofun nofun]
    by_cases c : j.val = v <;> simp [used, c]
  case Cut k =>
    simp only [used, List.map_append, List.map_map, List.sum_append, Function.comp_def, ← List.sum_toFinset _ (listed_nodup _),
      listed_toFinset, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rw [← Finset.sum_erase (a := v) _ (by simp), Finset.sum_congr rfl (g := fun _ => listBytes (step P p) k)
        fun j hj => if_pos (Finset.ne_of_mem_erase hj)]
      simp [listBytes]
    · simp [mem_members, hv]
  all_goals simp [used]
theorem used_places {P : Plan} (h : Framed P) {v : ℕ} (hv : v < 32) {l : List ℕ} (hl : ∀ p ∈ l, p < P.steps.val.length) :
    used false (l.flatMap fun p => portions (step P p) v) = ((l.map (step P)).map (replied · v)).sum ∧
    used true (l.flatMap fun p => portions (step P p) v) = ((l.map (step P)).map (ownBytes · v)).sum := by
  induction l with
  | nil => simp [used]
  | cons a l ih =>
    have := used_portions h (hl a (by simp)) hv
    have := ih fun p hp => hl p (by simp [hp])
    simp only [List.flatMap_cons, used_append, List.map_cons, List.sum_cons, *, and_self]

/-- The memory after the mask of a place is used. -/
def unmasked (s : Step) (e : Vec) (m : Mem) : Mem := match s.mask, s.out with
  | some a, some o => { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e)
                               values := update m.values a.val .none }
  | _, _ => m

/-- The same for the masks in further slots. -/
def also (l : List (Wire × Wire)) (e : Vec) (m : Mem) : Mem :=
  { m with points := l.foldl (init := m.points) fun v a => update (update v a.1.val .none) a.2.val ((v a.1.val).add e) }
theorem also_spec (W : Words64) {P : Plan} (h : Framed P) {ring : Ring} (c : Usize) (hc : c.val < cap) (l : alloc.vec.Vec (Wire × Wire)) {s m d e}
    (S : Stands P s m) (hl : ∀ a ∈ l.val, LaneRing ring ∧ e.There ∧ IsWire P a.1.val ring c.val ∧ IsWire P a.2.val ring c.val)
    (hd : IsVec (deg P) 1 ring c.val d e) :
    run.Run.take_place_loop ⟨0#usize, l.len⟩ s ring l d ⦃ s' => Stands P s' (also l.val e m) ⦄ := by
  unfold run.Run.take_place_loop
  refine index_loop _ (fun k z => Stands P z (also (l.val.take k) e m)) _ _ _ _ (by simp) S ?_ ?_
  · intro i it it' z hi n I
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨lane, t, ⟨u1, u2, u3⟩, w1, w2, w3⟩ := hl _ (List.getElem_mem hi)
    have narrow : ∀ n, ring ≠ .Z n := fun n c => by rcases lane with e | e | e <;> rw [e] at c <;> cases c
    have := I.points.1
    simp only [run.Run.take_place_loop.body, n, bind_tc_ok]
    step as ⟨u, w, e'⟩
    rw [← e'] at u1 u2 u3 w1 w2 w3
    dsimp only at u1 u2 u3 w1 w2 w3
    step as ⟨y, back, hy, eb⟩
    have hx := I.points.2 u.val (by omega)
    rw [← hy, u2, u3] at hx
    step with (lists_holds W _ _ c y d _ e lane.ok hc hd t).2 h.degree hx ring (fun n c => (narrow n c).elim) (fun _ => rfl) as ⟨v, hv⟩
    have : (back .None).val.length = P.nodes.val.length := by simp [*]
    step as ⟨_, back1, _, e1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, also, List.foldl_append, ← e']
    exact (I.set_point (w := u.val) (isVec_none.2 rfl) (a := back .None) (by simp [eb])).set_point (w := w.val) (w2 ▸ w3 ▸ hv)
      (a := back1 v) (by simp [e1]) fun k l q => by
        replace hv : IsVec (deg P) (deg P) ring c.val v (.two k l) := q ▸ hv
        cases v <;> simp only [IsVec] at hv
        all_goals obtain ⟨⟨n, c, -⟩, -⟩ := hv; rcases lane with e | e | e <;> rw [e] at c <;> cases c
  · intro it it' z n I
    simp only [run.Run.take_place_loop.body, n, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- The memory after the vector of a place is stored. -/
def stored (s : Step) (p : ℕ) (e : Vec) (m : Mem) : Mem := if s.public = none then { m with handed := update m.handed p e }
  else if s.ring = .Bit ∧ s.mask.isSome ∧ s.read = false then m else { m with publics := put s.public e m.publics }
theorem shows_eq (P : Plan) (p : ℕ) (y : Vec × Vec) (m : Mem) : Party.shows P p y m = stored (step P p) p y.1
    { also (step P p).also.val y.1 (unmasked (step P p) y.1 m) with
      publics := put (step P p).voids y.2 (also (step P p).also.val y.1 (unmasked (step P p) y.1 m)).publics } := rfl

theorem add_two {u v : Vec} {k l} (e : u.add v = .two k l) : ∃ a, u = .two k a := by
  rcases u with _ | _ | _ | _ | ⟨_, a⟩ | _ | _ | _ | _ | _ <;> cases v <;> cases e
  exact ⟨a, rfl⟩
theorem held_eq {P : Plan} {u : ℕ} {n : Usize} (e : (node P u).ring = .Z n) (h : ¬ FromSmall P u) : heldBits P u = held P n.val := by
  simp only [heldBits, e, if_neg h]
theorem held_same {P : Plan} {u w : ℕ} (e : (node P u).ring = (node P w).ring)
    (h : ∀ n, (node P u).ring = .Z n → ¬ FromSmall P u ∧ ¬ FromSmall P w) : heldBits P u = heldBits P w := by
  by_cases c : ∃ n, (node P u).ring = .Z n
  · obtain ⟨n, c⟩ := c
    rw [held_eq c (h n c).1, held_eq (e ▸ c) (h n c).2]
  · unfold heldBits
    rw [← e]
    cases q : (node P u).ring <;> first | rfl | exact (c ⟨_, q⟩).elim

theorem place_spec (W : Words64) {P : Plan} (h : Regular P) (r : run.Run) (ep : r.plan = P) (hm : r.me.val < 32) {m : Mem}
    (S : Stands P r.store m) (p : Usize) (hp : p.val < P.steps.val.length) (hu : (step P p.val).unseen.val = 0) (reply : Slice U8)
    (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof) {a b n : ℕ} {g e : Bytes} (hpos : nats pos.val = [a, b])
    (ha : a + replied (step P p.val) r.me.val ≤ reply.val.length) (hb : b + ownBytes (step P p.val) r.me.val ≤ r.lists.val.length)
    (hc : Chains c n g e) : run.Run.take_place r p reply pos c ⦃ o r' pos' c' => r' = { r with store := r'.store } ∧
      match Party.opened (step P p.val) r.me.val (Read.entry (step P p.val) r.me.val (bytes reply.val) (bytes r.lists.val) a b) with
      | none => o = .Err .Malformed ∧ r' = r
      | some y => o = .Ok () ∧ Stands P r'.store (Party.shows P p.val y m) ∧
          nats pos'.val = [a + replied (step P p.val) r.me.val, b + ownBytes (step P p.val) r.me.val] ∧
          Chains c' n g (e ++ rebuild (portions (step P p.val) r.me.val) ((bytes reply.val).drop a) ((bytes r.lists.val).drop b)) ⦄ := by
  subst ep
  obtain ⟨hr, -, hcap, -, -, -, -, -, -, -, -, more, hmask, hout, hpub, -, -, hvoid, kind⟩ := h.steps _ hp
  unfold run.Run.take_place
  step with step_at p hp as ⟨s, hs⟩
  subst hs
  step with read_spec W h hp hu r hm reply pos c hpos ha hb hc as ⟨o, pos1, c1, G⟩
  unfold Read.Gave at G
  generalize Party.opened _ _ _ = y at G ⊢
  cases o <;> cases y <;> first | exact G.elim | skip
  swap
  · obtain rfl := G
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  rename_i d y
  obtain ⟨shown', voids⟩ := d
  obtain ⟨g1, g2, g3, g4, g5⟩ := G
  dsimp only at g1 g3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [shows_eq]
  generalize es : step r.plan p.val = s at *
  apply spec_bind (Pₘ := fun z => Stands r.plan z.1 (unmasked s y.1 m) ∧ z.2 = (pos1, c1, s.ring, s.mask))
  · unfold unmasked
    cases em : s.mask with
    | none => exact (spec_ok _).2 ⟨S, rfl⟩
    | some u =>
      cases eo : s.out with
      | none => simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨S, rfl⟩
      | some w =>
        obtain ⟨⟨u1, u2, u3⟩, -⟩ := hmask u em
        obtain ⟨w1, w2, w3⟩ := hout w eo
        have := S.points.1
        have := S.values.1
        have t : y.1.There := g2 fun ⟨j, ej⟩ => by rw [ej] at kind; simp [eo] at kind
        have big : ∀ n, s.ring = .Z n → ¬ FromSmall r.plan u.val ∧ ¬ FromSmall r.plan w.val := fun n c => by
          obtain ⟨-, hk, -, -, small, -⟩ := (hr.resolve_left fun q => (q.narrow n).1 c).resolve_right fun q => by
            rcases q.1 with q | q <;> rw [c] at q <;> cases q
          refine ⟨small u em, fun ⟨_, _, q, _⟩ => ?_⟩
          rcases hk with k | k <;> rw [k] at kind
          · obtain ⟨⟨_, o, _, -, e', -, op, -⟩, -⟩ := kind
            obtain rfl : w = o := Option.some.inj (eo.symm.trans e')
            rw [op] at q; cases q
          · rw [kind.1.1] at em; cases em
        have ok : RingOk s.ring := hr.imp_right (.imp (·.1) (·.1))
        dsimp only
        clear kind
        refine spec_bind (Pₘ := fun z => Stands r.plan z.1 { m with
          points := update (update m.points u.val .none) w.val ((m.points u.val).add y.1), values := update m.values u.val .none } ∧
          z.2 = (pos1, c1, s.ring, u)) ?_ (by rintro ⟨_, _⟩ ⟨a, rfl⟩; exact (spec_ok _).2 ⟨a, rfl⟩)
        step as ⟨d, back, hd, eb⟩
        have hx := S.points.2 u.val (by omega)
        rw [← hd, u2, u3] at hx
        apply spec_bind (Pₘ := fun z => z.1 = back .None ∧ z.2.1 = s.ring ∧ (∀ n, s.ring = .Z n → ∃ k, z.2.2 = .Z k ∧ k.val = held r.plan n.val) ∧
          ((∀ n, s.ring ≠ .Z n) → z.2.2 = s.ring))
        · cases e : s.ring <;> first
            | exact (spec_ok _).2 ⟨rfl, rfl, nofun, fun _ => rfl⟩
            | exact spec_bind (held_spec _ _ h) fun k ek => (spec_ok _).2 ⟨rfl, rfl, fun _ c => by cases c; exact ⟨k, rfl, ek⟩, fun c => (c _ rfl).elim⟩
        rintro ⟨_, _, ring'⟩ ⟨rfl, rfl, r1, r2⟩
        step with (lists_holds W _ _ s.count d shown' (m.points u.val) y.1 ok hcap g1 t).2 h.degree hx ring' (fun n c k l q => by
          rw [S.held _ u1 k l q, held_eq (u2.trans c) (big n c).1]; exact r1 n c) r2 as ⟨z, hz⟩
        have : (back .None).val.length = r.plan.nodes.val.length := by simp [*]
        step as ⟨_, back1, _, e1⟩
        step as ⟨_, back2, _, e2⟩
        exact ((S.set_point (w := u.val) (isVec_none.2 rfl) (a := back .None) (by simp [eb])).set_point (w := w.val) (w2 ▸ w3 ▸ hz)
          (a := back1 z) (by simp [e1]) fun k l q => (add_two q).elim fun a ea => (S.held _ u1 k a ea).trans
            (held_same (u2.trans w2.symm) fun n c => big n (u2 ▸ c))).set_value (w := u.val) (isVec_none.2 rfl) (a := back2 .None) (by simp [e2])
  rintro ⟨s1, _⟩ ⟨S1, rfl⟩
  dsimp only at S1 ⊢
  generalize unmasked s y.1 m = m1 at *
  refine spec_bind (also_spec W h s.count hcap s.also S1 (fun u hu => ?_) g1) fun s1 S1 => ?_
  · obtain ⟨k, q1, q2, q3, -⟩ := more.2 u hu
    exact ⟨q1, g2 fun ⟨j, ej⟩ => (nomatch k.symm.trans ej), q2, q3⟩
  generalize also s.also.val y.1 m1 = m1 at *
  apply spec_bind (Pₘ := fun z => Stands r.plan z { m1 with publics := put s.voids y.2 m1.publics })
  · cases ev : s.voids with
    | none => exact (spec_ok _).2 S1
    | some u =>
      obtain ⟨k, ek⟩ := hvoid u ev
      rw [ek] at kind
      obtain ⟨u', e', hu, -, -, np⟩ := kind.2.2.2.2.2.2.2.2.2
      obtain rfl : u = u' := Option.some.inj (ev.symm.trans e')
      have := S1.publics.1
      dsimp only
      step as ⟨_, back, _, eb⟩
      exact S1.set_public ((g3 u ev).isPublic np) (by simp [eb])
  intro s2 S2
  generalize ({ m1 with publics := put s.voids y.2 m1.publics } : Mem) = m2 at *
  unfold stored
  cases eu : s.public with
  | none =>
    have := S2.handed.1
    dsimp only
    step as ⟨_, back, _, eb⟩
    exact ⟨S2.set_handed (es ▸ g1) (by simp [eb]), g4, g5⟩
  | some u =>
    obtain ⟨⟨u1, u2, u3, np⟩, -⟩ := hpub u eu
    have := S2.publics.1
    have fin : (do
        let (_, back) ← s2.publics.index_mut_usize u
        ok (core.result.Result.Ok (), { r with store := { s2 with publics := back shown' } }, pos1, c1) :
          Result (core.result.Result Unit Abort × run.Run × Array Usize 2#usize × mldsa.keccak.Xof)) ⦃ o r' pos' c' =>
        r' = { r with store := r'.store } ∧ o = .Ok () ∧ Stands r.plan r'.store { m2 with publics := update m2.publics u.val y.1 } ∧
          nats pos'.val = [a + replied s r.me.val, b + ownBytes s r.me.val] ∧
          Chains c' n g (e ++ rebuild (portions s r.me.val) ((bytes reply.val).drop a) ((bytes r.lists.val).drop b)) ⦄ := by
      step as ⟨_, back, _, eb⟩
      exact ⟨S2.set_public (IsVec.isPublic (u2 ▸ u3 ▸ g1) np) (by simp [eb]), g4, g5⟩
    simp only [ringEq_eq, bind_tc_ok, decide_eq_true_eq, reduceCtorEq, if_false, put, Option.elim_some]
    by_cases c1 : s.ring = .Bit <;> cases c2 : s.mask.isSome <;> cases c3 : s.read <;>
      simp only [c1, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, if_true, if_false] <;>
      first | exact fin | exact (spec_ok _).2 (And.intro rfl ⟨rfl, S2, g4, g5⟩)
theorem no_parts (W : Words64) {P : Plan} (h : Plain P) (r : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    program.parts.Plan.parts_in P r ⦃ v => v = .new _ ⦄ := by
  unfold program.parts.Plan.parts_in program.parts.Plan.parts_in_loop
  step as ⟨i, hi⟩
  step with places_at i hi h1 h2 as ⟨v, hv⟩
  refine index_loop _ (fun _ y => y = .new _) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' _ hj e rfl
    have hj : j.val < (places P r.val).length := by rw [← hv, nats_length]; simpa using hj
    simp only [program.parts.Plan.parts_in_loop.body, e, bind_tc_ok]
    step as ⟨i', hi'⟩
    step with places_at i' hi' h1 h2 as ⟨v', hv'⟩
    step with nats_at hv' j hj as ⟨p, hp⟩
    have lt : p.val < P.steps.val.length := hp ▸ ((h.mem_places h1 h2).1 (List.getElem_mem hj)).1
    step as ⟨s, hs⟩
    have z : s.unseen = 0#u32 := UScalar.eq_of_val_eq (h.whole.2.1 s (hs ▸ List.getElem_mem lt))
    simp [z]
  · rintro it it' _ e rfl
    simp [program.parts.Plan.parts_in_loop.body, e]
theorem none_closed (r : run.Run) (rest : Slice U8) (c : mldsa.keccak.Xof) :
    run.parts.Run.close_parts r (alloc.vec.Vec.new U32).deref (.new _) rest c ⦃ c' => c' = c ⦄ := by
  unfold run.parts.Run.close_parts run.parts.Run.close_parts_loop
  simp only [lift, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  refine index_loop _ (fun _ y => y.2 = c) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp [deref_val] at hi) ?_
  rintro it it' ⟨_, _⟩ e rfl
  simp [run.parts.Run.close_parts_loop.body, e]
end Places

/-- The store takes the places up to the first malformed one, and nothing else changes. -/
theorem take_places_spec (W : Words64) (h : Plain x.plan) (R : Core r x) (hd : x.done < rounds x.plan)
    (ll : x.lists.length = ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum) (reply : Slice U8)
    (hl : repliedTo x.plan (x.done + 1) x.me ≤ reply.val.length) (c : mldsa.keccak.Xof) {n : ℕ} {g : Bytes} (hc : Chains c n g []) :
    run.Run.take_places r reply c ⦃ o r' c' => r' = { r with store := r'.store } ∧ Stands x.plan r'.store (x.afterReply (bytes reply.val)) ∧
      if ∃ i < (places x.plan (x.done + 1)).length, x.openedAt (bytes reply.val) i = none then o = .Err .Malformed
      else o = .Ok () ∧ Chains c' n g (rebuilt x.plan (x.done + 1) x.me (bytes reply.val) x.lists) ⦄ := by
  obtain ⟨ep, em, -⟩ := R.fixed
  obtain ⟨-, ed, el⟩ := R.view
  have hm := R.me_lt32 h
  have mem : ∀ p ∈ places x.plan (x.done + 1), p < x.plan.steps.val.length := fun p hp => ((h.mem_places (by omega) hd).1 hp).1
  have row : cell r.plan.rounds r.done ⦃ v => nats v.val = places x.plan (x.done + 1) ⦄ := by
    rw [ep]; exact places_at _ (by omega) (by omega) hd
  rw [repliedTo] at hl
  rw [← el, bytes_length] at ll
  unfold Party.afterReply rebuilt
  generalize eo : x.openedAt (bytes reply.val) = f
  have ef : ∀ i, f i = Party.opened (step x.plan (places x.plan (x.done + 1))[i]!) r.me.val
      (Read.entry (step x.plan (places x.plan (x.done + 1))[i]!) r.me.val (bytes reply.val) (bytes r.lists.val)
        ((((places x.plan (x.done + 1)).take i).map (step x.plan)).map (replied · x.me)).sum
        ((((places x.plan (x.done + 1)).take i).map (step x.plan)).map (ownBytes · x.me)).sum) := fun i => by
    rw [← eo, em, el]; rfl
  generalize places x.plan (x.done + 1) = L at *
  let next (m : Mem) (i : ℕ) : Mem := Party.shows x.plan L[i]! ((f i).getD default) m
  have upto : ∀ k ≤ L.length, (∀ j < k, (f j).isSome) → (k < L.length → f k = none) →
      (List.range L.length).takeWhile (fun i => (f i).isSome) = List.range k := fun k hk all stop => by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le hk
    rw [e, List.range_add, List.takeWhile_append_of_pos fun j hj => all j (List.mem_range.1 hj)]
    cases d with
    | zero => simp
    | succ d => simp [List.range_succ_eq_map, stop (by omega)]
  unfold run.Run.take_places
  have := umax W
  have := h.lengths.2.2.2.2.2.1
  have := cap_eq
  step as ⟨d, hd'⟩
  have np : program.parts.Plan.parts_in r.plan d ⦃ v => v = .new _ ⦄ := by rw [ep]; exact Places.no_parts W h d (by omega) (by omega)
  step with np as ⟨u, hu⟩
  subst hu
  refine spec_bind (Pₘ := fun y => y = .new _) ?_ ?_
  · unfold run.Run.take_places_loop0
    refine index_loop _ (fun _ y => y = .new _) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) ?_
    rintro it it' _ e rfl
    simp [run.Run.take_places_loop0.body, e]
  rintro _ rfl
  step with row as ⟨v, hv⟩
  have lv : v.val.length = L.length := by rw [← hv, nats_length]
  unfold run.Run.take_places_loop1
  refine span_loop stepsSize _ (fun k (z : run.Run × mldsa.keccak.Xof × Array Usize 2#usize × alloc.vec.Vec mldsa.keccak.Xof) =>
    z.2.2.2 = .new _ ∧ z.1 = { r with store := z.1.store } ∧
    (∀ j < k, (f j).isSome) ∧ Stands x.plan z.1.store ((List.range k).foldl next x.mem) ∧
    nats z.2.2.1.val = [(((L.take k).map (step x.plan)).map (replied · x.me)).sum, (((L.take k).map (step x.plan)).map (ownBytes · x.me)).sum] ∧
    Chains z.2.1 n g (rebuild ((L.take k).flatMap fun p => portions (step x.plan p) x.me) (bytes reply.val) x.lists)) _ _ _ _
    ⟨rfl, rfl, nofun, R.store, by simp [nats], hc⟩ ?_ ?_
  · rintro i it it' ⟨r1, c1, pos, _⟩ - hi e ⟨rfl, e1, all, S, hpos, hch⟩
    dsimp only at e1 S hpos hch
    have hi : i.val < L.length := by simpa [lv] using hi
    have cut : L.take (i.val + 1) = L.take i.val ++ [L[i.val]] := List.take_succ_eq_append_getElem hi
    have room : ∀ w : Step → ℕ, (((L.take i.val).map (step x.plan)).map w).sum + w (step x.plan L[i.val]) ≤ (L.map fun p => w (step x.plan p)).sum :=
      fun w => by
        have := ((List.take_sublist (i.val + 1) L).map fun p => w (step x.plan p)).sum_le_sum fun _ _ => Nat.zero_le _
        rw [cut, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
        rwa [List.map_map]
    have f1 : r1.plan = r.plan := by rw [e1]
    have f2 : r1.done = r.done := by rw [e1]
    have f3 : r1.me = r.me := by rw [e1]
    have f4 : r1.lists = r.lists := by rw [e1]
    simp only [run.Run.take_places_loop1.body, e, bind_tc_ok, f1, f2]
    step with row as ⟨v', hv'⟩
    step with nats_at hv' i hi as ⟨p, hp⟩
    have lt : p.val < r.plan.steps.val.length := by rw [ep, hp]; exact mem _ (List.getElem_mem hi)
    step as ⟨s, hs⟩
    rw [if_pos (UScalar.eq_of_val_eq (h.whole.2.1 s (ep ▸ hs ▸ List.getElem_mem lt)))]
    step with Places.place_spec W h r1 (f1.trans ep) (f3 ▸ hm) S p (hp ▸ mem _ (List.getElem_mem hi)) (h.seen (hp ▸ mem _ (List.getElem_mem hi))) reply pos c1 hpos
      (by rw [hp, f3, em]; exact (room (replied · x.me)).trans hl) (by rw [hp, f3, em, f4, ll]; exact room (ownBytes · x.me)) hch as ⟨o, r2, pos2, c2, e2, G⟩
    have ei := ef i.val
    rw [getElem!_pos L _ hi] at ei
    rw [hp, f3, f4, ← ei] at G
    have e3 : r2 = { r with store := r2.store } := by rw [e2, e1]
    cases ey : f i.val with
    | none =>
      rw [ey] at G
      obtain ⟨rfl, rfl⟩ := G
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, e1, ?_, ?_⟩)
      · rw [upto i.val hi.le all fun _ => ey]; exact S
      · rw [if_pos ⟨_, hi, ey⟩]
    | some y =>
      rw [ey] at G
      obtain ⟨rfl, S2, g4, g5⟩ := G
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have U := Places.used_places h (v := x.me) (by omega) (l := L.take i.val) fun p hp => mem p (List.mem_of_mem_take hp)
      refine (spec_ok _).2 (.inl ⟨_, rfl, rfl, e3, fun j hj => ?_, ?_, ?_, ?_⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
        exacts [all j a, by rw [ey]; rfl]
      · rw [List.range_succ, List.foldl_append]
        simpa only [List.foldl_cons, List.foldl_nil, next, ey, Option.getD_some, getElem!_pos L i.val hi] using S2
      · simp only [g4, cut, em, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      · rw [cut, List.flatMap_append, Places.rebuild_append, U.1, U.2, List.flatMap_singleton, ← em, ← el]
        rwa [← em, ← el] at g5
  · rintro it it' ⟨r1, c1, pos, _⟩ e ⟨rfl, e1, all, S, hpos, hch⟩
    have ek : max (0#usize).val (alloc.vec.Vec.len v).val = L.length := by simp [lv]
    rw [ek] at all S hch hpos
    dsimp only at hpos
    simp only [run.Run.take_places_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have : a.val ≤ reply.val.length := by
      have := congrArg (·[0]!) hpos
      simp only [List.take_length, List.map_map, nats] at this
      have l2 := pos.property
      rw [getElem!_pos _ 0 (by simpa using by omega), List.getElem_map, ← ha] at this
      simp only [List.getElem!_cons_zero, Function.comp_def] at this
      omega
    step as ⟨rest, _⟩
    step with Places.none_closed as ⟨c2, e2⟩
    subst e2
    refine ⟨_, rfl, e1, ?_, ?_⟩
    · rw [upto _ le_rfl all fun a => absurd a (lt_irrefl _)]; exact S
    · rw [if_neg fun ⟨i, hi, a⟩ => by simpa [a] using all i hi]
      exact ⟨rfl, by simpa using hch⟩

end Refine.SeedEngine.Batch.Proof
