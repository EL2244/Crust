import Refine.SeedEngineFirm.Proof.Party.Hand
import Refine.SeedEngineFirm.Proof.Mirror.Blanks
import Refine.SeedEngine.Proof.Run.Places
/-! # Firm parties: the places of a reply -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan}

/-- One mask moves into its wire. -/
def moved (run : Bool) (e : Vec) (m : Mem) (a : Wire × Wire) : Mem := { m with
  points := update (if run then m.points else update m.points a.1.val .none) a.2.val ((m.points a.1.val).add e)
  values := update m.values a.1.val .none }

theorem shows_eq (P : Plan) (p : ℕ) (e : Vec) (m : Mem) : shows P p e m =
    let y := (((step P p).mask.bind fun a => (step P p).out.map fun o => (a, o) :: (step P p).also.val).getD []).foldl (moved P.run e) m
    { y with publics := put (step P p).public e y.publics } := rfl

theorem unmask_spec (W : Words64) (F : FirmOk P) {p : ℕ} (hp : p < P.steps.val.length) {s m d e} (S : Stands P s m)
    (hd : IsVec (deg P) 1 (step P p).ring (step P p).count.val d e) (t : e.There) : run.firm.unmask s (step P p) d P.run ⦃ s' => Stands P s'
      ((((step P p).mask.bind fun a => (step P p).out.map fun o => (a, o) :: (step P p).also.val).getD []).foldl (moved P.run e) m) ⦄ := by
  obtain ⟨-, -, hc, -, -, -, -, -, -, -, -, more, hmask, hout, -⟩ := F.steps _ hp
  have fr := (F.places _ (step_eq hp ▸ List.getElem_mem hp)).1
  have nz := F.carried.wide _ (step_eq hp ▸ List.getElem_mem hp)
  generalize step P p = st at *
  unfold run.firm.unmask
  cases ha : st.mask with
  | none => exact (spec_ok _).2 S
  | some a =>
  cases ho : st.out with
  | none => exact (spec_ok _).2 S
  | some o =>
  have narrow (n) : st.ring ≠ .Z n := fun c => by simp [nz n c] at ha
  have ok' : RingOk st.ring := by
    rcases fr with h | h | ⟨n, n1, h⟩
    exacts [.inl h, h.ok, h.elim (fun h => absurd h.1 (narrow n)) fun h => h.1 ▸ okL n1 (by have := F.rings.1; omega)]
  have all : ∀ b ∈ (a, o) :: st.also.val, IsWire P b.1.val st.ring st.count.val ∧ IsWire P b.2.val st.ring st.count.val := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [⟨(hmask a ha).1, hout o ho⟩, ⟨(more.2 b hb).2.2.1, (more.2 b hb).2.2.2.1⟩]
  have := more.1; have := umax W
  simp only [Option.bind_some, Option.map_some, Option.getD_some]
  step as ⟨n, hn⟩
  unfold run.firm.unmask_loop
  refine index_loop _ (fun k z => Stands P z ((((a, o) :: st.also.val).take k).foldl (moved P.run e) m)) _ _ _ _ (by simp) S ?_ ?_
  · intro i it it' z hi nx I
    have hi : i.val < ((a, o) :: st.also.val).length := by simp at hn ⊢; omega
    obtain ⟨⟨u1, u2, u3⟩, w1, w2, w3⟩ := all _ (List.getElem_mem hi)
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
    generalize List.foldl _ m _ = y at I
    simp only [run.firm.unmask_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun b => b = ((a, o) :: st.also.val)[i.val]) ?_ ?_
    · split <;> rename_i c
      · simp [c]
      · have c : i.val ≠ 0 := by simpa [nums] using c
        step as ⟨j, hj⟩
        refine spec_mono (alloc.vec.Vec.index_usize_spec st.also j (by simp only [List.length_cons] at hi; simp only [alloc.vec.Vec.length]; omega)) fun b hb => ?_
        rw [hb, List.getElem_cons]; simp [c, hj]
    rintro ⟨u, w⟩ eb
    rw [← eb] at u1 u2 u3 w1 w2 w3 ⊢
    dsimp only at u1 u2 u3 w1 w2 w3
    have l1 := I.points.1
    have l2 := I.values.1
    have hx := I.points.2 u.val (by omega)
    rw [u2, u3] at hx
    refine spec_bind (Pₘ := fun b => b.2.1 = u ∧ b.2.2 = z.points.val[u.val] ∧
      Stands P b.1 { y with points := if P.run then y.points else update y.points u.val .none }) ?_ ?_
    · split
      · step as ⟨v, hv⟩
        have six (l) : v ≠ .Six l := fun c => by
          rw [← hv, c] at hx
          cases q : y.points u.val <;> rw [q] at hx <;> simp only [IsVec] at hx
          rcases fr with h | h | ⟨n, -, h | h⟩ <;> simp_all [PlainRing, ShortRing]
        rw [Mirror.copy_same six]
        simp only [bind_tc_ok, spec_ok]
        exact ⟨trivial, hv, I⟩
      · step as ⟨v, back, hv, hb⟩
        exact ⟨hv, I.set_point (w := u.val) (isVec_none.2 rfl) (a := back .None) (by simp [hb]) nofun⟩
    rintro ⟨z1, u', pts⟩ ⟨q1, q2, I1⟩
    dsimp only at q1 q2 I1
    subst q1 q2
    simp only [Std.uncurry_apply_pair]
    step with (lists_holds W _ _ st.count _ d _ e ok' hc hd t).2 F.toFramed.degree hx st.ring (fun n c => (narrow n c).elim) (fun _ => rfl) as ⟨v, hv⟩
    have := I1.points.1
    have := I1.values.1
    step as ⟨_, b1, _, e1⟩
    step as ⟨_, b2, _, e2⟩
    refine ⟨_, rfl, ((I1.set_point (w := w.val) (w2 ▸ w3 ▸ hv) (a := b1 v) (by simp [e1]) fun k l q => ?_).set_value (w := u'.val)
      (isVec_none.2 rfl) (a := b2 .None) (by simp [e2]) :)⟩
    obtain ⟨a', q'⟩ := Places.add_two q
    rw [I.held _ u1 _ _ q']
    exact Places.held_same (u2.trans w2.symm) fun n c => absurd (u2 ▸ c) (narrow n)
  · intro it it' z nx I
    simp only [run.firm.unmask_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp at hn ⊢; omega)] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem place_spec (W : Words64) (F : FirmOk P) (r : run.Run) (ep : r.plan = P) (hm : r.me.val < 32) {m : Mem}
    (S : Stands P r.store m) (p : Usize) (hp : p.val < P.steps.val.length) (reply : Slice U8)
    (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof) {a b n : ℕ} {g e : Bytes} (hpos : nats pos.val = [a, b])
    (ha : a + replied (step P p.val) r.me.val ≤ reply.val.length) (hb : b + ownBytes (step P p.val) r.me.val ≤ r.lists.val.length)
    (hc : Chains c n g e) : run.firm.Run.place_firm r p reply pos c ⦃ o r' pos' c' => r' = { r with store := r'.store } ∧
      match Party.opened (step P p.val) r.me.val (Read.entry (step P p.val) r.me.val (bytes reply.val) (bytes r.lists.val) a b) with
      | none => o = .Err .Malformed ∧ r' = r
      | some y => o = .Ok () ∧ Stands P r'.store (shows P p.val y.1 m) ∧
          nats pos'.val = [a + replied (step P p.val) r.me.val, b + ownBytes (step P p.val) r.me.val] ∧
          Chains c' n g (e ++ rebuild (portions (step P p.val) r.me.val) ((bytes reply.val).drop a) ((bytes r.lists.val).drop b)) ⦄ := by
  subst ep
  have mem := step_eq hp ▸ List.getElem_mem hp
  obtain ⟨fr, hu, nl, -⟩ := F.places _ mem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hpub, -⟩ := F.steps _ hp
  unfold run.firm.Run.place_firm
  step with step_at p hp as ⟨s, hs⟩
  subst hs
  step with read_spec W F.toFramed hp hu r hm reply pos c hpos ha hb hc as ⟨o, pos1, c1, G⟩
  unfold Read.Gave at G
  generalize ey : Party.opened _ _ _ = y at G ⊢
  cases o <;> cases y <;> first | exact G.elim | skip
  swap
  · obtain rfl := G
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  rename_i u y
  obtain ⟨d, d'⟩ := u
  obtain ⟨g1, g3, -, g4, g5⟩ := G
  have t : y.1.There := g3 fun ⟨v, q⟩ => absurd q (nl v)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
  step with unmask_spec W F hp S g1 t as ⟨s1, S1⟩
  cases q : (step r.plan p.val).public with
  | none => exact (spec_ok _).2 ⟨rfl, rfl, by rw [shows_eq, q]; exact S1, g4, g5⟩
  | some u =>
    obtain ⟨⟨u1, u2, u3, u4⟩, -⟩ := hpub u q
    have := S1.publics.1
    step as ⟨_, back, _, eb⟩
    refine ⟨?_, g4, g5⟩
    rw [shows_eq, q]
    exact S1.set_public (p := u.val) (IsVec.isPublic (u2 ▸ u3 ▸ g1) u4) (a := back d) (by simp [eb])

theorem read_firm_spec (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (st : x.stage = .Sent) (reply : Slice U8)
    (hl : repliedTo x.plan (x.done + 1) x.me ≤ reply.val.length) (c : mldsa.keccak.Xof) {n : ℕ} {g : Bytes} (hc : Chains c n g []) :
    run.firm.Run.read_firm r reply (Array.repeat 2#usize 0#usize) c ⦃ o r' pos c' => r' = { r with store := r'.store } ∧
      Stands x.plan r'.store (x.afterPlaces (bytes reply.val)) ∧
      if ∃ i < (places x.plan (x.done + 1)).length, x.openedAt (bytes reply.val) i = none then o = .Err .Malformed
      else o = .Ok () ∧ (nats pos.val)[0]! = repliedTo x.plan (x.done + 1) x.me ∧
        Chains c' n g (rebuilt x.plan (x.done + 1) x.me (bytes reply.val) x.lists) ⦄ := by
  have h := F.toFramed
  obtain ⟨hd, ll⟩ := R.bounds.2.2 st
  obtain ⟨ep, em, -⟩ := R.fixed
  obtain ⟨-, -, ed, -, el⟩ := R.view
  have hm : r.me.val < 32 := em ▸ (me_bit R.remains).1
  have mem : ∀ p ∈ places x.plan (x.done + 1), p < x.plan.steps.val.length := fun p hp => ((h.mem_places (by omega) hd).1 hp).1
  have row : cell r.plan.rounds r.done ⦃ v => nats v.val = places x.plan (x.done + 1) ⦄ := by
    rw [ep]; exact places_at _ (by omega) (by omega) hd
  rw [ownSize, ← el, bytes_length] at ll
  unfold Member.afterPlaces rebuilt repliedTo at *
  generalize eo : x.openedAt (bytes reply.val) = f
  have ef : ∀ i, f i = Party.opened (step x.plan (places x.plan (x.done + 1))[i]!) r.me.val
      (Read.entry (step x.plan (places x.plan (x.done + 1))[i]!) r.me.val (bytes reply.val) (bytes r.lists.val)
        ((((places x.plan (x.done + 1)).take i).map (step x.plan)).map (replied · x.me)).sum
        ((((places x.plan (x.done + 1)).take i).map (step x.plan)).map (ownBytes · x.me)).sum) := fun i => by
    rw [← eo, em, el]; rfl
  generalize places x.plan (x.done + 1) = L at *
  let next (m : Mem) (i : ℕ) : Mem := shows x.plan L[i]! ((f i).getD default).1 m
  have upto : ∀ k ≤ L.length, (∀ j < k, (f j).isSome) → (k < L.length → f k = none) →
      (List.range L.length).takeWhile (fun i => (f i).isSome) = List.range k := fun k hk all stop => by
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le hk
    rw [e, List.range_add, List.takeWhile_append_of_pos fun j hj => all j (List.mem_range.1 hj)]
    cases d with
    | zero => simp
    | succ d => simp [List.range_succ_eq_map, stop (by omega)]
  unfold run.firm.Run.read_firm
  step with row as ⟨v, hv⟩
  have lv : v.val.length = L.length := by rw [← hv, nats_length]
  unfold run.firm.Run.read_firm_loop
  refine span_loop stepsSize _ (fun k (z : run.Run × Array Usize 2#usize × mldsa.keccak.Xof) =>
    z.1 = { r with store := z.1.store } ∧ (∀ j < k, (f j).isSome) ∧ Stands x.plan z.1.store ((List.range k).foldl next x.mem) ∧
    nats z.2.1.val = [(((L.take k).map (step x.plan)).map (replied · x.me)).sum, (((L.take k).map (step x.plan)).map (ownBytes · x.me)).sum] ∧
    Chains z.2.2 n g (rebuild ((L.take k).flatMap fun p => portions (step x.plan p) x.me) (bytes reply.val) x.lists)) _ _ _ _
    ⟨rfl, nofun, R.store, by simp [nats], hc⟩ ?_ ?_
  · rintro i it it' ⟨r1, pos, c1⟩ - hi e ⟨e1, all, S, hpos, hch⟩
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
    simp only [run.firm.Run.read_firm_loop.body, e, bind_tc_ok, f1, f2, Std.uncurry_apply_pair]
    step with row as ⟨v', hv'⟩
    step with nats_at hv' i hi as ⟨p, hp⟩
    step with place_spec W F r1 (f1.trans ep) (f3 ▸ hm) S p (hp ▸ mem _ (List.getElem_mem hi)) reply pos c1 hpos
      (by rw [hp, f3, em]; exact (room (replied · x.me)).trans hl) (by rw [hp, f3, em, f4, ll]; exact room (ownBytes · x.me)) hch
      as ⟨o, r2, pos2, c2, e2, G⟩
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
      refine (spec_ok _).2 (.inl ⟨_, rfl, e3, fun j hj => ?_, ?_, ?_, ?_⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
        exacts [all j a, by rw [ey]; rfl]
      · rw [List.range_succ, List.foldl_append]
        simpa only [List.foldl_cons, List.foldl_nil, next, ey, Option.getD_some, getElem!_pos L i.val hi] using S2
      · simp only [g4, cut, em, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      · rw [cut, List.flatMap_append, Places.rebuild_append, U.1, U.2, List.flatMap_singleton, ← em, ← el]
        rwa [← em, ← el] at g5
  · rintro it it' ⟨r1, pos, c1⟩ e ⟨e1, all, S, hpos, hch⟩
    have ek : max (0#usize).val (alloc.vec.Vec.len v).val = L.length := by simp [lv]
    rw [ek] at all S hch hpos
    dsimp only at hpos
    simp only [run.firm.Run.read_firm_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, e1, ?_, ?_⟩
    · rw [upto _ le_rfl all fun a => absurd a (lt_irrefl _)]; exact S
    · rw [if_neg fun ⟨i, hi, a⟩ => by simpa [a] using all i hi]
      exact ⟨rfl, by simp [hpos, Function.comp_def], by simpa using hch⟩

end Refine.SeedEngineFirm.Proof
