import Refine.GlazeLevers.Proof.Session.Weigh
import Refine.GlazeSamples.Proof.Session
/-! # The messages of the early test -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val messages_loop message fails tests_loop upload uploaded project projected early testEarly crossed multiply multiplied commit others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec
open GlazeSamples (Loaded Macs IsLoaded IsWrite IsOn Packed.Laws Load.Laws hashed blank dot modQ onQ)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Check (joined rel_get range_at vec_at vec_mut vec_at' vec_mut' set_z deref_z range_map_succ)
open GlazeSamples.Session (go_bind tables_ok are_of holds_of dot_is tossed_val columns_20 cleared rel_set rel_at blank_length smalls_of)
open GlazeSamples.Check (lane_step lane_end)

theorem early_val : session.EARLY.val = 5 := by simp [session.EARLY]
/-- The table of partner k leaves its place. -/
theorem take_table {n} {T : alloc.vec.Vec session.Macs} {M : List Macs} {k : Usize} (h : List.Forall₂ (MacsIs n) T.val ((M.take k.val).map cleared ++ M.drop k.val))
    (hk : k.val < M.length) (full : ∀ m ∈ M, m.columns.isSome) : ∃ (lt : k.val < T.val.length) (t : glaze_lasting_samples.samples.Table zq.Zq), T.val[k.val].columns = some t ∧
      GlazeSamples.Tags.IsTable IsZ t n (M.map (·.columns.getD default))[k.val]! ∧ AreZ T.val[k.val].joined.val M[k.val]!.joined ∧
      List.Forall₂ (MacsIs n) (T.set k { T.val[k.val] with columns := none }).val ((M.take (k.val + 1)).map cleared ++ M.drop (k.val + 1)) := by
  have l := h.length_eq
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at l
  have lt : k.val < T.val.length := by omega
  have q := rel_at h hk lt
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (full _ (List.getElem_mem hk))
  have c := q.1
  rw [e] at c
  generalize ec : T.val[k.val].columns = o at c
  cases c with
  | some ht =>
    refine ⟨lt, _, ec, ?_, by rw [getElem!_pos M _ hk]; exact q.2, ?_⟩
    · rw [getElem!_pos _ _ (by simpa using hk), List.getElem_map, e]; exact ht
    · rw [alloc.vec.Vec.set_val_eq]; exact rel_set h hk ⟨.none, q.2⟩
theorem all_cleared {n} {T : List session.Macs} {M : List Macs} {k} (e : k = M.length) (h : List.Forall₂ (MacsIs n) T ((M.take k).map cleared ++ M.drop k)) :
    List.Forall₂ (MacsIs n) T (M.map cleared) := by simpa [e] using h

variable [Arith.Laws]
theorem zero_lanes (n : Usize) (f : ℕ → ZQ) : AreZ (Array.repeat n zq.Zq.ZERO).val ((List.range n.val).map fun l => if l < (0#usize).val then f l else 0) := by
  rw [Std.Array.repeat_val]; exact (AreZ.replicate isZ_zero _).congr (by simp)
theorem keyed_loop (x : alloc.vec.Vec zq.Zq) {e w r n h K} (he : EarlyIs e w) (sh : Shaped r n h w) (hx : AreZ x.val K) (lx : K.length = n) (few : n ≤ 65536) :
    session.Session.impl.early_loop0 ⟨0#usize, session.CLAIMS⟩ x e (Array.repeat 3#usize zq.Zq.ZERO) ⦃ y => y.1 = e ∧ AreZ y.2.val ((List.range 3).map fun l => dot w.back[l]! K) ⦄ := by
  have cv := claims_val
  unfold session.Session.impl.early_loop0
  refine index_loop _ (fun i (y : Std.Array zq.Zq 3#usize) => AreZ y.val ((List.range 3).map fun l => if l < i then dot w.back[l]! K else 0)) _ _ _ _ (by simp)
    (zero_lanes 3#usize _) ?_ ?_
  · intro i it it' y hi q t
    obtain ⟨b, eb, hb, lb⟩ := row_is he.2.1 sh.2.1 i (by omega)
    simp only [session.Session.impl.early_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair, eb, secret_deref]
    refine spec_bind (dot_is _ _ (deref_z hb) (deref_z hx) (by omega) (by omega)) fun d hd => ?_
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    exact (t.set hd _).congr (lane_step (fun l => dot w.back[l]! K) ..)
  · intro it it' y q t
    simp only [session.Session.impl.early_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, t.congr (by rw [cv]; exact lane_end ..)⟩
theorem claims_loop [Ext] (H : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (T : alloc.vec.Vec session.Macs) {L l} (_ : IsLoaded L l) {e w r n h} (he : EarlyIs e w) (sh : Shaped r n h w) (few : r ≤ 99)
    {c C} (hc : IsZ c C) (z : Std.Array zq.Zq 3#usize) {Z : ℕ → ZQ} (hz : AreZ z.val ((List.range 3).map Z)) (k p : Usize) (lt : k.val < H.val.length) {V} (hv : AreZ H.val[k.val].val V)
    (lv : r + 6 ≤ V.length) (lT : k.val < T.val.length) {F} (hF : AreZ T.val[k.val].joined.val F) (lF : r + 6 ≤ F.length) {G}
    (tw : L.toward p ⦃ y => AreZ y.1.joined.val G ∧ G.length = 8192 ⦄) (u : alloc.vec.Vec zq.Zq) {U} (hu : AreZ u.val U) (lu : U.length ≤ 40) :
    session.Session.impl.early_loop1_loop0 ⟨0#usize, session.CLAIMS⟩ H T L e.chi e.back e.lasting e.beta e.lanes c z k p u (Array.repeat 5#usize zq.Zq.ZERO) ⦃ y =>
      AreZ y.1.val (U ++ (List.range 3).map fun l => claimed w l F C G) ∧ AreZ y.2.val (((List.range 3).map fun l => fresh w l V - Z l) ++ [0, 0]) ⦄ := by
  have cv := claims_val; have := big_size
  unfold session.Session.impl.early_loop1_loop0
  refine index_loop _ (fun i (y : alloc.vec.Vec zq.Zq × Std.Array zq.Zq 5#usize) => AreZ y.1.val (U ++ (List.range i).map fun l => claimed w l F C G) ∧
    AreZ y.2.val ((List.range 5).map fun l => if l < i then fresh w l V - Z l else 0)) _ _ _ _ (by simp)
    ⟨by simpa using hu, zero_lanes 5#usize _⟩ ?_ ?_
  · rintro i it it' ⟨v, a⟩ hi q ⟨t1, t2⟩
    have lv' : v.val.length = U.length + i.val := by simpa using t1.length
    simp only [session.Session.impl.early_loop1_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair, vec_at H k lt, vec_at T k lT, secret_deref]
    refine spec_bind (fresh_spec he sh few i (by omega) _ (deref_z hv) lv) fun d hd => ?_
    step as ⟨b, hb⟩
    have hb : IsZ b (Z i.val) := by have := hz.get (i := i.val) (by simp; omega); rwa [range_at _ (by omega), ← hb] at this
    refine spec_bind (Arith.Laws.sub hd hb) fun o ho => ?_
    step as ⟨a', ha⟩
    refine spec_bind tw fun ⟨t, _⟩ g => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (claim_spec he sh few i (by omega) _ (deref_z hF) lF hc _ (deref_z g.1) g.2) fun y hy => spec_bind (secret_push _ _ _ (by omega)) fun v' ev =>
      (spec_ok _).2 ⟨_, rfl, by rw [ev, range_map_succ, ← List.append_assoc]; exact t1.push hy, ?_⟩
    rw [ha, Array.set_val_eq]
    exact (t2.set ho _).congr (lane_step (fun l => fresh w l V - Z l) ..)
  · rintro it it' ⟨v, a⟩ q ⟨t1, t2⟩
    simp only [session.Session.impl.early_loop1_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, cv ▸ t1, t2.congr (by simp [cv, List.range_succ])⟩
theorem opened_loop (H : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {e w r n h} (he : EarlyIs e w) (sh : Shaped r n h w) (few : r + h ≤ 1000) (k : Usize) (lt : k.val < H.val.length) {V}
    (hv : AreZ H.val[k.val].val V) (lv : V.length = r + h) (a : Std.Array zq.Zq 5#usize) {Z : ℕ → ZQ} (ha : AreZ a.val ((List.range 3).map Z ++ [0, 0])) :
    session.Session.impl.early_loop1_loop1 ⟨0#usize, glaze_lasting_samples.params.TOSSED⟩ H e.lanes k a ⦃ y =>
      AreZ y.val ((List.range 3).map Z ++ [dot w.lanes[0]! V, dot w.lanes[1]! V]) ⦄ := by
  have := tossed_val; have := big_size; have cv := claims_val
  unfold session.Session.impl.early_loop1_loop1
  refine index_loop _ (fun i (y : Std.Array zq.Zq 5#usize) => AreZ y.val ((List.range 3).map Z ++ [if 0 < i then dot w.lanes[0]! V else 0, if 1 < i then dot w.lanes[1]! V else 0]))
    _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro i it it' y hi q t
    obtain ⟨b, eb, hb, lb⟩ := row_is he.2.2.2.2 sh.2.2.2.2 i (by omega)
    simp only [session.Session.impl.early_loop1_loop1.body, q, bind_tc_ok, Std.uncurry_apply_pair, eb, vec_at H k lt, secret_deref]
    refine spec_bind (dot_is _ _ (deref_z hb) (deref_z hv) (by omega) (by omega)) fun d hd => ?_
    step as ⟨j, hj⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    refine (t.set hd _).congr ?_
    obtain c | c : i.val = 0 ∨ i.val = 1 := by omega
    all_goals simp [hj, c, cv, List.range_succ]
  · intro it it' y q t
    simp only [session.Session.impl.early_loop1_loop1.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [tossed_val] using t⟩

variable [X : Ext] [Streams.Laws] [Packed.Laws] [GlazeSamples.Tags.Laws modQ onQ IsZ] [Load.Laws] {s : session.Session} {σ : Sess}
/-- The message to partner number k. -/
def toPartner (σ : Sess) (l : Loaded) (w : Early) (dg : Common.Bytes) (k : ℕ) : Common.Bytes :=
  let j := σ.partners[k]!; let v := σ.held[k]!
  let m := packZ (((List.range 3).map fun e => fresh w e v - dot w.back[e]! σ.keyed) ++ [dot w.lanes[0]! v, dot w.lanes[1]! v])
  σ.pairs.hand σ.others[k]! 5 dg (m ++ hashed dg σ.pairs.party j m (columns σ w (σ.tags.map (·.columns.getD default))[k]! ++
    (List.range 3).map fun e => claimed w e σ.tags[k]!.joined σ.weights[σ.pairs.place]! (l.partner j).tags.joined))
theorem hands_loop {L l} (h : SessionIs s σ) (st : σ.stage = 4) (hl : IsLoaded L l) (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party)
    (dg a : Std.Array U8 64#usize) (i1 o) {e w} (he : EarlyIs e w) (sh : Shaped σ.plan.rows σ.plan.n σ.plan.handed w) (others : alloc.vec.Vec Usize) (ho : nats others.val = σ.others)
    {c} (hc : IsZ c σ.weights[σ.pairs.place]!) (z : Std.Array zq.Zq 3#usize) (hz : AreZ z.val ((List.range 3).map fun l => dot w.back[l]! σ.keyed)) :
    session.Session.impl.early_loop1 ⟨0#usize, others.len⟩ s.pairs.set s.pairs.place s.pairs.keys a i1 o s.held s.tags L dg e others c
      (alloc.vec.Vec.new U8) z ⦃ r => ∃ d T, r = (.Ok d, dg, 5#u8, some e, T) ∧ owned d.val = [(List.range σ.others.length).flatMap (toPartner σ l w (bytes dg.val))] ∧
        List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) T.val (σ.tags.map cleared) ⦄ := by
  have hp := h.pairs; have f := h.fine; have g := f.plan.2.2.2.1; have eh : σ.plan.handed = 8 + 10 * σ.plan.groups := rfl; have rs := sess_small σ
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have cn := others_count pl; have lo := GlazeLasting.Session.nats_length ho; have sz := f.size
  have := big_size; have := tossed_val; have := columns_20; have := claims_val; have q := GlazeLasting.Session.PairsIs.at hp
  have l1 := h.held.length_eq; have l2 := f.held.1; have l3 := f.tags.1
  unfold session.Session.impl.early_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec session.Macs × alloc.vec.Vec U8) => List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) r.1.val ((σ.tags.take k).map cleared ++ σ.tags.drop k) ∧
    r.2.val.length = 179 * k ∧ bytes r.2.val = (List.range k).flatMap (toPartner σ l w (bytes dg.val))) _ _ _ _ (by simp) ⟨by simpa using h.macs.1, by simp, by simp [bytes]⟩ ?_ ?_
  · rintro k it it' ⟨T, out⟩ hi e' ⟨h0, h1, h2⟩
    have hi : k.val < σ.others.length := by simpa [lo] using hi
    dsimp only at h0 h1 h2
    have at' := others_at hi
    obtain ⟨j, p, e1, e2, ej, ep⟩ := Check.array_at h ho k hi at'.1
    obtain ⟨lt, tb, e3, htb, hjn, next⟩ := take_table h0 (by omega) fun m x => (f.tags.2 m x).2 (by omega)
    have lh : k.val < s.held.val.length := by omega
    have hH := rel_get h.held lh
    have lH := f.held.2 σ.held[k.val]! (by rw [getElem!_pos σ.held _ (by omega)]; exact List.getElem_mem _)
    have lJ := (f.tags.2 σ.tags[k.val]! (by rw [getElem!_pos σ.tags _ (by omega)]; exact List.getElem_mem _)).1
    have lHv := hH.length
    simp only [session.Session.impl.early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, lift, e1, e2, vec_mut T k lt, core.option.Option.take, e3,
      secret_deref, secret_new, core.option.Option.ok_or, branch_ok]
    have : glaze_lasting_samples.params.TOSSED.val * glaze_lasting_samples.params.COLUMNS.val = 40 := by rw [tossed_val, columns_20]
    step as ⟨n1, _⟩; step as ⟨n2, _⟩
    refine spec_bind (GlazeSamples.Tags.Laws.sums (I := modQ) (k := onQ) (Is := IsZ) _ (by omega) (by norm_num) htb (lanes_of he sh)) fun u hu => ?_
    have hu := are_of hu
    have lu : u.val.length = 40 := by simpa using hu.length
    refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp [alloc.vec.Vec.with_capacity, lu]; omega)) fun u1 hu1 => ?_
    have hu1 : u1.val = u.val := by simpa [alloc.vec.Vec.with_capacity] using hu1
    refine spec_bind (claims_loop s.held _ hl he sh (by omega) hc z hz k p lh hH (by omega) (by simpa using lt) (F := σ.tags[k.val]!.joined) (by simpa using hjn) (by omega)
      (spec_mono (toward_part hl hp inside own at'.1 at'.2 p ep) fun _ q => ⟨q.1.2, q.2.2.1.2.2⟩) u1 (hu1 ▸ hu) (by simp)) ?_
    rintro ⟨u2, sent1⟩ ⟨hu2, hs1⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (opened_loop s.held he sh (by omega) k lh hH lH sent1 hs1) fun sent hsent => ?_
    step as ⟨n3, _⟩; step as ⟨n4, _⟩; step as ⟨n5, _⟩
    refine spec_bind (Arith.Laws.pack _ _ (by rw [Array.val_to_slice]; exact hsent) (by simp [alloc.vec.Vec.with_capacity]; omega)) fun m hm => spec_bind (Streams.Laws.own hp) fun me hme => ?_
    have hm : bytes m.val = packZ _ := hm.trans (List.nil_append _)
    have lm : m.val.length = 83 := by rw [← bytes_length, hm]; simp
    refine spec_bind (hashed_spec dg me p _ _ (deref_z hu2) (by simp [lm]) (by simp)) fun hs hhs => ?_
    have : m.val.length + hs.to_slice.val.length ≤ Usize.max := by simp [lm]; omega
    step as ⟨m2, hm2⟩
    have lm2 : m2.val.length = 147 := by simp [hm2, lm]
    refine spec_bind (Streams.Laws.hand j _ _ _ out hp (ej ▸ at'.1) (by simp) (by simp [lm2]) (by simp; omega)) fun out' ho' => (spec_ok _).2 ⟨_, rfl, next, ?_, ?_⟩
    · have := congrArg List.length ho'; simp [Glaze.text, hand_length, lm2] at this; dsimp only; omega
    · rw [List.range_succ, List.flatMap_append, ← h2, List.flatMap_singleton]
      refine ho'.trans ?_
      simp only [Glaze.text, toPartner, deref_val, hm2, bytes_append, Array.val_to_slice] at hhs ⊢
      rw [hhs, hm, hme, ep, ej, early_val, partners_at hi]
      rfl
  · rintro it it' ⟨T, out⟩ e' ⟨h0, -, h2⟩
    simp only [session.Session.impl.early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, lift, ct.open_slice]
    rw [show others.len.val = σ.others.length by simpa using lo] at h0 h2
    exact (spec_ok _).2 ⟨_, rfl, _, _, rfl, by rw [one_vec]; exact congrArg ([·]) h2, all_cleared (by omega) h0⟩

theorem early_law [Ring.Laws] [Matrix.Laws] [Class.Laws] {L l} (t dg : Std.Array U8 64#usize) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) :
    Runs (session.Session.impl.early s L t dg) (early σ l (bytes t.val) (bytes dg.val)).run fun r => Goes σ 5 (Sends σ .early) r.1 r.2 := by
  have f := h.fine; have n := Check.whole f; have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl; have sz := f.size
  have q := GlazeLasting.Session.PairsIs.at h.pairs
  unfold session.Session.impl.early early
  refine turn_gate h.numbers.2.1 4#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 4 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ ad _ => ?_
  obtain ⟨same, inside⟩ := admits_inside ad
  rw [go_bind]
  refine Runs.bind (weigh_spec (s := ended s) t dg h.plan f h.vectors h.matrix) ?_
  rintro ⟨r, _⟩ y - ⟨hr, rfl⟩
  rcases r with e | a <;> rcases y with a' | W <;> simp only [Alike] at hr
  swap
  · subst hr; exact Runs.some (by simp [branch_err, residual_err, stopped h.plan, ended])
  obtain ⟨he, sh⟩ := hr
  simp only [ExceptT.bindCont, tables_ok fun m x => (f.tags.2 m x).2 (by omega), Std.uncurry_apply_pair, branch_ok, bind_tc_ok, ended]
  refine Runs.some (spec_bind (others_spec (σ := σ) h.pairs) fun o ho => ?_)
  obtain ⟨c, ec, hc⟩ := Check.weight_at h s.pairs.place (q.2.1 ▸ pl)
  rw [q.2.1] at hc
  simp only [ec, bind_tc_ok]
  refine spec_bind (keyed_loop s.keyed he sh h.residues.2.1 f.lasting.2.1 n.2) ?_
  rintro ⟨e', z⟩ ⟨ee, hz⟩
  obtain rfl : e = e' := ee.symm
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (hands_loop h st hl inside (on same.symm) dg _ _ _ he sh o ho hc z hz) ?_
  rintro _ ⟨d, T, rfl, hd, hT⟩
  refine (spec_ok _).2 (went ⟨hd, fun ps hp => ?_⟩
    { h with numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, names := ⟨h.names.1, rfl⟩, matrix := .none, early := .some he, macs := ⟨hT, h.macs.2⟩, fine :=
      { f with tags := by simpa [st, Sess.size] using ⟨f.tags.1, fun m x => (f.tags.2 m x).1⟩
               keys := by simpa [st, Sess.size] using f.keys, phase := fun _ => by simpa [st] using f.phase, z := by simpa [st] using f.z
               early := by rintro _ ⟨⟩; exact sh
               verdict := fun _ => f.verdict (by omega), products := nofun, cleared := nofun } } ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩)
  rw [List.map_singleton, flat_length (n := 179) fun k _ => by simp [hand_length, GlazeSamples.Check.hashed_length]]
  simp only [Plan.fields, List.map_singleton, sent_handed (hp ▸ pl), hp, List.length_range]
  congr 2; omega

end Refine.GlazeLevers.Session
