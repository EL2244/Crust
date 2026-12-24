import Refine.GlazeLevers.Proof.Session.Early
/-! # The reply to the early test -/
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
open Finset
open Common (Bytes)
open MoulinUnaided.Wire (Came)

set_option maxRecDepth 8000
theorem columns_less (σ : Sess) (w f) (g : ℕ → ZQ) : ((columns σ w f).mapIdx fun x s => s - g x) =
    (List.range (20 * 2)).map fun i => GlazeSamples.Tags.laneSum (σ.plan.rows + σ.plan.handed) (fun v => (w.lanes[i % 2]!)[v]!) f (i / 2) - g i :=
  List.ext_getElem (by simp [columns]) fun q _ _ => by simp only [columns, List.getElem_mapIdx, List.getElem_map, List.getElem_range]
/-- The digit test of partner k fails. -/
def missed (σ : Sess) (l : Loaded) (w : Early) (dg : Bytes) (m : List (List ZQ × Bytes × Bytes)) (k : ℕ) : Bool :=
  let j := σ.partners[k]!; let p := l.partner j; let u := m[k]!.1
  decide (hashed dg j σ.pairs.party m[k]!.2.1 (((columns σ w (σ.keys.map (·.columns.getD default))[k]!).mapIdx fun x s => s - ((p.digits[x / 2]! : ℤ) : ZQ) * u[3 + x % 2]!) ++
    (List.range 3).map fun e => claimed w e σ.keys[k]!.joined σ.weights[σ.others[k]!]! p.keys.joined - p.digit * u[e]!) ≠ m[k]!.2.2)

variable [Arith.Laws]
theorem less_loop' (z : alloc.vec.Vec I128) {e w r n h Z} (he : EarlyIs e w) (sh : Shaped r n h w) (hz : z.val.map (·.val) = Z) (lz : Z.length = r) (l : Usize) (hl : l.val < 3)
    (a : Std.Array zq.Zq 3#usize) {A O} (ha : AreZ a.val (List.set A l.val O)) : session.Session.test_early_loop0_loop0 ⟨0#usize, z.len⟩ z e.chi a l ⦃ y =>
      AreZ y.val (A.set l.val (O - ∑ k ∈ range r, (w.chi[l.val]!)[k]! * (Z[k]! : ZQ))) ⦄ := by
  obtain ⟨c, ec, hc, lc⟩ := row_is he.1 sh.1 l hl
  have := hc.length
  have lz' : z.val.length = r := by simpa [← hz] using lz
  have lA : A.length = 3 := by simpa using ha.length.symm
  unfold session.Session.test_early_loop0_loop0
  refine index_loop _ (fun i (y : Std.Array zq.Zq 3#usize) => AreZ y.val (A.set l.val (O - ∑ k ∈ range i, (w.chi[l.val]!)[k]! * (Z[k]! : ZQ)))) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro i it it' y hi q t
    have hi : i.val < r := by simpa [lz'] using hi
    simp only [session.Session.test_early_loop0_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair, ec]
    step as ⟨x, back, hx, hback⟩
    have tx := t.get (i := l.val) (by simpa using hl)
    rw [← hx, getElem!_pos _ _ (by simp; omega), List.getElem_set_self] at tx
    step as ⟨u, hu⟩; step as ⟨b, hb⟩
    refine spec_bind (Arith.Laws.from_i128 b) fun c h1 => spec_bind (Arith.Laws.mul (hu ▸ hc.get _) h1) fun d h2 => spec_bind (Arith.Laws.sub_assign tx h2) fun v h3 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback, Array.set_val_eq]
    refine (t.set h3 _).congr ?_
    rw [List.set_set, sum_range_succ, hb, get_of_map (f := fun x : I128 => x.val) hz]; congr 1; ring
  · intro it it' y q t
    simp only [session.Session.test_early_loop0_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lz'] using t⟩
theorem dues_loop [Ext] (ws : alloc.vec.Vec zq.Zq) (K : alloc.vec.Vec session.Macs) {e w r n h} (he : EarlyIs e w) (sh : Shaped r n h w) (few : r ≤ 99) (others : alloc.vec.Vec Usize)
    (z : Std.Array zq.Zq 3#usize) {O : ℕ → ZQ} (hz : AreZ z.val ((List.range 3).map O)) (k : Usize) {j c C}
    (e1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) others k = ok j) (ec : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) ws j = ok c)
    (hc : IsZ c C) (lK : k.val < K.val.length) {F} (hF : AreZ K.val[k.val].joined.val F) (lF : r + 6 ≤ F.length) (y : alloc.vec.Vec zq.Zq) {G} (hy : AreZ y.val G) (ly : G.length = 8192)
    (sent : alloc.vec.Vec zq.Zq) {S} (hs : AreZ sent.val S) (ls : S.length = 5) (u : alloc.vec.Vec zq.Zq) {U} (hu : AreZ u.val U) (lu : U.length ≤ 40) {d D} (hd : IsZ d D) :
    session.Session.test_early_loop1_loop0 ⟨0#usize, session.CLAIMS⟩ ws K e.chi e.back e.lasting e.beta e.lanes others z k y sent u d ⦃ x =>
      AreZ x.1.val ((List.range 3).map fun l => O l + S[l]!) ∧ AreZ x.2.val (U ++ (List.range 3).map fun l => claimed w l F C G - D * S[l]!) ⦄ := by
  have cv := claims_val; have := big_size; have := hs.length
  unfold session.Session.test_early_loop1_loop0
  refine index_loop _ (fun i (x : Std.Array zq.Zq 3#usize × alloc.vec.Vec zq.Zq) => AreZ x.1.val ((List.range 3).map fun l => if l < i then O l + S[l]! else O l) ∧
    AreZ x.2.val (U ++ (List.range i).map fun l => claimed w l F C G - D * S[l]!)) _ _ _ _ (by simp) ⟨by simpa using hz, by simpa using hu⟩ ?_ ?_
  · rintro i it it' ⟨a, v⟩ hi q ⟨t1, t2⟩
    have lv' : v.val.length = U.length + i.val := by simpa using t2.length
    have li : i.val < sent.val.length := by omega
    simp only [session.Session.test_early_loop1_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair, vec_at K k lK, secret_deref, e1, ec, vec_at sent i li]
    refine spec_bind (claim_spec he sh few i (by omega) _ (deref_z hF) lF hc _ (deref_z hy) ly) fun x hx => spec_bind (Arith.Laws.mul hd (hs.get li)) fun d1 h1 =>
      spec_bind (Arith.Laws.sub hx h1) fun d2 h2 => spec_bind (secret_push _ _ _ (by omega)) fun v' ev => ?_
    step as ⟨b, back, hb, hback⟩
    have tb := t1.get (i := i.val) (by simp; omega)
    rw [range_at _ (by omega), if_neg (lt_irrefl _), ← hb] at tb
    refine spec_bind (Arith.Laws.add_assign tb (hs.get li)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ev, range_map_succ, ← List.append_assoc]; exact t2.push h2⟩
    rw [hback, Array.set_val_eq]
    exact (t1.set ho _).congr (lane_step (fun l => O l + S[l]!) ..)
  · rintro it it' ⟨a, v⟩ q ⟨t1, t2⟩
    simp only [session.Session.test_early_loop1_loop0.body, q, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, t1.congr (by rw [cv]; exact lane_end ..), by rw [cv] at t2; exact t2⟩

variable [X : Ext] [Streams.Laws] [Class.Laws] [Packed.Laws] [GlazeSamples.Tags.Laws modQ onQ IsZ] [GlazeSamples.Tags.Joins] [Load.Laws] {s : session.Session} {σ : Sess}
omit X [Streams.Laws] [Packed.Laws] [GlazeSamples.Tags.Laws modQ onQ IsZ] [GlazeSamples.Tags.Joins] [Load.Laws] in
theorem offs_loop (h : SessionIs s σ) (st : σ.stage = 5) {e w} (he : EarlyIs e w) (sh : Shaped σ.plan.rows σ.plan.n σ.plan.handed w) :
    session.Session.test_early_loop0 ⟨0#usize, session.CLAIMS⟩ s.pairs s.plan s.rest s.z s.pads e (Array.repeat 3#usize zq.Zq.ZERO) ⦃ y => y.1 = s.pairs ∧ y.2.1 = e ∧
      AreZ y.2.2.val ((List.range 3).map fun l => joined w.beta (σ.pads.drop (σ.plan.pads * σ.pairs.place)) l + dot w.back[l]! σ.rest -
        ∑ k ∈ range σ.plan.rows, (w.chi[l]!)[k]! * (σ.z[k]! : ZQ)) ⦄ := by
  have f := h.fine; have n := Check.whole f; have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have q := GlazeLasting.Session.PairsIs.at h.pairs
  have := big_size; have sz := f.size; have g := f.plan.2.2.2.1; have ep : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl; have cv := claims_val
  have ld := h.residues.2.2.2.2.length; have lp := f.lasting.2.2.2
  have a1 : σ.plan.pads * (σ.pairs.place + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ pl
  have a2 : σ.plan.pads * σ.size ≤ 646 * 32 := Nat.mul_le_mul (by omega) sz.2
  rw [Nat.mul_succ] at a1; rw [Nat.mul_comm] at lp
  have hz := f.z; rw [if_neg (by omega)] at hz
  have ks := f.keys; rw [if_neg (by omega)] at ks
  unfold session.Session.test_early_loop0
  refine index_loop _ (fun i (y : Std.Array zq.Zq 3#usize) => AreZ y.val ((List.range 3).map fun l => if l < i then joined w.beta (σ.pads.drop (σ.plan.pads * σ.pairs.place)) l +
    dot w.back[l]! σ.rest - ∑ k ∈ range σ.plan.rows, (w.chi[l]!)[k]! * (σ.z[k]! : ZQ) else 0)) _ _ _ _ (by simp) (zero_lanes 3#usize _) ?_ ?_
  · intro i it it' y hi e' t
    obtain ⟨b, eb, hb, lb⟩ := row_is he.2.1 sh.2.1 i (by omega)
    simp only [session.Session.test_early_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, eb, secret_deref]
    refine spec_bind (Sums.pads_spec _ (by rw [← h.plan] at g; exact g)) fun k hk => ?_
    rw [h.plan] at hk
    refine spec_bind (Usize.mul_spec (by rw [hk, q.2.1]; omega)) fun a ea => ?_
    rw [hk, q.2.1] at ea
    step as ⟨u, hu, _⟩
    refine spec_bind (joined_long _ (by rw [deref_val]; exact (powers_three sh.2.2.2.1).1 he.2.2.2.1) u (both := σ.pads.drop (σ.plan.pads * σ.pairs.place))
      (by rw [hu, ea]; exact h.residues.2.2.2.2.drop _) (by rw [sh.2.2.2.1, List.length_drop]; omega) i (by rw [sh.2.2.2.1]; omega)) fun o ho =>
      spec_bind (dot_is _ _ (deref_z hb) (deref_z h.residues.2.2.1) (by omega) (by omega)) fun d hd => spec_bind (Arith.Laws.add ho hd) fun z hz' => ?_
    step as ⟨a', ha⟩
    refine spec_bind (less_loop' s.z he sh h.integers.2.2 hz.1 i (by omega) a' (by rw [ha, Array.set_val_eq]; exact t.set hz' _)) fun y' hy => (spec_ok _).2 ⟨_, rfl, hy.congr ?_⟩
    exact lane_step (fun l => joined w.beta (σ.pads.drop (σ.plan.pads * σ.pairs.place)) l + dot w.back[l]! σ.rest - ∑ k ∈ range σ.plan.rows, (w.chi[l]!)[k]! * (σ.z[k]! : ZQ)) ..
  · intro it it' y e' t
    simp only [session.Session.test_early_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, t.congr (by rw [cv]; exact lane_end ..)⟩
theorem digits_loop {L l} (h : SessionIs s σ) (st : σ.stage = 5) (hl : IsLoaded L l) (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party)
    (dg : Std.Array U8 64#usize) (i1) {e w} (he : EarlyIs e w) (sh : Shaped σ.plan.rows σ.plan.n σ.plan.handed w) (ms : alloc.vec.Vec _) {m} (hm : MessagesAre ms.val m)
    (lm : m.length = σ.others.length ∧ ∀ y ∈ m, y.1.length = 5 ∧ y.2.1.length = 83) (others partners : alloc.vec.Vec Usize) (ho : nats others.val = σ.others)
    (hq : nats partners.val = σ.partners) (failed : alloc.vec.Vec U64) (lf : failed.val.length = σ.others.length) (o : Std.Array zq.Zq 3#usize) {O : ℕ → ZQ} (hO : AreZ o.val ((List.range 3).map O)) :
    session.Session.test_early_loop1 ⟨0#usize, partners.len⟩ s.pairs s.plan s.load s.sid s.weighed i1 s.draws s.vectors s.weights s.keyed
      s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix none s.pads s.held s.tags s.keys s.verdict s.spent L dg ms e others partners failed o ⦃ r =>
      let bad := (List.range m.length).map (missed σ l w (bytes dg.val) m); let y := σ.erase 0 (σ.plan.first 0) 0 6
      ∃ W P H T K V L', r = (.Ok W, s.pairs, s.plan, s.load, s.sid, s.weighed, 6#u8, s.draws, s.vectors, s.weights, s.keyed, s.rest, s.ct, s.phase, s.slots, s.products, s.y,
          s.z, s.matrix, none, P, H, T, K, V, s.spent, L') ∧ IsWrite W (l.mark σ.partners bad).1 ∧ IsLoaded L' (l.mark σ.partners bad).2 ∧ AreZ P.val y.pads ∧
        List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) H.val y.held ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) T.val y.tags ∧
        List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) K.val (y.keys.map cleared) ∧ (V.val[0]!.val = 0 ↔ ∀ x < 3, O x + (m.map (·.1[x]!)).sum = 0) ∧ (V.val[1]!.val = 0 ↔ true ∉ bad) ⦄ := by
  have hp := h.pairs; have f := h.fine; have g := f.plan.2.2.2.1; have eh : σ.plan.handed = 8 + 10 * σ.plan.groups := rfl; have rs := sess_small σ; have cv := claims_val
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have cn := others_count pl; have lo := GlazeLasting.Session.nats_length ho; have lq := GlazeLasting.Session.nats_length hq; have sz := f.size
  have lP : σ.partners.length = σ.others.length := by simp [Sess.partners]
  have ks := f.keys; rw [if_neg (by omega)] at ks
  have := big_size; have := tossed_val; have := columns_20; have l1 := hm.length_eq; have l2 := ks.1
  unfold session.Session.test_early_loop1
  refine index_loop _ (fun i (r : alloc.vec.Vec session.Macs × Std.Array U64 2#usize × alloc.vec.Vec U64 × Std.Array zq.Zq 3#usize) =>
      List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) r.1.val ((σ.keys.take i).map cleared ++ σ.keys.drop i) ∧
      (r.2.1.val[1]!.val = 0 ↔ ∀ k < i, missed σ l w (bytes dg.val) m k = false) ∧ r.2.2.1.val.length = σ.others.length ∧
      (∀ k < i, decide (r.2.2.1.val[k]!.val ≠ 0) = missed σ l w (bytes dg.val) m k) ∧ AreZ r.2.2.2.val ((List.range 3).map fun x => O x + ((m.take i).map (·.1[x]!)).sum)) _ _ _ _ (by simp)
    ⟨by simpa using h.macs.2, by simpa using h.verdict.2.2 (f.verdict (by omega)), lf, by simp, by simpa using hO⟩ ?_ ?_
  · rintro i it it' ⟨K, v, u, z⟩ hi e' ⟨h0, h1, h2, h3, h4⟩
    have hi : i.val < σ.others.length := by simp at hi; omega
    have at' := others_at hi
    dsimp only at h0 h1 h2 h3 h4
    have lp : i.val < partners.val.length := by omega
    have ep : partners.val[i.val].val = σ.partners[i.val]! := nats_get hq _
    obtain ⟨j, _, e1, -, ej, -⟩ := Check.array_at h ho i hi at'.1
    obtain ⟨c, ec, hc⟩ := Check.weight_at h j (ej ▸ at'.1)
    obtain ⟨lt, tb, e3, htb, hjn, next⟩ := take_table h0 (by omega) fun m x => (ks.2.1 m x).2 (by omega)
    have lJ := (ks.2.1 σ.keys[i.val]! (by rw [getElem!_pos σ.keys _ (by omega)]; exact List.getElem_mem _)).1
    have lM : i.val < ms.val.length := by omega
    have hM := rel_get hm lM
    have sM := lm.2 m[i.val]! (by rw [getElem!_pos m _ (by omega)]; exact List.getElem_mem _)
    simp only [session.Session.test_early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair, lift, vec_at partners i lp, vec_at ms i lM]
    generalize partners.val[i.val] = p at ep ⊢
    generalize ms.val[i.val] = M at hM ⊢
    obtain ⟨sent, by', hash⟩ := M
    obtain ⟨a1, a2, a3⟩ := hM
    dsimp only at a1 a2 a3
    have ls := a1.length
    refine spec_bind (toward_part hl hp inside own at'.1 at'.2 p (ep.trans (partners_at hi))) fun ⟨_, on⟩ ⟨_, g2, _, g4, g5⟩ => ?_
    simp only [bind_tc_ok, Std.uncurry_apply_pair, vec_mut K i lt, core.option.Option.take, e3, secret_deref, secret_new, secret_mut, core.option.Option.ok_or, branch_ok]
    have : glaze_lasting_samples.params.TOSSED.val * glaze_lasting_samples.params.COLUMNS.val = 40 := by rw [tossed_val, columns_20]
    step as ⟨n1, _⟩; step as ⟨n2, _⟩; step as ⟨t, ht, _⟩
    have ht : GlazeSamples.Tags.Holds IsZ t.val 2 fun x => m[i.val]!.1[3 + x]! := by
      have := holds_of (a1.drop 3)
      rw [ht, cv, show (m[i.val]!.1.drop 3).length = 2 by rw [List.length_drop, sM.1]] at *
      simpa [List.getElem!_eq_getElem?_getD, Nat.add_comm] using this
    refine spec_bind (GlazeSamples.Tags.Laws.expected (I := modQ) (k := onQ) (Is := IsZ) _ _ t (by omega) (by norm_num) htb (lanes_of he sh) (smalls_of g2 g4) ht) fun x hx => ?_
    have hx := are_of hx
    have lx : x.val.length = 40 := by simpa using hx.length
    refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp [alloc.vec.Vec.with_capacity, lx]; omega)) fun x1 hx1 => ?_
    have hx1 : x1.val = x.val := by simpa [alloc.vec.Vec.with_capacity] using hx1
    refine spec_bind (GlazeSamples.Tags.Joins.digit_q _ (smalls_of g2 g4)) fun d hd => ?_
    refine spec_bind (dues_loop s.weights _ he sh (by omega) others z h4 i e1 ec hc (by simpa using lt) (F := σ.keys[i.val]!.joined) (by simpa using hjn) (by omega) _ g2.2.2 g5.2.2
      sent a1 sM.1 x1 (hx1 ▸ hx) (by simp) hd) ?_
    rintro ⟨z', x2⟩ ⟨hz', hx2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Streams.Laws.own hp) fun me hme => ?_
    have lb : by'.val.length = 83 := by rw [← bytes_length, a2, sM.2]
    refine spec_bind (hashed_spec dg p me _ _ (deref_z hx2) (by simp [lb]) (by simp)) fun hs hhs => spec_bind (Packed.Laws.differ hs _) fun df hdf => ?_
    have key : decide (df.val ≠ 0) = missed σ l w (bytes dg.val) m i.val := by
      rw [hhs, deref_val, deref_val, a2, a3, ep, hme, ej] at hdf
      simp only [missed, ne_eq, hdf, columns_less]
      rfl
    step as ⟨_, back, _, hback⟩
    step as ⟨t', et⟩
    · simp [hback]; omega
    obtain rfl : t' = df := by simp [et, hback]
    step as ⟨q, eq⟩; step as ⟨v', ev⟩
    refine ⟨_, rfl, next, ?_, by simp [hback, h2], fun k hk => ?_, hz'.congr (List.map_congr_left fun x _ => ?_)⟩
    · have : v'.val[1]! = q ||| t' := by have two : v.val.length = 2 := v.property; rw [ev]; simp [two]
      rw [this, UScalar.val_or, Nat.or_eq_zero_iff, Nat.forall_lt_succ_right, ← h1, ← key, eq, getElem!_pos v.val 1 (by scalar_tac)]; simp
    · by_cases c : k = i.val
      · subst c; simpa [hback, h2, hi] using key
      · rw [← h3 k (by omega)]
        simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
    · rw [List.take_add_one, List.getElem?_eq_getElem (show i.val < m.length by omega), getElem!_pos m _ (by omega), List.map_append, List.sum_append, add_assoc]; simp
  · rintro it it' ⟨K, v, u, z⟩ e' ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    rw [show partners.len.val = σ.others.length by simp; omega] at h0 h1 h3 h4
    rw [List.take_of_length_le lm.1.le] at h4
    simp only [session.Session.test_early_loop1.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Sums.first_spec _ 0#usize (by simp)) fun n hn => ?_
    have hn : n.val = σ.plan.first 0 := h.plan ▸ hn
    have hn' : n.val = σ.plan.rows + 8 := hn
    refine spec_bind (erase_spec (s := { s with stage := i1, early := none, keys := K, verdict := v }) (σ := { σ with keys := σ.keys.map cleared }) (n := σ.plan.rows + σ.plan.handed) hp h.plan g h.residues.2.2.2.2 f.lasting.2.2.2 h.held h.macs.1
      (all_cleared (by omega) h0) ⟨by have := f.held.1; have := f.tags.1; dsimp only; omega, by have := f.held.1; simp; omega⟩
      ⟨f.held.2, fun m q => (f.tags.2 m q).1, List.forall_mem_map.2 fun m q => (ks.2.1 m q).1⟩ 0#usize n 0 6 (by simp; omega) (by simp) (by dsimp only; omega)
      (by simp [Plan.pads])) ?_
    rintro _ ⟨P, H, T, K', rfl, g1, g2, g3, g4⟩
    rw [hn] at g1 g2 g3 g4
    have lane (x : Usize) (hx : x.val < 3) : z.index_usize x ⦃ y => IsZ y (O x.val + (m.map (·.1[x.val]!)).sum) ⦄ :=
      spec_mono (Array.index_usize_spec z x (by simpa using hx)) fun y hy => by have := h4.get (i := x.val) (by simpa using hx); rwa [range_at _ hx, ← hy] at this
    refine spec_bind (lane 0#usize (by simp)) fun z0 q0 => spec_bind (Arith.Laws.any q0) fun n0 a0 => spec_bind (lane 1#usize (by simp)) fun z1 q1 => spec_bind (Arith.Laws.any q1) fun n1 a1 => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (lane 2#usize (by simp)) fun z2 q2 => spec_bind (Arith.Laws.any q2) fun n2 a2 => ?_
    generalize ean : n0 ||| n1 ||| n2 = an
    have han : an.val = 0 ↔ ∀ x < 3, O x + (m.map (·.1[x]!)).sum = 0 := by
      rw [← ean, UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, a0, a1, a2, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]; simp
    simp only [secret_mut, secret_deref, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v', ev⟩
    have eF : u.deref.val.map (fun x : U64 => decide (x.val ≠ 0)) = (List.range m.length).map (missed σ l w (bytes dg.val) m) := by
      rw [deref_val, lm.1]; exact map_of_get h2 h3
    refine spec_bind (Load.Laws.mark partners.deref u.deref hl (fun j hj => ?_) (by simp; omega)) fun ⟨wr, L'⟩ hmark => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have : j.val ∈ σ.partners := hq ▸ List.mem_map_of_mem (by simpa using hj)
      obtain ⟨a, ha, e⟩ := List.mem_map.1 this
      have := (others_mem.1 ha).1
      exact e ▸ hp.2.2.1 _ (by rw [getElem!_pos σ.pairs.set a this]; exact List.getElem_mem _)
    rw [eF, deref_val, hq] at hmark
    have two : v.val.length = 2 := v.property
    refine ⟨wr, P, H, T, K', v', L', rfl, hmark.1, hmark.2, g1, g2, g3, by simpa [Sess.erase, cleared, Function.comp_def] using g4, ?_, ?_⟩
    · rw [show v'.val[0]! = an by rw [ev]; simp [two], han]
    · rw [show v'.val[1]! = v.val[1]! by rw [ev]; simp, h1, ← lm.1]; simp

variable (w : Words64)
include w
theorem testEarly_law {L l} (dg : Std.Array U8 64#usize) {Y y} (i : Usize) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l)
    (hy : Came Y y σ.size i.val (σ.plan.fields .early)) :
    Runs (s.test_early L dg Y i) (testEarly σ l (bytes dg.val) y i.val).run fun r y =>
      Goes σ 6 (fun w x => IsWrite w x.1 ∧ IsLoaded r.2.2 x.2 ∧ ∃ failed, x = l.mark σ.partners failed) r.1 r.2.1 y ∧ ∀ e, y = .error e → r.2.2 = L := by
  have f := h.fine; have n := Check.whole f; have pl : σ.pairs.place < σ.size := h.pairs.2.2.2.2.1; have cn := others_count pl; have q := GlazeLasting.Session.PairsIs.at h.pairs
  have := big_size; have sz := f.size; have := tossed_val; have g := f.plan.2.2.2.1; have ep : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl; have cv := claims_val
  unfold session.Session.test_early testEarly
  refine turn_gate h.numbers.2.1 5#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 5 := st
  refine gate (spec_mono (admitted_spec (s := ended s) h.pairs h.numbers.1 hl) fun _ => alike_of) (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun _ _ ad _ => ?_
  obtain ⟨same, inside⟩ := admits_inside ad
  refine Runs.step (spec_mono (MoulinUnaided.Wire.private_spec (wide_of w) hy.landed (List.getElem?_eq_some_iff.1 (hy.fits 0 _ rfl).1).1) fun x hx => Runs.step ?_)
  step as ⟨c, ec⟩
  have rd := read_spec (s := ended s) (σ := σ) h.pairs session.EARLY dg x c (by omega)
  rw [hx, show c.val = 5 by omega, early_val] at rd
  refine gate rd (fun e _ => by simp [residual_err, stopped h.plan, ended]) fun ms m hm' hm => ?_
  have lm := read_shape hm'
  simp only [ended]
  refine gate (due_alike h.early) (fun e _ => by simp [residual_err, stopped h.plan]) fun e W hW he => ?_
  have sh : Shaped σ.plan.rows σ.plan.n σ.plan.handed W := f.early W (due_ok hW)
  have ks := f.keys; rw [if_neg (by omega)] at ks
  rw [tables_ok fun m x => (ks.2.1 m x).2 (by omega), go_ok]
  refine Runs.some (spec_bind (others_spec (σ := σ) h.pairs) fun o ho => spec_bind (partners_spec (σ := σ) h.pairs) fun ps hps => ?_)
  have lP : ps.val.length = σ.others.length := by simpa [Sess.partners] using GlazeLasting.Session.nats_length hps
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z0 ⟨_, lz⟩ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (offs_loop h st he sh) ?_
  rintro ⟨p', e', o2⟩ ⟨ep', ee', h2⟩
  obtain rfl : e = e' := ee'.symm
  subst ep'
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (digits_loop h st hl inside (on same.symm) dg _ he sh ms hm lm o ps ho hps z0 (by simpa [lP] using lz) o2 h2) ?_
  rintro _ ⟨wr, P, H, T, K, V, L', rfl, g1, g2, g3, g4, g5, g6, g7, g8⟩
  have fe := erase_fine f 0 (σ.plan.first 0) 0 6
  refine (spec_ok _).2 ⟨went ⟨g1, g2, _, rfl⟩
    { h with
      numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, early := .none, held := g4, macs := ⟨g5, g6⟩, verdict := ⟨?_, ?_⟩
      residues := ⟨h.residues.1, h.residues.2.1, h.residues.2.2.1, h.residues.2.2.2.1, g3⟩
      fine := { fe with
        tags := ⟨fe.tags.1, fun m x => ⟨(fe.tags.2 m x).1, nofun⟩⟩
        keys := by simpa [Sess.erase, Sess.size, blank_length] using ⟨ks.1, fun m x => (ks.2.1 m x).1, ks.2.2⟩
        phase := fun _ => by simpa [st, Sess.erase] using f.phase
        z := by simpa [st, Sess.erase] using f.z
        early := nofun, verdict := nofun, products := nofun, cleared := nofun } } ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, nofun⟩
  · dsimp only
    rw [g7, decide_eq_false_iff_not, not_exists]
    refine forall_congr' fun x => ?_
    rw [not_and, not_not]
    refine imp_congr_right fun _ => ?_
    constructor <;> intro c <;> linear_combination c
  · dsimp only
    rw [g8, decide_eq_false_iff_not]; rfl

end Refine.GlazeLevers.Session
