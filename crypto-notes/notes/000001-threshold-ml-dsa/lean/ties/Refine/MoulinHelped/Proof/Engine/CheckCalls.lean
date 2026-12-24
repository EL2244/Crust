import Refine.MoulinHelped.Proof.Engine.CheckFlow
import Refine.MoulinHelped.Proof.Engine.Shows
open Common Refine.Moulin Moulin MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The small calls of the check -/
noncomputable section
namespace Refine.Helped.Check
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
abbrev KP := extension.Ext field.Fp 8#usize
abbrev KQ := extension.Ext field.Fq 16#usize
/-- An element of the check's field mod q. -/
abbrev QIs (e : KQ) (v : Kq) : Prop := Ext.ExtIs fqLaws (5 : Fq) e v
theorem d_val : suite.D.val = 8 := by unfold suite.D; rfl
theorem dq_val : suite.DQ.val = 16 := by unfold suite.DQ; rfl
theorem names_p : Ext.Names (7 : Fp) := if_pos rfl
theorem names_q : Ext.Names (5 : Fq) := if_neg (by decide)
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
theorem try_err {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
theorem try_back (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem at_fps {s : Slice U64} {n : ℕ} {f : ℕ → Fp} (h : Fps s.val n f) (i : Usize) (hi : 8 * i.val + 8 ≤ n) :
    extension.Ext.at 8#usize field.Fp.Insts.Moulin_coreFieldScalar s i ⦃ e => KIs e (quadAt f (8 * i.val)) ⦄ := by
  have l := h.1
  refine spec_mono (Ext.at_spec fpLaws (7 : Fp) s i (show 8 * i.val + 8 ≤ _ by omega) fun x hx => ?_) fun e he => ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact (h.at hk).1
  · have e : quadAt f (8 * i.val) = _ := congrArg ofCoords (funext fun c => (h.at (i := 8 * i.val + c.val) (by have := c.isLt; omega)).2.symm)
    rw [e]; exact he
theorem kis_fps {e : KP} {v : Kp} (h : KIs e v) : Fps e.val 8 (nth (Check.coords v)) :=
  Fps.of e.property fun i hi => by
    have hi' : i < 8 := by simpa using hi
    rw [nth, dif_pos hi']; exact h ⟨i, hi'⟩
theorem quadAt_congr {f g : ℕ → Fp} {a b : ℕ} (h : ∀ c < 8, f (a + c) = g (b + c)) : quadAt f a = quadAt g b :=
  congrArg ofCoords (funext fun c => h c c.isLt)
theorem nth_quadAt (f : ℕ → Fp) (a : ℕ) {k : ℕ} (hk : k < 8) : nth (Check.coords (quadAt f a)) k = f (a + k) := by
  simp [nth, hk, quadAt]
theorem quads_at (x : ℕ → Kp) (p : ℕ) {c : ℕ} (hc : c < 8) : flatten x (8 * p + c) = nth (Check.coords (x p)) c := by
  rw [flatten, show (8 * p + c) / 8 = p by omega, nth, dif_pos hc]
  exact congrArg _ (Fin.ext (show (8 * p + c) % 8 = c by omega))
theorem entry_p {s : Slice U64} {n : ℕ} {z : Vals} (h : Fps s.val n fun i => (z i).1) (hn : n ≤ 2 ^ 24) :
    channel.entry field.Fp.Insts.Moulin_coreFieldScalar s ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(false, n)] z ⦄ :=
  entry_spec side_p (holdsIn_p.2 h.holds) (by have := Rust.usize_big; omega)
theorem entry_q {s : Slice U32} {n : ℕ} {z : Vals} (h : HoldsQ s.val n z) (hn : n ≤ 2 ^ 24) :
    channel.entry field.Fq.Insts.Moulin_coreFieldScalar s ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(true, n)] z ⦄ :=
  entry_spec side_q (holdsIn_q.2 h) (by have := Rust.usize_big; omega)
theorem packed_le {v : List U8} {F : Form} {z : Vals} (h : bytes v = MoulinHelped.pack F z) : v.length = F.size := by
  rw [← bytes_length, h, Byte.pack_length]
theorem join_bytes (a : alloc.vec.Vec U8) (b : Slice U8) (h : a.val.length + b.val.length ≤ 2 ^ 30) :
    secret.SecretVec.extend_from_slice moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes a b ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = bytes a.val ++ bytes b.val ⦄ :=
  spec_mono (secret_extend _ (fun _ => rfl) a b (by have := Rust.usize_big; omega)) fun r e => by rw [e, bytes_append]
theorem pack_pair (a b : ℕ) (z : Vals) : MoulinHelped.pack [(false, a), (true, b)] z = MoulinHelped.pack [(false, a)] z ++ MoulinHelped.pack [(true, b)] z := by
  simp only [MoulinHelped.pack, List.append_nil]; simp [skip, span]

theorem quads_spec {s t : Slice U64} {n : ℕ} {f g : ℕ → Fp} (hs : Fps s.val (8 * n) f) (ht : Fps t.val (8 * n) g) (hn : n ≤ 2 ^ 20) :
    engine.quads s t ⦃ r => KsAre (show alloc.vec.Vec KP from r).val n fun m => quadAt f (8 * m) + quadAt g (8 * m) ⦄ := by
  unfold engine.quads engine.quads_loop
  have l := hs.1; have := d_val
  step as ⟨i1, e1⟩
  erw [secret_new, bind_tc_ok]
  step as ⟨i3, e3⟩
  have e3 : i3.val = n := by rw [e3, d_val]; simp [l]
  refine index_loop _ (fun p (o : alloc.vec.Vec KP) => KsAre o.val p fun m => quadAt f (8 * m) + quadAt g (8 * m)) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (by simp [alloc.vec.Vec.with_capacity])⟩ ?_ ?_
  · rintro p it it' o hp k ⟨lo, J⟩
    simp only [engine.quads_loop.body, k, bind_tc_ok]
    refine spec_bind (at_fps hs p (by omega)) fun a ha => spec_bind (at_fps ht p (by omega)) fun b hb =>
      spec_bind (Ext.add_spec fpLaws _ ha hb) fun c hc => spec_bind (secret_push _ o c (by have := Rust.usize_big; omega)) fun o' eo =>
      (spec_ok _).2 ⟨_, rfl, by rw [eo]; simp [lo], fun i hi => ?_⟩
    simp only [eo, List.getElem_append]
    split
    · exact J i _
    · obtain rfl : i = p.val := by simp [eo] at hi; omega
      simp only [List.getElem_singleton]; exact hc
  · intro it it' o k J
    simp only [engine.quads_loop.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e3 ▸ J⟩

variable {G : Setup} {X : Tables} {role : Role} {e : engine.Engine} {t : MoulinHelped.Task G} {i : Party G} {o : PartyState G}
/-- The engine holds its points, whatever claim it carries. -/
abbrev Holds (role : Role) (e : engine.Engine) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) : Prop := Dealt role { e with claim := none } t i o
/-- The sizes of the check of a plain batch or of key generation. -/
structure Fits (t : MoulinHelped.Task G) : Prop where
  sized : Eng.Sized t.plan
  cover : t.plan.products ≤ t.plan.k1 * t.plan.k2
  k : 0 < t.plan.k1 ∧ t.plan.k1 ≤ 2048 ∧ 1 ≤ t.plan.k2 ∧ t.plan.k2 ≤ 3200
  plain : t.plan.count t false = (t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2, 16)
  kept : t.plan.count t true = (t.plan.kept + 8, t.plan.keptModQ + 16)
theorem fits_of (s : Sound t) (h : t.receivers = ∅) : Fits t := by
  have p : 0 < t.plan.products ∧ t.plan.products ≤ 3751936 := by
    have := s.attempts_le
    rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp only [Task.plan, Task.attempts] at * <;> first | omega | (have := s.task.2.2.2.1; omega)
  have k := Plan.k_le t.plan p.1 p.2
  refine ⟨⟨p.1, by omega⟩, (Plan.rounds_ok t.plan p.1 p.2).1, ⟨t.plan.k1_pos, k.2⟩, ?_, ?_⟩ <;> cases t <;>
    first | rfl | exact absurd h (s.task.2.2.2.2.2).ne_empty
theorem deals_spec (h : Holds role e t i o) : engine.Engine.deals_in e ⦃ b => b = decide (Deals role t i) ⦄ := h.deals_in
theorem own_values_spec (h : Holds role e t i o) (n count : Usize)
    (hn : t.plan.signs + t.plan.masks + n.val + count.val ≤ (t.plan.count t false).1) :
    engine.Engine.own_values e n count ⦃ s => if Deals role t i then Fps s.val count.val fun k => own t.plan t i o (n.val + k)
      else s.val = [] ⦄ := by
  unfold engine.Engine.own_values
  have := h.some; have s1 : e.sizes.signs.val = _ := h.sizes.signs; have s2 : e.sizes.masks.val = _ := h.sizes.masks
  have := Rust.usize_big
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  refine spec_bind (deals_spec h) fun c hc => ?_
  by_cases d : Deals role t i
  · simp only [hc, d, decide_true, if_true]
    step as ⟨z, ez⟩
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    erw [secret_deref, bind_tc_ok]
    have ex : x = b := by simpa using ex
    have ey : y = z := by simpa using ey
    subst ex ey
    refine spec_mono (fps_vec_range (h.plainP d) x y count.val ez (by omega)) fun s hs => ?_
    convert hs using 2; rename_i k
    simp only [own, ptsOf, eb, ea, s1, s2, Nat.add_assoc]
  · simp only [hc, d, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    erw [secret_deref, bind_tc_ok]
    have ex : x = 0#usize := by simpa using ex
    have ey : y = 0#usize := by simpa using ey
    subst ex ey
    exact spec_mono (vec_range _ _ _ le_rfl (by simp)) fun s hs => by simpa [List.slice] using hs
variable {ch : channel.Channel} {H : Here G}
/-- The sum of the elements hv less the masks from place n on. -/
theorem masked_spec (hc : ChannelIs role true 0 ch H) (hN : role ≠ .follower → H.Named X) (hk : H.l.task.slots = 0 ∧ H.l.task.receivers = ∅)
    (hr : ch.round.val < 32) (h : Holds role e H.l.task H.l.party H.own) (hs : Slice KP) (n count : Usize) {hv : ℕ → Kp} (hcount : count.val ≤ 2 ^ 16)
    (hh : if Deals role H.l.task H.l.party then KsAre hs.val count.val hv else hs.val = [])
    (hn : H.l.task.plan.signs + H.l.task.plan.masks + n.val + 8 * count.val ≤ (H.l.task.plan.count H.l.task false).1) :
    engine.Engine.masked (X := X.ext) e ch hs n count ⦃ m => ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party →
      (b.sum = H.own.padded H.l.task H.l.party ch.round.val (8 * count.val)
        (flatten fun m => hv m - quadAt (own H.l.task.plan H.l.task H.l.party H.own) (n.val + 8 * m))) →
      PartIs X role H' b [.sum H.l.task.dealers [(false, 8 * count.val)]] m ⦄ := by
  unfold engine.Engine.masked
  have := d_val; have := Rust.usize_big
  have lh : hs.val.length = if Deals role H.l.task H.l.party then count.val else 0 := by split_ifs at hh ⊢; exacts [hh.1, by simp [hh]]
  have lh' : hs.val.length ≤ count.val := by rw [lh]; split <;> omega
  step as ⟨c, ec⟩
  rw [d_val] at ec
  refine spec_bind (own_values_spec h n c (by omega)) fun ms hm => ?_
  step as ⟨c2, ec2⟩
  erw [secret_new, bind_tc_ok]
  set x := flatten fun m => hv m - quadAt (own H.l.task.plan H.l.task H.l.party H.own) (n.val + 8 * m)
  have loop : engine.Engine.masked_loop ⟨0#usize, hs.len⟩ hs ms (alloc.vec.Vec.with_capacity field.Fp c2) ⦃ v =>
      Fps (show alloc.vec.Vec U64 from v).val (8 * hs.val.length) x ⦄ := by
    unfold engine.Engine.masked_loop
    refine index_loop _ (fun p (v : alloc.vec.Vec U64) => Fps v.val (8 * p) x) _ _ _ _ (by simp) (Fps.nil _) ?_ ?_
    · intro p it it' v hp k J
      have hp : p.val < hs.val.length := by simpa using hp
      have d : Deals role H.l.task H.l.party := by by_contra d; simp [lh, d] at hp
      rw [if_pos d] at hh hm
      simp only [engine.Engine.masked_loop.body, k, bind_tc_ok]
      step as ⟨a, ea⟩
      have ha : KIs a (hv p.val) := ea ▸ hh.2 _ hp
      refine spec_bind (at_fps hm p (by omega)) fun b hb => spec_bind (Ext.sub_spec fpLaws _ ha hb) fun u hu => ?_
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (secret_extend _ (fun _ => rfl) v _ (by rw [J.1]; simp; omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ev, Nat.mul_add_one]
      refine J.append (Fps.of (by simp) fun j hj => ?_)
      have hj' : j < 8 := by simpa using hj
      rw [show x (8 * p.val + j) = _ from quads_at _ _ hj', show quadAt (own H.l.task.plan H.l.task H.l.party H.own) (n.val + 8 * p.val) =
        quadAt (fun k => own H.l.task.plan H.l.task H.l.party H.own (n.val + k)) (8 * p.val) from quadAt_congr fun c _ => by rw [Nat.add_assoc]]
      simp only [Array.val_to_slice]
      exact (kis_fps hu).at (i := j) (by simpa using hj')
    · intro it it' v k J
      simp only [engine.Engine.masked_loop.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
  refine spec_bind loop fun v hv' => ?_
  step as ⟨c4, ec4⟩
  rw [d_val] at ec4
  refine spec_mono (engine_summed hc hN ((new_eq_empty hc.group.sound.task).1 hk.2) hr v c4 (by omega) (x := x) ?_) fun m hm' H' b h1 h2 h3 => ec4 ▸ hm' H' b h1 h2 fun j _ => by rw [h3, ec4]
  split_ifs at lh ⊢
  · rwa [ec4, ← lh]
  · exact List.length_eq_zero_iff.1 (by rw [hv'.1, lh])
theorem coin_field_spec (hg : GroupIs ch.group t) {l : Link G} (hl : l.task = t) {form : Slice pack.Vector} {F : Form}
    (hf : List.Forall₂ FormIs form.val F) : engine.coin_field ch form ⦃ c => FieldIs l c (.list F) ⦄ := by
  unfold engine.coin_field
  subst hl
  refine spec_bind hg.dealers_spec fun v hv => plain_spec hg rfl rfl (by rw [deref_val]; exact hv) fun j _ => ?_
  exact List.forall₂_map_right_iff.2 hf

/-! ## Coins -/
variable {l l' : Link G} {d : wire.Landed} {x : Cut G} {common : Bytes}
theorem dealers_facts (s : Sound t) : t.dealers.Nodup ∧ (∀ j ∈ t.dealers, j ∈ partyList t) ∧ (∀ j ∈ t.dealers, j ∈ G.members t.committee) ∧
    t.f + 1 ≤ t.dealers.length ∧ t.dealers.length ≤ 256 := by
  have : t.f + 1 ≤ t.dealers.length := by
    by_cases h : ∀ S key ρ, t ≠ .reshare S key ρ
    · have := s.holders_ge (new_eq h); rw [dealers_eq h, List.length_take, length_sort]; omega
    · push Not at h; obtain ⟨S, key, ρ, rfl⟩ := h; exact s.olds_pos.1
  exact ⟨dealers_nodup t, dealers_sub, fun j hj => s.task.1 (dealers_subset t (List.mem_toFinset.2 hj)), by omega,
    ((dealers_nodup t).length_le_of_subset dealers_sub).trans s.size_le⟩
/-- The opening of vector v of a list in the first field, from the parties ls. -/
theorem opens (T : Tables) {F : Type} {I : field.Scalar F} {b : Bool} [Fact (modulus b).Prime] {L : Laws I (modulus b)} (S : Side L b)
    (hd : LandedIs role l d x common) {g : group.Group} (hg : GroupIs g l.task) {f : MoulinHelped.Field G} (hf : l.fields = [f]) (hl : isListed f)
    {ls : List (Party G)} (hs : ls ⊆ f.senders l.task) (nd : ls.Nodup) (hρ : ∀ j ∈ ls, j ∈ G.members l.task.committee) (hn : l.task.f + 1 ≤ ls.length)
    {v : Usize} {cnt : ℕ} (hv : ∀ j ∈ ls, (f.entry l.task j)[v.val]? = some (b, cnt)) (hc : cnt < 2 ^ 24) {a : ℕ × ℕ}
    (ha : ∀ j ∈ ls, Form.span ((f.entry l.task j).take v.val) = a) (ht : l'.task = l.task) (s u c) (p : Slice Usize) (hp : nats p.val = placesOf l.task ls) :
    open.at_zero I g d 0#usize v p g.f ⦃ Opened L ls.toFinset l.task.f cnt (fun j => skip a ((l'.common x s u c).list j)) cnt (· 0) ⦄ := by
  have sub : ls ⊆ partyList l.task := fun j hj => (hd.ok.senders f (by simp [hf])).2 (hs hj)
  have := at_zero_spec (X := T.ext) (L := L) hg.sound.wide hg (d := d) (n := 0#usize) (v := v) (ls := ls) (cnt := cnt)
    (w := fun j => skip a ((l'.common x s u c).list j)) (fun p hp => spec_mono (hd.rows_spec S (by rw [hf]; rfl) hl hs
      ((nd.length_le_of_subset sub).trans hg.sound.size_le) hp hv ht s u c) fun r hr => ⟨hr.1, hr.2.trans ?_⟩) nd sub hρ p hp g.f (by rw [hg.f]; exact hn) hc
  · rwa [hg.f] at this
  · exact List.flatMap_congr fun j hj => by simp only [ha j hj]
/-- What a coin gives: the element at 0, or the abort. -/
def CoinIs {W K : Type} (R : W → K → Prop) (b : Bool) (t : MoulinHelped.Task G) (n : ℕ) (w : Party G → Vals) (at0 : Vals → K) : core.result.Result W Abort → Prop
  | .Ok e => FitsIn b t.dealers.toFinset t.f n w ∧ ∀ c, OnCurve b t.dealers.toFinset t.f n w c → R e (at0 (c 0))
  | .Err a => a = .Inconsistent ∧ ¬ FitsIn b t.dealers.toFinset t.f n w
theorem coin_spec (T : Tables) (hd : LandedIs role l d x common) (hg : GroupIs ch.group l.task) {M : Form} (hf : l.fields = [.list ((false, 8) :: M)])
    (ht : l'.task = l.task) (s u c) : engine.coin ch d 0#usize ⦃
      CoinIs KIs false l.task 8 (l'.common x s u c).list fun v => (wide v).1 ⦄ := by
  unfold engine.coin
  obtain ⟨a1, -, a3, a4, -⟩ := dealers_facts hg.sound
  refine spec_bind hg.dealers_spec fun v hv => spec_bind (opens T (L := fpLaws) side_p hd hg hf rfl (List.Subset.refl _) a1 a3 a4
    (cnt := 8) (fun _ _ => rfl) (by omega) (a := (0, 0)) (fun _ _ => rfl) ht s u c _ (by rw [deref_val]; exact hv)) fun r hr => ?_
  simp only [show ∀ v : Vals, skip (0, 0) v = v from fun v => funext fun k => by simp [skip]] at hr
  cases r with
  | Err a => rw [try_err, bind_tc_ok]; simp only [try_back]; exact (spec_ok _).2 hr
  | Ok w =>
    rw [try_ok, bind_tc_ok]
    obtain ⟨c0, h0⟩ := hr.1
    refine spec_bind (at_fps (s := w.deref) (by rw [deref_val]; exact (holdsIn_p.1 (hr.2 c0 h0)).fps) 0#usize (by simp)) fun e he =>
      (spec_ok _).2 ⟨hr.1, fun c hc => ?_⟩
    have e1 := (holdsIn_p.1 (hr.2 c0 h0)).fps; have e2 := (holdsIn_p.1 (hr.2 c hc)).fps
    convert he using 1
    exact congrArg ofCoords (funext fun k => by simpa using (e2.2 k k.isLt).2.symm.trans (e1.2 k k.isLt).2)
theorem coin_q_spec (T : Tables) (hd : LandedIs role l d x common) (hg : GroupIs ch.group l.task) (hf : l.fields = [.list [(false, 8), (true, 16)]])
    (ht : l'.task = l.task) (s u c) : engine.coin_q ch d 1#usize ⦃
      CoinIs QIs true l.task 16 (l'.common x s u c).list fun v => (wide v).2 ⦄ := by
  unfold engine.coin_q
  obtain ⟨a1, -, a3, a4, -⟩ := dealers_facts hg.sound
  refine spec_bind hg.dealers_spec fun v hv => spec_bind (opens T (L := fqLaws) side_q hd hg hf rfl (List.Subset.refl _) a1 a3 a4
    (cnt := 16) (fun _ _ => rfl) (by omega) (a := (8, 0)) (fun _ _ => rfl) ht s u c _ (by rw [deref_val]; exact hv)) fun r hr => ?_
  have same (j k) : half true (skip (8, 0) ((l'.common x s u c).list j) k) = half true ((l'.common x s u c).list j k) := by simp [half_skip]
  cases r with
  | Err a => rw [try_err, bind_tc_ok]; simp only [try_back]; exact (spec_ok _).2 ⟨hr.1, by rw [← fitsIn_congr fun j _ k _ => same j k]; exact hr.2⟩
  | Ok w =>
    rw [try_ok, bind_tc_ok]
    obtain ⟨c0, h0⟩ := hr.1
    have h1 := hr.2 c0 h0
    refine spec_bind (Ext.at_spec fqLaws (5 : Fq) w.deref 0#usize (by rw [deref_val, h1.length]; simp) (by rw [deref_val]; exact h1.1))
      fun e he => (spec_ok _).2 ⟨(fitsIn_congr fun j _ k _ => same j k).1 hr.1, fun c hc => ?_⟩
    have h2 := ((holdsIn_iff (h := true) (L := fqLaws)).1 (hr.2 c (hc.congr fun j _ k _ => same j k))).2
    refine (congrArg (QIs e) (?_ : _ = (wide (c 0)).2)).mp he
    refine congrArg coordsq.symm (funext fun k => ?_)
    have := congrArg (·[k.val]?) h2
    simp only [List.getElem?_map, List.getElem?_range (show k.val < 16 from k.isLt), List.getElem?_eq_getElem (show k.val < w.val.length by rw [h1.length]; exact k.isLt),
      Option.map_some, Option.some.injEq] at this
    simp only [deref_val, show ((0#usize : Usize).val) = 0 from rfl, Nat.mul_zero, Nat.zero_add]
    exact this

/-! ## Sums for the test of degrees -/
local instance : Algebra (ZMod (modulus false)) (Extension.Root (7 : Fp) (8#usize : Usize).val) := inferInstanceAs (Algebra Fp _)
local instance : Algebra (ZMod (modulus true)) (Extension.Root (5 : Fq) (16#usize : Usize).val) := inferInstanceAs (Algebra Fq _)
theorem fit_p {r : KP} {ρ : Kp × Kq} (hr : KIs r ρ.1) {first last : Slice U64} (h0 : first.val = []) {n : ℕ × ℕ} {z : Vals}
    (hz : HoldsP last.val (n.1 + 8) z) : open.fit_sum field.Fp.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 8#usize field.Fp.Insts.Moulin_coreFieldScalar) r first last ⦃ v =>
      Fps (show alloc.vec.Vec U64 from v).val 8 fun k => (fitSum n ρ z k).1 ⦄ := by
  obtain ⟨g, e⟩ := (Ext.laws_iff fpLaws (7 : Fp) names_p (by decide)).1 hr
  have hz' := holdsIn_p.2 hz
  refine spec_mono (fit_sum_spec (h := false) (L := fpLaws) (Ext.laws fpLaws (7 : Fp) names_p (by decide)) (by decide) (by decide) r g
    first last (n := n.1) (x := z) (by rw [hz'.length]; simp) (by rw [h0]; exact hz')) fun v hv => ?_
  refine (holdsIn_p.1 ((holdsIn_iff (h := false)).2 ⟨hv.1, hv.2.trans ?_⟩)).fps
  rw [Ext.laws_coords, e]
  exact List.ext_getElem (by simp) fun k h1 _ => by
    have hk : k < 8 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, fitSum, narrow, half, nth, dif_pos hk]; rfl
theorem fit_q {r : KQ} {ρ : Kp × Kq} (hr : QIs r ρ.2) {first last : Slice U32} (h0 : first.val = []) {n : ℕ × ℕ} {z : Vals}
    (hz : HoldsQ last.val (n.2 + 16) z) : open.fit_sum field.Fq.Insts.Moulin_coreFieldScalar
      (extension.Ext.Insts.Moulin_coreFieldElement 16#usize field.Fq.Insts.Moulin_coreFieldScalar) r first last ⦃ v =>
      HoldsQ (show alloc.vec.Vec U32 from v).val 16 (fitSum n ρ z) ⦄ := by
  obtain ⟨g, e⟩ := (Ext.laws_iff fqLaws (5 : Fq) names_q (by decide)).1 hr
  have hz' := holdsIn_q.2 hz
  refine spec_mono (fit_sum_spec (h := true) (L := fqLaws) (Ext.laws fqLaws (5 : Fq) names_q (by decide)) (by decide) (by decide) r g
    first last (n := n.2) (x := z) (by rw [hz'.length]; simp) (by rw [h0]; exact hz')) fun v hv => ?_
  refine holdsIn_q.1 ((holdsIn_iff (h := true)).2 ⟨hv.1, hv.2.trans ?_⟩)
  rw [Ext.laws_coords, e]
  exact List.ext_getElem (by simp) fun k h1 _ => by
    have hk : k < 16 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, fitSum, narrow, half, nth, dif_pos hk]; rfl
end Refine.Helped.Check
