import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Core.Proof.Shamir.SpecDivide
import Refine.MoulinHelped.Core.Proof.Shamir.SpecOpen
import Refine.MoulinHelped.Proof.Channel.Base
import Refine.MoulinMajority.Proof.Open.Opened
import Rust.MoulinMajority.Funs.Open
open Refine.Moulin MoulinMajority MoulinHelped
/-! # Openings: tests of fit, lists and spreads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {t : MoulinHelped.Task G} {g : group.Group} [X : moulin_majority.Ext] {F : Type} {I : field.Scalar F} {h : Bool}
  [Fact (modulus h).Prime] {L : Laws I (modulus h)}

/-- Vector v of the entries of the parties ls in field n of the reply holds cnt values, those of w. -/
def RowsAre (L : Laws I (modulus h)) (d : wire.Landed) (n v : Usize) (t : MoulinHelped.Task G) (ls : List (Party G)) (cnt : ℕ) (w : Party G → Vals) : Prop :=
  ∀ p : Slice Usize, nats p.val = placesOf t ls →
    wire.Landed.rows I d n v p ⦃ r => Goods L r.val ∧ r.val.map L.val = rowsL h ls cnt w ⦄
/-- An opening passes exactly when the n columns fit, and then gives cnt values, which out reads from the coefficients of
any polynomials through the points. -/
def Opened (L : Laws I (modulus h)) (s : Finset (Party G)) (f n : ℕ) (w : Party G → Vals) (cnt : ℕ) (out : (ℕ → Vals) → Vals)
    (r : core.result.Result (alloc.vec.Vec F) Abort) : Prop := match r with
  | .Ok v => FitsIn h s f n w ∧ ∀ c, OnCurve h s f n w c → HoldsIn L h v.val cnt (out c)
  | .Err a => a = .Inconsistent ∧ ¬ FitsIn h s f n w

omit X [Fact (modulus h).Prime] in
theorem max_64 (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
omit X [Fact (modulus h).Prime] in
theorem committee_le (hG : G.Ok) {ls : List (Party G)} (nd : ls.Nodup) {ρ} (hρ : ∀ j ∈ ls, j ∈ G.members ρ) : ls.length ≤ 128 := by
  rw [← List.toFinset_card_of_nodup nd]
  simpa using Finset.card_le_card_of_injOn G.point (t := Icc 1 128) (fun a _ => Finset.mem_coe.2 (mem_Icc.2 (hG.1 a)))
    fun a ha b hb e => point_injOn hG ρ (hρ a (by simpa using ha)) (hρ b (by simpa using hb)) e
omit X in
/-- Fit::open on rows of n values for the parties ls. -/
theorem open_rows [moulin_core.Ext] (hw : System.Platform.numBits = 64) {ls : List (Party G)} (h128 : ls.length ≤ 128) {f n w} (hf : f + 1 ≤ ls.length)
    (hn : n < 2 ^ 24) {ws : List (List (ZMod (modulus h)))} (hws : ws.length ≤ f + 1) {fit : shamir.Fit F}
    (hfit : FitIs L fit (FitL.new (ls.map G.point) f ws)) (rows : Slice F) (hg : Goods L rows.val) (hv : rows.val.map L.val = rowsL h ls n w) :
    shamir.Fit.open I fit rows ⦃ o => (o.map fun v => v.val.map L.val) = (FitL.new (ls.map G.point) f ws).open (rowsL h ls n w) ∧
      ∀ v ∈ o, Goods L v.val ⦄ := by
  have mx := max_64 hw
  have hp : fit.parties.val = ls.length := by rw [hfit.1]; simp [FitL.new]
  have ho : fit.opens.val = ws.length := hfit.2.1
  have hl : rows.val.length = n * ls.length := by rw [← List.length_map L.val, hv, rowsL_length]
  have hwl : fit.weights.val.length ≤ ls.length := by
    have := congrArg List.length hfit.2.2.1
    simp only [List.length_map, FitL.new, List.length_append, List.length_drop, numL] at this
    omega
  have b1 : n * ls.length ≤ 2 ^ 24 * 128 := Nat.mul_le_mul hn.le h128
  have b2 : n * ls.length * fit.weights.val.length ≤ 2 ^ 24 * 128 * 128 := Nat.mul_le_mul b1 (by omega)
  rw [← hv]
  exact points_Fit_open_spec L fit _ hfit rows hg (by omega) (by omega) (by omega)
    (by rw [hp, hl, Nat.mul_div_cancel _ (by omega)]) (by omega) (by rw [hl]; omega)
omit X [Fact (modulus h).Prime] in
theorem opened_of {ls : List (Party G)} {f n w cnt} {out : (ℕ → Vals) → Vals} {O : Option (List (ZMod (modulus h)))}
    (h1 : O = none ↔ ¬ FitsIn h ls.toFinset f n w)
    (h2 : ∀ v ∈ O, ∀ c, OnCurve h ls.toFinset f n w c → v = (List.range cnt).map fun k => half h (out c k))
    {o : Option (alloc.vec.Vec F)} (e : (o.map fun v => v.val.map L.val) = O) (hg : ∀ v ∈ o, Goods L v.val) :
    Opened L ls.toFinset f n w cnt out (match o with | none => .Err .Inconsistent | some v => .Ok v) := by
  cases o with
  | none => exact ⟨rfl, h1.1 e.symm⟩
  | some v => exact ⟨by_contra fun a => (by rw [h1.2 a] at e; cases e), fun c hc => holdsIn_iff.2 ⟨hg v rfl, h2 _ e.symm c hc⟩⟩

/-- A copy of a value is the value, in the instance that wiping carries. -/
def Copies (I : field.Scalar F) : Prop := ∀ a, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone a = ok a
omit X in
theorem copies_p : Copies field.Fp.Insts.Moulin_coreFieldScalar := fun _ => rfl
omit X in
theorem copies_q : Copies field.Fq.Insts.Moulin_coreFieldScalar := fun _ => rfl
omit X [Fact (modulus h).Prime] in
theorem Copies.extend (C : Copies I) (v : alloc.vec.Vec F) (s : Slice F) (hl : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice I.zeroizeDefaultIsZeroesInst v s ⦃ r => alloc.vec.Vec.val r = v.val ++ s.val ⦄ := by
  unfold secret.SecretVec.extend_from_slice secret.SecretVec.room
  simp only [bind_tc_ok]
  exact spec_bind (extend_spec' _ C v s hl) fun r e => (spec_ok _).2 e
omit X [Fact (modulus h).Prime] in
theorem to_vec_any {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ v => v.val = s.val ⦄ := by
  step as ⟨v, e⟩
  rw [e]; rfl

theorem at_zero_spec (hw : System.Platform.numBits = 64) (hg : GroupIs g t) {d n v} {ls : List (Party G)} {cnt w} (hr : RowsAre L d n v t ls cnt w)
    (nd : ls.Nodup) (hl : ∀ j ∈ ls, j ∈ partyList t) {ρ} (hρ : ∀ j ∈ ls, j ∈ G.members ρ) (p : Slice Usize) (hp : nats p.val = placesOf t ls)
    (deg : Usize) (hf : deg.val + 1 ≤ ls.length) (hc : cnt < 2 ^ 24) :
    open.at_zero I g d n v p deg ⦃ Opened L ls.toFinset deg.val cnt w cnt (· 0) ⦄ := by
  unfold open.at_zero
  refine spec_bind (hg.points_spec hl hp) fun v1 e1 => ?_
  have l1 : v1.val.length = ls.length := by simpa using congrArg List.length e1
  refine spec_bind (points_Fit_at_zero_spec L v1.deref deg (by rw [deref_val]; omega)) fun fit hfit => ?_
  rw [deref_val, show v1.val.map (·.val) = ls.map G.point from e1] at hfit
  refine spec_bind (hr p hp) fun rows ⟨g1, g2⟩ => ?_
  refine spec_bind (open_rows (w := w) hw (committee_le hg.sound.setup nd hρ) hf hc (by simp) hfit rows.deref (by rwa [deref_val]) (by rwa [deref_val])) fun o ⟨e, hgo⟩ => ?_
  have A := atZero_open (h := h) (n := cnt) (w := w) hg.sound.setup nd hρ hf
  have := opened_of (L := L) (out := (· 0)) A.1 A.2 e hgo
  cases o <;> exact (spec_ok _).2 this
omit X [Fact (modulus h).Prime] in
theorem olds_facts (s : Sound t) : t.partyList.Nodup ∧ (∀ j ∈ t.partyList, j ∈ partyList t) ∧ (∀ j ∈ t.partyList, j ∈ G.members t.committee) ∧
    t.f + 1 ≤ t.partyList.length ∧ t.partyList.toFinset = t.parties := by
  have := f_lt s.setup s.task
  refine ⟨sort_nodup _ _, fun j hj => List.mem_append_left _ hj, fun j hj => s.task.1 (by simpa [Task.partyList] using hj), ?_, sort_toFinset _ _⟩
  rw [Task.partyList, length_sort]; omega
variable {role early skew} {ch : channel.Channel} {H : Here G}
theorem listed_spec (hw : System.Platform.numBits = 64) (hc : GroupIs ch.group t) {d v cnt w} (hr : RowsAre L d 0#usize v t t.partyList cnt w) (hn : cnt < 2 ^ 24) :
    open.listed I ch d v ⦃ Opened L t.parties t.f cnt w cnt (· 0) ⦄ := by
  obtain ⟨a, b, c, e, f⟩ := olds_facts hc.sound
  unfold open.listed
  refine spec_bind (hc.olds_spec) fun v1 e1 => ?_
  rw [← f, ← hc.f]
  exact at_zero_spec hw hc hr a b c v1.deref (by rwa [deref_val]) _ (by rw [hc.f]; exact e) hn
omit X [Fact (modulus h).Prime] in
theorem groups_eq (t : MoulinHelped.Task G) (n : ℕ) : t.groups n = groupsN n t.f := (groupsN_eq_per ..).symm
omit X [Fact (modulus h).Prime] in
theorem groups_bounds (t : MoulinHelped.Task G) (n : ℕ) : t.groups n ≤ n ∧ n ≤ t.groups n * (t.f + 1) := by
  rw [groups_eq]
  refine ⟨by_contra fun a => ?_, by_contra fun a => ?_⟩
  · have := PointsSym.lt_groupsN.1 (show n < groupsN n t.f by omega); nlinarith
  · exact absurd (PointsSym.lt_groupsN.2 (show (t.f + 1) * groupsN n t.f < n by rw [Nat.mul_comm]; omega)) (lt_irrefl _)
/-- The count values of a long vector, from the listed symbols. -/
theorem gathered_in_spec (hw : System.Platform.numBits = 64) (hc : GroupIs ch.group t) {d v w} (count : Usize) (hn : count.val < 2 ^ 24)
    (hr : RowsAre L d 0#usize v t t.partyList (t.groups count.val) w) :
    open.gathered_in I ch d v count ⦃ Opened L t.parties t.f (t.groups count.val) w count.val fun c k => c (k % (t.f + 1)) (k / (t.f + 1)) ⦄ := by
  obtain ⟨a, b, c, e, f⟩ := olds_facts hc.sound
  have h128 := committee_le hc.sound.setup a c
  have mx := max_64 hw
  have gl := groups_bounds t count.val
  have l1 : ch.group.old.val.length = t.partyList.length := by simpa using congrArg List.length hc.old
  unfold open.gathered_in
  refine spec_bind (points_Fit_coefficients_spec L ch.group.old.deref ch.group.f (by rw [deref_val, hc.f]; omega)
    (by rw [hc.f]; omega)) fun fit hfit => ?_
  rw [deref_val, show ch.group.old.val.map (·.val) = t.partyList.map G.point from hc.old, hc.f] at hfit
  refine spec_bind (hc.olds_spec) fun v1 e1 => ?_
  refine spec_bind (hr v1.deref (by rwa [deref_val])) fun rows ⟨g1, g2⟩ => ?_
  refine spec_bind (open_rows (n := t.groups count.val) (w := w) hw h128 e (by omega) (by simp [coefL]) hfit rows.deref (by rwa [deref_val]) (by rwa [deref_val])) fun o ⟨eo, hgo⟩ => ?_
  have A := coefficients_open (h := h) (n := t.groups count.val) (w := w) hc.sound.setup a c e
  have := opened_of (L := L) (out := fun c k => c (k % (t.f + 1)) (k / (t.f + 1))) A.1 A.2 eo hgo
  rw [f] at this
  cases o with
  | none => exact (spec_ok _).2 this
  | some vals =>
    obtain ⟨fits, hv⟩ := this
    have lv : vals.val.length = t.groups count.val * (t.f + 1) := let ⟨c, hc⟩ := fits; (hv c hc).length
    dsimp only
    step as ⟨s3, e3⟩
    refine spec_bind (to_vec_any _ L.clone s3) fun v3 e4 => (spec_ok _).2 ⟨fits, fun c hc => ?_⟩
    obtain ⟨g3, g4⟩ := holdsIn_iff.1 (hv c hc)
    have : v3.val = vals.val.take count.val := by rw [e4, e3]; simp [List.slice]
    rw [holdsIn_iff, this]
    exact ⟨fun y hy => g3 y (List.mem_of_mem_take hy), by rw [List.map_take, g4, ← List.map_take, List.take_range, min_eq_left gl.2]⟩
theorem gathered_spec (hw : System.Platform.numBits = 64) (hc : GroupIs ch.group t) {d w} (count : Usize) (hn : count.val < 2 ^ 24)
    (hr : RowsAre L d 0#usize 0#usize t t.partyList (t.groups count.val) w) :
    open.gathered I ch d count ⦃ Opened L t.parties t.f (t.groups count.val) w count.val fun c k => c (k % (t.f + 1)) (k / (t.f + 1)) ⦄ :=
  gathered_in_spec hw hc count hn hr
omit X [Fact (modulus h).Prime] in
theorem symbol_form_spec (S : Side L h) (hg : GroupIs g t) (count : Usize) :
    open.symbol_form I g count ⦃ v => FormIs v (h, t.groups count.val) ⦄ := by
  obtain ⟨a, -, c, e, -⟩ := olds_facts hg.sound
  have h128 := committee_le hg.sound.setup a c
  unfold open.symbol_form
  refine spec_bind (points_groups_spec count g.f (by rw [hg.f]; scalar_tac)) fun i hi => ?_
  rw [groups_eq, ← hg.f, ← hi]
  exact S.of_spec i
omit X [Fact (modulus h).Prime] in
theorem entry_role (S : Side L h) {role : Role} {points : Slice F} {n z}
    (hp : if role = .follower then points.val = [] else HoldsIn L h points.val n z) (hn : n < 2 ^ 24) :
    channel.entry I points ⦃ r => role ≠ .follower → bytes (show alloc.vec.Vec U8 from r).val = MoulinHelped.pack [(h, n)] z ⦄ := by
  split_ifs at hp with r
  · exact spec_mono (entry_spec (n := 0) (z := 0) S (by rw [hp]; exact ⟨by simp, rfl⟩) (by simp)) fun _ _ a => absurd r a
  · exact spec_mono (entry_spec S hp (by have := usize_big; omega)) fun _ e _ => e
omit X [Fact (modulus h).Prime] in
theorem message_one (T : Tables) {role : Role} {H : Here G} {b : Message G} {f : MoulinHelped.Field G} (hf : H.l.fields = [f]) {c : wire.Field}
    (hc : FieldIs H.l c f) {e : alloc.vec.Vec U8} (he : role ≠ .follower → H.l.party ∈ f.senders H.l.task → bytes e.val = H.entryAt T b f) :
    channel.single c e ⦃ m => MessageIs T role H b m ⦄ :=
  spec_mono (single_spec c e) fun m ⟨m1, m2⟩ =>
    ⟨by rw [FieldsAre, m1, hf]; exact .cons hc .nil, by rw [m2, hf]; exact .cons he .nil⟩
omit X in
theorem echo_entry (t : MoulinHelped.Task G) (j : Party G) (w s s' f) : (Field.echo w s s' f [] : MoulinHelped.Field G).entry t j = f := by
  simp only [Field.entry, ite_self, List.append_nil]
omit X in
theorem keepers_plain (hk : t.slots = 0) : t.holders = t.parties := by
  rcases t with _ | ⟨S, key, a, _ | k, w⟩ | _
  exacts [rfl, rfl, absurd hk (by simp [Task.slots]), rfl]
omit X in
theorem one_slice {T : Type} (v : T) (p) : (Array.make 1#usize [v] p).to_slice.val = [v] := by simp
omit X in
/-- A list of count values, where the round has this one echo from all of S to all of S. -/
theorem list_spec (T : Tables) (S : Side L h) (hc : ChannelIs role early skew ch H) {H' : Here G} (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hk : H.l.task.slots = 0) {w : String} (nm : Slice U8) (count : Usize) (hf : H'.l.fields = [.echo w H.l.task.partyList H.l.task.partyList [(h, count.val)]])
    (hw : bytes nm.val = text w ++ H'.l.picks) (points : Slice F) {b : Message G} (hn : count.val < 2 ^ 24)
    (hp : if role = .follower then points.val = [] else HoldsIn L h points.val count.val (b.entry H.l.party)) :
    open.list I ch nm points count ⦃ m => MessageIs T role H' b m ⦄ := by
  unfold open.list
  refine spec_bind (S.of_spec count) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (echo_spec (l := H'.l) (F := [(h, count.val)]) (ht ▸ hc.group) hw (by rw [one_slice]; exact .cons hv .nil)) fun c F1 => ?_
  have e : H'.l.task.holders.sort (· ≤ ·) = H'.l.task.partyList := by rw [ht, keepers_plain hk]; rfl
  rw [e, ht] at F1
  refine spec_bind (entry_role S hp hn) fun e he => message_one T hf F1 fun r _ => ?_
  rw [he r, ← hs]
  exact congrArg (MoulinHelped.pack · _) (echo_entry ..).symm
/-- The first round of a long vector x, and the party's point of its own symbols. -/
theorem open_spread_spec (T : Tables) (S : Side L h) (hc : ChannelIs role early skew ch H) {H' : Here G} (ht : H'.l.task = H.l.task)
    {w : String} (nm : Slice U8) (count : Usize) (hf : H'.l.fields = [.batched w (h, count.val)])
    (hw : bytes nm.val = text w ++ H'.l.picks) (points : Slice F) {b : Message G} {x : Vals} (hn : count.val < 2 ^ 24)
    (hb : b.toCoordinator = cut (span (h, count.val)) x) (hp : if role = .follower then points.val = [] else HoldsIn L h points.val count.val x) :
    open.spread I ch nm points count ⦃ r => MessageIs T role H' b r.1 ∧ if role = .follower then (show alloc.vec.Vec F from r.2).val = [] else
      HoldsIn L h (show alloc.vec.Vec F from r.2).val (H.l.task.groups count.val)
        (codeword H.l.task.f (cut (span (h, count.val)) x) (G.point H.l.party)) ⦄ := by
  obtain ⟨a, b', c', -, -⟩ := olds_facts hc.group.sound
  have h128 := committee_le hc.group.sound.setup a c'
  have gl := groups_bounds H.l.task count.val
  unfold open.spread
  refine spec_bind (hc.group.olds_spec) fun o eo => ?_
  refine spec_bind (S.of_spec count) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (new_spec hc.group _ nm o.deref o.deref _) fun c hc' => ?_
  rw [← ht] at hc' eo a b'
  have F1 : FieldIs H'.l c (.batched w (h, count.val)) :=
    hc'.is (ht ▸ hc.group.sound) rfl hw (by rwa [deref_val]) b' a (by rwa [deref_val]) (fun _ _ => rfl)
      (fun _ _ => by rw [one_slice]; exact .cons hv .nil) (by simp)
  refine spec_bind hc.is_party fun p ep => ?_
  replace ep : p = true ↔ role ≠ .follower := by rw [ep]; simp
  refine spec_bind (Pₘ := fun own : alloc.vec.Vec F => if role = .follower then own.val = [] else
    HoldsIn L h own.val (H.l.task.groups count.val) (codeword H.l.task.f (cut (span (h, count.val)) x) (G.point H.l.party))) ?_ fun own ho => ?_
  · by_cases r : role = .follower
    · rw [if_neg (by rw [ep]; simpa using r)]; exact (spec_ok _).2 (by rw [if_pos r]; rfl)
    · rw [if_pos (ep.2 r)]
      simp only [if_neg r]
      rw [if_neg r] at hp
      refine spec_bind (hc.group.point_party hc.member (hc.me_eq r)) fun i ei => ?_
      obtain ⟨g1, g2⟩ := holdsIn_iff.1 hp
      have fl := f_lt hc.group.sound.setup hc.group.sound.task
      have : #H.l.task.parties ≤ 128 := by rwa [Task.partyList, length_sort] at h128
      refine spec_mono (points_symbols_spec L points _ ch.group.f g1 (by rw [hc.group.f]; omega)
        (by rw [hp.length, hc.group.f, ← groups_eq]; simp; scalar_tac)) fun r ⟨r1, r2⟩ => holdsIn_iff.2 ⟨r1, ?_⟩
      rw [r2, g2, hc.group.f]
      simp only [symbolsL, List.length_map, List.length_range, ← groups_eq]
      simp only [one_slice, List.map_cons, List.map_nil, numL, List.flatMap_cons, List.flatMap_nil, List.append_nil, ei]
      refine List.map_congr_left fun k _ => ?_
      rw [weighL_take_drop_pow, codeword, half_curve]
      refine sum_congr rfl fun e _ => ?_
      rw [half_cut]
      rw [show (if h = true then (span (h, count.val)).2 else (span (h, count.val)).1) = count.val by cases h <;> rfl]
      split_ifs with a
      · rw [List.getD_eq_getElem _ _ (by simpa using a)]; simp
      · rw [List.getD_eq_default _ _ (by simpa using a)]
  refine spec_bind (entry_role S hp hn) fun e he => spec_bind (message_one T hf F1 fun r _ => ?_) fun m hm => (spec_ok _).2 ⟨hm, ho⟩
  rw [he r, Here.entryAt, hb]
  rw [← Byte.pack_cut [(h, count.val)] x]; congr 2
/-- The party's symbols, from the pieces of the spread in field n and its own point of them. -/
theorem symbols_in_spec (hw : System.Platform.numBits = 64) (S : Side L h) (C : Copies I) (hc : ChannelIs role early skew ch H) {l : Link G} {d x common}
    (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (hs : l.party = H.l.party) (hk : l.task.slots = 0) (hnew : l.task.receivers = ∅) (n : Usize) {w cnt}
    (hf : l.fields[n.val]? = some (.batched w (h, cnt))) (hn : cnt < 2 ^ 24) (own : Slice F)
    (ho : role ≠ .follower → HoldsIn L h own.val (l.task.groups cnt) (l.last.entry l.party)) :
    open.symbols_in I ch d n own ⦃ r => if role = .follower then ∃ v : alloc.vec.Vec F, r = .Ok v ∧ v.val = [] else
      Opened L l.task.parties l.task.f (l.task.groups cnt) (l.received x false) (l.task.groups cnt) (· 0) r ⦄ := by
  unfold open.symbols_in
  refine spec_bind hc.is_party fun p ep => ?_
  replace ep : p = true ↔ role ≠ .follower := by rw [ep]; simp
  by_cases r : role = .follower
  · rw [if_neg (by rw [ep]; simpa using r)]; simp only [secret_new, bind_tc_ok, spec_ok, if_pos r]; exact ⟨_, rfl, rfl⟩
  rw [if_pos (ep.2 r)]
  simp only [if_neg r]
  have hg := hc.group; have hme := hc.me; have mem := hc.member
  rw [← ht, ← hs] at hme mem; rw [← ht] at hg; rw [if_neg r] at hme
  obtain ⟨a, b', c', e', f'⟩ := olds_facts hg.sound
  have h128 := committee_le hg.sound.setup a c'
  have gl := groups_bounds l.task cnt
  have mx := max_64 hw
  have ho := ho r
  have so : partyList l.task = l.task.partyList := by rw [partyList, Task.receiverList, hnew, sort_empty, List.append_nil]
  rw [so] at mem
  have pl : placeOf l.task l.party = l.task.partyList.idxOf l.party := by rw [placeOf, so]
  have l1 : ch.group.old.val.length = l.task.partyList.length := by simpa using congrArg List.length hg.old
  have sz : Form.size [(h, l.task.groups cnt)] ≤ 44 * 2 ^ 24 := by rw [Bits.size_one]; have := width_le h; have : l.task.groups cnt * width h ≤ 2 ^ 24 * 44 := Nat.mul_le_mul (by omega) (by omega); omega
  refine spec_bind (S.of_spec _) fun v hv => ?_
  rw [show own.len.val = l.task.groups cnt by simpa using ho.length] at hv
  refine spec_bind (Bits.form_len_spec hv (by omega)) fun size hsz => ?_
  have fits : l.task.groups cnt * l.task.partyList.length ≤ 2 ^ 24 * 128 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (Usize.mul_spec (by simp only [Slice.len_val, alloc.vec.Vec.len_val, Slice.length, alloc.vec.Vec.length, ho.length, l1]; omega)) fun _ _ => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun rows : alloc.vec.Vec F => Goods L rows.val ∧ rows.val.map L.val = rowsL h l.task.partyList (l.task.groups cnt) (l.received x false)) ?_
    fun rows ⟨g1, g2⟩ => ?_
  · unfold open.symbols_in_loop
    refine index_loop _ (fun k (rows : alloc.vec.Vec F) => Goods L rows.val ∧
      rows.val.map L.val = rowsL h (l.task.partyList.take k) (l.task.groups cnt) (l.received x false)) _ _ _ _ (by simp) ⟨by simp [Goods, alloc.vec.Vec.with_capacity], by simp [rowsL, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · intro i it it' rows hi e ⟨g1, g2⟩
      have hi : i.val < l.task.partyList.length := by simpa [l1] using hi
      have len : rows.val.length = l.task.groups cnt * i.val := by
        rw [← List.length_map L.val, g2, rowsL_length, List.length_take, min_eq_left hi.le]
      have room : rows.val.length + l.task.groups cnt ≤ Usize.max := by
        have : l.task.groups cnt * i.val ≤ 2 ^ 24 * 128 := Nat.mul_le_mul (by omega) (by omega)
        omega
      have next : ∀ (y : List F) z, HoldsIn L h y (l.task.groups cnt) z → (∀ k, half h (z k) = half h (l.received x false l.task.partyList[i.val] k)) →
          Goods L (rows.val ++ y) ∧ (rows.val ++ y).map L.val = rowsL h (l.task.partyList.take (i.val + 1)) (l.task.groups cnt) (l.received x false) := by
        intro y z hy hz
        obtain ⟨y1, y2⟩ := holdsIn_iff.1 hy
        refine ⟨fun a ha => (List.mem_append.1 ha).elim (g1 a) (y1 a), ?_⟩
        rw [List.map_append, g2, y2, List.take_succ_eq_append_getElem hi]
        simp only [rowsL, hz, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [open.symbols_in_loop.body, e, bind_tc_ok]
      show spec (if _ then _ else _) _
      by_cases me : i = ch.me
      · rw [if_pos me]
        refine spec_bind (C.extend rows own (by rw [ho.length]; exact room)) fun r er => (spec_ok _).2 ⟨r, rfl, ?_⟩
        rw [er]
        refine next _ _ ho fun k => ?_
        have : l.task.partyList[i.val] = l.party := by simp only [me, hme, pl, List.getElem_idxOf]
        rw [this, Link.received, if_neg (by simpa using hk), if_pos rfl]
      · rw [if_neg me]
        have ne : i.val ≠ l.task.partyList.idxOf l.party := fun a => me (UScalar.eq_of_val_eq (by rw [hme, pl, a]))
        refine spec_bind (Pₘ := fun s : Usize => s.val = if i.val < l.task.partyList.idxOf l.party then i.val else i.val - 1) ?_ fun s hs' => ?_
        · by_cases lt : i < ch.me
          · rw [if_pos lt]; exact (spec_ok _).2 (by rw [if_pos (by rw [← pl, ← hme]; exact lt)])
          · rw [if_neg lt]
            have : ¬ i.val < l.task.partyList.idxOf l.party := by rw [← pl, ← hme]; exact lt
            step as ⟨s, es⟩
            rw [if_neg this]; simpa using es
        have tag : wire.TAG.val = 32 := by unfold wire.TAG; rfl
        step as ⟨i3, e3⟩
        have src : ((Field.batched w (h, cnt) : MoulinHelped.Field G).sources l.task l.party)[s.val]? = some l.task.partyList[i.val] := by
          have : (Field.batched w (h, cnt) : MoulinHelped.Field G).sources l.task l.party = l.task.partyList.eraseIdx (l.task.partyList.idxOf l.party) := by
            rw [← List.erase_eq_eraseIdx_of_idxOf rfl, a.erase_eq_filter]
            refine List.filter_congr fun j _ => ?_
            by_cases q : j = l.party
            · simp [Field.targets, a.mem_erase_iff, q]
            · simp [Field.targets, a.mem_erase_iff, mem, q, Ne.symm q]
          rw [this, List.getElem?_eraseIdx, hs']
          by_cases p : i.val < l.task.partyList.idxOf l.party
          · rw [if_pos p, if_pos p]; exact List.getElem?_eq_getElem hi
          · rw [if_neg p, if_neg (by omega)]
            rw [show i.val - 1 + 1 = i.val by omega]; exact List.getElem?_eq_getElem hi
        obtain ⟨pv, hx, -⟩ := hd.cut
        have mf := List.mem_of_getElem? hf
        refine spec_bind (hd.piece_spec r hf (by simp) src (by rw [e3, hsz, tag]; rfl)) fun y y0 => ?_
        have y2 := handed_spread (b := false) hd.ok hx rfl rfl mf (List.mem_of_getElem? src)
        have y1 : y.val.length = size.val + 32 := by
          rw [← bytes_length, y0, (piece_fits hd.ok hx mf (List.mem_of_getElem? src)).length, hsz]; rfl
        rw [← y0] at y2
        step as ⟨y', ey⟩
        simp only [secret_deref_mut, bind_tc_ok]
        have ly : y'.val.length = Form.size [(h, l.task.groups cnt)] := by rw [ey, ← hsz]; simp [List.slice]; omega
        refine spec_bind (S.into_spec y' ly rows (by omega) room) fun r ⟨z, er, hz⟩ => (spec_ok _).2 ⟨r, rfl, ?_⟩
        rw [er]
        refine next _ _ hz fun k => ?_
        rw [y2, ey]
        simp only [MoulinHelped.unpack, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, hsz, List.take_take, min_self]
    · intro it it' rows e ⟨g1, g2⟩
      simp only [open.symbols_in_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨rows, rfl, g1, by rw [g2, List.take_of_length_le (by simp [l1])]⟩
  refine spec_bind (points_Fit_at_zero_spec L ch.group.old.deref ch.group.f (by rw [deref_val, hg.f]; omega)) fun fit hfit => ?_
  rw [deref_val, show ch.group.old.val.map (·.val) = l.task.partyList.map G.point from hg.old, hg.f] at hfit
  simp only [secret_deref, bind_tc_ok, secret_opened]
  refine spec_bind (open_rows (n := l.task.groups cnt) (w := l.received x false) hw h128 e' (by omega) (by simp) hfit rows.deref
    (by rwa [deref_val]) (by rwa [deref_val])) fun o ⟨eo, hgo⟩ => ?_
  have A := atZero_open (h := h) (n := l.task.groups cnt) (w := l.received x false) hg.sound.setup a c' e'
  have := opened_of (L := L) (out := (· 0)) A.1 A.2 eo hgo
  rw [f'] at this
  cases o <;> exact (spec_ok _).2 this
theorem own_symbols_spec (hw : System.Platform.numBits = 64) (S : Side L h) (C : Copies I) (hc : ChannelIs role early skew ch H) {l : Link G} {d x common}
    (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (hs : l.party = H.l.party) (hk : l.task.slots = 0) (hnew : l.task.receivers = ∅) {w cnt}
    (hf : l.fields = [.batched w (h, cnt)]) (hn : cnt < 2 ^ 24) (own : Slice F)
    (ho : role ≠ .follower → HoldsIn L h own.val (l.task.groups cnt) (l.last.entry l.party)) :
    open.own_symbols I ch d own ⦃ r => if role = .follower then ∃ v : alloc.vec.Vec F, r = .Ok v ∧ v.val = [] else
      Opened L l.task.parties l.task.f (l.task.groups cnt) (l.received x false) (l.task.groups cnt) (· 0) r ⦄ :=
  symbols_in_spec hw S C hc hd ht hs hk hnew 0#usize (by rw [hf]; rfl) hn own ho
omit X in
/-- The sum for the test of degrees: first and last hold n values and then a blind of d values. -/
theorem fit_sum_spec {W K : Type} [_root_.Field K] [Algebra (ZMod (modulus h)) K] {E : field.Element W F} {d : ℕ} (A : ElemLaws L E K d)
    (h0 : 0 < d) (hd : d ≤ 32) (r : W) (hr : A.good r) (first last : Slice F) {n : ℕ} {x : Vals} (hl : d ≤ last.val.length)
    (hx : HoldsIn L h (first.val ++ last.val) (n + d) x) :
    open.fit_sum I E r first last ⦃ v => Goods L (show alloc.vec.Vec F from v).val ∧ (show alloc.vec.Vec F from v).val.map L.val =
      List.ofFn (A.coords (A.coords.symm (fun c => half h (x (n + c))) + ∑ k ∈ range n, half h (x k) • A.val r ^ (k + 1))) ⦄ := by
  obtain ⟨hg, hv⟩ := holdsIn_iff.1 hx
  have len : first.val.length + last.val.length = n + d := by simpa using hx.length
  unfold open.fit_sum
  refine spec_bind A.degree fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨last1, blind, e3, e4, e5, e6⟩
  have gl : ∀ y ∈ last.val, L.good y := fun y hy => hg y (List.mem_append_right _ hy)
  have e2' : i2.val = last.val.length - d := by scalar_tac
  have lb : blind.val.length = d := by rw [e6, List.length_drop]; omega
  refine spec_bind (A.read blind 0#usize (by simp [lb]) fun y hy => gl y (List.mem_of_mem_drop (e6 ▸ hy))) fun t ⟨gt, et⟩ => ?_
  refine spec_bind (weigh_spec L A h0 hd r first last1 hr (fun y hy => hg y (List.mem_append_left _ hy))
    fun y hy => gl y (List.mem_of_mem_take (e5 ▸ hy))) fun t1 ⟨g1, v1⟩ => ?_
  refine spec_bind (A.add _ _ gt g1) fun t2 ⟨g2, v2⟩ => ?_
  refine spec_bind (A.values _ g2) fun s ⟨ls, hs⟩ => ?_
  refine spec_bind (to_vec_any _ L.clone s) fun v ev => ?_
  simp only [secret_new, spec_ok]
  rw [ev]
  refine ⟨fun y hy => let ⟨i, hi, e⟩ := List.getElem_of_mem hy; e ▸ (hs ⟨i, ls ▸ hi⟩).1, ?_⟩
  rw [show s.val.map L.val = List.ofFn (A.coords (A.val t2)) from
    List.ext_getElem (by simp [ls]) fun i h1 h2 => by simpa using (hs ⟨i, by simpa using h2⟩).2]
  have take : (first.val ++ last1.val).map L.val = (List.range n).map fun k => half h (x k) := by
    rw [e5, show first.val ++ last.val.take i2.val = (first.val ++ last.val).take n by
      rw [List.take_append, List.take_of_length_le (l := first.val) (by omega)]; congr 2; omega, List.map_take, hv, ← List.map_take, List.take_range,
      min_eq_left (by omega)]
  rw [v2, v1, take, weighed_range]
  congr 3
  apply A.coords.injective
  rw [LinearEquiv.apply_symm_apply]
  funext c
  have hc := c.2
  rw [et c]
  have := congrArg (·.getD (n + c) 0) hv
  simp only [List.map_append] at this
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (n := n + c) (by simp)] at this
  simp only [List.getElem_map, List.getElem_range, List.length_map] at this
  rw [← this, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  simp only [e6, List.getElem_drop]
  congr 2; simp; omega
end Refine.Helped
