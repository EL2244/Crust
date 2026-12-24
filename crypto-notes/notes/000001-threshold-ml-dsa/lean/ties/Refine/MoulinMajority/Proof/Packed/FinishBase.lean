import Refine.MoulinMajority.Proof.Engine.CheckTests
import Refine.MoulinMajority.Proof.Packed.Take
import Refine.MoulinMajority.Proof.Packed.Verify
import Rust.MoulinMajority.Funs.PackedFinish
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
/-! # The small calls of finish.rs, and what its rounds read -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Moulin.Fold (Tab tab_vec tab_slice)
open Refine.Moulin.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed} {t : MoulinMajority.Task G} {i : Party G}

theorem none_ok {T : Type} (z : zeroize.DefaultIsZeroes T) : packed.none z = ok (alloc.vec.Vec.new T) := by simp only [packed.none, secret_new]
theorem plan_sized (h : Packed.Ok t) : Eng.Sized (plan t) := by
  have := h.facts.products
  exact ⟨this.1, by omega⟩
/-- The party holds kept points. -/
def Holder (role : Role) (t : MoulinMajority.Task G) (i : Party G) : Prop := role ≠ .follower ∧ i ∈ t.signers
theorem dealer_keeps (s : Sound t) (hk : t.slots ≠ 0) (h : i ∈ t.dealers) : i ∈ t.signers := by
  have kg := s.keepers_ge
  rw [← Finset.mem_sort (· ≤ ·), keepers_sort]
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  exact List.mem_of_mem_take (i := 2 * _ + 1) (by rw [List.take_take, min_eq_left kg.1]; exact h)
/-- What the calls on kept points read. -/
structure KeptAs (role : Role) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (p : packed.Packed) : Prop where
  layout : LayoutIs p.l t
  kept : if Holder role t i then Fps p.kept.val (count t true).1 (vals t i o true) else p.kept.val = []
theorem State.unkept (S : State t i γ o role n p) (h : ¬ Holder role t i) : Unkept p := by
  by_cases r : role = .follower
  · exact (S.idle r).toUnkept
  · exact S.helper fun u => h ⟨r, u⟩
theorem State.keptAs (S : State t i γ o role n p) (h2 : 2 ≤ n) : KeptAs role t i o p := by
  refine ⟨S.all.layout, ?_⟩
  split
  · exact (S.held ‹Holder ..›.1 ‹Holder ..›.2).kept h2
  · exact (S.unkept ‹_›).kept
theorem count_kept : (count t true).1 = top t true + 40 + 16 * (plan t).k1 + 16 * (plan t).k2 := by
  simp only [count, top, if_true]; omega
theorem KeptAs.holds (K : KeptAs role t i o p) : p.holds ⦃ b => b = decide (Holder role t i) ⦄ := by
  have k := K.kept; have c := @count_kept G t
  unfold packed.Packed.holds
  simp only [secret_deref, bind_tc_ok]
  step as ⟨b, hb⟩
  split at k
  · have : p.kept.val ≠ [] := fun u => by have := k.1; rw [u] at this; simp at this; omega
    simp [*]
  · simp [*]
theorem part_spec {T : Type} (all : Slice T) (first count : Usize) (h : all.val ≠ [] → first.val + count.val ≤ all.val.length) :
    packed.finish.part all first count ⦃ s => s.val = all.val.slice first.val (first.val + count.val) ⦄ := by
  unfold packed.finish.part
  step as ⟨b, hb⟩
  split
  · have : all.val = [] := List.length_eq_zero_iff.1 (by simpa [*] using hb)
    rw [spec_ok, this]; simp [List.slice]
  · have := h fun u => by simp [u] at hb; simp_all
    have := all.property
    step as ⟨j, hj⟩
    step as ⟨s, hs, _⟩
    rw [hs, hj]
/-- A part of points that a holder has, and that another role has not. -/
theorem part_fps {c : Prop} [Decidable c] {all : Slice U64} {m : ℕ} {f : ℕ → Fp} (h : if c then Fps all.val m f else all.val = []) (first count : Usize)
    (hm : first.val + count.val ≤ m) : packed.finish.part all first count ⦃ s =>
      if c then Fps s.val count.val fun k => f (first.val + k) else s.val = [] ⦄ := by
  split at h
  · refine spec_mono (part_spec all first count fun _ => h.1 ▸ hm) fun s hs => ?_
    rw [if_pos ‹_›, hs]; exact h.piece hm
  · refine spec_mono (part_spec all first count fun u => absurd h u) fun s hs => ?_
    rw [if_neg ‹_›, hs, h]; simp [List.slice]
theorem KeptAs.own (K : KeptAs role t i o p) (ha : e.task.attempts.val = t.attempts) (a count : Usize)
    (h : a.val + count.val ≤ 40 + 16 * (plan t).k1 + 16 * (plan t).k2) : packed.finish.Packed.own p e a count ⦃ s =>
      if Holder role t i then Fps s.val count.val fun k => vals t i o true (top t true + a.val + k) else s.val = [] ⦄ := by
  have c := @count_kept G t; have s := K.layout.small.2.2.2.2.2.2.2.2.2.2.1; have mx := K.layout.max
  have c1 : dist.COORDINATES.val = 2816 := by simp [dist.COORDINATES]
  have c2 : ntt.N.val = 256 := by simp [ntt.N]
  have tp : top t true = rest t true + 2816 + 256 * t.attempts := rfl
  unfold packed.finish.Packed.own
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (K.layout.rest_spec true) fun j hj => ?_
  step as ⟨j1, h1⟩
  have : ntt.N.val * e.task.attempts.val = 256 * t.attempts := by rw [c2, ha]
  step as ⟨j2, h2⟩
  step as ⟨j3, h3⟩
  step as ⟨j4, h4⟩
  have e4 : j4.val = top t true + a.val := by omega
  exact e4 ▸ part_fps (by rw [deref_val]; exact K.kept) j4 count (by omega)
theorem ch_quad (v : Bool → ℕ → Fp) (b : Bool) (a m : ℕ) : quadAt (fun k => v b (top t b + a + k)) m = ch t v b (a + m) :=
  congrArg ofCoords (funext fun c => by simp only [add_assoc])
theorem narrow_ch (v : Bool → ℕ → Fp) (b : Bool) (a : ℕ) (z) {k : ℕ} (hk : k < 8) : (narrow (ch t v b a, z) k).1 = v b (top t b + a + k) := by
  simp [narrow, nth, hk, ch]

namespace Round
variable (R : Round X role n H H' e d x common γ o) (L : LayoutIs p.l H'.l.task)
include R
theorem t_eq : H.l.task = H'.l.task := R.took.t.symm
theorem n_eq : H'.l.n = n + 1 := by rw [R.took.n, R.count]
theorem sound : Sound H'.l.task := R.early.ch.group.sound
theorem heard : γ (n + 1) = (H.linkAt X x common).common x { pk := fun _ => [] } (H.auditAt X x) common := by
  rw [R.later.replies _ (by omega) R.n_eq.ge, ← R.count, (reply_took R.took R.early.early.2.2.2).2]; rfl
theorem head : H'.past.headD {} = γ (n + 1) := by rw [R.took.past, R.heard]; rfl
theorem next (hn : n ≠ 0) : programFields H'.l = H'.l.task.rounds.getD (n + 1) [] := by
  rw [programFields, if_neg (by have := R.n_eq; omega)]; exact fields_at R.early.early.2.1 R.n_eq
theorem shaped (L : LayoutIs p.l H'.l.task) (h3 : 3 ≤ n) : Packed.Shaped H'.l.task γ := Packed.shaped L.ok γ (R.goes 3 h3)
theorem indexed (L : LayoutIs p.l H'.l.task) : H'.l.task.receivers = ∅ ∧ H'.l.party ∈ H'.l.task.parties := by
  have : H'.l.task.receivers = ∅ := by obtain ⟨S, key, K, k, w, u⟩ := Task.packed L.ok.packed; rw [u]; rfl
  exact ⟨this, by simpa [this] using mem_partiesOf.1 R.early.ch.member⟩
/-- The kind of a failed test on a list of the dealers. -/
theorem why_list {F} (hf : H'.l.task.rounds.getD n [] = [.list F]) : H'.why =
    if (fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ (n + 1)).list).isSome then .badCoin else .inconsistent := by
  simp only [Here.why, R.early.early.2.1, R.n_eq, R.head, Nat.add_sub_cancel, hf, List.head?_cons, ne_eq, not_true_eq_false, if_false, id]
end Round
theorem _root_.Refine.Moulin.FieldIs.move {l l' : Link G} {c : wire.Field} {f : MoulinMajority.Field G} (h : FieldIs l c f) (ht : l'.task = l.task) (hk : ¬ isTagged f)
    (hn : ∀ k, f ≠ .octets k) : FieldIs l' c f :=
  let u := h.congr (l' := { l' with picks := l.picks }) ht rfl (.inr hn)
  ⟨u.route, by cases f <;> trivial, u.senders, u.entry, u.targets, u.given⟩
theorem part_one {H : Here G} {b : MoulinMajority.Message G} {c : wire.Field} {f : MoulinMajority.Field G} {y : alloc.vec.Vec U8} (hc : FieldIs H.l c f)
    (hy : role ≠ .follower → H.l.party ∈ f.senders H.l.task → bytes y.val = H.entryAt X b f) {m : Message} (h : m.1.val = [c] ∧ m.2.val = [y]) :
    Moulin.PartIs X role H b [f] m := ⟨h.1 ▸ .cons hc .nil, h.2 ▸ .cons hy .nil⟩
theorem entry_if {c : Prop} [Decidable c] {s : Slice U64} {m : ℕ} {z : Vals} (h : if c then Fps s.val m fun k => (z k).1 else s.val = [])
    (hm : m ≤ 2 ^ 20) : channel.entry field.Fp.Insts.Moulin_coreFieldScalar s ⦃ y => (show alloc.vec.Vec U8 from y).val.length ≤ 2 ^ 24 ∧
      (c → bytes (show alloc.vec.Vec U8 from y).val = MoulinMajority.pack [(false, m)] z) ⦄ := by
  split at h
  · exact spec_mono (entry_p h (by omega)) fun y u => ⟨by rw [Check.packed_le u]; simp [Form.size, MoulinMajority.width]; omega, fun _ => u⟩
  · exact spec_mono (entry_p (n := 0) (z := 0) (h ▸ Fps.nil _) (by simp)) fun y u => ⟨by rw [Check.packed_le u]; simp [Form.size], fun c => absurd c ‹_›⟩
theorem pack_app : ∀ (A B : Form) (z : Vals), MoulinMajority.pack (A ++ B) z = MoulinMajority.pack A z ++ MoulinMajority.pack B (skip A.span z)
  | [], B, z => by rw [show skip (Form.span []) z = z from funext fun k => by simp [skip, Form.span]]; rfl
  | a :: A, B, z => by
    have e (M : Form) : MoulinMajority.pack (a :: M) z = MoulinMajority.pack [a] z ++ MoulinMajority.pack M (skip (span a) z) := by simp [MoulinMajority.pack]
    rw [List.cons_append, e, e A, pack_app A, skip_skip, Byte.span_cons, List.append_assoc]
/-! The states past the commit of the claims, from the parts that still hold. -/
theorem Public.late (h : Public t i γ o role n p) (h11 : 11 ≤ n) {m : ℕ} (hm : 12 ≤ m) {q : packed.Packed} (e1 : q.l = p.l) (e2 : q.images = p.images)
    (e3 : q.outputs = p.outputs) (σ : KIs q.sigma (course t γ).σ) (f : m ≤ 13 → q.folded.val = []) : Public t i γ o role m q :=
  ⟨e1 ▸ h.layout, fun _ => e2 ▸ h.images (by omega), fun _ => by omega, fun _ u => e3 ▸ h.outputs h11 u, fun _ => σ, fun _ => by omega, f⟩
theorem Plain.late {m : ℕ} (hm : 12 ≤ m) (plain : m ≤ 13 → Fps p.work.plain.val (count t false).1 (vals t i o false))
    (part : m ≤ 13 → ∃ P, p.parts.val[0]? = some P ∧ PartIs P (course t γ).r₀.1 (course t γ).r₀.1
      (c₁ t (course t γ) (vals t i o) (G.point i)) ((plan t).k1, (plan t).k2))
    (fit : m ≤ 15 → bytes (p.fits.val[0]'(by simp)).val = MoulinMajority.pack [(false, 8)] (fitOf t i (course t γ).r₀ false o))
    (folded : 14 ≤ m → m ≤ 15 → p.folded.val.length = (if i ∈ t.signers then 2 else 1) ∧ ∃ x, p.folded.val[0]? = some x ∧
      FoldedIs x (plan t).k2 (c₃ t (course t γ) (vals t i o) (G.point i))) : Plain t i γ o m p := by
  refine ⟨?_, ?_, fun _ => plain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => part, fun _ => fit, folded⟩ <;> (intros; omega)
theorem Held'.late {m : ℕ} (hm : 12 ≤ m) (kept : Fps p.kept.val (count t true).1 (vals t i o true))
    (keptQ : HoldsQ p.kept_q.val (count t true).2 (Packed.points t i o true))
    (part : m ≤ 13 → (∃ P, p.parts.val[1]? = some P ∧ PartIs P ((course t γ).r₀.1 ^ ((checked t γ).length + 1))
      (course t γ).r₀.1 (c₁' t (course t γ) (vals t i o)) ((plan t).k1, (plan t).k2)) ∧
      KIs (p.z.val[0]'(by simp)) (c₁' t (course t γ) (vals t i o)).z)
    (fit : m ≤ 15 → bytes (p.fits.val[1]'(by simp)).val = MoulinMajority.pack [(false, 8), (true, 16)] (fitOf t i (course t γ).r₀ true o))
    (first : m = 13 → KsAre p.h.val (2 * (plan t).k1 - 2) fun e => nth (course t γ).τ₂ e + mask2 t (vals t i o) e)
    (folded : 14 ≤ m → m ≤ 15 → (∃ x, p.folded.val[1]? = some x ∧ FoldedIs x (plan t).k2 (c₃' t (course t γ) (vals t i o))) ∧
      KIs (p.z.val[0]'(by simp)) (c₃' t (course t γ) (vals t i o)).z)
    (second : m = 15 → KsAre p.h.val (2 * (plan t).k2) fun e => nth (course t γ).τ₄ e + mask4 t (vals t i o) e) :
    Held' t i γ o m p := by
  refine ⟨?_, fun _ => kept, fun _ => keptQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => part, fun _ => fit, first, folded, second⟩ <;> (intros; omega)
theorem plan_le (h : Packed.Ok t) : 2 * (plan t).k1 ≤ 6400 ∧ 2 * (plan t).k2 ≤ 6400 := by
  have := Plan.k_le (plan t) h.facts.products.1 h.facts.products.2
  omega
theorem pieces_at (L : LayoutIs p.l t) : (p.l.pieces.val[0]'(by simp)).val = (plan t).k1 ∧ (p.l.pieces.val[1]'(by simp)).val = (plan t).k2 := by
  have := L.pieces
  exact ⟨Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[0]?) this)), Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[1]?) this))⟩
theorem counts_at (L : LayoutIs p.l t) : (p.l.counts.val[0]'(by simp)).val = (count t false).1 ∧
    (p.l.counts.val[1]'(by simp)).val = (count t true).1 ∧ (p.l.counts.val[2]'(by simp)).val = (count t true).2 := by
  have := L.counts
  exact ⟨Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[0]?) this)), Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[1]?) this)),
    Option.some.inj ((nats_at (by simp)).symm.trans (congrArg (·[2]?) this))⟩
/-- The coin of a list of the dealers in reply n + 1. -/
theorem Round.coin (R : Round X role n H H' e d x common γ o) (hf : H'.l.task.rounds.getD n [] = [.list [(false, 8)]]) :
    engine.coin e.ch d 0#usize ⦃ r => if (fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ (n + 1)).list).isSome then
      ∃ c, r = .Ok c ∧ KIs c (wide (listed H'.l.task γ (n + 1))).1 else r = .Err (faultOf H'.why) ⦄ := by
  refine spec_mono (Check.coin_one X R.landed R.early.ch.group R.t_eq (l' := H.linkAt X x common) rfl (R.fields.trans hf)
    { pk := fun _ => [] } (H.auditAt X x) common) fun r hr => ?_
  rw [← R.heard, Check.coinOf] at hr
  rw [R.why_list hf, listed]
  cases hc : fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ (n + 1)).list <;> simp only [hc, Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, false_and, and_false, exists_false, or_false, false_or, and_true] at hr
  · exact hr
  · obtain ⟨c, _, rfl, rfl, u⟩ := hr; exact ⟨c, rfl, u⟩

/-- The sum of a round of products. f and g are the products of the two parts, and the masks stand from place a. -/
theorem summed_spec (R : Round X role n H H' e d x common γ o) (K : KeptAs role H'.l.task H'.l.party o p) (hn : n < 20) {σ : Kp} (hσ : KIs p.sigma σ)
    {first second : Slice Packed.K} {a count : Usize} {f g : ℕ → Kp} (hf : role ≠ .follower → KsAre first.val count.val f)
    (hg : if role ≠ .follower ∧ H'.l.party ∈ H'.l.task.dealers then KsAre second.val count.val g else second.val = [])
    (ha : a.val + 8 * count.val ≤ 40 + 16 * (plan H'.l.task).k1 + 16 * (plan H'.l.task).k2) :
    packed.finish.Packed.summed (X := X.ext) p e first second a count ⦃ m => ∀ (H₂ : Here G) (b : MoulinMajority.Message G), H₂.l.task = H'.l.task → H₂.l.party = H'.l.party →
      b.sum = cut (8 * count.val, 0) (ofP (flatten fun k => Packed.mu H'.l.task H'.l.party σ * f k + (weightIn H'.l.task.dealers.toFinset H'.l.party).1 •
        (g k - ch H'.l.task (vals H'.l.task H'.l.party o) true (a.val + 8 * k))) +
        padOver H'.l.party H'.l.task.parties H'.own.streams (.opening (.ofNat 32 (n + 2)))) →
      Moulin.PartIs X role H₂ b [.sum H'.l.task.partyList [(false, 8 * count.val)]] m ⦄ := by
  have C := R.early.ch; have S := R.sound; have d8 := d_val; have mx := S.max
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds (plan_sized K.layout.ok)
  obtain ⟨nw, old⟩ := R.indexed K.layout
  have fin (olds : alloc.vec.Vec Usize) (ho : nats olds.val = placesOf H'.l.task H'.l.task.partyList) (v : Slice U64) (z : Vals)
      (hv : if role = .follower then v.val = [] else Fps v.val (8 * count.val) fun k => (z k).1) : (do
      let j ← suite.D * count
      let u ← pack.Vector.values j
      let s ← Std.lift (Array.to_slice (Array.make 1#usize [u]))
      let c ← wire.Field.plain e.ch.group .Sum olds.deref s
      let y ← channel.entry field.Fp.Insts.Moulin_coreFieldScalar v
      channel.single c y) ⦃ m => ∀ (H₂ : Here G) (b : MoulinMajority.Message G), H₂.l.task = H'.l.task → H₂.l.party = H'.l.party → b.sum = cut (8 * count.val, 0) z →
        Moulin.PartIs X role H₂ b [.sum H'.l.task.partyList [(false, 8 * count.val)]] m ⦄ := by
    have : suite.D.val * count.val = 8 * count.val := by rw [d8]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (plain_spec (l := H'.l) (f := .sum H'.l.task.partyList [(false, 8 * count.val)]) C.group rfl rfl (by rwa [deref_val])
      fun _ _ => shapes_form.2 (.cons (by rw [← this, ← hj]; exact hu) .nil)) fun c hc => ?_
    refine spec_bind (Pₘ := fun y : alloc.vec.Vec U8 => role ≠ .follower → bytes y.val = MoulinMajority.pack [(false, 8 * count.val)] z) ?_ fun y hy =>
      spec_mono (single_spec c y) fun m hm H₂ b ht hs hb => part_one (hc.move ht (by simp [isTagged]) (by simp)) (fun r _ => ?_) hm
    · split at hv
      · exact spec_mono (entry_p (n := 0) (z := 0) (hv ▸ Fps.nil _) (by simp)) fun _ _ r => absurd ‹_› r
      · exact spec_mono (entry_p hv (by omega)) fun _ u _ => u
    · rw [hy r, Here.entryAt, hb, ← Byte.pack_cut [(false, 8 * count.val)] z]; rfl
  unfold packed.finish.Packed.summed packed.finish.Packed.summed_loop
  refine spec_bind C.group.olds_spec fun olds ho => ?_
  rw [none_ok, bind_tc_ok]
  refine spec_bind C.is_party fun c hc => ?_
  by_cases r : role = .follower
  · rw [if_neg (by simp [hc, r])]
    simp only [secret_deref, bind_tc_ok]
    exact fin olds ho _ _ (by rw [if_pos r, deref_val]; rfl)
  rw [if_pos (by simp [hc, r])]
  have me := C.me_eq r
  refine spec_bind (slot_weight_spec K.layout.ok old _ (by rw [deref_val]; exact C.group.old) e.ch.me p.l.k
    (by rw [me, placeOf, (parties_after nw).2]) K.layout.k hσ) fun mu hmu => ?_
  have : suite.D.val * count.val = 8 * count.val := by rw [d8]
  step as ⟨j, hj⟩
  refine spec_bind (K.own R.early.task.attempts a j (by omega)) fun ms hms => spec_bind C.group.dealers_spec fun ds hds =>
    spec_bind (C.group.weight_spec (b := false) fpLaws (dealers_nodup _) (.inl fun u hu => mem_olds.2 (dealers_subset _ (List.mem_toFinset.2 hu)))
      (by rwa [deref_val]) C.member me) fun w hw => ?_
  let y (k : ℕ) : Kp := Packed.mu H'.l.task H'.l.party σ * f k + (weightIn H'.l.task.dealers.toFinset H'.l.party).1 •
    (g k - ch H'.l.task (vals H'.l.task H'.l.party o) true (a.val + 8 * k))
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => Fps v.val (8 * k) (flatten y)) (fun v : alloc.vec.Vec U64 => Fps v.val (8 * count.val) (flatten y))
    0#usize count _ (by simp) (Fps.nil _) ?_ ?_) fun v hv => ?_
  · intro k it it' v hk u h1
    have := h1.1
    simp only [packed.finish.Packed.summed_loop.body, u, bind_tc_ok]
    step as ⟨b, hb⟩
    refine spec_bind (Pₘ := fun m => KIs m ((weightIn H'.l.task.dealers.toFinset H'.l.party).1 •
      (g k.val - ch H'.l.task (vals H'.l.task H'.l.party o) true (a.val + 8 * k.val)))) ?_ fun m hm => ?_
    · split at hg
      · rename_i c'
        have := hg.1
        rw [if_neg (by rw [hb]; show ¬ second.val.length = 0; omega)]
        rw [if_pos ⟨r, dealer_keeps S K.layout.ok.packed c'.2⟩] at hms
        refine spec_bind (tab_slice (R := KIs) second k hg hk) fun e1 he1 => spec_bind (at_fps hms k (by omega)) fun e2 he2 =>
          spec_bind (k_sub he1 he2) fun e3 he3 => spec_mono (k_scale he3 w hw.1) fun e4 he4 => ?_
        rwa [ch_quad, show fpOf w = _ from hw.2] at he4
      · rename_i c'
        rw [if_pos (by rw [hb]; simp [hg]), weightIn, if_neg fun u => c' ⟨r, List.mem_toFinset.1 u⟩]
        exact spec_mono k_zero fun z hz => by rwa [Prod.fst_zero, zero_smul]
    refine spec_bind (tab_slice (R := KIs) first k (hf r) hk) fun e1 he1 => spec_bind (k_mul hmu he1) fun e2 he2 => spec_bind (k_add he2 hm) fun e3 he3 => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (secret_extend _ (fun _ => rfl) v _ (by simp; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv', to_slice_val, Nat.mul_succ]
    exact h1.append ((kis_fps he3).congr fun c hc => (Check.quads_at y k.val hc).symm)
  · intro it it' v u h1
    simp only [packed.finish.Packed.summed_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  simp only [secret_deref_mut, secret_deref, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (C.pad_holds r (R.early.named (by have := R.n_eq; omega)) side_p (u := .opening (.ofNat 32 e.ch.round.val))
    (.opening label_open_pad (by have := R.round; omega)) (s := H'.l.task.parties) subset_rfl old ?_ (by rwa [deref_val]) (z := ofP (flatten y))
    (holdsIn_p.2 (Fps.holds hv)) (by omega)) fun s hs => ?_
  · rw [if_neg (by simp)]
    refine ⟨rfl, fun j hj => ?_⟩
    rw [Task.partners, if_pos (.inr K.layout.ok.packed), List.Nodup.mem_erase_iff (l := H'.l.task.partyList ++ H'.l.task.receiverList) S.nodup]
    exact ⟨(mem_erase.1 hj).1, List.mem_append_left _ (mem_olds.2 (mem_erase.1 hj).2)⟩
  · have := fin olds ho (alloc.vec.Vec.deref ⟨s⟩) _ (by rw [if_neg r, deref_val]; exact (holdsIn_p.1 hs).fps)
    rw [R.round] at this
    simpa only [Std.lift, bind_tc_ok] using this
end Refine.Moulin.Packed
