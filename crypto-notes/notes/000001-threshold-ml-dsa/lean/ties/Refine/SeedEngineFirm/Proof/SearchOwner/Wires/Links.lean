import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Worth
/-! # The link of one party -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
open Refine.SeedEngineFirm.Honest.Gap (Cover expo stateAt state_same state_coin state_none link_step at_link as_owner sums_at list_at rows_at start_at)
open Refine.SeedEngineFirm.Honest.Parts (passes)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y z : Member} {out : Bytes} {P : Plan} {u : Party} {ws : List Vec}
  {j n a : ℕ} {id g : Bytes} {l : Link}

/-- What the table holds of holder j after n messages and replies. -/
structure Made (P : Plan) (T : Table) (j a : ℕ) (id g : Bytes) (n : ℕ) : Prop where
  pre : ∀ d ∈ dealers P, d.owner.val = j → ∀ u ∈ d.sums.val, T.values u.nu_bits.val = bitsOfN T.mem u
  quot : 2 * (a + 1) < n → ∀ d ∈ dealers P, d.owner.val = j → ∀ u ∈ d.sums.val, T.values u.quotients.val = bitsOfK P (Honest.Gap.weighed P T id) T.mem d u
  list : 2 * (a + 3) < n → ∀ d ∈ dealers P, d.owner.val = j →
    T.values (listWire P d) = (enterList P (Honest.Gap.weighed P T id) g (expo P T id) T.mem d).values (listWire P d)
  rows : 2 * (a + 4) < n → ∀ d ∈ dealers P, ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val],
    T.points j w = (Batch.rowsOf P (Honest.Gap.weighed P T id) g (expo P T id) (Honest.pointsOf T j)).points w
def Linking (T : Table) (a : ℕ) (x : Member) : Prop := x.now ≠ .Joining → ∃ g, ∀ n, n = x.done + passes x →
  x.link = some (stateAt x.plan T a x.rid g n) ∧ Made x.plan T x.me a x.rid g n ∧ (2 * (a + 3) < n → a + 3 < x.views.length ∧ g = x.views[a + 3]!)
/-- The step of the link before a message. -/
theorem Sends.step (S : Sends aes k T x u z y out ws) (hl : l ∈ x.plan.link) (e : x.link = some (stateAt x.plan T l.after.val x.rid g (2 * x.done))) :
    let a := l.after.val; let Y := stateAt x.plan T a x.rid g (2 * x.done); let b := x.toParty.form.mem
    Cover T x.plan x.me u.mem ∧ (x.done = a + 1 → SumsNeeds x.plan x.me b ∧ u.mem = asDealer x.plan x.me (enterK x.plan Y) b) ∧
    (x.done = a + 3 → ProveNeeds x.plan x.me Y b ∧ z.link = some { Y with coin := some (x.g, expo x.plan T x.rid) } ∧
      u.mem = asDealer x.plan x.me (enterList x.plan Y x.g (expo x.plan T x.rid)) b) ∧
    (x.done = a + 4 → RowsNeeds x.plan Y b ∧ z.link = some { Y with coin := none } ∧ u.mem = (linkRows x.plan Y b).2) ∧
    (x.done ≠ a + 3 → x.done ≠ a + 4 → z.link = some Y) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := S.link
  have st := link_step (x := x.toParty.form) hl e e1
  rw [← e2] at st
  have cv : Cover T x.plan x.me u.mem := ⟨e3 ▸ S.cover.points, e4 ▸ S.cover.values, e5 ▸ S.cover.publics⟩
  refine ⟨cv, fun c => ⟨(st.1 c).1, (st.1 c).2.2⟩, fun c => ?_, st.2.2⟩
  obtain ⟨n, e⟩ := st.2.1 c
  have pub : u.mem.publics = x.toParty.form.mem.publics := e.2 ▸ Honest.Whole.fold_at (enterList x.plan _ _ _) (·.publics) (fun _ _ _ => rfl) _
  have : replyAt x.plan x.toParty.form.mem (coinPlace x.plan 1) = replyAt x.plan T.mem (coinPlace x.plan 1) := by
    have := cv.shown (p := coinPlace x.plan 1)
    simp only [replyAt, pub] at this
    exact this n.2.1
  have q : chi (coinTape x.plan x.rid x.toParty.form.mem 1) = expo x.plan T x.rid := by simp only [coinTape, this, expo]
  exact ⟨n, q ▸ e⟩
theorem late_same (c : a + 1 ≤ n) : let Y := stateAt P T a id g (2 * n)
    bitsOfK P Y = bitsOfK P (Honest.Gap.weighed P T id) ∧ Batch.noteOf P Y = Batch.noteOf P (Honest.Gap.weighed P T id) ∧ enterList P Y = enterList P (Honest.Gap.weighed P T id) ∧
      Batch.rowsOf P Y = Batch.rowsOf P (Honest.Gap.weighed P T id) :=
  LinkRun.same (by rw [stateAt, if_neg (by omega)]) (by rw [stateAt, if_neg (by omega)])
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
include W A al K
theorem Pace.linking (h : Pace aes k T H x) (R : Slotted x.plan) (hl : l ∈ x.plan.link) : Linking T l.after.val x := by
  induction h with
  | join x _ n e => exact fun c => absurd n c
  | pass x y reply h n e n' _ c ih =>
    obtain ⟨-, nd, v, rfl⟩ := pass_eq n e n'
    have d := (((h.good.2 (now_eq n nofun).1).1 (now_eq n nofun).2).2.2.1)
    have some : x.plan.link.isSome := by rw [show x.plan.link = some l from hl]; rfl
    refine fun _ => ⟨[], fun n e => ?_⟩
    obtain rfl : n = 0 := by simpa [passes, d] using e
    refine ⟨by rw [stateAt, if_pos (by omega)]; exact if_pos some, ⟨fun d hd o => ?_, by omega, by omega, by omega⟩, by omega⟩
    have c := c.values
    simp only [if_pos some, linkStart] at c
    rw [← show d.owner.val = x.me from o, as_owner (batch_of h.firm h.run) hd] at c
    exact start_at ((link_ok h.firm hl).dealers d hd) c ((nd some) d hd o)
  | send x y out h n e _ c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, lw, ls, t, rfl⟩ := S.shape
    obtain ⟨g, i⟩ := ih R hl (by rw [n]; nofun)
    obtain ⟨i1, i2, i3⟩ := i (2 * x.done) (by simp [passes, S.ready.1, two_mul])
    clear i
    have F := h.firm
    have B := batch_of F h.run
    obtain ⟨cv, s1, s3, s4, s0⟩ := S.step hl i1
    generalize l.after.val = a at *
    refine fun _ => ⟨if x.done = a + 3 then x.g else g, fun n e => ?_⟩
    obtain rfl : n = 2 * x.done + 1 := by simp [passes] at e; omega
    dsimp only
    refine ⟨?_, ⟨i2.pre, fun c => ?_, fun c => ?_, fun c d hd => ?_⟩, fun c => ?_⟩
    · by_cases c3 : x.done = a + 3
      · rw [(s3 c3).2.1, if_pos c3, state_none (by omega) (by omega), state_coin (by omega)]
      by_cases c4 : x.done = a + 4
      · rw [(s4 c4).2.1, state_coin (by omega), state_none (by omega) (by omega)]
      rw [s0 c3 c4, if_neg c3, state_same (n' := 2 * x.done + 1) (by omega) (by omega)]
    · by_cases q : x.done = a + 1
      swap
      · exact i2.quot (by omega)
      intro d hd o v hv
      obtain ⟨n1, n2⟩ := s1 q
      rw [← show d.owner.val = x.me from o, as_owner B hd] at n2
      exact (late_same q.ge).1 ▸ (sums_at F hl R hd (n2 ▸ cv.values) (n1 d hd o) v hv).1
    · split
      swap
      · exact i2.list (by omega)
      next q =>
      intro d hd o
      obtain ⟨n1, -, n2⟩ := s3 q
      rw [← show d.owner.val = x.me from o, as_owner B hd, (late_same (by omega)).2.2.1] at n2
      exact (list_at F hl hd (n2 ▸ cv.values) (n1.2.2 d hd o)).1
    · rw [if_neg (by omega)]
      by_cases q : x.done = a + 4
      swap
      · exact i2.rows (by omega) d hd
      obtain ⟨n1, -, n2⟩ := s4 q
      rw [state_coin (by omega)] at n1 n2
      rw [n2] at cv
      exact rows_at F hl R hd cv (n1.2.2 d hd)
    · split
      · next q => exact ⟨by have := S.ready.2.2.2.1; omega, q ▸ S.ready.2.2.2.2.symm⟩
      · exact i3 (by omega)
  | take x reply a h n e go b _ L c ih =>
    obtain ⟨s, hd, E', g', o, t, p, ph, lw, more, q, ⟨g2, ew⟩, -⟩ := h.took n e go b c
    generalize hm : a.2.mem = m at ew c
    rw [q] at R hl ⊢
    obtain ⟨g, i⟩ := ih R hl (by rw [n]; nofun)
    obtain ⟨i1, i2, i3⟩ := i (2 * x.done + 1) (by simp [passes, s]; omega)
    refine fun _ => ⟨g, fun n e => ?_⟩
    obtain rfl : n = 2 * (x.done + 1) := by simp [passes] at e; omega
    refine ⟨?_, ⟨i2.pre, fun c => i2.quot (by omega), fun c => i2.list (by omega), fun c => i2.rows (by omega)⟩, fun c =>
      let ⟨a, b⟩ := i3 (by omega); ⟨by simp; omega, b.trans (Bridge.bang_snoc a).symm⟩⟩
    simp only [Party.weigh, i1, at_link (show l ∈ x.plan.link from hl)] at ew
    split at ew
    · obtain ⟨nd, q⟩ := need_bind.1 ew
      obtain ⟨Y, q, e⟩ := halts_map.1 q
      rw [stateAt, if_pos (by omega)] at q nd
      replace q := draws_ok.1 q
      simp only [linkWeigh, weightTape, coinTape, Batch.Proof.Whole.replyAt_eq c nd.2.2] at q
      have w : Honest.Gap.weighed x.plan T x.rid = Y := by simp only [Honest.Gap.weighed, linkWeigh, weightTape, coinTape, q, Option.getD_some]
      obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
      obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 q
      dsimp only
      rw [← e, state_none (by omega) (by omega), w, ← q]
      rfl
    · dsimp only
      rw [← halts_pure.1 ew, state_same (n' := 2 * (x.done + 1)) (by omega) (by omega)]
  | form x h s _ c ih => exact ih R hl
  | gift x y h g _ c _ ih =>
    obtain ⟨m, e, -⟩ := Bridge.gift_grows h.firm g
    rw [e] at R hl ⊢
    exact ih R hl
/-- The notes of the own dealers come back. -/
theorem Pace.notes (h : Pace aes k T H x) (R : Slotted x.plan) (hl : l ∈ x.plan.link) {d} (hd : d ∈ dealers x.plan) (o : d.owner.val = x.me) {v}
    (hv : v ∈ d.sums.val) (r : l.after.val + 2 ≤ x.done) : replyAt x.plan T.mem v.gaps.val = Batch.noteOf x.plan (Honest.Gap.weighed x.plan T x.rid) T.mem d v := by
  have F := h.firm
  obtain ⟨lp, kind, ring, count⟩ := (((link_ok F hl).dealers d hd).sums v hv).2.1
  have ro := (((batch_of F h.run).flow.link l hl).2.2.2.2 d hd).2.2.2.2.1 v hv
  have ok := (F.steps _ lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [kind] at ok
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Safe.has_public F lp)
  rw [replyAt, ha]
  refine (h.lists W A al K (rid := x.rid) (Q := (· = v.gaps.val)) (Says := fun _ e => e = Batch.noteOf x.plan (Honest.Gap.weighed x.plan T x.rid) T.mem d v)
    (fun b u z y out ws g n S e1 e2 e3 p hp q => ?_) (fun p q => q ▸ ⟨⟨_, .inr kind⟩, by simp [Batch.Sends, ok.2.1, o]⟩) rfl rfl rfl).1 _ lp (by omega) rfl a ha
  subst q
  have dn : b.done = l.after.val + 1 := by have := ((F.mem_places (by omega) (e1 ▸ S.ready.2.1)).1 hp).2; omega
  obtain ⟨g', i⟩ := g.linking W A al K (e1 ▸ R) (e1 ▸ hl) (by rw [n]; nofun)
  obtain ⟨i1, -⟩ := i (2 * b.done) (by simp [passes, S.ready.1, two_mul])
  obtain ⟨cv, s1, -⟩ := S.step (e1 ▸ hl) i1
  obtain ⟨n1, n2⟩ := s1 dn
  obtain ⟨_, St⟩ := S.typed
  have hand := S.link.2.2.2.2.2 v.gaps.val _ (e1 ▸ kind)
  rw [e1] at n1 n2 cv St
  rw [e2] at n1 n2
  rw [e3, ← o, as_owner (batch_of F h.run) hd] at n2
  have e := hand.trans (n2 ▸ (sums_at F hl R hd (n2 ▸ cv.values) (n1 d hd o) v hv).2)
  rw [(late_same dn.ge).2.1] at e
  have part : z.part v.gaps.val = z.mem.handed v.gaps.val := by simp only [Party.part, S.same.1, e1, kind]
  exact ⟨part ▸ Honest.Pair.told_of_vec F.toFramed.degree (St.hand lp) (by rw [e, Batch.noteOf, ofResidues]; split <;> nofun), part.trans e⟩

end Refine.SeedEngineFirm.Dispute.Owner.Wires
