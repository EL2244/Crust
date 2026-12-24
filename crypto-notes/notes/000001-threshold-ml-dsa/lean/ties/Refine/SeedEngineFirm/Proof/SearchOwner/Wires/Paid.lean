import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.End
import Refine.SeedEngineFirm.Proof.HonestSearch.Plain
/-! # The messages at sum places -/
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
open Refine.SeedEngineFirm.Honest.Rows (Lane)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y : Member}

/-- The prepared state u has sent message s of x, with H at its sum places. -/
structure Paid (H : ℕ → Vec) (x : Member) (s : ℕ) (u : Member) (ws : List Vec) : Prop where
  same : u.plan = x.plan ∧ u.me = x.me ∧ u.setup = x.setup ∧ u.crew = x.crew ∧ u.done + 1 = s ∧ u.done < x.views.length ∧ u.g = x.views[u.done]!
  cut : ∀ i < (loads x.plan s).length, (loads x.plan s)[i]!.senders.testBit x.me → cutAt x.plan s x.me i x.sent[s]! = u.vector ws (loads x.plan s) i
  part : ∀ p ∈ places x.plan s, (step x.plan p).kind = .Sum → Batch.Sends (step x.plan p) x.me →
    u.part p = H p ∧ ∃ d, IsVec (deg x.plan) 1 (step x.plan p).ring (step x.plan p).count.val d (H p) ∧ (H p).There
theorem Pace.paid (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k) (h : Pace aes k T H x) :
    (∀ p, (step x.plan p).kind = .Sum → (x.mem.handed p).There → x.mem.handed p = H p) ∧
      ∀ s, 1 ≤ s → s < x.sent.length → ∃ u ws, Paid H x s u ws := by
  have short {x : Member} (R : Member.Reached aes x) (n : x.now = .Joining) : x.sent.length = 1 :=
    let c := now_eq n nofun; (((reached_held R).2 c.1 (((reached_good R).2 c.1).1 c.2).2.1).1 c.2).1
  induction h with
  | join x R n e => exact ⟨fun _ _ t => absurd (by rw [e]; rfl) t, fun s a b => by have := short R n; omega⟩
  | pass x y reply h n e n' R c ih =>
    obtain ⟨-, -, v, rfl⟩ := pass_eq n e n'
    refine ⟨fun p s => ?_, fun s a b => by have := short h.base.1 n; dsimp only at b; omega⟩
    obtain ⟨_, q⟩ := (Honest.Pair.lock_facts h.firm h.run (Honest.Pair.rank_lt h.good.1)).2.2.2.1.2
    dsimp only
    rw [update_of_ne fun e => by rw [e] at s; cases s.symm.trans q]
    split
    · rw [linkStart, asDealer, Honest.Whole.fold_at enterN (·.handed p) fun d _ m =>
        List.foldlRecOn (motive := fun a : Mem => a.handed p = m.handed p) _ _ rfl fun _ e _ _ => e]
      exact ih.1 p s
    · exact ih.1 p s
  | send x y out h n e R c ih =>
    obtain ⟨u, z, ws, S⟩ := sends W A al K h n e c
    obtain ⟨m, w, l, ls, t, ey⟩ := S.shape
    have sm := S.sums
    rw [ey] at sm ⊢
    refine ⟨fun p s t => ((sm p s).2 t).trans (ih.1 p s ((sm p s).2 t ▸ t)), fun s a b => ?_⟩
    obtain ⟨rd, hd, l1, l2, g⟩ := S.ready
    by_cases old : s < x.sent.length
    · obtain ⟨u, ws, q⟩ := ih.2 s a old
      exact ⟨u, ws, q.same, by simpa only [Bridge.bang_snoc old] using q.cut, q.part⟩
    obtain rfl : s = x.done + 1 := by simp at b; omega
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S.same
    refine ⟨z, ws, ⟨a1, a3, a4, a6, by rw [a2], by rw [a2]; dsimp only; omega, by rw [a2, a5]; exact g.symm⟩,
      by simpa only [show (x.sent ++ [out])[x.done + 1]! = out by simp [← l1]] using S.cut, fun p hp s sd => ?_⟩
    have F := h.firm
    have lp := ((F.mem_places (by omega) hd).1 hp).1
    have ok := (F.steps p lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    replace s : (step x.plan p).kind = .Sum := s
    simp only [s] at ok
    have ow := (S.owed p hp).2 (List.mem_filter.2 ⟨by rw [a1, a2]; exact hp, decide_eq_true (by
      rw [a1, a3]
      refine ⟨sd, Relay.unpacked_of_kind F.toFramed lp (by simp [s]) (by simp [s]), ?_⟩
      rw [if_neg (by simp [IsList, s])]
      exact ⟨(batch_of F h.run).alone.2.1 p, by simp [h.run]⟩)⟩)
    simp only [a1, s] at ow
    have t := ow ok.2.1
    have e := (sm p s).1.trans (ih.1 p s ((sm p s).1 ▸ t))
    obtain ⟨st, St⟩ := S.typed
    exact ⟨by simp only [Party.part, a1, s, e], _, e ▸ St.hand lp, e ▸ t⟩
  | take x reply a h n e go b R L c ih =>
    obtain ⟨s, hd, E', g, o, t, p, ph, l, more, q, -⟩ := h.took n e go b c
    rw [q]
    refine ⟨fun p s => ?_, fun s a b => ?_⟩
    · dsimp only
      rw [Honest.Parts.shown', Honest.Whole.fold_at (fun m p => shows x.plan p (E' p) m) (·.handed p) fun r _ m =>
        List.foldlRecOn (motive := fun a : Mem => a.handed p = m.handed p) _ _ rfl fun _ e _ _ => e]
      exact ih.1 p s
    · obtain ⟨u, ws, ⟨a1, a2, a3, a4, a5, a6, a7⟩, c, d⟩ := ih.2 s a b
      exact ⟨u, ws, ⟨a1, a2, a3, a4, a5, by simp; omega, a7.trans (Bridge.bang_snoc a6).symm⟩, c, d⟩
  | form x h s R c ih =>
    exact ⟨fun p s => by dsimp only; rw [Honest.Pair.form_handed]; exact ih.1 p s, fun s a b => let ⟨u, ws, q⟩ := ih.2 s a b; ⟨u, ws, q.same, q.cut, q.part⟩⟩
  | gift x y h g R c s ih =>
    obtain ⟨m, e, -⟩ := Bridge.gift_grows h.firm g
    have em : y.mem = m := congrArg (·.mem) e
    rw [e]
    exact ⟨em ▸ s, fun s a b => let ⟨u, ws, q⟩ := ih.2 s a b; ⟨u, ws, q.same, q.cut, q.part⟩⟩
variable {R S : Type} [CommRing R] {C : Dead R S} {I : firm.dispute.field.Whole S} {v : View R} {o : Own R} {log : ℕ → ℕ → Bytes} {len p i : ℕ}
/-- A message that holds the value z under the pads of its sender. -/
theorem sum_sent (L : Laws C v.P I) (F : Facts v.toSeen len) (hp : Padded v.P p i) (pk : (step v.P p).packed = none) (cls : classOf (step v.P p).ring = C.cls)
    (s1 : y.plan = v.P) (s2 : y.me = o.me) (s3 : y.setup = o.setup) (s4 : y.g = v.views y.done) (hr : (step v.P p).round.val = y.done + 1)
    (crew : ∃ c ∈ y.crew, ∀ l, (keyList c.pairs)[l]! = o.pairs l) {ws} (hw : ∀ i < (loads v.P (y.done + 1)).length,
      (loads v.P (y.done + 1))[i]!.senders.testBit o.me → cutAt v.P (y.done + 1) o.me i (log (y.done + 1) (rank v.P o.me)) = y.vector ws (loads v.P (y.done + 1)) i)
    {d} (ty : IsVec (deg v.P) 1 (step v.P p).ring (step v.P p).count.val d (y.part p)) (th : (y.part p).There) :
    Sent C v o log p i (C.lane (step v.P p).ring (y.part p) i) := seen_at L F (F.rings p hp.1) cls fun S _ V _ => by
  generalize e : (step v.P p).ring = ring at V ty
  obtain ⟨c, hc⟩ := carrier_there F hp
  obtain ⟨e1, -, e3, e4, -, e6, -⟩ := carrier_facts F hp.1 hc
  have np : ¬ c.load.Packed := by rw [e6, pk]; simp
  obtain ⟨-, ci, q⟩ := carrier_kinds F hp.1 hc
  obtain ⟨sg, cy, -⟩ := q.resolve_left fun ⟨s, _, _, B, _⟩ => np ⟨s, B.carry⟩
  refine ⟨hp, c, hc, fun sd => ?_⟩
  have all := (V.shown ty th).2
  obtain ⟨k, hk, k2⟩ := crew
  have G := F.plan.2.2.2.2.2
  have hm := G.toFramed.degree
  have nl := no_list hp
  have T := Honest.Pair.told_of_vec hm ty th
  rw [hr] at e1
  let pad (l : ℕ) := padOf (o.pairs l) (padInput o.setup (y.done + 1) (v.views y.done) (classAt ring) (2 ^ o.me + 2 ^ l)) ring
    (step v.P p).count.val (padAt c.loads c.i (2 ^ o.me + 2 ^ l))
  have tp (l) : Wide.Told (deg v.P) ring (step v.P p).count.val (pad l) := Honest.Pair.told_pad (e ▸ Honest.Pair.placed G hp.1) ..
  have eM : y.padded c.loads c.i p = ((listed c.load.senders).erase o.me).foldl (fun u l => u.move (o.me < l) (pad l)) (y.part p) := by
    simp only [Member.padded, Option.mem_def.1 hk, Option.elim_some, s1, s2, s3, s4, k2, e, e4, pad]; rfl
  have TM : Wide.Told (deg v.P) ring (step v.P p).count.val (y.padded c.loads c.i p) :=
    eM ▸ List.foldlRecOn _ _ T fun u hu l _ => Honest.Pair.told_move hm _ hu (tp l)
  have aM := eM ▸ fold_pads V.A ((listed c.load.senders).erase o.me) (o.me < ·) (fun l => (tp l).has hm) (Lane.at_has (T.has hm))
  have pads (j) (hj : j < (step v.P p).count.val) : ((((listed c.load.senders).erase o.me).map fun l =>
      (if decide (o.me < l) then 1 else -1) * V.A.get (pad l) j).sum, ((padKeys o c).map fun a => keyWeight C v c.load o.me a.1 *
        valueAt' C ring o.setup a.2 (spotAt v.P v.rid (v.views y.done) (y.done + 1) c j a.1)).sum) ∈ V.G := by
    rw [padKeys, if_neg np, List.map_map]
    refine pair_sum V.G fun l hl => ?_
    have ne : l ≠ o.me := ((listed_nodup _).mem_erase_iff.1 hl).1
    refine mul_mem (a := (_, _)) (b := (_, _)) ?_ (V.pad _ _ _ _ _ _ c _ j (e3.trans e) e np (plain_facts F.plan.2.1 sg cy).1 hj)
    show ((if decide (o.me < l) then 1 else -1), keyWeight C v c.load o.me (2 ^ o.me + 2 ^ l)) ∈ V.G
    rw [keyWeight, if_neg np]
    by_cases k : o.me < l
    · rw [if_pos (decide_eq_true k), if_neg (by rw [pair_low ne]; exact not_not.2 k)]; exact one_mem V.G
    · rw [if_neg (by simpa using k), if_pos ((pair_low ne).2 k)]; exact neg_mem (one_mem V.G)
  obtain ⟨-, -, u, eu⟩ := sg.place
  have ev : vectorOf log v.P p c o.me = some (y.padded c.loads c.i p) := by
    have := hw c.i (e1 ▸ ci) (e1 ▸ sd)
    rw [Honest.Pair.cutAt, piece, ← e1] at this
    simp only [vectorOf, if_neg np, hr]
    rw [show c.load.bytes = c.loads[c.i]!.bytes from rfl, this, Member.vector]
    simp only [show c.loads[c.i]! = c.load from rfl, s2, sd, if_true, cy, s1, F.plan.2.1, Bool.false_eq_true, false_and, if_false,
      show c.load.word = none from eu ▸ (Message.single_batch nl (no_bare F p) F.plan.2.1).2.1, Option.elim_none, e3, e]
    exact TM.reads hm
  refine ⟨_, ev, ?_⟩
  have en (e) : entries v.P c.load e = [] := by simp [entries, cy]
  have m := V.inside aM (fun j hj => ⟨_, add_mem (all j) (pads j hj)⟩) i hp.2.1
  have := V.same m (add_mem (all i) (pads i hp.2.1))
  simp only [en, List.not_mem_nil, false_imp_iff, implies_true, true_and, if_neg np, e]
  dsimp only at this
  rw [add_comm (C.lane ring (y.part p) i)] at this
  simp only [siteOf, hr, Nat.add_sub_cancel]
  exact this

end Refine.SeedEngineFirm.Dispute.Owner.Wires
