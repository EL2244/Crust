import Refine.FrazilRobust.Proof.Safe.Party.Runs.Machine
import Refine.FrazilRobust.Proof.Safe.Plans.Facts
import Refine.SeedEngineFirm.Proof.Party
import Refine.SeedEngineFirm.Proof.Rest
import Refine.SeedEngineFirm.Witness.Keys.Crews
/-! # The calls on a firm run return -/
noncomputable section
namespace Refine.RobustRuns
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm Refine.SeedEngineFirm.Proof.Safe
open Refine.SeedEngineFirm.Proof.Bridge
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.FrazilRobust.Proof (AllReplies Sprung)
variable {x : Member} {aes : Cipher} {k : keys.Keys} {r : run.Run}

/-- The code holds a state that is reached, on a plan with no link and no given public vector. -/
structure On (aes : Cipher) (r : run.Run) (x : Member) : Prop where
  reached : Member.Reached aes x
  acts : Acts r x
  plain : x.plan.link = none ∧ AllReplies x.plan ∧ ¬ IsAudit x.plan
namespace On
variable (h : On aes r x)
include h
theorem good : Good x := reached_good h.reached
theorem ok : FirmOk x.plan := h.good.1.1
theorem plan : r.plan = x.plan := h.acts.fixed.1
theorem link : x.link = none := Option.eq_none_iff_forall_not_mem.2 fun y hy => by simpa [h.plain.1] using (h.acts.link.2 y hy).1
theorem fresh {u} (hu : u < x.plan.publics.val.length) : (shown x.plan u).given = false := by
  obtain ⟨p, hp, e⟩ := h.plain.2.1 u hu
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (h.ok.fresh p hp a ha).1
theorem values {u} (hu : u < x.plan.publics.val.length) (l) : x.mem.publics u ≠ .lanes l := fun e => by
  have S := h.acts.store.publics
  rcases S.2 u (S.1 ▸ hu) with v | v
  · rw [e] at v; generalize r.store.publics.val[u]'_ = d at v; cases d <;> exact v
  · exact nomatch (h.fresh hu).symm.trans v.1.1
/-- All replies up to round d are in. -/
theorem replies {m d c s} (M : Mems x.plan x.me m d c s) {u} (hu : u < x.plan.publics.val.length) (t : (shown x.plan u).ready.val ≤ d) :
    (m.publics u).There := by
  obtain ⟨p, hp, e⟩ := h.plain.2.1 u hu
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact M.publics p hp ((public_in (h.ok.steps p hp) a ha).2 ▸ t) a ha
theorem last {m c s} (M : Mems x.plan x.me m (rounds x.plan) c s) {u} (hu : u < x.plan.publics.val.length) : (m.publics u).There := by
  obtain ⟨p, hp, e⟩ := h.plain.2.1 u hu
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact M.publics p hp (round_in (h.ok.steps p hp)).2 a ha
/-- A source of a batch is there from the pass of Join on. -/
theorem source (b : x.plan.run = false) {m d c s} (M : Mems x.plan x.me m d c s) {w n k} (a : IsWire x.plan w.val (.Z n) k) (t : Sprung x.plan w) :
    (m.points w.val).There := by
  obtain ⟨-, G, i, e, u⟩ := t
  refine M.points _ a.1 (fun p hp y hy q => ?_) (.inr (.inr (early_batch b (.inl ⟨G, i, .inl e, u⟩))))
  have F := (batch_of h.ok b).flow
  have no (t : DrawnFrom x.plan y.1.val .Mask) : False := by
    obtain ⟨G', i', e' | e', u'⟩ := t <;> rw [q, e] at e' <;> cases e'
    exact nomatch u.symm.trans u'
  rcases mem_moves.1 hy with t | t
  · exact ((F.masks p hp _ t.1).1.elim no fun ⟨⟨_, z⟩, _⟩ => by rw [q, e] at z; cases z).elim
  · exact (no (F.also.2 _ (Batch.Proof.Safe.step_mem hp) y t.2.2)).elim
theorem kept {m c s} (M : Mems x.plan x.me m (rounds x.plan) c s) {w} (hw : w < x.plan.nodes.val.length) (e : (node x.plan w).op = .Shown) :
    (m.points w).There := by
  obtain ⟨p, hp, a, ha, rfl, -⟩ := (flows h.ok).shown w hw e
  exact M.points _ hw ((flows h.ok).left_shown e _) (.inr (.inl ⟨e, ((flows h.ok).wires p hp a ha).2.2.2.1 ▸ (round_in (h.ok.steps p hp)).2⟩))
omit h in
/-- A reveal comes in the last round if the plan has one tally, which ends there. -/
theorem ended {c} (e : SeedEngineFirm.tallies x.plan = [c]) (t : c.commit.val + 1 = rounds x.plan) {d} (v : (revealIn x.plan d).isSome) :
    d = rounds x.plan := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 v
  unfold revealIn at hi
  split at hi
  · cases hi
  obtain ⟨a, b⟩ := commit_some hi
  obtain rfl : i = 0 := by simpa [e] using a
  simp only [e, List.getElem!_cons_zero] at b
  omega
variable (W : Words64)
include W
theorem phase : run.firm.Run.phase r ⦃ p => p = x.now ⦄ := (Proof.tellsFirm W r x h.ok h.acts).2.2.1
theorem give {w : Usize} {n c} (a : IsWire x.plan w.val (.Z n) c) (g : (node x.plan w.val).op = .Given) (s : x.stage = .Ready)
    (t : x.done ≤ (node x.plan w.val).ready.val) {l : alloc.vec.Vec U64} (hl : l.val.length = deg x.plan * c) :
    run.Run.give_wide r w l ⦃ r' => ∃ v, v.There ∧ On aes r' (x.on (x.toParty.give w.val v)) ⦄ := by
  have may : x.MayGive w.val (.Z n) c := ⟨a, g, .inl s, t⟩
  refine spec_mono (((Proof.takesGiftsFirm W r x h.ok h.acts w c).1 l).2.2 n may hl) fun r' R => ?_
  generalize pointsZ _ _ _ _ _ = z at R
  have t : (Vec.two (held x.plan n.val) z).There := nofun
  refine ⟨_, t, .gift x _ h.reached ?_, R, h.plain⟩
  have S := R.store.points
  have V : IsVec (deg x.plan) (deg x.plan) (node x.plan w.val).ring (node x.plan w.val).count.val _
    (update x.mem.points w.val (.two (held x.plan n.val) z) w.val) := S.2 w.val (S.1 ▸ a.1)
  generalize r'.store.points.val[w.val]'_ = d at V
  rw [update_self, a.2.1, a.2.2] at V
  refine .give _ _ c d _ may V t fun _ _ q => ?_
  cases q
  rw [heldBits, a.2.1]
  exact (if_neg fun ⟨_, _, z, _⟩ => by rw [g] at z; cases z).symm
variable {X : Ext} (A : Aes X aes) (L : Aligns X) (C : Coined) (E : Either k)
include A L
theorem finish (reply : Slice U8) : run.Run.finish r reply ⦃ o r' => ∀ g, o = .Ok g → ∃ y, Acts r' y ∧ y.plan = x.plan ∧
    y.mem.publics = x.mem.publics ∧ ∀ w < x.plan.own_wires.val, y.mem.points w = x.mem.points w ⦄ := by
  obtain ⟨a, e⟩ := (Proof.safeFirm_holds W X aes A L x h.reached).2.2.1 reply
  refine spec_mono ((Proof.endsFirm_holds W r x h.ok h.acts).2.2.2 reply a e) fun ⟨o, r'⟩ q g eo => ⟨_, q.2, ?_⟩
  unfold Member.finish at e
  dsimp only at e
  iterate 2
    split at e
    · cases halts_pure.1 e; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  replace e := (need_bind.1 e).2
  split at e <;> cases halts_pure.1 e
  exacts [⟨rfl, rfl, fun w hw => if_neg (by omega)⟩, ⟨rfl, rfl, fun _ _ => rfl⟩]
include C E
theorem take (reply : Slice U8) : run.Run.take r k reply ⦃ o r' => ∃ a, Matches Done o a.1 ∧ On aes r' a.2 ∧ Took x a ⦄ := by
  obtain ⟨a, e⟩ := halts (take_wet C h.link _) (((Proof.safeFirm_holds W X aes A L x h.reached).2.2.2 k E).2 reply)
  have T := took h.good e
  exact spec_mono (Proof.takesFirm_holds W X aes A L k r x reply a E h.ok h.acts e) fun ⟨_, _⟩ q =>
    ⟨a, q.1, ⟨.take x k reply a h.reached E e, q.2, T.1 ▸ h.plain⟩, T⟩
theorem send : run.Run.send r k ⦃ o r' => ∃ a, Matches Same o a.1 ∧ On aes r' a.2 ∧ Sent x a ⦄ := by
  obtain ⟨a, e⟩ := halts (send_wet C h.link h.good.1.2.2.2.2) (((Proof.safeFirm_holds W X aes A L x h.reached).2.2.2 k E).1 fun l hl u hu g =>
    nomatch (h.fresh ((h.ok.size.2.2.2.lines l hl).2.2 u hu)).symm.trans g)
  have T := sent W Proof.below A E h.good h.acts h.plain.2.2 e
  exact spec_mono (Proof.sendsFirm_holds W X aes A L k r x a E h.ok h.acts e) fun ⟨_, _⟩ q =>
    ⟨a, q.1, ⟨.send x k a h.reached E e, q.2, T.1 ▸ h.plain⟩, T⟩
end On

theorem manned {kid P c} (h : Staffed k.terms P) (i : IsCrew k kid P c) : Manned k.terms c := by
  have n31 : k.terms.n.val ≤ 31 := h.1.2.2.1
  have p : 2 ^ k.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) n31
  have lt (B) (m : B ∈ (crewSets k.terms P).filter (·.testBit k.me.val)) := Met.Keys.crew_lt h (List.mem_filter.1 m).1
  have few := (nodup_le ((Proof.Crew.crewSets_sorted k.terms P).filter _).nodup lt).trans p
  refine ⟨by simpa [byPair, keyList] using congrArg List.length i.pairs, ⟨by simpa [keyList] using congrArg List.length i.covers, ?_⟩,
    i.names.1 ▸ h.2.2.2.1, i.sets ▸ lt⟩
  rw [← i.sets, nats, List.length_map] at few
  rw [cap_eq]; omega
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (E : Either k) {P : Plan} (h : FirmOk P)
  (p : P.link = none ∧ AllReplies P ∧ ¬ IsAudit P) (coins : Array U8 64#usize)
include W A L E h p
theorem start_spec {c} (M : Manned P.terms c) (s) {q : name.Request} (hq : q.body.val.length < 2 ^ 32) (held : Slice U8) :
    run.firm.Run.start_firm k c s (q, held) P coins ⦃ o => ∀ a, o = .Ok a → a.2.val.length = 64 ∧ ∃ x, On aes a.1 x ∧ x.plan = P ∧
      x.crew = some c ∧ x.asked = none ∧ x.now = .Joining ⦄ := by
  refine spec_mono ((Proof.startsFirm_holds W X aes A L k P coins E h).1 c s q held M hq) fun o t a e => ?_
  subst e
  cases e : Member.start aes k c s q (bytes held.val) P (bytes coins.val) <;> rw [e] at t
  · exact t.elim
  rename_i b
  have R := Member.Reached.start k c s q held P coins b.1 b.2 E h M hq e
  unfold Member.start at e
  split at e <;> cases e
  exact ⟨by simpa [Member.commit, commitOf, digest] using congrArg List.length t.2, _, ⟨R, t.1, p⟩, rfl, rfl, rfl, if_neg nofun⟩
theorem open_spec (id) (names : Slice (Array U8 64#usize)) : run.firm.Run.open_firm k id names P coins ⦃ o => ∀ a, o = .Ok a →
    ∃ x, On aes a x ∧ x.plan = P ∧ x.now = .Working ∧ x.stage = .Ready ∧ x.done = 0 ⦄ := by
  refine spec_mono ((Proof.startsFirm_holds W X aes A L k P coins E h).2 id names) fun o t a e => ?_
  subst e
  cases e : Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val) <;> rw [e] at t
  · exact t.elim
  rename_i b
  have R := Member.Reached.open k id coins names P b E h e
  suffices b.plan = P ∧ b.now = .Working ∧ b.stage = .Ready ∧ b.done = 0 from ⟨b, ⟨R, t, this.1 ▸ p⟩, this⟩
  unfold Member.open Online.start Online.masks at e
  split at e
  swap
  · cases e
  dsimp only at e
  split at e <;> cases e
  exact ⟨rfl, if_neg nofun, rfl, rfl⟩

end Refine.RobustRuns
