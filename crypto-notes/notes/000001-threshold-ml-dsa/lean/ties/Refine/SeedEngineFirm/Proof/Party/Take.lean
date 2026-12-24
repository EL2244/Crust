import Refine.SeedEngineFirm.Proof.Party.Tails
/-! # Firm parties: take -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan} {s : run.firm.State} {k : keys.Keys}

theorem piece_bytes (b : Slice U8) (a n : ℕ) : bytes (b.val.slice a (a + n)) = piece (bytes b.val) a n := by
  simp [List.slice, piece, bytes_take, bytes_drop]
theorem tallied_keeps (c : ℕ) (b : Bytes) : (x.tallied c b).2.toOnline = x.toOnline ∧ (x.tallied c b).2.views = x.views := ⟨rfl, rfl⟩
theorem tail_keeps (n : ℕ) (b : Bytes) : (x.takeTail n b).2.toOnline = x.toOnline := by
  have k : (x.takeRoot b).2.toOnline = x.toOnline := by rw [root_keeps]
  unfold Member.takeTail
  dsimp only
  split <;> split <;> first | exact k | rfl | (cases revealIn x.plan n <;> first | exact k | rfl)

/-- The end of taken, after the tail. -/
def afterTail (a : Member.Move Unit) (n : ℕ) : Halts (Member.Move Unit) := if a.1 ≠ .ok () then pure a else do
  let b ← a.2.fold n
  pure (if b.1 then .ok () else .error .Test, { a.2 with works := b.2 })

theorem taken_spec (O : Others) (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (F : FirmOk x.plan) (R : Acts r x) (ph : x.phase ≠ .Joining)
    (reply : Slice U8) {a} (g : x.taken (bytes reply.val) = .ok a) : run.firm.Run.taken_firm r reply ⦃ o r' => Took x.phase o r' a ⦄ := by
  have um := umax W
  have d := R.view.2.2.1
  have dr : x.done < 256 := lt_of_le_of_lt R.bounds.2.1 F.kind.2.2.2.2.2
  unfold run.firm.Run.taken_firm
  simp only [Member.taken] at g
  step as ⟨n, hn⟩
  have hn : n.val = x.done + 1 := by rw [hn, d]
  rw [stageNe_eq, bind_tc_ok, R.view.2.1]
  by_cases st : x.stage = .Sent
  swap
  · rw [if_pos st, halts_pure] at g
    subst g
    simpa [st] using Took.of (o := .Err .Order) (a := (.error .Order, x)) rfl R
  rw [if_neg (not_not.2 st)] at g
  have lt := (R.bounds.2.2 st).1
  have m32 : r.me.val < 32 := R.fixed.2.1 ▸ (me_bit R.remains).1
  simp only [st, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, R.fixed.1]
  step with ((B.onFirm W _ F).1 n r.me (by omega) (by omega) m32).2 as ⟨len, hl⟩
  rw [hn, R.fixed.2.1] at hl
  split <;> rename_i q
  · rw [if_pos (by simpa [nums, hl] using q), halts_pure] at g
    subst g
    exact (spec_ok _).2 (.of rfl R)
  have q : reply.val.length = repliedFirm x.plan (x.done + 1) x.me := by simpa [nums, hl] using q
  rw [if_neg (by simp [q])] at g
  rw [repliedFirm] at q
  step as ⟨c, hc⟩
  step with read_firm_spec W F R st reply (by omega) c hc as ⟨o, r1, pos, c1, e1, S1, h1⟩
  have R1 : Acts r1 { x with mem := x.afterPlaces (bytes reply.val) } := e1 ▸ R.put S1
  split at h1 <;> rename_i bad
  · rw [if_pos bad, halts_pure] at g
    subst g h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 (.of rfl R1)
  rw [if_neg bad] at g
  obtain ⟨rfl, p0, ch⟩ := h1
  obtain ⟨lk, g1, g⟩ := halts_bind.1 g
  obtain ⟨⟨s, es, S⟩, dd⟩ := R1.firm
  have p1 : r1.plan = x.plan := R1.fixed.1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, p1]
  step with ((B.reads x.plan).2.2.2.2.2 n).2.1 as ⟨more, hm⟩
  rw [hn] at hm ch
  rw [R.view.1] at ch
  have l2 : pos.val.length = 2 := pos.property
  have p0 : (pos.val[0]).val = repliedTo x.plan (x.done + 1) x.me := by rw [← p0]; simp [nats, l2]
  generalize em : piece (bytes reply.val) (repliedTo x.plan (x.done + 1) x.me) (appended x.plan (x.done + 1)) = ex at *
  refine spec_bind (Pₘ := fun u => ∃ v : alloc.vec.Vec U8, u.1 = { r1 with firm := some { s with appended := v } } ∧
    bytes v.val = (if 0 < appended x.plan (x.done + 1) then ex else x.more) ∧
    (nats u.2.1.val)[0]! = repliedTo x.plan (x.done + 1) x.me + appended x.plan (x.done + 1) ∧
    Chains u.2.2 (x.done + 1) x.g (rebuilt x.plan (x.done + 1) x.me (bytes reply.val) x.lists ++ ex)) ?_ ?_
  · have := reply.property
    split <;> rename_i z
    · have z : 0 < appended x.plan (x.done + 1) := by simpa [nums, hm] using z
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨u, hu, _⟩
      step with Chains.absorb ch u as ⟨c3, hc3⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨u', hu', _⟩
      step as ⟨v, hv⟩
      simp only [state_mut_eq es, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      step as ⟨a', ha'⟩
      refine ⟨v, rfl, ?_, ?_, ?_⟩
      · rw [if_pos z, hv, hu', h7, h5, h6, p0, hm, piece_bytes, em]
      · simp [ha', nats, l2, h9, h8, p0, hm]
      · rwa [hu, h4, h2, h3, p0, hm, piece_bytes, em] at hc3
    · have z : appended x.plan (x.done + 1) = 0 := by simpa [nums, hm] using z
      have : ex = [] := by rw [← em, z]; simp [piece]
      exact (spec_ok _).2 ⟨s.appended, (firm_same es).symm, by simpa [z] using S.fixed.2.2.2, by simp [nats, l2, p0, z], by simpa [this] using ch⟩
  rintro ⟨_, at2, c2⟩ ⟨v, rfl, hv, p2, ch2⟩
  simp only [Std.uncurry_apply_pair]
  step with Refine.SeedEngine.Proof.close_spec ch2 as ⟨gg, _, hg, _⟩
  have hg : bytes gg.val = digest "seed-engine/chain" (le 2 (x.done + 1) ++ x.g ++ rebuilt x.plan (x.done + 1) x.me (bytes reply.val) x.lists ++ ex) := by
    rw [hg, digest, List.append_assoc (le 2 (x.done + 1) ++ x.g)]
  rw [← hg] at g g1
  simp only [run.firm.Run.state_mut, bind_tc_ok, Std.uncurry_apply_pair]
  obtain ⟨v1, v2, v3, v4, v5, -, v7, v8⟩ := R1.logs
  have lv : s.views.val.length = x.done + 1 := by rw [← v1, ← S.logs.1, List.length_map]
  step as ⟨vs, hvs⟩
  generalize ey : ({ x with mem := x.afterPlaces (bytes reply.val), g := bytes gg.val, done := x.done + 1, stage := .Ready
                            views := x.views ++ [bytes gg.val], more := if 0 < appended x.plan (x.done + 1) then ex else x.more } : Member) = y
  have lr := link_rules F
  have := cap_eq; have := F.kind.2.2.2.2.2
  have R2 : Acts { r1 with g := gg, stage := .Ready, done := n, firm := some { s with appended := v, views := vs } } y := by
    subst ey
    exact ⟨R1.fixed, ⟨rfl, rfl, hn, R1.view.2.2.2⟩, R1.store, ⟨R1.link.1, fun l hl => ⟨(R1.link.2 l hl).1, (R1.link.2 l hl).2.1,
      fun c u hu => Nat.le_succ_of_le ((R1.link.2 l hl).2.2 c u hu)⟩⟩, R1.waiting, R1.tables, R1.panels, ⟨R1.bounds.1, lt, nofun⟩, R1.unused,
      R1.names, R1.seals, ⟨⟨_, rfl, ⟨S.fixed.1, S.fixed.2.1, S.fixed.2.2.1, hv⟩, ⟨by simp [hvs, S.logs.1], S.logs.2⟩, S.tally, S.works⟩, dd⟩,
      R1.crew, ⟨by simp [show x.views.length = _ from v1], by rw [← show x.views[0]! = _ from v2]; simp [show x.views.length = _ from v1],
        by simp [show x.views.length = _ from v1], v4, Nat.le_succ_of_le v5, fun _ => v5, v7, v8⟩,
fun j => absurd j ph⟩
  have py : y.plan = x.plan := by rw [← ey]
  have fy : y.phase = x.phase := by rw [← ey]
  have dy : y.done = x.done + 1 := by rw [← ey]
  replace g : afterTail (Member.takeTail { y with link := lk } (x.done + 1)
      ((bytes reply.val).drop (repliedTo x.plan (x.done + 1) x.me + appended x.plan (x.done + 1)))) (x.done + 1) = .ok a := by rw [← ey]; exact g
  replace g1 : y.toParty.weigh = .ok lk := by rw [← ey]; exact g1
  have Wg := Take.weigh_spec (x := y.toParty) O W A (py ▸ F.toFramed) (py ▸ fun h => (lr.1 h).2) (py ▸ fun l hl => by have := lr.2 l hl; omega)
    r1.store R2.store r1.link r1.rid R2.fixed.2.2.2.1 n (hn.trans dy.symm) R2.link g1
  rw [py] at Wg
  simp only [p1]
  refine spec_bind Wg ?_
  rintro ⟨_, l'⟩ ⟨rfl, L1, L2⟩
  simp only [Std.uncurry_apply_pair]
  have l3 : at2.val.length = 2 := at2.property
  step as ⟨i2, h2⟩
  have h2 : i2.val = repliedTo x.plan (x.done + 1) x.me + appended x.plan (x.done + 1) := by rw [← p2, h2]; simp [nats, l3]
  step as ⟨tail, ht⟩
  have R3 : Acts { r1 with plan := x.plan, g := gg, stage := .Ready, done := n, link := l', firm := some { s with appended := v, views := vs } }
      { y with link := lk } := by
    obtain ⟨⟨u, eu, U⟩, dd⟩ := R2.firm
    exact ⟨⟨py.symm, R2.fixed.2⟩, R2.view, R2.store, ⟨py ▸ L1, py ▸ L2⟩, R2.waiting, R2.tables, R2.panels, R2.bounds, R2.unused, R2.names, R2.seals,
      ⟨⟨u, eu, U.fixed, U.logs, U.tally, U.works⟩, dd⟩, R2.crew, R2.logs, R2.joining⟩
  step with take_tail_spec B W (x := { y with link := lk }) (py ▸ F) R3 n tail as ⟨o, r4, T⟩
  have kp := tail_keeps (x := { y with link := lk }) (x.done + 1) ((bytes reply.val).drop (repliedTo x.plan (x.done + 1) x.me + appended x.plan (x.done + 1)))
  rw [ht, h2, bytes_drop, hn] at T
  generalize Member.takeTail _ _ _ = b at g T kp
  rw [show ({ y with link := lk } : Member).phase = x.phase from fy] at T
  obtain ⟨e, z⟩ := b
  unfold afterTail at g
  have E := T.1
  cases o <;> cases e <;> simp only [Ends] at E
  swap
  · rw [if_pos nofun, halts_pure] at g
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 (g ▸ T)
  rw [if_neg (by simp)] at g
  obtain ⟨f, g2, g⟩ := halts_bind.1 g
  obtain rfl := halts_pure.1 g
  have R4 := E.2
  obtain ⟨⟨u, eu, U⟩, -⟩ := R4.firm
  have pz : z.plan = x.plan := (congrArg (·.plan) kp).trans py
  have dz : z.done = x.done + 1 := (congrArg (·.done) kp).trans dy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, eu, R4.fixed.1]
  step with fold_all_spec B W (pz ▸ F) R4 eu n (hn.trans dz.symm) (hn ▸ g2) as ⟨ok', u', f1, f2, f3, f4⟩
  have R5 : Acts { r4 with firm := some u' } { z with works := f.2 } := by
    have := R4.turn eu (ph := u.phase) U.tally f3 (f4 ▸ R4.logs.2.2.2.2.2.2.2) U.logs.2.2 R4.logs.2.2.2.2.2.2.1 (U.fixed.2.1 ▸ id)
    rw [f2]; convert this using 2; exact U.fixed.2.1.symm
  rw [← R4.fixed.1, f1]
  split <;> exact (spec_ok _).2 (.of (by simp [Matches, Done]) R5)

end Refine.SeedEngineFirm.Proof
