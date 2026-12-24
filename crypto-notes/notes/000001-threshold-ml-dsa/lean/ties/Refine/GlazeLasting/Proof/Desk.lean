import Refine.GlazeLasting.Statement.Hub
import Refine.GlazeLasting.Proof.Desk.Hub
import Refine.GlazeLasting.Proof.Desk.Block
import Refine.GlazeLasting.Proof.Use.Layout
import Refine.GlazeJoined.Proof.Steer
/-! # The coordinator -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Words64 Holds Vec cshake ip text)
open GlazeJoined hiding Accepted Kept Ask LayoutIs Layout
open GlazeJoined.Coord
open MoulinUnaided.Wire (Gather Hands Parties gather_new parties_clone)
open Pool (Ask RequestIs)

section
variable [glaze_lasting.Ext] {q : pool.Request} {a : Ask}
theorem hands (h : a.Fits) (r : ℕ) (g : Gather) (hf : g.fields = a.fields r) (hp : g.parties = ⟨false, a.indices, 0⟩) :
    Hands g (if r = 6 then (course a).handOut g.products else []) := by
  intro f m o held e
  rw [hf] at m
  split
  · subst r
    obtain rfl := List.mem_singleton.1 m
    obtain ⟨rfl, rfl⟩ := MoulinUnaided.Wire.Route.products.inj e
    have : g.products.length = a.plan.n := by
      simp [Gather.products, hf, Ask.fields, Plan.fields, Plan.field, Gather.sum]
    simp [course, Plan.handOut, this, Function.comp_def]
  · exfalso
    rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> cases t : a.tossed <;>
      simp [Ask.fields, t, Plan.fields, Plan.field, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.commitments, MoulinUnaided.Wire.Field.values] at m <;>
      first | omega | (rcases m with rfl | rfl | rfl | rfl <;> cases e) | (rcases m with rfl | rfl <;> cases e) | (subst m; cases e)
theorem below [R : Pool.Requests] [S : Session.Base] (h : RequestIs q a) : Below q (course a) a.indices := by
  have ls : q.set.val.length = a.set.length := by rw [← h.set]; simp [nats]
  obtain ⟨f1, f2, -, -, f5, -⟩ := h.fits
  refine ⟨⟨by simp [Ask.indices, ls], by simpa [Ask.indices] using f2⟩, ⟨(R.counts h).2.2.1, ?_⟩, fun r => R.fields r h, fun r => ?_, fun x => ?_,
    hands h.fits, R.moved⟩
  · have := f5.rounds_le; show a.L.rounds + 8 < _; omega
  · rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> simp [course, Ask.fields, Plan.fields, MoulinUnaided.Wire.nonces]
  · have o := f5.opened_length
    have := S.handOut q.plan q.set.len x (h.plan ▸ ⟨o.1, o.2.1, o.2.2.2, f5.2.2.2.1, by unfold Ask.plan; cases a.tossed <;> simp⟩) (by simp; omega) (by simp; omega)
    rwa [h.plan, show q.set.len.val = a.set.length by simp [ls]] at this
theorem HubIs.holds {p h} (H : HubIs p a h) : Holds' p (course a) a.indices h := ⟨H.channel, H.gather, H.round, H.last⟩
end

theorem pools : PoolClaim := by
  intro _ R _ w64
  refine ⟨fun {q a} h => ?_, fun j y H => spec_mono (take_spec w64 H.holds j y) fun _ ⟨e, r, k⟩ => ⟨e, r ▸ H.request, k.1, k.2, k.3, k.4⟩,
    fun H => spec_mono (close_spec' w64 (below H.request) H.holds) fun _ ⟨e, r, k⟩ => ⟨e, r ▸ H.request, k.1, k.2, k.3, k.4⟩, fun {p a h} H => ⟨?_, ?_⟩⟩
  · have B := below h
    unfold coordinator.Pool.new
    step with R.task h as ⟨t, tt, tw⟩
    obtain ⟨t1, t2, t3, t4⟩ := tt
    step with tw as ⟨y, y1, _⟩
    refine spec_bind (Pₘ := fun c => ChanIs c (a.channel cshake 0 (fun _ => []) false)) ?_ fun c hc => ?_
    · unfold moulin_mpc.channel.Channel.coordinator moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
      simp only [vec_clone, bind_tc_ok, moulin_core.secret.Secret.new]
      exact (spec_ok _).2 ⟨by simp [seeded, MoulinUnaided.Wire.partiesOf, Ask.channel, t2, t3], ⟨by have := B.size.2; simp only [Ask.channel]; omega, by simp [Ask.channel],
        fun _ => rfl⟩, rfl, by simp [seeded, Ask.channel, bytes]; rfl, by simp [seeded, Ask.channel, bytes]; rfl, rfl, rfl, congrArg some t1,
        fun _ e => Option.some.inj e ▸ rfl, by simp [seeded, Ask.channel, bytes]; rfl, nofun, nofun⟩
    step with B.fields 0#usize as ⟨fs, hf⟩
    simp only [parties_clone, bind_tc_ok, (R.counts h).2.2.2.2.2]
    step with gather_new w64.max (p := c.parties) ⟨hc.parties, hc.fine⟩ hf as ⟨G, k⟩
    exact ⟨⟨h, ⟨hc, rfl, nofun⟩, ⟨.some k, by rintro _ ⟨⟩; exact ⟨rfl, rfl, Nat.succ_pos _, rfl⟩⟩, rfl, nofun, rfl⟩, y1⟩
  · have := H.gather.1
    unfold coordinator.Pool.ready
    generalize p.gather = G at this; generalize h.gather = g at this
    cases this <;> exact (spec_ok _).2 rfl
  · obtain ⟨s, e, z⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := p.request.set.slice) fun _ _ => rfl)
    unfold coordinator.Pool.public
    simp only [alloc.vec.CloneVec.clone, e, ← z, bind_tc_ok, spec_ok]
    rw [← H.request.set, H.request.layout.fields, ← H.channel.1.sid]; rfl

theorem verifies : Verifies := by
  intro place size t h1 h2 h3 h4
  have := usize_big
  unfold strings.verified
  step as ⟨i, hi⟩
  unfold strings.verified_loop
  refine index_loop _ (fun k v => 1 ≤ k ∧ nats v.val = verified place.val size.val k) _ _ _ _ (by simpa using h3) (by simp [verified, nats]) ?_ ?_
  · intro s it it' v hs e ⟨h1, hv⟩
    have l : v.val.length = s.val - 1 := by simpa [verified] using congrArg List.length hv
    simp only [strings.verified_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩; step as ⟨w, ew⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ew, nats_append, hv, verified, verified, show s.val + 1 - 1 = s.val - 1 + 1 by omega, List.range'_concat, List.map_append,
      show 1 + 1 * (s.val - 1) = s.val by omega]
    simp [nats, ec, eb, ea]
  · intro it it' v e ⟨_, hv⟩
    simp only [strings.verified_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem count_spec {l L} (h : LayoutIs l L) : claims.Lanes.count l ⦃ r => r.val = 5 * L.squares ⦄ ∧ 5 * L.squares ≤ 2 ^ 20 := by
  have a := h.fits.squares_le; have := usize_big
  have e : L.squares = l.chain.val + l.index.val + l.masks.val := by rw [h.asked.2, Layout.squares, Layout.sources, h.fields]
  have n : claims.LANES.val = 5 := by simp [claims.LANES]
  refine ⟨?_, by omega⟩
  unfold claims.Lanes.count layout.Layout.squares layout.Layout.sources
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨k, hk⟩
  rw [hk, n, hj, hi, e]
theorem fine [glaze_lasting.Ext] {g A Φ b} (w64 : Words64) (h : Built g A Φ) (k : Kept g (setting g A Φ) b) : Fine g (setting g A Φ) b := by
  have use {α : Type} {x : Result α} {P : α → Prop} {y} (s : x ⦃ P ⦄) (e : x = .ok y) : P y := by rw [e] at s; exact (spec_ok _).1 s
  induction k with
  | new e => exact (use (new_spec' w64 h _ _ _) e).2 _ rfl
  | seeds _ hM hx e ih => exact (use (seeds_spec' w64 h ih _ hM _ hx) e).2.2
  | picks _ hx e ih => exact (use (score_spec' w64 h ih _ hx) e).2.2
  | scores _ hx e ih => exact (use (scores_spec' w64 h ih _ hx) e).2.2
  | weighed _ H hx e ih => exact (use (weigh_spec' w64 h ih _ _ (count_spec H.request.layout) _ hx) e).1
theorem moved' {α β : Type} {f : α → β} {b : coordinator.Block} {r : α × coordinator.Block} {y : β × GlazeJoined.Desk}
    (e : (f r.1, (blk r.2).d) = y) (p : r.2.proofs = b.proofs) : f r.1 = y.1 ∧ blockOf r.2 = { blockOf b with d := y.2 } := by
  subst e; exact ⟨rfl, by simp only [blockOf, blk, p]⟩
theorem blocks [glaze_lasting.Ext] [Z : Check.Sized] (w64 : Words64) : Blocks := by
  intro g A Φ h Γ
  refine ⟨fun p n => spec_mono (head_spec p.sid n) fun _ r => r.1, fun p n x => spec_mono (new_spec' w64 h p n x) fun _ r => r.1, fun b kept => ?_⟩
  have k := fine w64 h kept
  refine ⟨reveal_spec w64 k.inner, fun M x hM hx => spec_mono (seeds_spec' w64 h k M hM x hx) fun _ r => moved' (f := id) r.1 r.2.1,
    Inner.steer_spec w64 h k.inner, fun x hx => spec_mono (score_spec' w64 h k x hx) fun _ r => moved' r.1 r.2.1, prove_spec' w64 h k,
    fun x => open_spec' w64 k x (by have := Inner.numbers h; omega), fun p a _ H => have n := And.intro (congrArg (·.blocks) H.request.layout.fields).symm H.request.layout.fits.blocks_le
      ⟨passing_spec' w64 h k p H.last n, call_spec' w64 h k p H.last n⟩,
    fun x hx => ⟨spec_mono (scores_spec' w64 h k x hx) fun _ r => moved' (f := id) r.1 r.2.1, fun j => Inner.combine_spec w64 h k.inner j x hx, fun p a _ H => ⟨?_, ?_⟩⟩⟩
  · refine spec_mono (weigh_spec' w64 h k p _ (count_spec H.request.layout) x hx) fun ⟨r, b'⟩ ⟨_, e, z⟩ => ?_
    rw [H.request.tossed] at z
    change match (blockOf b).weighRequest _ _ _ with | some y => _ | none => _ at z
    show _ ∧ _
    generalize (blockOf b).weighRequest _ _ _ = w at z ⊢
    cases w with
    | none => obtain ⟨rfl, rfl⟩ : r = none ∧ b' = b := z; exact ⟨rfl, rfl⟩
    | some y => exact ⟨z.1, by simp only [blockOf, show b'.inner = b.inner from e, show owned b'.proofs.val = y.2 from z.2, Option.elim_some]⟩
  · have l : p.request.plan.lanes.val = a.plan.lanes := congrArg Plan.lanes H.request.plan
    have l5 : a.plan.lanes ≤ 5 := by unfold Ask.plan; cases a.tossed <;> simp
    rw [← H.request.tossed]
    exact answer_spec' w64 h k verifies p _ ⟨l ▸ Z.size _ (by omega), by unfold Check.size; omega⟩ x hx
theorem accepted [glaze_lasting.Ext] [Check.Sized] (w64 : Words64) : Accepted := by
  intro g A Φ h Γ pk hA d kept j x σ M cells hp hx e v hv
  obtain ⟨r, e', hr⟩ := spec_imp_exists (Inner.combine_spec w64 h (fine w64 h kept).inner j x hx)
  obtain rfl : r = some σ := by simpa using e'.symm.trans e
  unfold Desk.combine at hr
  obtain ⟨y, hy, hr⟩ := Option.bind_eq_some_iff.1 hr.symm
  obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨u, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  dsimp only at hr
  obtain ⟨-, -, -, ect, -⟩ := picks g.public.format A _ _ Φ (Γ.mu M) cells Γ.signers y (hp ▸ hy)
  generalize Fips204.modq (Vector.ofFn _ : Vector Fips204.R Γ.S.P.l) = Z at hr
  set W : Vector Fips204.R Γ.S.P.k := .ofFn fun r => y.w1[r.val]!
  have st : Fips204.Stock Γ.S.P := Mldsa.par_stock _
  have lp : pk.length = Γ.S.P.pkLen := (bytes_length _).trans h.key.1.pk
  have hct : y.ct.take Γ.hb = Fips204.real.h (Γ.mu M ++ Fips204.w1Encode Γ.S.P W) (Γ.S.P.lambda / 4) := by
    rw [ect]; exact List.take_left' (Fips204.h_length _ _)
  have lc : (y.ct.take Γ.hb).length = Γ.S.P.lambda / 4 := by rw [hct]; exact Fips204.h_length _ _
  have em : Fips204.real.h (Fips204.real.h pk 64 ++ (Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ([] : Bytes).length 1 ++ [] ++ M)) 64 = Γ.mu M := by
    rw [← h.key.1.tr, List.append_nil, ← List.append_assoc]
    simp only [Fips204.Xof.h, Setting.mu, Mldsa.read, Nat.zero_add]; rfl
  rw [Fips204.verify, if_neg (by simp), Fips204.verifyInternal, em] at hv
  obtain ⟨v, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
  clear hv; have hv := hw
  refine congrArg some ?_
  cases hc : Fips204.sampleInBall Γ.S.P Fips204.real Mldsa.used (y.ct.take Γ.hb) with
  | some c =>
    have ec : Glaze.Steering.challenge Γ.S y.ct = c := by
      rw [Mldsa.sampleInBall_total] at hc
      split at hc
      · exact Option.some.inj hc
      · cases hc
    have : Fips204.assemble Γ.S.P Fips204.real Mldsa.used pk (y.ct.take Γ.hb) Z W = some (text σ) := by
      rw [Mldsa.Verifier.assemble_some hA hc rfl, ← hr, ← ec]; rfl
    rw [Fips204.assembleSound _ st _ _ _ (Γ.mu M) _ _ _ _ lp hct this] at hv
    exact (Option.some.inj hv).symm
  | none =>
    unfold Mldsa.assembleOn at hr
    dsimp only at hr
    split at hr
    · rename_i ok
      obtain ⟨hl, hd⟩ := Fips204.sigDecode_sigEncode st _ _ _ lc (Fips204.centre_within st ok.2.1) ok.2.2
      rw [← Option.some.inj hr, Fips204.verifyMu_eq, if_neg (by push Not; exact ⟨lp, hl⟩), hd] at hv
      simp only [Option.elim_some, show Fips204.expandA Γ.S.P Fips204.real Mldsa.used (Fips204.pkDecode Γ.S.P pk).1 = some A from hA, hc,
        Option.bind_some, Option.bind_none] at hv
      cases hv
    · cases hr

theorem blockClaim : BlockClaim := fun w64 => ⟨blocks w64, accepted w64⟩

end Refine.GlazeLasting.Desk
