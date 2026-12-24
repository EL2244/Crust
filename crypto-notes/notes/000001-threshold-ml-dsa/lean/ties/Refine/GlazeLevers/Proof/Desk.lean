import Refine.GlazeLevers.Statement.Hub
import Refine.GlazeLevers.Proof.Desk.Close
import Refine.GlazeLevers.Proof.Desk.Block
/-! # The coordinator -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (F Words64 Holds Vec cshake ip text)
open GlazeJoined hiding Accepted Kept Ask LayoutIs Layout
open GlazeJoined.Coord
open MoulinUnaided.Wire (Gather Hands Parties gather_new parties_clone)
open GlazeLevers.Pool (Ask RequestIs)
open GlazeSamples (Beside.Laws)
open GlazeLasting (Built ChanIs seeded)

theorem pools : PoolClaim := by
  intro _ R _ _ _ _ _ w64
  refine ⟨fun {q a} h => ?_, fun {p a h} j y H ly => spec_mono (take_spec w64 H j y ly) fun ⟨r, p'⟩ t => ?_, close_spec' w64, fun word H => replies_spec w64 H word,
    fun {p a h} H => ⟨(spec_ok _).2 (by rw [← H.closed.1, Option.isSome_map]; rfl), word_spec w64 H, idle_spec H, (Chain.Laws.tests H.chain.1).2.2.2.2, fun n => ?_, ?_⟩⟩
  · have few := h.fits.size; have bl := h.fits.blocks
    unfold coordinator.Pool.new
    step with R.task h as ⟨t, tt, tw⟩
    rw [(R.counts h).2.2.2, bind_tc_ok]
    step with R.task h as ⟨t', tt', _⟩
    obtain ⟨t1, t2, t3, t4⟩ := tt'
    refine spec_bind (Pₘ := fun c => ChanIs c (a.channel cshake 0 (fun _ => []) false)) ?_ fun c hc => ?_
    · unfold moulin_mpc.channel.Channel.coordinator moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
      simp only [vec_clone, bind_tc_ok, moulin_core.secret.Secret.new]
      exact (spec_ok _).2 ⟨by simp [seeded, MoulinUnaided.Wire.partiesOf, Ask.channel, t2, t3], h.fits.fine, rfl, by simp [seeded, Ask.channel, bytes]; rfl,
        by simp [seeded, Ask.channel, bytes]; rfl, rfl, rfl, congrArg some t1, fun _ e => Option.some.inj e ▸ rfl, by simp [seeded, Ask.channel, bytes]; rfl, nofun, nofun⟩
    have ls : q.set.len.val = a.set.length := by rw [← h.set]; simp [nats]
    refine spec_bind (Chain.Laws.new h.layout _) fun cn hcn => spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun row ⟨er, _⟩ => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ (MoulinUnaided.Wire.vec_clone _ _ vec_clone)) fun all ⟨ea, _⟩ => spec_bind (Layout.Laws.counts h.layout).1 fun n hn =>
      spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun la ⟨el, _⟩ => ?_
    rw [h.ahead] at hcn
    have nones (n) : Lasts (.replicate n none) (.replicate n none) := by
      induction n with
      | zero => exact .nil
      | succ n ih => exact .cons .none ih
    refine spec_bind (open_spec (a := a) (h := ⟨_, 0, .start a.L a.ahead, none, none, none, [], .replicate a.set.length (.replicate a.set.length []), none, .replicate a.L.coins none⟩) w64
      ⟨h, ⟨hc, rfl, nofun, by simp⟩, rfl, ⟨hcn, Chain.start_fits bl.1 _, by simp [Chain.start], fun _ => rfl⟩, ⟨.none, nofun⟩, ⟨.none, by simp⟩, ⟨.none, by simp⟩, rfl,
        ⟨by simp [ea, er, ls, owned], by simp, by simp⟩, ⟨rfl, nofun⟩, by simp, by rw [el, hn]; exact nones _, by simp⟩ rfl rfl (.inl rfl) fun z => Chain.start_busy bl.1 _ z.1) fun p hp => ?_
    exact spec_bind tw fun y hy => (spec_ok _).2 ⟨hp, hy.1⟩
  · unfold Hub.take
    generalize h.taken a j.val (bytes y.val) = z at t
    cases z
    · cases t; exact ⟨rfl, H⟩
    · exact ⟨by rw [show r = _ from t.1]; rfl, t.2⟩
  · have f := H.request.layout.fields; have good := H.request.layout.good
    unfold coordinator.Pool.ready Hub.Ready
    split <;> rename_i c
    · have c : n.val < a.L.blocks := f.2.1 ▸ c
      have lt := Layout.coin_lt c good.1.1; have := good.coins_le; have := w64.max
      refine spec_bind (Usize.mul_spec (by rw [f.1]; omega)) fun i hi => ?_
      have rel := Pool.rel_at H.last.1 i.val
      rw [MoulinUnaided.Wire.vec_at _ (by rw [H.last.1.length_eq, H.last.2, hi, f.1]; omega), bind_tc_ok, ← f.1, ← hi]
      generalize p.last.val[i.val]! = x, h.last[i.val]! = y at rel
      cases rel <;> exact (spec_ok _).2 (by simp [c])
    · exact (spec_ok _).2 ⟨nofun, fun z => absurd (show n.val < p.request.layout.blocks.val from f.2.1 ▸ z.1) c⟩
  · obtain ⟨s, e, z⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := p.request.set.slice) fun _ _ => rfl)
    unfold coordinator.Pool.public
    simp only [alloc.vec.CloneVec.clone, e, ← z, bind_tc_ok, spec_ok]
    rw [← H.request.set, H.request.layout.fields.2.1, ← H.channel.1.sid]; simp [bytes, zeros]; exact ⟨rfl, rfl, rfl⟩
theorem count_spec [Ext] [Lanes.Laws] {l L} (h : LayoutIs l L) : claims.Lanes.count l ⦃ r => r.val = 5 * L.squares ⦄ ∧ 5 * L.squares ≤ 2 ^ 20 :=
  ⟨Lanes.Laws.count h, by have := h.good.squares_le; omega⟩

theorem fine [glaze_lasting_levers.Ext] [R : Pool.Requests] [Lanes.Laws] [Beside.Laws] {g A Φ b} (w64 : Words64) (h : Built g A Φ) (k : Kept g (setting g A Φ) b) : Fine g (setting g A Φ) b := by
  have use {α : Type} {x : Result α} {P : α → Prop} {y} (s : x ⦃ P ⦄) (e : x = .ok y) : P y := by rw [e] at s; exact (spec_ok _).1 s
  induction k with
  | new e => exact (use (new_spec' w64 h _ _ _) e).2 _ rfl
  | seeds _ hM hx e ih => exact (use (seeds_spec' w64 h ih _ hM _ hx) e).2.2
  | picks _ hx e ih => exact (use (score_spec' w64 h ih _ hx) e).2.2
  | scores _ hx e ih => exact (use (scores_spec' w64 h ih _ hx) e).2.2
  | weighed _ H hx e ih => exact (use (weigh_spec' w64 h ih _ _ _ (count_spec H.request.layout) (R.listed H.request h) _ hx) e).1
theorem moved' {α β : Type} {f : α → β} {b : coordinator.Block} {r : α × coordinator.Block} {y : β × GlazeJoined.Desk}
    (e : (f r.1, (blk r.2).d) = y) (p : r.2.proofs = b.proofs) : f r.1 = y.1 ∧ blockOf r.2 = { blockOf b with d := y.2 } := by
  subst e; exact ⟨rfl, by simp only [blockOf, blk, p]⟩
theorem blocks [glaze_lasting_levers.Ext] [Z : Check.Sized] [R : Pool.Requests] [Lanes.Laws] [Pools] [Beside.Laws] (w64 : Words64) : Blocks := by
  intro g A Φ h Γ
  refine ⟨fun p n => spec_mono (head_spec p.sid n) fun _ r => r.1, fun p n x => spec_mono (new_spec' w64 h p n x) fun _ r => r.1, fun b kept => ?_⟩
  have k := fine w64 h kept
  refine ⟨reveal_spec w64 k.inner, fun M x hM hx => spec_mono (seeds_spec' w64 h k M hM x hx) fun _ r => moved' (f := id) r.1 r.2.1,
    GlazeLasting.Inner.steer_spec w64 h k.inner, fun x hx => spec_mono (score_spec' w64 h k x hx) fun _ r => moved' r.1 r.2.1, prove_spec' w64 h k,
    fun p a _ H => ⟨passing_spec' w64 h k H, call_spec' w64 h k H⟩,
    fun x hx => ⟨spec_mono (scores_spec' w64 h k x hx) fun _ r => moved' (f := id) r.1 r.2.1, fun j => GlazeLasting.Inner.combine_spec w64 h k.inner j x hx, answer_spec' w64 h k Z.size x,
      fun p a _ H => ?_⟩⟩
  refine spec_mono (weigh_spec' w64 h k p _ _ (count_spec H.request.layout) (R.listed H.request h) x hx) fun ⟨r, b'⟩ ⟨_, e, z⟩ => ?_
  change match (blockOf b).weighRequest _ _ _ _ with | some y => _ | none => _ at z
  show _ ∧ _
  generalize (blockOf b).weighRequest _ _ _ _ = w at z ⊢
  cases w with
  | none => obtain ⟨rfl, rfl⟩ : r = none ∧ b' = b := z; exact ⟨rfl, rfl⟩
  | some y => exact ⟨z.1, by rw [Option.elim_some, ← z.2, blockOf, show b'.inner = b.inner from e]; rfl⟩
theorem accepted [glaze_lasting_levers.Ext] [Pool.Requests] [Lanes.Laws] [Beside.Laws] (w64 : Words64) : Accepted := by
  intro g A Φ h Γ pk hA d kept j x σ M cells hp hx e v hv
  obtain ⟨r, e', hr⟩ := spec_imp_exists (GlazeLasting.Inner.combine_spec w64 h (fine w64 h kept).inner j x hx)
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

end Refine.GlazeLevers.Desk
