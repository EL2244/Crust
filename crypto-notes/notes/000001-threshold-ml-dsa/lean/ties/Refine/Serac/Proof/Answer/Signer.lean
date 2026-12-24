import Refine.Serac.Proof.Answer.Steps
/-! # Open and Answer at a signer -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.NunatakCores.Proof.Sign (hold_length hold_red)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

variable {sh : key.Share} {layer : Slice (Array U8 32#usize)} {L : view.Limits}

theorem refused_spec (W : Words64) (names : answer.Names) (κ : items.Kit) (vw : Array U8 64#usize) (out : alloc.vec.Vec U8) (reply : Slice U8)
    (z : Slice U32) (e : Both.parse (1, 1) (bytes reply.val) = none) :
    answer.send_answer (sh, layer, L) names κ vw reply z out ⦃ r o => r = .Err .Malformed ∧ o = out ⦄ := by
  unfold answer.send_answer
  refine spec_bind (zeros_spec _ _) fun x ⟨sx, _⟩ => spec_bind (addBoth_spec W x reply sx (by decide) (by decide)) fun ⟨r, y⟩ ⟨_, h⟩ => ?_
  rw [show Both.parse ((1#usize).val, (1#usize).val) (bytes reply.val) = none from e] at h
  obtain ⟨rfl, -⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

theorem send_answer_spec (W : Words64) {a b} (names : answer.Names) (κ : items.Kit) (vw : Array U8 64#usize) (out : alloc.vec.Vec U8)
    (reply : Slice U8) (z : Slice U32) (h : Signer sh layer L κ.signers.val) (hk : sh.group.profile.kind = .First)
    (hκ : FitKit sh.group.profile κ) (ho : out.val.length < 2 ^ 58) (lz : z.val.length = 1280) (hz : Red z.val)
    (ea : Both.parse (1, 1) (bytes reply.val) = some a) (e : answerMessage sh (keyBytes layer.val) κ (bytes names.kit.1.val, names.kit.2.val)
      (bytes vw.val) (bytes reply.val) a (resQ z.val) = some b) :
    answer.send_answer (sh, layer, L) names κ vw reply z out ⦃ r o => r = .Ok () ∧ bytes o.val = bytes out.val ++ b ⦄ := by
  have row := h.share.group.row
  have := row.sizes
  have := Put.usize_max W
  have lS := hκ.sets.1.length
  obtain ⟨⟨g, i⟩, nonce⟩ := names
  obtain ⟨ξ, e1, d1⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨hand, e2, d2⟩ := Option.bind_eq_some_iff.1 d1
  obtain ⟨x, e3, d3⟩ := Option.bind_eq_some_iff.1 d2
  obtain ⟨lock, e4, d4⟩ := Option.bind_eq_some_iff.1 d3
  obtain ⟨y, e5, d5⟩ := Option.bind_eq_some_iff.1 d4
  obtain rfl := Option.some.inj d5
  clear e d1 d2 d3 d4 d5
  obtain ⟨a1, a2, -⟩ := parse_lengths ea
  unfold answer.send_answer
  refine spec_bind (zeros_spec _ _) fun x0 ⟨sx, ex⟩ => spec_bind (addBoth_spec W x0 reply sx (by decide) (by decide)) fun ⟨r, s⟩ ⟨ss, hs⟩ => ?_
  rw [show Both.parse ((1#usize).val, (1#usize).val) (bytes reply.val) = some a from ea] at hs
  obtain ⟨rfl, es⟩ := hs
  have es : both s = a := by
    obtain ⟨p, k⟩ := a
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 a1
    obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 a2
    rw [es, ex]; simp [Both.add, Both.zeros]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, alloc.vec.Vec.deref_mut, ct.open_slice]
  refine spec_bind (NunatakCores.Proof.small_spec' row.cores) fun E hE => spec_bind (second_spec vw reply) fun v hv => ?_
  rw [← hv] at e1 e3 e4 e5 ⊢
  refine spec_bind (Batch.Proof.members_spec κ.signers) fun all hall => ?_
  have la : all.val.length = T sh.group.profile := by rw [← lS, ← hall, nats_length]
  refine spec_bind (kitWeights h hκ hE).1 fun ⟨l1, l2⟩ ⟨hl1, hl2⟩ => spec_bind (kitWeights h hκ hE).2 fun ⟨m1, m2⟩ ⟨hm1, hm2⟩ => ?_
  refine keys_then sh v e1 _ fun ⟨k1, k2⟩ hkeys => spec_bind (vec_at s.p 0#usize (by rw [ss.1]; decide)) fun p0 ep => ?_
  have hp : IsSix p0 a.p[0]! := ep ▸ es ▸ ss.atP (i := 0) (by decide)
  have rs := hκ.screens
  generalize hsc : κ.screens = sc at rs e3
  obtain ⟨c1, c2⟩ := sc
  refine spec_bind (scaleSix p0 m1 hp hm1) fun s1 h1 => spec_bind (scaleSix c1 l1 (isSix_self rs) hl1) fun s3 h3 => ?_
  refine spec_bind (plusSix s1 s3 h1 h3) fun s4 h4 => spec_bind (vec_at s.k 0#usize (by rw [ss.2.1]; decide)) fun k3 ek => ?_
  have hk3 : elK k3 = a.k[0]! := ek ▸ es ▸ ss.atK (i := 0) (by decide)
  refine spec_bind (timesK_spec k3 m2) fun k4 g4 => spec_bind (timesK_spec c2 l2) fun k5 g5 => spec_bind (plusK_spec k4 k5) fun k6 g6 => ?_
  refine spec_bind (hands_spec W sh L layer g (.Kit i) _ _ row h.named h.layer hκ.sets.1 hκ.sets.2 e2) fun hd ⟨sh', eh⟩ => ?_
  refine spec_bind (toward_spec (t := T sh.group.profile) κ all.deref sh.me (s4, k6) (k1, k2) hd (deref_val _ ▸ la) (by omega)
    (by simpa [tagging, hk] using hκ.factors.1) hκ.factors.2 ⟨h4.1, rfl⟩ hkeys sh')
    fun t ⟨st, et⟩ => ?_
  rw [deref_val, hall, eh, show twin (s4, k6) = (_, a.k[0]! * (weights sh κ.signers.val).2 + elK c2 * (weights sh (everyone sh.group.profile)).2) from
    Prod.ext h4.2 (by rw [← hk3, ← hm2, ← hl2, ← g4, ← g5, ← g6]; rfl)] at et
  refine spec_bind (among_spec (y := x) _ h t _ _ v (by constructor <;> decide +kernel) (by constructor <;> decide +kernel) st (et ▸ e3))
    fun x1 ⟨s1', q1⟩ => spec_bind (twins_spec W x1 s1' (by omega)) fun ⟨last, x2⟩ ⟨hl, s2, q2⟩ => ?_
  refine spec_bind (answerWrap_spec W L v sh.me k1 last.val.slice hkeys.1) fun w hw => ?_
  refine spec_bind (encodeBoth_spec W x2 out s2 (by omega) (by simp) (by omega)) fun o1 ho1 => ?_
  have lx := s1'.lengths
  rw [q2, q1, Both.write, List.flatMap_nil, List.append_nil] at ho1
  rw [show bytes last.val.slice.val = _ from hl, q1, show elSix k1 = ξ from congrArg Prod.fst hkeys.2] at hw
  have l1 := congrArg List.length ho1
  have l2 := congrArg List.length hw
  simp only [bytes_length, List.length_append, sixesBytes_length, wrapped, xorBytes, List.length_zipWith, flatK_length, Mldsa.read,
    List.length_ofFn, ← q1, lx.1, lx.2, min_self] at l1 l2
  refine spec_bind (extend_spec' _ (fun _ => rfl) o1 _ (by rw [deref_val]; change _ + w.val.length ≤ _; omega)) fun o2 ho2 => ?_
  rw [deref_val] at ho2
  refine spec_bind (answerLock_spec W v sh.me (k1, k2) hkeys.1 (hkeys.2 ▸ e4)) fun lk ⟨ll, hlk⟩ => ?_
  refine spec_bind (masked_spec h all.deref v z lk.val.slice (deref_val _ ▸ hall) lz hz hlk ((hold_length hlk).symm.trans ll) e5) fun m ⟨hm, lm⟩ => ?_
  refine spec_bind (wipe_twin _) fun _ _ => spec_bind (wipe_twin _) fun _ _ => ?_
  have lm' := hold_length hm
  have lo : o2.val.length = o1.val.length + w.val.length := by rw [ho2, List.length_append]; rfl
  refine spec_bind (put_values_spec W o2 _ _ (by omega) (by rw [deref_val]; change m.val.length < _; omega) (by simp)
    fun c hc => (hold_red hm c (by rwa [deref_val] at hc)).trans (by decide)) fun o3 ho3 => (spec_ok _).2 ⟨rfl, ?_⟩
  rw [ho3, deref_val, ho2, bytes, List.map_append, ← bytes, ← bytes, ho1, List.append_assoc, List.append_assoc, List.append_assoc]
  exact congrArg _ (congrArg _ (congr (congrArg _ hw) (congrArg _ hm)))

theorem answers_holds : Answers := fun W _ _ _ names κ vw out h hk hκ ho =>
  ⟨fun t _ D β u _ ht hD hβ lu hu e => send_open_spec W names κ vw out t D β u h hκ ho ht hD hβ lu hu e, fun reply z lz hz => by
    split
    · exact refused_spec W names κ vw out reply z ‹_›
    · exact fun _ e => send_answer_spec W names κ vw out reply z h hk hκ ho lz hz ‹_› e⟩

end Refine.Serac.Proof
