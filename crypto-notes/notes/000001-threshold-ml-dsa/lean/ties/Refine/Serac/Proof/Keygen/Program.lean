import Refine.Serac.Proof.Keygen.Layout
import Refine.NunatakCores.Proof.Keygen.Finish
/-! # The program of key generation, the start of a holder, and the coordinator -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical Scripts Scripts.OnKeys
open Refine.NunatakCores.Proof.Lay (unc)
open Refine.SeedEngine.Batch.Proof (fromElem_spec)
open Refine.Serac.Keygen (standIn)

theorem standIn_spec {p} (t : seed_engine.keys.Terms) (h : Row p) (ht : Valid t) : keygen.stand_in p t ⦃ r => bytes r.val = standIn p t ⦄ := by
  unfold keygen.stand_in
  refine spec_bind (encodeRow_spec h) fun a ha => ?_
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  step as ⟨l, hl⟩
  refine spec_mono (digest_spec _ l ⟨by decide, by decide⟩) fun x e => ?_
  rw [e, standIn, joined, hl, to_slice_val, ← ha, ← hv, hs]
  simp [parts, Array.make]

variable [X : serac.Ext]
theorem keygenLaysOut : Keygen.LaysOut := fun W p t r _ e => spec_mono (new_runs W p t r e) fun _ h => ⟨h.1, fun a b => (h.2 a b).2.2⟩
theorem keygenStarts : Keygen.Starts := by
  intro W p k o d salt own hk few
  have on := NunatakCores.Proof.recorded_eq W k o few
  refine ⟨fun c => by rcases c with c | c <;> simp [keygen.Keygen.new, on, sealed_eq, family_eq, family_empty, c], fun l c plain e => ?_⟩
  obtain ⟨_, g, rfl, h⟩ := spec_imp_exists (new_runs W p k.terms l e)
  unfold keygen.Keygen.new
  simp only [unc, on, sealed_eq, family_eq, family_empty, bind_tc_ok]
  rw [if_neg (by simp [c, plain, show k.tag.digest.val = [] from hk.fit.tag.1]), g, bind_tc_ok]
  rename_i l
  cases l with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | Ok a =>
    obtain ⟨hp, sv, sh⟩ := h a rfl
    obtain ⟨L, P⟩ := a
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, unc]
    refine spec_bind (standIn_spec k.terms hp hk.fit.valid) fun kid hkid => ?_
    obtain ⟨s, es, -⟩ := spec_imp_exists (drawSalt_spec k kid salt)
    rw [es, bind_tc_ok]
    step as ⟨a1, ha1⟩
    step as ⟨s3, hs3⟩
    step as ⟨out, hout⟩
    split
    · exact .ret ⟨‹_›, rfl⟩
    refine spec_bind (digest_either W k hk) fun d hd => ?_
    rw [delta_plain plain] at hd
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨z, hz⟩
    simp only [keygen.compare.Nodes.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    refine spec_bind (fromElem_spec _ _ (NunatakCores.Keygen.clonePoly _) _) fun v hv => ?_
    refine spec_bind (fromElem_spec _ _ (NunatakCores.Keygen.clonePoly _) _) fun v1 hv1 => ?_
    have me : k.me.val < k.terms.n.val := hk.fit.me
    rw [sv.1] at me
    exact .ret ⟨by simpa using ‹¬ p.sealed = true›, rfl, ⟨⟨hp, me, sh, rfl⟩, by simp [Keygen.HoldsP, hz, RedP], ⟨rfl, by simp [Keygen.HoldsP, RedP], by simp [Keygen.HoldsP, RedP]⟩,
      ⟨by simp [hv], hv ▸ NunatakCores.Keygen.zero_polys 5⟩, by simp [hv1], hv1 ▸ NunatakCores.Keygen.zero_polys 6⟩, rfl, rfl, rfl, hd, rfl, rfl, rfl,
      s, kid, rfl, hkid, es, by rw [hout, hs3, ha1, to_slice_val]⟩

omit X in
theorem salts_loop (W : Words64) (h : keygen.Host) (m : Slice (alloc.vec.Vec U8)) (P) (hp : Row h.profile) (ht : Valid h.terms)
    (hm : m.val.length = h.terms.n.val) (v : alloc.vec.Vec (Array U8 64#usize)) (hv : v.val.length = h.terms.n.val)
    (post : Answer (alloc.vec.Vec (alloc.vec.Vec U8)) × Option seed_engine.relay.Relay → Prop)
    (bad : (∃ s ∈ m.val, s.val.length ≠ 64) → post (.Err .Malformed, none))
    (good : (∀ s ∈ m.val, s.val.length = 64) → ∃ (q : seed_engine.name.Request) (id : Array U8 64#usize) (x : seed_engine.relay.Relay),
      bytes q.kid.val = standIn h.profile h.terms ∧ q.setup = h.setup ∧ q.preparers.val = 2 ^ h.terms.n.val - 1 ∧ q.outsiders.val = 0 ∧
      q.body.val = [] ∧ q.salts.val.map (·.val) = m.val.map (·.val) ∧ bytes id.val = rid q [] ∧ seed_engine.relay.Relay.new P id = ok x ∧
      ∀ out, out.val.map (bytes ·.val) = List.replicate h.terms.n.val (requestBytes q) → post (.Ok out, some x)) :
    keygen.Host.round_loop ⟨0#usize, h.terms.n⟩ h.profile h.terms.n h.terms.f h.terms.holders h.terms.long h.terms.slots h.setup m P v ⦃ post ⦄ := by
  have n31 : h.terms.n.val ≤ 31 := ht.2.2.1
  have mx := NunatakCores.Proof.Sim.max_eq W
  unfold keygen.Host.round_loop
  refine span_loop stepsSize _ (fun k (w : alloc.vec.Vec (Array U8 64#usize)) => w.val.length = h.terms.n.val ∧
    (w.val.map (·.val)).take k = (m.val.map (·.val)).take k) _ _ _ _ ⟨hv, by simp⟩ ?_ ?_
  · rintro i it it' w - hi e ⟨I1, I2⟩
    simp only [keygen.Host.round_loop.body, e, bind_tc_ok, unc]
    step as ⟨x, hx⟩
    split
    · exact .ret (.inr ⟨_, rfl, bad ⟨x, hx ▸ List.getElem_mem _, by scalar_tac⟩⟩)
    have c : x.val.length = 64 := by scalar_tac
    step as ⟨a, back, ha, hback⟩
    step as ⟨s, back2, hs, hback2⟩
    step as ⟨y, hy⟩
    have la : a.val.length = 64 := a.property
    have ly : y.val.length = 64 := by rw [hy, ← hx]; exact c
    step with core.slice.Slice.copy_from_slice.step_spec _ s y.deref (by show s.val.length = y.deref.val.length; rw [hs, la, deref_val, ly])
      as ⟨z, hz⟩
    have ez : (back2 z).val = (m.val[i.val]'(by omega)).val := by rw [hback2, hz, Array.from_slice_val _ _ (by simpa using ly), deref_val, hy]
    refine .inl ⟨_, rfl, by simp [hback, I1], ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, List.take_add_one, List.take_add_one, List.take_set_of_le le_rfl, I2,
      List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem (by simp; omega), ez, List.getElem_map]
  · rintro it it' w e ⟨I1, I2⟩
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at I2
    obtain ⟨⟨kid, _, U, o, body, salts⟩, id, x, q1, rfl, q3, q4, q5, q6, q7, q8, q9⟩ := good fun s hs => by
      have : s.val ∈ w.val.map (·.val) := I2 ▸ List.mem_map_of_mem hs
      obtain ⟨a, -, e⟩ := List.mem_map.1 this
      exact e ▸ a.property
    dsimp only at q1 q3 q4 q5 q6
    obtain rfl : salts = w := alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => Aeneas.Std.Array.ext _ _) (q6.trans I2.symm))
    obtain rfl : body = alloc.vec.Vec.new U8 := alloc.vec.Vec.ext _ _ q5
    obtain rfl : o = 0#u32 := by scalar_tac
    obtain rfl : U = NunatakCores.word32 (2 ^ h.terms.n.val - 1) := Batch.Build.set_eq q3
    simp only [keygen.Host.round_loop.body, e, bind_tc_ok, unc]
    step with standIn_spec h.terms hp ht as ⟨kid', hk⟩
    obtain rfl : kid' = kid := Aeneas.Std.Array.ext _ _ (bytes_injective (hk.trans q1.symm))
    refine ones_spec _ n31 ?_
    simp only [lift, bind_tc_ok]
    step as ⟨id', hid⟩
    obtain rfl : id' = id := Aeneas.Std.Array.ext _ _ (bytes_injective (hid.trans q7.symm))
    rw [q8, bind_tc_ok]
    step as ⟨b, hb⟩
    refine spec_bind (fromElem_spec _ _ (vec_clone _) _) fun out hout => .ret ⟨_, rfl, q9 out ?_⟩
    rw [hout, List.map_replicate, hb]
theorem keygenHosts : Keygen.Hosts := by
  refine fun W => ⟨fun p t setup l _ e => ?_, fun h m hp ht => ⟨fun x a e r => ?_, fun e => ?_⟩⟩
  · obtain ⟨_, g, rfl, -⟩ := spec_imp_exists (new_runs W p t l e)
    unfold keygen.Host.new
    rename_i l
    rcases l with ⟨_, _⟩ | _ <;> simp [g, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  · obtain ⟨_, _⟩ := a
    simp [keygen.Host.round, e, r]
  obtain ⟨p, t, setup, plan, relay⟩ := h
  obtain rfl : relay = none := e
  cases plan with
  | none => simp [keygen.Host.round, core.option.Option.take, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  | some P =>
    dsimp only
    have start {post} (a : m.val.length ≠ t.n.val → post (.Err .Order, ⟨p, t, setup, none, none⟩)) (b : m.val.length = t.n.val →
        ∀ v : alloc.vec.Vec (Array U8 64#usize), v.val.length = t.n.val → keygen.Host.round_loop ⟨0#usize, t.n⟩ p t.n t.f t.holders t.long t.slots
          setup m P v ⦃ z => post (z.1, ⟨p, t, setup, none, z.2⟩) ⦄) : keygen.Host.round ⟨p, t, setup, some P, none⟩ m ⦃ post ⦄ := by
      simp only [keygen.Host.round, core.option.Option.take, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, unc]
      refine spec_bind (fromElem_spec _ _ (array_clone _) _) fun v hv => ?_
      split
      · exact .ret (a (by scalar_tac))
      · exact spec_bind (b (by scalar_tac) v (by simp [hv])) fun ⟨_, _⟩ h => .ret h
    split_ifs with c1 c2
    · exact start (fun _ => ⟨rfl, rfl⟩) fun a => absurd a c1
    · refine start (fun a => absurd a c1) fun a v hv => salts_loop W ⟨p, t, setup, none, none⟩ m P hp ht a v hv _ (fun _ => ⟨rfl, rfl⟩) fun g => ?_
      obtain ⟨s, hs, n⟩ := c2
      exact absurd (g s hs) n
    · intro q id x q1 q2 q3 q4 q5 q6 q7 q8
      exact start (fun a => absurd a c1) fun a v hv => salts_loop W ⟨p, t, setup, none, none⟩ m P hp ht a v hv _ (fun b => absurd b c2)
        fun _ => ⟨q, id, x, q1, q2, q3, q4, q5, q6, q7, q8, fun out o => ⟨rfl, out, rfl, o⟩⟩

end Refine.Serac.Proof
