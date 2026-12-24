import Refine.FrazilLarge.Proof.Keygen.HostLoops
import Refine.FrazilLarge.Proof.Keygen.Base
/-! The coordinator's part of key generation. -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Hosting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.keygen (Keygen Host)
open large_engine.keys (Keys Request)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes)
open FrazilLarge.Calls LargeEngine.Calls
open Small (stand_in_spec parts_spec partsOk after_spec group_spec seed_of_spec view_eq relayed_shape)
open Script (branch_ok branch_err residual_err)

section
variable {H : Host} {m : Slice (alloc.vec.Vec U8)}
theorem halts_of {e : Abort} (h : Host.answer H m ⦃ r H' => r = .Err e ∧ ∃ x n, H' = { H with relay := x, number := n } ⦄) :
    Halts (Host.round H m) H e := by
  unfold Host.round Halts
  refine spec_bind h ?_
  rintro ⟨_, _⟩ ⟨rfl, x, n, rfl⟩
  simp [core.result.Result.is_err]
theorem replies_of {l : List Bytes} {c : Host → Prop} (h : Replies (Host.answer H m) l c) : Replies (Host.round H m) l c := by
  unfold Host.round Replies
  refine spec_bind h ?_
  rintro ⟨_, _⟩ ⟨⟨v, rfl, h1⟩, h2⟩
  simpa [core.result.Result.is_err, h1] using h2
end

theorem salted_spec (i : Usize) : 64#usize * UScalar.cast_fromBool .Usize (i < 2#usize) ⦃ (r : Usize) => r.val = if i.val < 2 then 64 else 0 ⦄ := by
  have := usize_big
  have e : (UScalar.cast_fromBool .Usize (i < 2#usize)).val = if i.val < 2 then 1 else 0 := by split <;> simp [*]
  refine spec_mono (Usize.mul_spec (by rw [e]; split <;> scalar_tac)) fun r hr => ?_
  rw [hr, e]; split <;> rfl

variable [W : Fact Words64]
theorem new_spec (p : Profile) (setup : Digest) (h : p.terms.f.val < 2 ^ 62) : Host.new p setup ⦃ r => match r with
    | .Ok H => FitHost H ∧ H.profile = p ∧ H.setup = setup ∧ H.relay = none ∧ H.number.val = 0 ∧ bytes H.view.val = zeros 64 ∧
        bytes H.rho.val = zeros 32 ∧ H.group = none
    | .Err e => e = .Order ∧ ¬ Listed p ⦄ := by
  unfold Host.new
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨⟨hb.1 ‹_›, by simp, nofun⟩, rfl, rfl, rfl, rfl, Proof.Pairs.zero_bytes _, Proof.Pairs.zero_bytes _, rfl⟩
  · exact (spec_ok _).2 ⟨rfl, mt hb.2 ‹_›⟩
/-- The request for the salts that end the messages. -/
theorem request_spec (H : Host) (P) (body : Slice U8) (m : Slice (alloc.vec.Vec U8)) (hb : body.val.length ≤ 64) (hm : m.val.length ≤ 100)
    (h : ∀ x ∈ owned m.val, 64 ≤ x.length) : ∃ q : Request, bytes q.kid.val = standIn H.profile ∧ q.setup = H.setup ∧ q.body.val = body.val ∧
      digests q.salts = (owned m.val).map (fun b => b.drop (b.length - 64)) ∧ (LargeEngine.requestBytes q).length ≤ 2 ^ 20 ∧ ∀ z, Relay.new P q = .ok z →
      Host.request H P body m ⦃ r H' => match z with
        | .Ok x => (∃ v, r = .Ok v ∧ bytes v.val = LargeEngine.requestBytes q) ∧ H' = { H with relay := some x }
        | .Err e => r = .Err e ∧ H' = H ⦄ := by
  obtain ⟨z, e1, -, l1⟩ := spec_imp_exists (Proof.Pairs.zero_arrays 64#usize m.len)
  obtain ⟨s, e2, h2⟩ := spec_imp_exists (salts_loop m (fun x hx => by simpa using h _ (List.mem_map_of_mem hx)) z (by simpa using l1))
  obtain ⟨a, e3, h3⟩ := spec_imp_exists (stand_in_spec H.profile)
  have ls : s.val.length = m.val.length := by simpa [digests, owned] using congrArg List.length h2
  refine ⟨⟨a, H.setup, ⟨body⟩, s⟩, h3, rfl, rfl, h2, ?_, fun y e => ?_⟩
  · simp only [LargeEngine.requestBytes, List.length_append, bytes_length, le_length, digests, Proof.Pairs.flat_size, vec_mk_val, Array.property]
    simp; omega
  unfold Host.request
  simp only [e1, e2, e3, to_vec_eq, e, bind_tc_ok]
  rcases y with x | e
  · simp only [branch_ok, bind_tc_ok]
    step with Request.encode_spec ⟨a, H.setup, ⟨body⟩, s⟩ (by simp; omega) (by simp; omega) as ⟨v, hv⟩
    exact ⟨v, rfl, hv⟩
  · simp [branch_err, residual_err]
theorem relay_spec (H : Host) (m : Slice (alloc.vec.Vec U8)) (hH : FitHost H) (r : Relay) (hr : H.relay = some r) :
    ∀ x r', Relay.impl.round r m = .ok (x, r') → LargeEngine.Formed r'.plan → match x with
      | .Err e => Halts (Host.round H m) H e
      | .Ok out => Replies (Host.round H m) (owned out.val) fun H' => if r'.stopped = false ∧ r'.round.val = rounds r'.plan then
          H' = { H with relay := none, view := H'.view } ∧ bytes H'.view.val = named (bytes r'.view.val) (2 * (H.number.val - 1)) []
        else H' = { H with relay := some r' } := by
  intro x r' e hP
  have ea : Host.answer H m = Host.answer H m := rfl
  conv at ea => rhs; unfold Host.answer
  obtain ⟨h1, h2, h3⟩ := hH
  have h4 := (h3 r hr).2
  have := usize_big
  rcases x with out | a
  · refine replies_of ?_
    simp only [hr, e, bind_tc_ok, uncurry_apply_pair, branch_ok, Relay.digest, lift] at ea
    rw [Replies, ea]
    step with ended_spec r' hP as ⟨b, hb⟩
    split
    · step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with after_spec r'.view j (Std.Array.empty _).to_slice (v := []) (by simp [AreData, Std.Array.empty]) (by simp [Light]) as ⟨a, ha⟩
      exact ⟨⟨_, rfl, rfl⟩, ⟨h1, h2, nofun⟩, by rw [if_pos (hb.1 ‹_›), ha, hj, hi]⟩
    · refine (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, ⟨h1, h2, fun y hy => ?_⟩, by rw [if_neg (mt hb.2 ‹_›)]⟩
      obtain rfl := Option.some.inj hy
      exact ⟨hP, h4⟩
  · refine halts_of ?_
    simp only [hr, e, bind_tc_ok, uncurry_apply_pair, branch_err, residual_err] at ea
    rw [ea]
    exact (spec_ok _).2 ⟨rfl, _, _, rfl⟩
theorem lists_spec (H : Host) (m : Slice (alloc.vec.Vec U8)) (hH : FitHost H) (hr : H.relay = none) :
    let (p, i, ν, call, l) := (H.profile, H.number.val, bytes H.view.val, Host.round H m, owned m.val)
    let salted := if i < 2 then 64 else 0
    if 4 < i ∨ l.length ≠ p.terms.n.val then Halts call H .Order
    else if ∃ x ∈ l, x.length < salted ∨ i = 0 ∧ x.length ≠ 64 then Halts call H .Malformed
    else if i = 0 then Asks call H (keygen.first p) [] l (List.replicate l.length [])
    else match listRelayed p.terms (partsOf p i) (l.map fun x => x.take (x.length - salted)) with
      | .error e => Halts call H e
      | .ok (out, shown) => if i = 1 then Asks call H (keygen.second p) (named ν 1 shown) l out
        else if i = 4 then match groupOf p (bytes H.setup.val) ν (bytes H.rho.val) shown with
          | .error e => Halts call H e
          | .ok g => Replies call out (· = { H with number := 5#usize, group := some g })
        else Replies call out fun H' => H' = { H with number := word (i + 1), view := H'.view, rho := H'.rho } ∧
          bytes H'.view.val = named ν (i + 1) shown ∧ bytes H'.rho.val = if i = 3 then seedOf (partNo shown 0) else bytes H.rho.val := by
  have ea : Host.answer H m = Host.answer H m := rfl
  conv at ea => rhs; unfold Host.answer
  obtain ⟨h1, h2, -⟩ := hH
  have sz := h1.sizes
  have big := usize_big
  have none' := hr
  have same : ∃ x n, H = { H with relay := x, number := n } := ⟨_, _, rfl⟩
  simp only [hr] at ea
  dsimp only
  rw [owned_length]
  split
  · refine halts_of ?_
    rw [ea]
    split
    · exact (spec_ok _).2 ⟨rfl, same⟩
    · rw [if_pos (by clear ea; scalar_tac)]
      exact (spec_ok _).2 ⟨rfl, same⟩
  rename_i c
  have c1 : H.number.val ≤ 4 := by omega
  have c2 : m.val.length = H.profile.terms.n.val := by omega
  obtain ⟨salted, e1, hs⟩ := spec_imp_exists (salted_spec H.number)
  obtain ⟨⟨lists, good⟩, e2, hg, hl⟩ := spec_imp_exists (strip_loop H.number salted m)
  rw [if_neg (by clear ea; scalar_tac), if_neg (by clear ea; scalar_tac)] at ea
  simp only [lift, bind_tc_ok, e1, e2, uncurry_apply_pair] at ea
  rw [← hs]
  split
  · refine halts_of ?_
    rw [ea, if_neg fun d => hg.1 d ‹_›]
    exact (spec_ok _).2 ⟨rfl, same⟩
  rename_i c3
  obtain ⟨next, e3, hn⟩ := spec_imp_exists (Usize.add_spec (x := H.number) (y := 1#usize) (by clear ea; scalar_tac))
  have hn : next.val = H.number.val + 1 := hn
  have wn : word (H.number.val + 1) = next := by rw [← hn, word_self]
  rw [if_pos (hg.2 c3), e3, bind_tc_ok] at ea
  have long : H.number.val < 2 → ∀ x ∈ owned m.val, 64 ≤ x.length := fun d x hx => by
    by_contra u
    exact c3 ⟨x, hx, .inl (by rw [hs, if_pos d]; omega)⟩
  split
  · rw [if_pos (by clear ea; scalar_tac)] at ea
    intro y ey
    rcases y with ⟨w, P⟩ | e
    · obtain ⟨q, q1, q2, q3, q4, q5, hq⟩ := request_spec { H with relay := none, number := next } P (Std.Array.empty U8).to_slice m
        (by simp) (by omega) (long (by omega))
      refine ⟨q, q1, q2, by simp [q3, Std.Array.empty], q4, fun z ez => ?_⟩
      simp only [ey, bind_tc_ok, branch_ok] at ea
      have hq := hq z ez
      rcases z with r | e
      · refine fun hP => replies_of ?_
        rw [Replies, ea]
        refine spec_bind hq ?_
        rintro ⟨_, _⟩ ⟨⟨v, rfl, hv⟩, rfl⟩
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
        step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) v _ (Rust.vec_clone v) as ⟨u, hu, _⟩
        exact ⟨⟨u, rfl, by simp [owned, hu, hv, c2]⟩, ⟨h1, by dsimp only; omega, fun y hy => Option.some.inj hy ▸ ⟨hP, by dsimp only; omega⟩⟩,
          by rw [wn]⟩
      · refine halts_of ?_
        rw [ea]
        refine spec_bind hq ?_
        rintro ⟨_, _⟩ ⟨rfl, rfl⟩
        simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, _, _, rfl⟩
    · refine halts_of ?_
      simp only [ey, bind_tc_ok, branch_err, residual_err] at ea
      rw [ea]
      exact (spec_ok _).2 ⟨rfl, _, _, rfl⟩
  rename_i c4
  obtain ⟨v, e4, hv⟩ := spec_imp_exists (parts_spec H.profile h1 H.number)
  have ok := partsOk h1 H.number.val
  obtain ⟨r, e5, hr'⟩ := spec_imp_exists (list.relay_spec H.profile.terms v.deref lists.deref h1.valid (by rwa [deref_val, hv]))
  rw [deref_val, deref_val, hv, hl (hg.2 c3)] at hr'
  rw [if_neg (by clear ea; scalar_tac)] at ea
  simp only [e4, e5, bind_tc_ok] at ea
  split <;> rename_i e6 <;> rw [e6] at hr' <;> rcases r with ⟨out, slots⟩ | e <;> try exact hr'.elim
  · refine halts_of ?_
    simp only [bind_tc_ok, branch_err, residual_err] at ea
    rw [ea]
    exact (spec_ok _).2 ⟨congrArg _ hr', _, _, rfl⟩
  obtain ⟨rfl, hd⟩ := hr'
  have hd : AreData slots.deref.val _ := deref_val slots ▸ hd
  have shape := relayed_shape e6
  have light := shape.light h1 (by omega)
  simp only [bind_tc_ok, branch_ok, uncurry_apply_pair] at ea light shape ⊢
  split
  · rename_i c5
    rw [if_pos (by clear ea; scalar_tac)] at ea
    intro y ey
    rcases y with ⟨w, P⟩ | e
    · obtain ⟨a, e7, ha⟩ := spec_imp_exists (after_spec H.view 1#usize _ hd light)
      obtain ⟨q, q1, q2, q3, q4, q5, hq⟩ := request_spec { H with relay := none, number := next } P a.to_slice m
        (by simp) (by omega) (long (by omega))
      refine ⟨q, q1, q2, by rw [q3, to_slice_val, ha]; rfl, q4, fun z ez => ?_⟩
      simp only [ey, e7, bind_tc_ok, branch_ok, uncurry_apply_pair] at ea
      have hq := hq z ez
      rcases z with r | e
      · refine fun hP => replies_of ?_
        rw [Replies, ea]
        refine spec_bind hq ?_
        rintro ⟨_, _⟩ ⟨⟨v, rfl, hv⟩, rfl⟩
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
        step with append_loop W.out out v (relayed_le e6 ok) (by rw [← bytes_length, hv]; omega) as ⟨u, hu⟩
        exact ⟨⟨u, rfl, by rw [hu, hv]⟩, ⟨h1, by dsimp only; omega, fun y hy => Option.some.inj hy ▸ ⟨hP, by dsimp only; omega⟩⟩, by rw [wn]⟩
      · refine halts_of ?_
        rw [ea]
        refine spec_bind hq ?_
        rintro ⟨_, _⟩ ⟨rfl, rfl⟩
        simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, _, _, rfl⟩
    · refine halts_of ?_
      simp only [ey, bind_tc_ok, branch_err, residual_err] at ea
      rw [ea]
      exact (spec_ok _).2 ⟨rfl, _, _, rfl⟩
  rename_i c5
  rw [if_neg (by clear ea; scalar_tac)] at ea
  split
  · rename_i c6
    rw [if_pos (by clear ea; scalar_tac)] at ea
    obtain ⟨r, e7, hr⟩ := spec_imp_exists (group_spec _ h1 H.setup H.view H.rho slots.deref hd (c6 ▸ shape))
    simp only [e7, bind_tc_ok] at ea
    split <;> rename_i e8 <;> rw [e8] at hr <;> rcases r with g | e <;> try exact hr.elim
    · refine halts_of ?_
      simp only [bind_tc_ok, branch_err, residual_err] at ea
      rw [ea]
      exact (spec_ok _).2 ⟨congrArg _ hr, _, _, rfl⟩
    · refine replies_of ?_
      simp only [bind_tc_ok, branch_ok] at ea
      rw [Replies, ea]
      exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, ⟨h1, by dsimp only; omega, nofun⟩, by
        rw [show next = 5#usize from UScalar.eq_of_val_eq (by rw [hn, c6]; rfl), show g = _ from hr.1, none']⟩
  rename_i c6
  rw [if_neg (by clear ea; scalar_tac)] at ea
  refine replies_of ?_
  rw [Replies, ea]
  split
  · have c7 : H.number.val = 3 := by clear ea; scalar_tac
    rw [c7, show partsOf H.profile 3 = [⟨.Bit, 32#usize, H.profile.terms.f⟩] from rfl] at shape
    obtain ⟨_, _, ⟨g, rfl, hg⟩, e7, rfl⟩ := List.forall₂_cons_right_iff.1 shape
    obtain rfl := List.forall₂_nil_right_iff.1 e7
    obtain ⟨d, l, e8, -, e9⟩ := List.forall₂_cons_right_iff.1 (deref_val slots ▸ hd)
    obtain ⟨x, ex, hx⟩ := view_eq onBit e8
    have : 0 < slots.val.length := by simp [e9]
    obtain ⟨g1, g2⟩ := Prod.mk.inj hg
    step as ⟨d', hd'⟩
    rw [show d' = d by simp [hd', e9], ex]
    simp only [bind_tc_ok, branch_ok]
    step with seed_of_spec x hx (by rw [g1]; show _ ≤ _ * 8; omega) g2 as ⟨a, ha⟩
    step with after_spec H.view next _ hd light as ⟨u, hu⟩
    exact ⟨⟨_, rfl, rfl⟩, ⟨h1, by dsimp only; omega, nofun⟩, by rw [wn, ← hr], by rw [hu, hn], by rw [if_pos c7, ha]; rfl⟩
  · have c7 : H.number.val ≠ 3 := by clear ea; scalar_tac
    step with after_spec H.view next _ hd light as ⟨u, hu⟩
    exact ⟨⟨_, rfl, rfl⟩, ⟨h1, by dsimp only; omega, nofun⟩, by rw [wn, ← hr], by rw [hu, hn], by rw [if_neg c7]⟩
omit W in
theorem hosts : Hosts := fun W => have : Fact Words64 := ⟨W⟩; ⟨new_spec, fun H m hH => ⟨by unfold Host.impl.group; cases H.group <;> rfl, by
  dsimp only
  split
  · exact relay_spec H m hH _ ‹_›
  · exact lists_spec H m hH ‹_›⟩⟩

end Refine.FrazilLarge.Generation.Hosting
