import Refine.MoulinHelpedSealed.Layer.Main
import Refine.MoulinHelped.Proof.Key.Claim
import Rust.MoulinHelpedAbove.Funs
/-! # The wrapper of helped Moulin around its key generation -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {olds news : List (Party G)} {s : moulin_helped.sealed.KeyGen} {due}
  {incoming cut : Slice U8}

theorem channel_eq (s : moulin_helped.keygen.KeyGen) : s.channel = ok s.inner.ch := rfl
/-- A reply that fails an outer test ends both calls. -/
theorem made_refuses (L : LayerClaim R i keys hedge) {a} (S : Seated R s.inner.inner.ch olds news i keys) (hl : R.listed = olds ++ news) (W : Waits s.layer due)
    (T : Tested R i keys hedge due (bytes incoming.val) (.inl a)) : letI := R.X.ext
    s.round incoming ⦃ r => r.1 = .Err a ⦄ ∧ s.confirm incoming ⦃ r => r = .Err a ⦄ := by
  unfold moulin_helped.sealed.KeyGen.round moulin_helped.sealed.KeyGen.confirm
  simp only [take_err L S hl W T, bind_tc_ok, uncurry_apply_pair, go_off, go_back]
  exact ⟨(spec_ok _).2 rfl, (spec_ok _).2 rfl⟩
/-- A reply that passes goes to the inner call, whose message is sealed. -/
theorem made_passes (L : LayerClaim R i keys hedge) {inner} {tail : Octets} (S : Seated R s.inner.inner.ch olds news i keys) (hl : R.listed = olds ++ news)
    (W : Waits s.layer due) (T : Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val))) (C : Cuts incoming cut inner) : letI := R.X.ext
    let ch := { s.inner.inner.ch with tail := tail }; let x : moulin_helped.keygen.KeyGen := { s.inner with inner := { s.inner.inner with ch := ch } }
    s.confirm incoming = x.confirm cut ∧
    ∀ seed y q, sealed.party.Layer.wide_seed { s.layer with due := alloc.vec.Vec.new U8 } ch cut = .ok (seed, y) → x.round cut seed = .ok q →
      (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ x, q.1 = .Ok (.Done x m)) → Fits R i keys q.2.inner.ch olds news m) → s.round incoming ⦃ r => r.2.inner = q.2 ∧ match q.1 with
        | .Err a => r.1 = .Err a ∧ r.2.layer = y
        | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ Leaves R i keys hedge q.2.inner.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer
        | .Ok (.Done x m) => ∃ out, r.1 = .Ok (.Done x out) ∧ Leaves R i keys hedge q.2.inner.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer ⦄ := by
  obtain ⟨n, e, c⟩ := take_ok L S hl W T C
  unfold moulin_helped.sealed.KeyGen.round moulin_helped.sealed.KeyGen.confirm
  simp only [e, bind_tc_ok, uncurry_apply_pair, go_on, c, channel_eq]
  refine ⟨trivial, fun seed y q hw hq F => ?_⟩
  have W' : Waits y none := let k := wide_keeps hw; ⟨k.1.trans W.1, by rw [k.2]; rfl⟩
  simp only [hw, bind_tc_ok, uncurry_apply_pair, Moulin.secret_deref, hq]
  rcases q with ⟨(m | ⟨x, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back]
  · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inl rfl)) W') fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h⟩
  · exact spec_bind (L.send _ _ _ _ _ false m (F m (.inr ⟨_, rfl⟩)) W') fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, h⟩
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
/-- The first call takes its own sealed task alone, draws as an old party, and keeps the secret for the wide masks. -/
theorem made_starts (L : LayerClaim R i keys hedge) {c kem} {task : Slice U8} {x u t t'} {w : Octets} (h : Ours c) : letI := R.X.ext
    committee.Task.keygen c = .ok t → sealed.sealed_task t = .ok t' → t'.write = .ok w →
      (w.val ≠ task.val → moulin_helped.sealed.KeyGen.start c kem task x ⦃ r => r = .Err .Task ⦄) ∧
      ∀ (drawn : Octets) q, w.val = task.val → Sized R.X.K → SourceIs x hedge u → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t'.group.kind, 0] →
        bytes drawn.val = drawnBytes R i keys hedge u → pairs.Greeting.sealed t' c c false kem (alloc.vec.Vec.new U8) drawn.deref = .ok q →
        match q with
        | .Err a => moulin_helped.sealed.KeyGen.start c kem task x ⦃ r => r = .Err a ⦄
        | .Ok (ch, h, fields) => ∀ p m, keygen.KeyGen.new c ch h fields = .ok (p, m) →
          moulin_helped.sealed.KeyGen.start c kem task x ⦃ r => ∃ z, r = .Ok (z, m) ∧ z.inner = ⟨{ p with task := t' }, none⟩ ∧ Waits z.layer none ∧
            bytes (show Octets from z.layer.secret).val = (bytes drawn.val).drop 64 ⦄ := by
  have no : moulin_majority.require false .Task = ok (.Err .Task) := rfl
  have yes : moulin_majority.require true .Task = ok (.Ok ()) := rfl
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Key.ours_eq c)
  obtain rfl := hb.2 h
  unfold moulin_helped.sealed.KeyGen.start sealed.party.Layer.keygen sealed.party.Layer.keygen_on moulin_helped.keygen.KeyGen.on
  refine fun ht ht' hv => ⟨fun ne => ?_, fun drawn q e hK hx hk hp hd hq => ?_⟩
  · simp only [eb, yes, ht, ht', hv, vec_eq, bytes_inj, ne, decide_false, no, bind_tc_ok, go_on, go_off, go_back]; exact (spec_ok _).2 rfl
  obtain ⟨v, ev, hv'⟩ := kem_eq hK kem
  have l : 64 ≤ drawn.val.length := by rw [← bytes_length, hd]; simp [drawnBytes]
  simp only [eb, decide_true, yes, ht, ht', hv, vec_eq, e, bind_tc_ok, go_on, ev, draw_eq L (joins := false) hx (hv'.trans hk.symm) hp hd, empty_eq, Moulin.secret_deref, hq]
  rcases q with ⟨ch, g, f⟩ | a
  · intro p m hn
    have := key_val
    simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn, LawfulMonad.bind_assoc, Moulin.secret_new]
    step as ⟨z, hz⟩
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun u eu => (spec_ok _).2 ⟨_, rfl, rfl, ⟨rfl, rfl⟩, by
      show bytes u.val = _; rw [eu, hz, ← bytes_drop, key_val]⟩
  · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
end Refine.HelpedLayer
