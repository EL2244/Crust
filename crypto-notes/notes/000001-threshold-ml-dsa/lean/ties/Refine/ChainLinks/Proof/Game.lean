import Refine.ChainLinks.Proof.Hybrid
import Refine.ChainLinks.Proof.Frames
import Refine.Handshake.Proof.Game
/-! The code replies as the honest party of the game. -/
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Refine.Handshake chain_handshake chain_links

theorem is_game : IsGame := by
  intro P d pk sk
  have sg : ∀ ns m, signature .MlDsa65 sk ns m = signed sk (frame ns m) := fun ns m => (signed_frame sk ns m).symm
  have nm : ∀ k, nameOf k = ((setting P d).hash nameLabel k).1 := fun k => (List.Vector.toList_ofFn _).symm
  obtain ⟨l1, -, l3⟩ : Fips204.ml65.pkLen = 1952 ∧ Fips204.ml65.skLen = 4032 ∧ Fips204.ml65.sigLen = 3309 := by
    simpa only [Prod.mk.injEq] using Fips204.lengths_hold.2.1
  refine ⟨?_, sg⟩
  unfold form Handshake.identity Setting.identity
  congr 1
  · funext ns m
    cases d <;> simp [wrap, setting, sg]
  · funext p ns m s
    rw [verifies_iff]
    cases d <;> simp [Valid, ValidNamed, framed, Refine.Mldsa.par, l1, nm, Channels.keyOf, bare, Channels.«name», setting, screened, Consensus.standard]

theorem plays {T : Type} {inst : steps.Identity T} {me : T} {d pk sk}
    (h : Handshake.Answers inst me (form .MlDsa65 d pk sk) fun ns m => (signature .MlDsa65 sk ns m).isSome) :
    Plays inst me d pk sk := by
  intro X P n m i fake st R hi G len play answers
  have A : Handshake.Answers inst me (Handshake.identity P d pk sk) fun ns m => (signed sk (frame ns m)).isSome := by
    simpa only [(is_game P d pk sk).1, (is_game P d pk sk).2] using h
  obtain ⟨a1, a2, a3, a4, -⟩ := refines_steps X P _ inst me _ _ R A
  have g := fun y => Channels.gameRunsSteps G n m len fake pk (fun x => (signed sk x).getD []) y st i hi
  have ctLen : G.ctLen = 1701 := by show P.inner.ctLen + 133 = _; rw [R.ctLen]
  refine ⟨fun y ns x h1 h2 free hs => ?_, fun ns peer draw h1 h2 hn => ?_, fun ns peer syn draw h1 hn => ?_, fun y a s msg hs ho hm he na =>
    ⟨fun dl hd D ek can => ?_, fun l ct k hd hc hk L => ?_⟩⟩
  · refine spec_mono (A.sign ns x h1 h2 hs) fun r hr => ⟨_, ?_, hr.1⟩
    simp only [play, Channels.answer, if_neg free, Channels.signer, if_true, map_pure]
  · refine spec_mono (a1 ns peer draw h1 h2) fun r hr => ?_
    let seed := seedOf (blocks (.dial i (bytes ns.val) (bytes peer.val)) draw)
    exact ⟨⟨i, true, bytes ns.val, Channels.«name» G pk, bytes peer.val, G.pub seed, seed, none, none, none, False,
      Unsafe G st (bytes peer.val), False⟩, (g _).1 _ _ hn,
      spec_mono (opening_spec A r.2) fun _ e => e.trans (by rw [hr.2]; rfl), rfl, hr.1, rfl⟩
  · intro c can
    have gl := (g (blocks c draw)).2.1 (bytes ns.val) (bytes peer.val) (bytes syn.val) hn
    have form : ∀ b, listenStart G.toKem G.kdf (Handshake.identity P d pk sk) (bytes ns.val) (bytes peer.val) (bytes syn.val)
        (coinsOf (blocks c draw)) = .ok b → b.1 = Channels.«name» G pk ++ bytes peer.val ++ bytes syn.val ++
          (G.enc (bytes syn.val) (coinsOf (blocks c draw))).1 := fun b e => by
      unfold listenStart at e
      split at e
      · cases e
      · split at e <;> cases e; rfl
    refine spec_mono (a2 ns peer syn draw h1 fun b e => ?_) fun r hr => ?_
    · have e' : listenStart G.toKem G.kdf (G.identity len pk fun x => (signed sk x).getD []) (bytes ns.val) (bytes peer.val)
          (bytes syn.val) (coinsOf (blocks c draw)) = .ok b := e
      rw [e'] at gl
      rw [form b e]
      have := can _ _ _ gl rfl
      simp only [answers, Session.signed, Session.body, Bool.false_eq_true, if_false] at this
      exact this
    · change Same _ r (listenStart G.toKem G.kdf (Handshake.identity P d pk sk) _ _ _ (coinsOf (blocks c draw))) at hr
      change _ = pure (match listenStart G.toKem G.kdf (Handshake.identity P d pk sk) _ _ _ (coinsOf (blocks c draw)) with
        | .ok r => _ | .error _ => _) at gl
      cases e : listenStart G.toKem G.kdf (Handshake.identity P d pk sk) (bytes ns.val) (bytes peer.val) (bytes syn.val)
        (coinsOf (blocks c draw)) <;> rw [e] at hr gl <;> cases r <;> first | exact hr.elim | skip
      · exact ⟨_, gl, fun _ h => by cases h⟩
      · refine ⟨_, by rw [sent, hr.2]; exact gl, fun _ h => ?_⟩
        cases h
        exact ⟨_, _, _, rfl, rfl, rfl, (form _ e ▸ hr.1 :)⟩
  · let x := bytes msg.val
    refine spec_mono (a3 dl s.ns s.peer s.secret msg D fun _ _ => ?_) fun r hr => ⟨fun ne => ?_, fun eq => ?_⟩
    · simp only [answers, Session.signed, Session.body, hd, if_true, hm, ek] at can
      exact can
    · have : x.length ≠ (Channels.composite P).ctLen + (Handshake.identity P d pk sk).sigLen + 32 ∨
          s.peer.length ≠ (Handshake.identity P d pk sk).«name».length := .inl (by rwa [show (Channels.composite P).ctLen = 1701 from ctLen])
      rw [dialEnd, if_pos this] at hr
      exact hr.length
    · obtain ⟨st', h1, h2⟩ := ((g y).2.2 a s x hs ho hm he na).1 hd ek (ctLen ▸ eq)
      obtain ⟨e1, e2⟩ := hr.sent (f := fun a => bytes a.1.val) (g := (·.1)) (u := fun a => key a.2) (v := (·.2)) fun _ _ h => h
      exact ⟨st', e1 ▸ ctLen ▸ h1, fun k => (h2 k).trans (e2 k)⟩
  · let x := bytes msg.val
    refine spec_mono (a4 l s.ns s.peer _ k msg L) fun r hr => ⟨fun ne => ?_, fun eq => ?_⟩
    · rw [listenEnd, if_pos (show x.length ≠ (Handshake.identity P d pk sk).sigLen + 32 from ne)] at hr
      exact hr.length
    · obtain ⟨st', h1, h2⟩ := ((g y).2.2 a s x hs ho hm he na).2 ct k hd hc hk eq
      obtain ⟨e1, e2⟩ := hr.sent (f := fun _ => []) (g := fun _ => []) (u := key) (v := id) fun _ _ h => ⟨rfl, h⟩
      exact ⟨st', e1 ▸ h1, fun k => (h2 k).trans (by rw [Option.map_id] at e2; exact e2 k)⟩

theorem code_runs : CodeRunsGame := fun _ _ _ =>
  ⟨fun me hm => plays (whole_wraps levels.2.1 me hm).1, fun me hm => plays (named_wraps levels.2.1 me hm).1⟩

end Refine.ChainLinks
