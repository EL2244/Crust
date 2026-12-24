import Refine.Handshake.Proof.Stock
/-! The code replies as the honest party of the game. -/
namespace Refine.Handshake
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels chain_handshake

theorem Same.sent {α β : Type} {rel : α → β → Prop} {r : core.result.Result α steps.Refusal} {x : Except Refusal β}
    (h : Same rel r x) {f : α → Bytes} {g : β → Bytes} {u : α → Key} {v : β → Key}
    (e : ∀ a b, rel a b → f a = g b ∧ u a = v b) :
    x.toOption.map g = sent f r ∧ ∀ k, x.toOption.map v = some k ↔ ∃ out, r = .Ok out ∧ u out = k := by
  cases r <;> cases x <;> first | exact h.elim | skip
  · simp [Except.toOption, Handshake.sent, (e _ _ h).1, (e _ _ h).2]
  · simp [Except.toOption, Handshake.sent]
theorem Same.length {α β : Type} {rel : α → β → Prop} {r : core.result.Result α steps.Refusal}
    (h : Same rel r (.error .length : Except Refusal β)) : r = .Err .Length := by
  cases r with
  | Ok a => exact h.elim
  | Err e => cases e <;> first | rfl | cases h

theorem code_runs_game : CodeRunsGame := by
  intro X P me d pk sk n m i fake st R S hi G len play answers
  have A := stock_answers P me d pk sk S
  obtain ⟨a1, a2, a3, a4, -⟩ := refines_steps X P _ stock me _ _ R A
  have g := fun y => Channels.gameRunsSteps G n m len fake pk (fun x => (signed sk x).getD []) y st i hi
  have ctLen : G.ctLen = 1701 := by show P.inner.ctLen + 133 = _; rw [R.ctLen]
  refine ⟨fun ns peer draw h1 h2 hn => ?_, fun ns peer syn draw h1 hn => ?_, fun y a s msg hs ho hm he na =>
    ⟨fun dl hd D ek can => ?_, fun l ct k hd hc hk L => ?_⟩⟩
  · refine spec_mono (a1 ns peer draw h1 h2) fun r hr => ?_
    exact ⟨_, by rw [hr.2]; exact (g _).1 _ _ hn, hr.1, rfl⟩
  · intro c can
    have gl := (g (blocks c draw)).2.1 (bytes ns.val) (bytes peer.val) (bytes syn.val) hn
    have form : ∀ b, listenStart G.toKem G.kdf (identity P d pk sk) (bytes ns.val) (bytes peer.val) (bytes syn.val)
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
    · change Same _ r (listenStart G.toKem G.kdf (identity P d pk sk) _ _ _ (coinsOf (blocks c draw))) at hr
      change _ = pure (match listenStart G.toKem G.kdf (identity P d pk sk) _ _ _ (coinsOf (blocks c draw)) with
        | .ok r => _ | .error _ => _) at gl
      cases e : listenStart G.toKem G.kdf (identity P d pk sk) (bytes ns.val) (bytes peer.val) (bytes syn.val)
        (coinsOf (blocks c draw)) <;> rw [e] at hr gl <;> cases r <;> first | exact hr.elim | skip
      · exact ⟨_, gl, fun _ h => by cases h⟩
      · refine ⟨_, by rw [sent, hr.2]; exact gl, fun _ h => ?_⟩
        cases h
        exact ⟨_, _, _, rfl, rfl, rfl, (form _ e ▸ hr.1 :)⟩
  · let x := bytes msg.val
    refine spec_mono (a3 dl s.ns s.peer s.secret msg D fun _ _ => ?_) fun r hr => ⟨fun ne => ?_, fun eq => ?_⟩
    · simp only [answers, Session.signed, Session.body, hd, if_true, hm, ek] at can
      exact can
    · have : x.length ≠ (Channels.composite P).ctLen + (identity P d pk sk).sigLen + 32 ∨
          s.peer.length ≠ (identity P d pk sk).«name».length := .inl (by rwa [show (Channels.composite P).ctLen = 1701 from ctLen])
      rw [dialEnd, if_pos this] at hr
      exact hr.length
    · obtain ⟨st', h1, h2⟩ := ((g y).2.2 a s x hs ho hm he na).1 hd ek (ctLen ▸ eq)
      obtain ⟨e1, e2⟩ := hr.sent (f := fun a => bytes a.1.val) (g := (·.1)) (u := fun a => key a.2) (v := (·.2)) fun _ _ h => h
      exact ⟨st', e1 ▸ ctLen ▸ h1, fun k => (h2 k).trans (e2 k)⟩
  · let x := bytes msg.val
    refine spec_mono (a4 l s.ns s.peer _ k msg L) fun r hr => ⟨fun ne => ?_, fun eq => ?_⟩
    · rw [listenEnd, if_pos (show x.length ≠ (identity P d pk sk).sigLen + 32 from ne)] at hr
      exact hr.length
    · obtain ⟨st', h1, h2⟩ := ((g y).2.2 a s x hs ho hm he na).2 ct k hd hc hk eq
      obtain ⟨e1, e2⟩ := hr.sent (f := fun _ => []) (g := fun _ => []) (u := key) (v := id) fun _ _ h => ⟨rfl, h⟩
      exact ⟨st', e1 ▸ h1, fun k => (h2 k).trans (by rw [Option.map_id] at e2; exact e2 k)⟩

end Refine.Handshake
