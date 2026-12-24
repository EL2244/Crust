import Nunatak.Proof.Completes
import Nunatak.Engine.Proof.Delivers.Eval
/-! # What the five steps of signing log

With no corrupt party, on one nonce and one attempt, a signature that the first signer outputs at step 5 comes after the second
signer's release at step 4. So the log holds the attempt's signature, and the challenge was whole. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery

variable {M : EtaMac} (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (X : Piece → NoncePiece)
  (P : Piece → AttemptPiece) (msg : Bytes)

/-- The log holds the signature that the pieces `X` and `P` give on the message, if they give one. -/
def Logged (l : Log) : Prop :=
  ∀ J σ, (settleOut H a.2 s J X P (fixedMu H (.of a (image a.2 s)) msg)).2 = some σ → (msg, some σ) ∈ l
/-- What the steps keep of the nonce, the attempt and the log. -/
structure Good (n : Protocol.NonceRec) (t : Protocol.AttemptRec M) (l : Log) : Prop where
  nonce : t.nonce = 0
  pieces : n.X = X
  masks : t.P = P
  message : ∀ m, t.message 1 = some m → m = msg
  challenge : ∀ ch, t.challenge 0 = some ch → ∃ mu w, ch.2.2 = cOf H mu w
  release : ∀ m, t.sent4 = some (some m) → Logged H a s X P msg l
/-- Signing holds one nonce and one attempt, which are good. -/
def Track (st : Protocol.State M) : Prop := ∃ n t, st.nonces = [n] ∧ st.attempts = [t] ∧ Good H a s X P msg n t st.log

variable {H E a s X P msg}
theorem Logged.grow {l : Log} (h : Logged H a s X P msg l) (more : Log) : Logged H a s X P msg (more ++ l) :=
  fun J σ e => List.mem_append_right _ (h J σ e)
theorem track_put {b : List BatchRec} {n n' : Protocol.NonceRec} {t t' : Protocol.AttemptRec M} {l more : Log}
    (g : Good H a s X P msg n' t' (more ++ l)) : Track H a s X P msg (Protocol.State.put ⟨b, [n], [t], l⟩ 0 t' n' more) :=
  ⟨n', t', by simp [Protocol.State.put, g.nonce], rfl, g⟩
theorem Track.abort {st : Protocol.State M} (h : Track H a s X P msg st) (c roles i) : Track H a s X P msg (st.abort c roles i) := by
  unfold Protocol.State.abort
  split
  · exact h
  · obtain ⟨n, t, e₁, e₂, g⟩ := h
    exact ⟨n.endBy (roles (roleOf i)), t, by simp [Protocol.State.endSession, e₁], e₂,
      g.nonce, g.pieces, g.masks, g.message, g.challenge, g.release⟩
theorem abort_log (st : Protocol.State M) (c roles i) : (st.abort c roles i).log = st.log := by unfold Protocol.State.abort; split <;> rfl
theorem logEntry_eq [EarlyRule] (c : Corruption) (n : Protocol.NonceRec) (t : Protocol.AttemptRec M) (m : Bytes) :
    logEntry (.plain H E) c a s n t m = pure ((settleOut H a.2 s (lackedBy (c.role n.roles)) n.X t.P
      (fixedMu H (.of a (image a.2 s)) m)).2.elim [] fun σ => [(m, some σ)]) := rfl
theorem settleOut_snd (A : Mat) (J J' : Piece) (mu : Bytes) :
    (settleOut H A s J X P mu).2 = (settleOut H A s J' X P mu).2 := by
  unfold settleOut
  dsimp only
  split_ifs <;> rfl
theorem logged_entry (J : Piece) (l : Log) : Logged H a s X P msg ((settleOut H a.2 s J X P
    (fixedMu H (.of a (image a.2 s)) msg)).2.elim [] (fun σ => [(msg, some σ)]) ++ l) := fun J' σ e => by
  rw [settleOut_snd a.2 J J', e]
  exact List.mem_append_left _ (List.mem_singleton_self _)

variable [EarlyRule] (p : Party) (piece : Party → ModPair) {st : Protocol.State M} (h : Track H a s X P msg st)
include h
theorem Track.step1 : Leaves (fun r => Track H a s X P msg r.2)
    (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.step1 0 msg)) st) := by
  obtain ⟨b, _, _, l⟩ := st
  have h' := h
  obtain ⟨n, t, rfl, rfl, g⟩ := h'
  have f : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, g.nonce]
  simp only [Protocol.parties, f]
  split
  · refine track_put ?_
    exact ⟨g.nonce, g.pieces, g.masks, g.message, g.challenge, fun m e => (g.release m e).grow _⟩
  · exact h
theorem Track.step2 (m₁ : Msg1 M) : Leaves (fun r => Track H a s X P msg r.2)
    (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.step2 0 msg m₁)) st) := by
  obtain ⟨b, _, _, l⟩ := st
  have h' := h
  obtain ⟨n, t, rfl, rfl, g⟩ := h'
  have f : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, g.nonce]
  have u : ∀ m, update t.message 1 (some msg) 1 = some m → m = msg := fun m e => by simpa using e.symm
  simp only [Protocol.parties, f]
  repeat' split
  all_goals first
    | exact h.abort _ _ _
    | (refine Track.abort (track_put ?_) _ _ _
       exact ⟨g.nonce, g.pieces, g.masks, u, g.challenge, fun m e => (g.release m e).grow _⟩)
    | (refine track_put ?_
       exact ⟨g.nonce, g.pieces, g.masks, u, g.challenge, fun m e => (g.release m e).grow _⟩)
theorem Track.step3 (m₂ : Msg2 M) : Leaves (fun r => Track H a s X P msg r.2)
    (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.step3 0 m₂)) st) := by
  obtain ⟨b, _, _, l⟩ := st
  have h' := h
  obtain ⟨n, t, rfl, rfl, g⟩ := h'
  have f : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, g.nonce]
  have hd (m) : digest (World.plain H E).hash (.of a (image a.2 s)) m = pure (fixedMu H (.of a (image a.2 s)) m) := rfl
  have hc (mu w) : challengeOf (World.plain H E).hash mu w = pure (ctOf H mu w, cOf H mu w) := rfl
  simp only [Protocol.parties, f, hd, hc, logEntry_eq, pure_bind]
  repeat' split
  all_goals first
    | exact h.abort _ _ _
    | (refine track_put ⟨g.nonce, g.pieces, g.masks, g.message, fun ch e => ?_, fun m e => (g.release m e).grow _⟩
       first
        | exact g.challenge ch e
        | (simp only [update_self, Option.some.injEq] at e; exact ⟨_, _, by rw [← e]⟩))
theorem Track.step4 (m₃ : Msg3) : Leaves (fun r => Track H a s X P msg r.2)
    (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.step4 0 m₃)) st) := by
  obtain ⟨b, _, _, l⟩ := st
  have h' := h
  obtain ⟨n, t, rfl, rfl, g⟩ := h'
  have f : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, g.nonce]
  simp only [Protocol.parties, f, logEntry_eq, pure_bind, g.pieces, g.masks]
  split
  swap
  · exact h.abort _ _ _
  rename_i m ch _ e _
  obtain rfl := g.message m e
  repeat' split
  all_goals first
    | exact h.abort _ _ _
    | (refine track_put ?_
       exact ⟨g.nonce, g.pieces, rfl, g.message, g.challenge, fun _ _ => logged_entry _ _⟩)
theorem Track.step5 : Leaves (fun r => ∀ σ : Sig, r.1 = some (some σ) → Logged H a s X P msg r.2.log ∧ ∃ mu w, Whole (cOf H mu w))
    (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.step5 0 none)) st) := by
  obtain ⟨b, _, _, l⟩ := st
  obtain ⟨n, t, rfl, rfl, g⟩ := h
  have f : Protocol.State.find ⟨b, [n], [t], l⟩ 0 = some (t, n) := by simp [Protocol.State.find, g.nonce]
  have r : received ((⟨p, false⟩ : Corruption).At n.roles 2) none t.sent4 = t.sent4 := if_neg fun h => Bool.noConfusion h.1
  simp only [Protocol.parties, f, r]
  split
  swap
  · exact fun _ e => nomatch e
  rename_i e₄ _ e₀ _
  repeat' split
  all_goals try exact fun _ e => nomatch e
  refine leaves_bind.2 (leaves_mono (P := fun _ => True) trivial fun ok _ => ?_)
  split
  · next w =>
    obtain ⟨mu, w1, e⟩ := g.challenge _ e₀
    exact fun _ _ => ⟨g.release _ e₄, mu, w1, e ▸ w.2.1⟩
  · exact fun _ e => nomatch e
/-- If the five steps output a signature, the log holds the attempt's signature, and some challenge is whole. -/
theorem Track.deliver (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) :
    Leaves (fun r => r.1.isSome → Logged H a s X P msg r.2.log ∧ ∃ mu w, Whole (cOf H mu w))
      ((deliver (.plain H E) msg m₁ m₂ m₃).serve (Protocol.parties (.plain H E) ⟨p, false⟩ a s piece) st) := by
  refine leaves_bind.2 (leaves_mono (h.step1 p piece) fun _ h₁ => ?_)
  refine leaves_bind.2 (leaves_mono (h₁.step2 p piece m₁) fun _ h₂ => ?_)
  refine leaves_bind.2 (leaves_mono (h₂.step3 p piece m₂) fun _ h₃ => ?_)
  refine leaves_bind.2 (leaves_mono (h₃.step4 p piece m₃) fun _ h₄ => ?_)
  refine leaves_bind.2 (leaves_mono (h₄.step5 p piece) ?_)
  rintro ⟨_ | _ | σ, st'⟩ h₅ e
  · exact nomatch e
  · exact nomatch e
  · exact h₅ σ rfl
end Nunatak.Engine.Reaches
