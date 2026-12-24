import Common.Threshold
/-! # What a log excuses: statements

Each claim takes a case in which a careless definition of unforgeability would excuse a forgery or drop a key, and says
that the game does neither. They hold for every scheme. A committee is *within the bound* if the model bears its corrupt
parties. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

/-- **A key survives the corruption of the party that made it.** If a key was born, nobody began to move it, and its
committee is still within the bound after machine `i` is corrupted, then the key is still protected. This holds in each
model whose committees bear fewer corrupt parties than their threshold. Since the committee's fitness after the
corruption is a premise, the claim says only that the corruption does not undo the key's birth. -/
def KeyStays : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S)
  (h : Holding τ) (i : τ.Id) (strict : Bool), (∀ c B, M.tolerates c B → #B < c.T) → w.Born h →
  (∀ j run new aux, ¬ w.Started j run (.reshare h new aux)) → M.Fit (w.add (.corrupt i)) h →
  M.Protects (w.add (.corrupt i)) strict h

/-- **Below the threshold, one consent does not move a key.** Let `i` be the only machine of the committee of `h` that begins
to move its key, and let it and the corrupt parties stay below the threshold; with `T - 1` corrupt parties this premise
fails, since one more consent reaches the threshold. Above level 0 the key then stays with its committee, and a message in which no party
took part under `h` is new, whatever was approved under the committee that `i` named. -/
def OneConsentMovesNothing : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S)
  (h : Holding τ) (i : τ.Id) (m : τ.Msg) (s : τ.Sig) (did : τ.Card → Request τ → Prop) (exact : Bool) (level : Fin 5),
  level ≠ 0 → (∀ j run new aux, w.Started j run (.reshare h new aux) → S.card w.pub j ∈ h.com.parties → j = i) →
  #{c ∈ h.com.parties | ¬ M.Honest w h c} + 1 < h.com.T → (∀ c r, r.share = h → r.msg = m → ¬ did c r) →
  (∀ h', M.Reach w (strictAt level) h h' → h' = h) ∧ M.New w did exact level ⟨h, m, s⟩

/-- **Corrupt parties excuse nothing by themselves.** Under static, adaptive or mobile corruption with any bound `f`, a message
in which no party took part under a holding within the bound is excused at no level. -/
def CorruptExcuseNothing : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (f : Committee τ → ℕ)
  (w : Log S) (h : Holding τ) (m : τ.Msg) (did : τ.Card → Request τ → Prop) (exact : Bool) (level : Fin 5),
  (∀ c r, r.share = h → r.msg = m → ¬ did c r) → ∀ M ∈ [Model.static f, Model.adaptive f, Model.roaming f],
  M.Fit w h → ¬ M.Trivial w did exact h m level

/-- **Level 3 asks for the parties' own tokens.** Take a holding within the bound, in a model whose committees bear fewer
corrupt parties than their threshold. If each request for a message that an honest party answered names for it a token
that it did not issue, then level 3 at release does not excuse the message. This is the log of the attack in Appendix A
of Bellare, Tessaro and Zhu that shows a scheme meeting their TS-SUF-2 but not TS-UF-3. In a scheme with no tokens,
level 3 is level 4. -/
def LevelThreeReadsTokens : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S)
  (h : Holding τ) (m : τ.Msg),
  ((∀ c B, M.tolerates c B → #B < c.T) → M.Fit w h →
    (∀ c r, r.share = h → r.msg = m → M.Honest w h c → w.Answered c r → ¬ w.Echoed c r) →
    ¬ M.Trivial w w.Answered true h m 3) ∧
  ((∀ a c, S.echo a c = none) → ∀ did exact, M.Trivial w did exact h m 3 ↔ M.Trivial w did exact h m 4)
end Common.Threshold.Witness
