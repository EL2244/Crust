import Channels.Statement.Steps
import Channels.Proof.State
/-! The honest parties of the game run the four steps. -/
noncomputable section
namespace Channels
open Common Consensus Classical

theorem accepts_put {st : State} {a : ℕ} {s s' : Session} (hs : st.sessions[a]? = some s) (key : Key) :
    Accepts (st.put a s') a key ↔ s'.accepted ∧ ∃ k, s'.keys = some k ∧ k.2.2 = key := by
  simp only [Accepts, put_self s' hs, Option.some.injEq]
  exact ⟨fun ⟨_, k, e, h1, h2⟩ => e ▸ ⟨h1, k, h2⟩, fun ⟨h1, k, h2⟩ => ⟨_, k, rfl, h1, h2⟩⟩

theorem accepts_rush {st : State} {a : ℕ} (x : Prop) (key : Key) : Accepts { st with rushed := x } a key ↔ Accepts st a key :=
  .rfl

theorem game_runs_steps : GameRunsSteps := by
  intro G n m sigLen fake pk σ y st i hp I play
  refine ⟨fun ns peer hn => ?_, fun ns peer ek hn => ?_, fun a s msg hs ho hm he na => ⟨fun d hk hl => ?_, ?_⟩⟩
  · simp only [play, answer, hp, if_pos hn]; rfl
  · simp only [play, answer, hp, listenStart, hn, true_and]
    by_cases h1 : ek.length = G.ekLen <;> by_cases h2 : peer.length = (name G pk).length <;> by_cases h3 : G.valid ek <;>
      simp [h1, h2, h3, I, Setting.identity, boxOf, signer, Session.signed, Session.body]
  · have hc : (msg.take G.ctLen).length = G.ctLen := by simp [hl, Nat.add_assoc]
    have hw : st.pks.getD i [] = pk := by simp [hp]
    have ev : ∀ p n x z, I.verify p n x z = Verifies G p (frame n x) z := fun _ _ _ _ => rfl
    have es : ∀ n x, I.sign n x = wrap G pk (σ (frame n x)) := fun _ _ => rfl
    simp only [play, answer, hs, d, he, and_self, if_true, dialEnd, hc, true_and, signer, ho, bind_eq, pure_eq, ret_bind, hw,
      show I.sigLen = sigLen from rfl, hl, ne_eq, not_true_eq_false, false_or, ← hm, Session.signed, Session.body, hk,
      boxOf, ev, es]
    by_cases h1 : s.peer.length = s.me.length
    swap
    · simp [accepts_put hs, na, h1, Except.toOption]
    by_cases h2 : Verifies G s.peer (frame (s.ns ++ listenerLabel) (s.peer ++ s.me ++ G.pub s.secret ++ msg.take G.ctLen))
      ((msg.drop G.ctLen).take sigLen)
    swap
    · simp only [h1, h2]; simp [accepts_put hs, na, Except.toOption]
    by_cases h3 : G.opens (msg.take G.ctLen)
    swap
    · simp only [h1, h2, h3, and_self, if_true, not_true_eq_false, if_false, false_and, not_false_eq_true]
      exact ⟨_, rfl, fun key => by simp [accepts_put hs, na, Except.toOption]⟩
    simp only [h1, h2, h3, and_self, true_and, if_true, not_true_eq_false, if_false]
    split
    · exact ⟨_, rfl, fun key => by simp [accepts_put hs, Except.toOption]⟩
    · exact ⟨_, rfl, fun key => by simp [accepts_put hs, na, Except.toOption]⟩
  · intro ct k d hc hk hl
    have ev : ∀ p n x z, I.verify p n x z = Verifies G p (frame n x) z := fun _ _ _ _ => rfl
    simp only [play, answer, hs, hc, hk, d, he, Bool.false_eq_true, not_false_eq_true, and_self, if_true, listenEnd, signer,
      bind_eq, pure_eq, ret_bind, show I.sigLen = sigLen from rfl, hl, ne_eq, not_true_eq_false, if_false,
      Session.signed, Session.body, ev]
    by_cases h2 : Verifies G s.peer (frame (s.ns ++ dialerLabel) (s.me ++ s.peer ++ s.ek ++ ct)) (msg.take sigLen) <;>
      by_cases h3 : msg.drop sigLen = k.2.1.1 <;> simp only [h2, h3] <;>
      simp [accepts_rush, accepts_put hs, na, Except.toOption]

end Channels
