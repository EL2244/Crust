import Rime.BoundSessions.Proof.Identity.Game.All
import Rime.BoundSessions.Statement.ForgerRows
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound Rime.Tool
open Rime.Bound (sends_on)
open Rime.Identity (strip_steps)
theorem row : Row := fun G T C' ld w i d fit => by
  refine ⟨(made_forger fit i d le_rfl).solver' tools lasts (fun A => by rw [tools.composes, tools.composes]; rfl) rfl False.elim False.elim,
    fun A N s y => ?_⟩
  obtain ⟨a, -, c⟩ := freshShape fit
  obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
  obtain ⟨_, e⟩ := (made_strip G.W.identity d 1).reads
  exact Law.calls_mono (sends_on tools e (strip_steps _ d _ 1 fun _ => le_rfl) (sends_on tools b (signer_steps _ i) (sends_on tools a c s)) y)
    (by beta_reduce; omega)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Model.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound Rime.Tool Rime.BoundSessions.Identity
theorem fitted : Fitted := fun _ h _ _ _ _ f _ => fit h f
theorem byteRows : ByteRows := fun G T C' ld w i d C whole fit => by
  obtain ⟨ans, Inv, r, s, f, -⟩ := made_forger fit i d le_rfl
  obtain ⟨ans', Inv', r', s', f', -⟩ := (Shaped.comp' tools lasts le_rfl (leads_rec T 1) (made_forger fit i d le_rfl)).mono
    (w' := 2 * work G w) (fits' := fun _ => True) (by simp) fun _ _ => trivial
  have a := Whole.behind tools lasts G T C whole _ _ _ _ _ _ _ _ ans _ (fun _ => True) Inv _ r s f
  have b := Whole.behind tools lasts G T C whole _ _ _ _ _ _ _ _ ans' _ (fun _ => True) Inv' _ r' s' f'
  rw [show 2 * (2 * work G w) = 4 * work G w by omega] at b
  have e (X) : forger T i d X = ((toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d))).run X := by
    rw [tools.composes, tools.composes]; rfl
  have e' (X) : forger T i d ((Whole.toRec T).run X) =
      ((Whole.toRec T).comp ((toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d)))).run X := by rw [tools.composes, e]
  simp only [e']; simp only [e]
  exact ⟨a, b⟩
theorem requests : Requests := fun ρ h W C' ld _ f _ i d v N => by
  have p {B : Attacker (signer ρ W)} {u : Gains} (e : u.Bounds Call.isOra B ∧ Sends Call.isOra B N) (vk) :=
    And.intro ((row _ _ C' ld _ i d (fit h f)).2 B N e.2 vk) ((row _ _ C' ld _ i d (fit h f)).2 _ N (rec_pass e.1 e.2).2 vk)
  exact ⟨fun A b n => p (typed_pass A b n), fun C => ⟨fun _ A b n => p (bytes_pass A b n), fun A b n => p (both_pass A b n)⟩⟩
theorem forgers : Forgers := ⟨hop, fitted, row, byteRows, rows, requests⟩
end Rime.BoundSessions.Model.Identity
