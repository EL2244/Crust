import Sylvanite.Spec.Code.Pw.PorterRules
import Sylvanite.Proof.Impl.Pw.WebProbe
import Sylvanite.Proof.Impl.Pw.Clip
import Sylvanite.Proof.Math.Passwords.HardenOblNames
import Sylvanite.Proof.Math.Passwords.Login.Script
import Sylvanite.Proof.Math.Passwords.RaidMeter
import Sylvanite.Proof.Math.Passwords.RaidMain
import Sylvanite.Proof.Math.Passwords.PorterRules
/-! The game of Spec/Passwords/PorterRules with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.RulesPlay
open Sylvanite.Pw Sylvanite.Pw.Rules HardenPlay ProbePlay
open WebPlay (okDesk)

theorem serve_shipped {K St SK} (shape c d e s) :
    Rules.serve (K := K) (St := St) (SK := SK) shape Rules.shipped c d e s = Probe.serve shape c d e s := by cases e <;> rfl

variable {η K St SK : Type} {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

theorem game_follows : Follows H.ans (game I (serve I H.ans)) (Rules.game H.shape Rules.shipped)
    fun s s' => s'.1 = s.1 ∧ s'.2 = s.2.view ∧ Wf s.2 where
  init h := by
    obtain ⟨⟨_, h'⟩, e, v, rfl, a, b⟩ := WP.spec_imp_exists (H.rand h 32#usize (by simp))
    refine ⟨({}, { decoy := bV v }), ({}, { decoy := bV v }), h', ?_, ?_, rfl, rfl,
      by simp [bV, bytesV] at a ⊢; omega, nofun, nofun, nofun, nofun⟩
    · show Option.bind (Run.call _ h) _ = _
      rw [Run.call, e]; rfl
    · exact (exec_map ..).trans (congrArg (Option.map _) (congrArg some b.symm))
  tick _ _ _ h := h
  judge _ _ _ h := congrArg Notes.broken h.1.symm
  step := by
    rintro (⟨c, d, e⟩ | ⟨a, y⟩) ⟨w, s⟩ ⟨_, _⟩ q ⟨e₁, e₂, p⟩ <;> dsimp only at e₁ e₂ p <;> subst e₁ e₂ <;>
      refine .det ?_ <;> simp only [Rules.game, serve_shipped]
    · exact (serve_agrees H q.1 q.2.1 q.2.2 p).map fun _ _ z => ⟨z.1, by rw [z.1, z.2.1], z.2⟩
    · refine .pure ⟨trivial, rfl, ?_, { p with records := fun b z e => ?_ }⟩
      · simp only [Box.view, Probe.Box.mk.injEq, true_and, and_true]
        funext b; by_cases e : b = a <;> simp [e, bV_buf (lt32 q)]
      · by_cases g : b = a
        · simp only [g, Function.update_self, Option.mem_def, Option.some.injEq] at e; exact e ▸ WebPlay.small_buf q
        · exact p.records b z (by simpa [g] using e)

omit H [Hashing 𝒪] in
/-- A check is marked retired exactly if the stored record names a key that is not on the list. -/
theorem test_retired [sylvanite_core.Hasher] {R} (J : porter.Records R) {h w r a pw new m j h' r'}
    (e : porter.test I J h w r a pw new = .ok (.Ok (.Send m j), h', r')) : ∃ x, J.get r a = .ok (.Ok x, r') ∧
      (AccountPlay.retired j ↔ ∃ b ∈ x, ∃ q, porter.stored b.deref = .ok (.Ok q) ∧ gate.find w.keys.deref q.kref.deref = .ok none) := by
  have B {α β} {x : Result α} {f : α → Result β} {y} (e : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
    cases x
    · exact ⟨_, rfl, by simpa using e⟩
    all_goals simp at e
  unfold porter.test at e
  obtain ⟨⟨(_ | b) | x, r₁⟩, g, e⟩ := B e <;> simp at e
  · obtain ⟨⟨⟨_, _, _⟩ | _, _⟩, -, e⟩ := B e <;> simp at e
    obtain ⟨-, rfl, -, rfl⟩ := e
    exact ⟨none, g, by simp [AccountPlay.retired]⟩
  obtain ⟨⟨y, _⟩, k, e⟩ := B e
  simp at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨_, g, ?_⟩
  unfold porter.known at k
  obtain ⟨q | x, s, k⟩ := B k <;> simp at k
  obtain ⟨_ | i, f, k⟩ := B k <;> simp at k
  · refine ⟨fun _ => ⟨b, rfl, q, s, f⟩, fun _ => ?_⟩
    obtain ⟨_, -, k⟩ := B k
    obtain ⟨_, -, k⟩ := B k
    obtain ⟨_, -, k⟩ := B k
    obtain ⟨_ | _, -, k⟩ := B k <;> simp at k
    obtain ⟨⟨⟨_, _, _⟩ | _, _⟩, -, k⟩ := B k <;> simp at k
    obtain ⟨-, rfl, -⟩ := k
    rfl
  · obtain ⟨⟨⟨_, _, _⟩ | _, _⟩, -, k⟩ := B k <;> simp at k
    obtain ⟨_, -, k⟩ := B k
    simp at k
    obtain ⟨-, rfl, -⟩ := k
    refine ⟨nofun, ?_⟩
    rintro ⟨_, ⟨⟩, _, s', f'⟩
    cases Result.ok_injective (s.symm.trans s')
    cases Result.ok_injective (f.symm.trans f')

end Sylvanite.Impl.Pw.RulesPlay
