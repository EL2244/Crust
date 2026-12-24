import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Witness.OnBytes.RunBytesLap
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open MoulinMajority.Approvals (Does hashOf)

variable {tab : ByteMove.Wit.Tab kit} {g₀ : (z : Box.Ora) → z.Ans} {h : Bytes → Dig} {L : ByteMove.Run.Low ByteMove.Run.Below g₀ h} {pk : Sit → Bytes}

theorem wb_tab_hash (u : Sound tab L) (m : ByteMove.Run.Below) (x : Bytes) : tab (ByteMove.Wit.funAt kit (.hash x)) = h x := by
  obtain ⟨y, m', a, -, -, -, n⟩ := L.sec (.hash x) rfl m nofun
  have s := u _ _ _ _ a
  obtain ⟨e, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 s)
  exact List.ofFn_injective (e.symm.trans n)

theorem wb_begun_step (W : Walks) (u : Sound tab L) (ky : Keys pk) (j : Sit) {w m} (b : Begun tab L pk j.val w m) :
    ∃ y l m', L.Makes (.start j (encode (keyTask (yOf h pk)))) (w, m) (some y) ({ w with links := w.links ++ [l] }, m') ∧
      Begun tab L pk (j.val + 1) { w with links := w.links ++ [l] } m' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 3 := j.2
  have d : Does g₀ (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show ByteMove.Run.Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := W.2.1 _ g₀ h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) d
  refine ⟨y, l, m', t, b1.step u t, ⟨rfl, b2⟩, b3, by simp [b4], by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [Task.attempts, Task.candidates, Task.audits, Task.slots] using r14)⟩
theorem wb_roster_begun (W : Walks) (u : Sound tab L) (ky : Keys pk) {m} (a : ByteMove.Run.OnBytes.Got tab pk { pk := pk } m) (c : L.core m = .init)
    (r : 6 ≤ L.room m) : ∃ m', L.Makes (.committee 0 (rosterOf pk)) ({ pk := pk }, m) (some [])
      ({ ({ pk := pk } : Wires ByteMove.Run.Tri) with committees := [(0, rosterOf pk, yOf h pk)] }, m') ∧
      Begun tab L pk 0 { ({ pk := pk } : Wires ByteMove.Run.Tri) with committees := [(0, rosterOf pk, yOf h pk)] } m' := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g₀ h L { pk := pk } m ky rfl rfl
  exact ⟨m', t, a.step u t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
end MoulinMajority.OnBytes.Witness
