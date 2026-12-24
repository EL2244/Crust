import MoulinHelped.Witness.OnBytes.RunIdealStart
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Byte
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (servedLog)
variable {o : Oracles} {h : Bytes → Dig}

def flat (g : Oracles) : Oracles | .h _ => 0 | .a x => g (.a x) | .tie x y => g (.tie x y)
theorem served_flat (g : Oracles) {G : Setup} {β : Type} : servedLog (G := G) (β := β) (flat g) = servedLog g := by
  funext p
  induction p with
  | ask x k ih => cases x <;> simp only [servedLog, ih, flat]
  | _ => rfl
theorem keyRun_flat {g T B rid wd key v} (K : KeyRun g T B rid wd key v) : KeyRun (flat g) T B rid wd key v := by
  unfold KeyRun Late' at K ⊢; rw [served_flat]; exact K
def σ₀ : Sig := ⟨take 48 0, 0, fun _ => false⟩
theorem verifies_flat (g : Oracles) (pk : Mat → PK) (rho m) :
    fixed (flat g) (do verify hash (pk (← call (Ora.a rho))) m σ₀ : X Prop) = pure True := by
  have h0 (y) : flat g (.h y) = (0 : Out) := rfl
  have : Verifies (flat g) (pk (g (.a rho))) m σ₀ := by
    unfold Verifies; simp only [h0]; simp only [σ₀, and_true]; simp [size, centred]
  exact (congrArg PMF.pure (eq_true this) :)
theorem opens (W : Waves) {w : Wires Tri} {z : World Tri} {s : State Tri} {rid m key} {D : Transcript Tri} {c e : Sit → ℕ} (he : Injective e)
    (lr : rid.length = 64) (lm : m.length < 2 ^ 100) (old : D.task.parties = univ) (met : s.attemptsSpent = 0)
    (links : ∀ j, ∃ l ∈ w.links[c j]?, l.runBelow = .inr (e j) ∧ l.sid = rid ∧ l.attempts = 0)
    (runs : ∀ j, ∃ a ∈ s.runs[e j]?, a.party = j ∧ a.transcript = D ∧ ∃ p, a.result = some (some p) ∧ p.key = key ∧ p.image 0 ≠ none) :
    ∃ z', Wit.Opens kit o h (encode [rid, counted [0], m, [2]]) (seats.map c) (w, z, s) z' ∧ z'.2.2.stored = s.stored ∧
      ∃ y ∈ z'.2.2.sessions, y.1 = key.keyNo ∧ y.2.2.1 = m ∧ z'.2.2.Signed y.2.1 := by
  let d : Transcript Tri := ⟨D.task, { request := ([0], m) } :: D.past⟩
  have all : ∀ (L : List Sit) (w : Wires Tri) (s : State Tri), L.Nodup → s.attemptsSpent + L.length ≤ 3 →
      (∀ j ∈ L, ∃ l ∈ w.links[c j]?, l.runBelow = .inr (e j) ∧ l.sid = rid ∧ l.attempts = 0) →
      (∀ j ∈ L, ∃ a ∈ s.runs[e j]?, a.party = j ∧ a.transcript = D ∧ ∃ p, a.result = some (some p) ∧ p.key = key ∧ p.image 0 ≠ none) →
      ∃ z', Wit.Opens kit o h (encode [rid, counted [0], m, [2]]) (L.map c) (w, z, s) z' ∧ z'.2.2.stored = s.stored ∧ s.tags ⊆ z'.2.2.tags ∧
        s.sessions ⊆ z'.2.2.sessions ∧ ∀ j ∈ L, (∃ x, (j, d, x) ∈ z'.2.2.tags) ∧ ∃ mu, (key.keyNo, d, m, mu) ∈ z'.2.2.sessions := by
    intro L
    induction L with
    | nil => exact fun w s _ _ _ _ => ⟨_, rfl, rfl, fun _ => id, fun _ => id, by simp⟩
    | cons j L ih =>
      intro w s nd mt lk rn
      obtain ⟨l, hl, a1, a2, a3⟩ := lk j List.mem_cons_self
      obtain ⟨a, ha, b1, b2, p, b3, b4, b5⟩ := rn j List.mem_cons_self
      simp only [List.length_cons] at mt
      obtain ⟨b, s', mu, x, ds, r1, r2, r3, r4, r5⟩ := does_wave (o := o) (w := z) (m := m) ha b3 b5 (by show _ ≤ 32; omega) (by simp [b2, old])
      obtain ⟨y, l', z₁, mv, ez⟩ := W _ o h (low o h) w (z, s) (c j) l (e j) m b _ hl a1 a3 (a2 ▸ lr) lm ds
      obtain rfl : z₁ = _ := ez
      rw [a2] at mv; rw [b1, b2] at r4; rw [b2, b4] at r3
      obtain ⟨z', op, q1, q2, q3, q4⟩ := ih { w with links := w.links ++ [l'] } s' (List.nodup_cons.1 nd).2 (by omega)
        (fun i m => let ⟨x, hx, u⟩ := lk i (List.mem_cons_of_mem _ m)
          ⟨x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, u⟩)
        fun i m => let ⟨x, hx, u⟩ := rn i (List.mem_cons_of_mem _ m)
          ⟨x, (r5 _ (he.ne fun v => (List.nodup_cons.1 nd).1 (v ▸ m)) (List.getElem?_eq_some_iff.1 hx).1).trans hx, u⟩
      refine ⟨z', ⟨y, _, mv, op⟩, q1.trans r1, fun _ v => q2 (r4 ▸ List.mem_cons_of_mem _ v), fun _ v => q3 (r3 ▸ List.mem_cons_of_mem _ v), fun i v => ?_⟩
      rcases List.mem_cons.1 v with rfl | v
      exacts [⟨⟨x, q2 (r4 ▸ List.mem_cons_self)⟩, mu, q3 (r3 ▸ List.mem_cons_self)⟩, q4 i v]
  obtain ⟨z', op, q1, -, -, q⟩ := all seats w s (List.nodup_finRange _) (by rw [met, seats_length]) (fun j _ => links j) fun j _ => runs j
  obtain ⟨-, mu, v⟩ := q ⟨0, by decide⟩ (List.mem_finRange _)
  exact ⟨z', op, q1, _, v, rfl, rfl, fun j _ => let ⟨⟨x, u⟩, _⟩ := q j (List.mem_finRange _); .inl ⟨_, u, rfl, rfl⟩⟩
end MoulinHelped.ByteMove.Run.Ideal
