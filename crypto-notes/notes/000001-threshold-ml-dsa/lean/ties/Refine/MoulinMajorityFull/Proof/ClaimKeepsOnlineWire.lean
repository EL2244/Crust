import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.JoinOnlineWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem runW_online_wrong (c : ℕ) (data : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Link G) (e : ℕ)
    (rid ts' msg : Bytes) (hl : w.links[c]? = some l) (hdec : decodeParts data = some [rid, ts', msg])
    (hat : l.runBelow = .inr e) (hn : ¬ (rid = l.sid ∧ ts' = counted (ts'.tail.map (·.val)))) :
    Msg.runW k X ch (act k (.sign c data)) w b f = ((none, w), b, f) := by
  unfold act
  rw [Msg.runW_bind, online_runW_get]
  try dsimp only
  simp only [hl, hdec, hat]
  rw [Msg.runW_bind]
  simp only [need', if_neg hn]
  rfl

theorem coreAt_online_refused (e : ℕ) (ts : List ℕ) (msg : Bytes) (w : MoulinMajority.World G) (s : State G) (f : Feed) (a : OnlineRun G)
    (pool : ReadyBatch) (ha : s.runs[e]? = some a) (hk : a.result = some (some pool))
    (hT : ¬ (ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts)) :
    coreAt X ch (.move (.online (.sign e ts msg))) (w, s) f = (.quiet, (w, s), f) := by
  have e1 : (StepCall.move (.online (.sign e ts msg))).answer (w, s) =
      (fun r => (r.1, w, r.2)) <$> State.answer realHooks (.sign e ts msg) s := by
    simp only [StepCall.answer, host, answer, mode, StateT.run, StateT.map, Functor.map]
    exact Law.bind_assoc ..
  unfold coreAt
  rw [e1]
  simp only [State.answer, ha, hk]
  rw [if_neg hT]
  rfl

theorem runW_online_refused (c : ℕ) (data : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (l : Link G) (e : ℕ)
    (rid ts' msg : Bytes) (hl : w.links[c]? = some l) (hdec : decodeParts data = some [rid, ts', msg])
    (hat : l.runBelow = .inr e) (hr : rid = l.sid ∧ ts' = counted (ts'.tail.map (·.val)))
    (hc : coreAt X ch (.move (.online (.sign e (ts'.tail.map (·.val)) msg))) b.1 f = (.quiet, b.1, f)) :
    Msg.runW k X ch (act k (.sign c data)) w b f = ((none, w), b, f) := by
  unfold act
  rw [Msg.runW_bind, online_runW_get]
  try dsimp only
  simp only [hl, hdec, hat]
  rw [Msg.runW_bind]
  simp only [need', if_pos hr, Msg.runW_pure]
  try dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_look]
  try dsimp only
  rw [Msg.runW_bind, runW_down, vaultAt_online]
  try dsimp only
  rw [hc]
  rfl

theorem lowerAct_online_refused {β : Type} {last : Approvals.LayerOutput G β → State G → Box.X Bool} {c : ℕ} {o : Bytes}
    {b b' : Lower k last} {l l' : List Point} {y : ByteMove.Reply (G := G) (.sign c o)}
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y))
    (hw : ∀ (ch : Pick) (f : Feed), Msg.runW k X ch (act k (.sign c o)) b.1.1 (b.1.2.2, b.2.1.1, b.2.2) f =
      ((none, b.1.1), (b.1.2.2, b.2.1.1, b.2.2), f))
    (h : LowerAct k last X (.sign c o) (b, l) y (b', l')) : y = none ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  obtain ⟨ch, -, pts, hby, hl⟩ := lowerAct_by k last X (.sign c o) b l y b' l' h
  have e := lowerBy_wireAt k last X ch hsafe (.sign c o) b 0
  simp only [hby] at e
  have hz : wireAt k X (fun n x p => ch n p) (ByteMove.sign c o) b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩ =
      (none, (b.1.1, b.1.2.2, b.2.1.1, b.2.2), ⟨b.2.1.2, 0⟩) := by
    have h1 := wireAt_online k X (fun n x p => ch n p) c o b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩
    rw [hw] at h1
    exact h1
  rw [hz] at e
  obtain ⟨e1, e2⟩ := e
  refine ⟨e1, ?_, pts, hl⟩
  rw [e2]
  obtain ⟨⟨w, ⟨⟩, wh⟩, ⟨sf, u⟩, rg⟩ := b
  rfl
end Refine.MoulinMajorityFull
