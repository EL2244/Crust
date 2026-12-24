import ExactSeeds.Shares.Witness.ControlsPads
import ExactSeeds.Shares.Witness.ControlsPlay
/-! # Control in the game: the view in the labels of pads

Three holders share a key, and holder 0 is corrupt. The coordinator starts one attempt at holder 1 on one message and at holder 2 on
another. No message is then signed, and the ideal engine refuses to show Top. If pads do not read the digest of the view, the two
messages and that of holder 0 still sum to the high bits of the attempt. -/
noncomputable section
namespace ExactSeeds.Shares.Witness.Choices
open Classical Finset Function Common Engine
open Protocol (State Local partsOf newOf)
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Choices G ρ) (msg : Bytes) (W : World)

/-- The same choices with another message. -/
def other : Choices G ρ := { x with msg := msg }
/-- The program: one batch, and starts on two messages. It needs no call of `H'`. -/
def split (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  ask W (.fix x.known x.key) >>= fun _ => ask W (.plain (.approve 1 x.msg)) >>= fun _ => ask W (.plain (.name oneBatch)) >>= fun _ =>
  ask W (.plain (.join 1 0)) >>= fun _ => ask W (.plain (.join 2 0)) >>= fun _ => ask W (.offer x.offer) >>= fun o =>
  let g : G.Dg := match o with | .digest g => g | _ => Classical.arbitrary _
  ask W (.go g) >>= fun _ => ask W (.verdict 1 0 true x.points) >>= fun _ => ask W (.verdict 2 0 true x.points) >>= fun _ =>
  ask W (.start 1 x.request) >>= fun o₁ => ask W (.start 2 (x.other msg).request) >>= fun o₂ =>
  pure (x.adds pk a g (Classical.arbitrary _) o₁ o₂)

variable {msg} {cap : ℕ} (a : Rho × Mat) (s : Pair)
theorem rules_other (ne : msg ≠ x.msg) (h : Held ρ) (hash) :
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s (.start 2 (x.other msg).request)
      (x.start (x.ready h) 1) = pure (.done, (x.other msg).start (x.start (x.ready h) 1) 2) := by
  simp only [memory]
  rw [if_pos ⟨by simp, (x.other msg).mayStart (by simp [start, ready, pass, put, Local.verdict, oneBatch])
    (by simp [start, ready, pass, put, Local.verdict, oneBatch, partsOf, newOf]) rfl (by simp) (by simp)⟩]
  refine if_neg fun e => ne ?_
  simpa [start, ready, pass, go, join, first, put, Local.verdict, State.start, request, other, eq_comm] using e 1 (mem_univ _) (by simp)
/-- With pads that do not read the digest, a message of Top is the same on all first views of the attempt. -/
theorem speech_first (V : G.Valid) {A t₀} {d : Dealt G} {t : G.Streams} (e : viewless t = t) (m : G.Mem ρ) (msg g g' j k i)
    (l : 0 < G.most) : (speech A t₀ d t (m.first (x.other msg).request g') j).1 ⟨0, l⟩ (top k i) =
      (speech A t₀ d t (m.first x.request g) j).1 ⟨0, l⟩ (top k i) := by
  have s := ((x.other msg).all_send V t₀ m g' k i).trans (x.all_send V t₀ m g k i).symm
  rw [← e, ← sub_eq_zero, view_dropped_sender (u := m.first (x.other msg).request g') (u' := m.first x.request g) rfl s
    (by rw [(x.other msg).all_send V]; exact mem_univ _), weighted, weighted, sub_eq_zero, s]
  rfl
/-- **Control.** Let hidden and known pads ignore the digest. Whatever the streams, the draws and the oracle give, the program gets the
bits of `w₁`, while the attempt has not settled and no message is signed. -/
theorem split_top (V : G.Valid) (c : ({0} : Finset G.H) ⊆ G.plus.1) (l : 0 < G.most) (cp : 1 ≤ cap) (ne : msg ≠ x.msg)
    (known : viewless x.known = x.known) (hid : G.Streams) :
    Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
        y.2.2.settled (0, 0) = none ∧ y.2.2.signed = [])
      (ends ρ W {0} cap a s (viewless hid) (x.split msg W ⟨0, l⟩ (a, image a.2 s))) := by
  generalize hh : viewless hid = w
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  refine .plain (x.host_fix ..) (.plain rfl (.plain (s' := (x.named, x.first)) rfl (.plain (host_join W cap a s w _ (by simp) rfl rfl)
    (.plain (host_join W cap a s w _ (by simp) rfl (by simp [join, put]; rfl)) ?_))))
  refine .step (leaves_served (x.host_offer W cap a s w _) _ _) ?_
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.host_go W cap a s w cp g) _ _) ?_
  rintro ⟨_, T⟩ ⟨h, rfl⟩
  refine .plain (x.host_pass W cap a s w _ (by simp) rfl (by simp [go, join, put])) ?_
  rw [if_pos (show ¬ (x.going g).passed 0 from id)]
  refine .plain (x.host_pass W cap a s w _ (by simp) rfl (by simp [pass, go, join, put])) ?_
  rw [if_neg (not_not.2 (by simp))]
  refine .step (x.host_start W cap a s w l (x.passed g) T (x.rules_one W cap a s h)) ?_
  rintro ⟨_, T⟩ ⟨g₁, runs, -, -, rfl⟩
  refine .step ((x.other msg).host_start W cap a s w l _ T (x.rules_other W a s ne h)) ?_
  rintro ⟨_, T'⟩ ⟨g₂, runs', -, -, rfl⟩
  refine ⟨congrArg some (funext fun k => funext fun i => ?_), rfl, rfl⟩
  have e : viewless (w.mix {0} (x.passed g).streams) = w.mix {0} (x.passed g).streams := by
    have p (r g') : (x.passed g).streams.pad r (Classical.arbitrary _) = (x.passed g).streams.pad r g' :=
      congrFun₂ (congrArg Streams.pad known) r g'
    simp only [viewless, Streams.mix, ← hh]
    congr 1; funext r g' y; rw [p r g']
  have := sum_top (A := a.2) (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) (t := w.mix {0} (x.passed g).streams)
    (a := ⟨0, l⟩) V (x.all_send V (image a.2 s) (x.passed g) g₁ k i)
  rw [Fin.sum_univ_three, ← x.speech_first V e _ x.msg g₁ (Classical.arbitrary _) 0, ← x.speech_first V e _ msg g₁ g₂ 2,
    speech_corrupt V c, add_assoc, add_comm] at this
  exact this
end ExactSeeds.Shares.Witness.Choices
