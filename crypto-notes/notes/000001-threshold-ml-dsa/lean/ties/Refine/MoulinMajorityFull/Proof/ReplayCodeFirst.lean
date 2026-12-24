import Refine.MoulinMajorityFull.Proof.ReplayForm
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Rc
open Classical Shared.Games Moulin.Proof Refine.MoulinMajorityFull.Coordinator.Again
variable {G : Setup} {t : MoulinMajority.Task G} {i : Party G} {K : Kem}

theorem first_short (X : Tables) (h : ByteBlame.Road.Batch t) {parts nonce seeds runs} (hn : nonce.length = 64) (hs : seeds.length ≤ 64) {m}
    (e : (exec X (replayRun K t i parts nonce seeds runs).run (taped [])).2.out = some (some m)) : m.length ≤ 2 ^ 20 := by
  obtain ⟨S, key, ⟨K₀, k₀, w₀⟩, rfl⟩ := h.form
  set K' : Size := ⟨K₀, k₀, w₀⟩ with hK
  let H : Here G := { l := { bareLink (.batch S key K') 0 i with parts := parts, nonce := nonce }, runs := runs, seeds := seeds, bare := true }
  obtain ⟨k, e'⟩ : ∃ k : Bytes → Got → Prg Unit, replayRun K (.batch S key K') i parts nonce seeds runs =
      H.message {} >>= fun m => query (.trade (if H.Sends then some m else none)) >>= k m := by
    unfold replayRun early toCommit
    simp only [exchange, map_eq_pure_bind]
    show ∃ k : Bytes → Got → Prg Unit, StateT.run (earlyP (partyRole K) (PartySteps.send _ _)) H >>= _ = _
    have hf : (H.staged .other).l.fields = [.nonces, .octets ((Task.batch S key K').rounders.sort (· ≤ ·))] := by cases k₀ <;> rfl
    unfold earlyP
    simp only [show ∀ b e l s st, (partyRole (G := G) K).oneRound b e l s st = Here.send K b e l s st from fun _ _ _ _ _ => rfl, Here.send_eq]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc, StateT.run_set, lift, StateT.run_lift, hf, List.any_cons,
      List.any_nil, Bool.or_self, Bool.false_eq_true, if_false]
    exact ⟨_, rfl⟩
  rw [e', Computes.exec_bind (computes_message (X := X) (H := H) (b := {}) (by cases k₀ <;> rfl))] at e
  have : (if H.Sends then some (msgV X H {}) else none) = some m := Option.some.inj e
  split_ifs at this
  cases this
  have r (y : Bytes × ℕ) : ((X.gOf "seed" (y.1 :: [H.l.nonce, le 2 (H.l.task.number H.l.party), le 2 y.2])).read 0 192).length = 192 := by
    simp [Stream.read]
  have a : (entryV X H {} (.octets (H.l.task.rounders.sort (· ≤ ·)))).length ≤ 192 * 64 := by
    show (List.flatten _).length ≤ _
    rw [List.length_flatten, List.map_map, Function.comp_def, List.map_congr_left (g := fun _ => 192) fun y _ => r y]
    simp [H]; omega
  have b : (entryV X H {} .nonces).length = 64 := hn
  have hf : H.l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by cases k₀ <;> rfl
  rw [msgV, hf]
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] <;> omega
end Refine.MoulinMajorityFull.Coordinator.Rc
