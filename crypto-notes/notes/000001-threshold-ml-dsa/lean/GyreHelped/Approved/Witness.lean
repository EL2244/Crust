import GyreHelped.Approved.Proof
import GyreHelped.Engine.Witness.Relay.Forges
/-! # Approvals that name the signers: witnesses and controls

Each play of the engine's game is a play of this game in which each round 1 is approved first (`lifted`), so the relay signs here
as often as there, on an approved message (`signs`). The forger that relays a key generation and searches wins (`winnable`).
Approvals for unlike sets do not add up, and a request on an attempt of another set is refused (`split`). -/
noncomputable section
namespace GyreHelped.Approved.Witness
theorem no_set : ∀ S : Finset (Fin 3), S.card = 2 → ¬ ∀ j ∈ S, (j = 0 ∧ S = {0, 1}) ∨ (j = 1 ∧ S = {1, 2}) := by decide
open Classical Finset Function Common GyreHelped.Engine GyreHelped.Engine.Witness
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)

abbrev Asks (p : Setup) (L : Layer.LockField) := Prog (Move p L ⊕ Word p) (Two Move.Reply fun _ => Unit)
def move (mv : Move p L) : Asks p L mv.Reply := call (R := Two Move.Reply fun _ => Unit) (.inl mv)
/-- Each round 1 is approved before it is asked. -/
def approving {α : Type} (𝒜 : Prog (Move p L) Move.Reply α) : Asks p L α := 𝒜.via fun
  | .round1 a j msg => do
    let _ ← call (R := Two Move.Reply fun _ => Unit) (.inr (j, a.1.rid.run, a.1.req.signers, msg))
    move (.round1 a j msg)
  | mv => move mv

theorem lifted_from {α : Type} (𝒜 : Prog (Move p L) Move.Reply α) (l) : Prod.fst <$> (approving 𝒜).serve callers l = 𝒜 := by
  induction 𝒜 generalizing l with
  | ret => rfl
  | draw _ k ih => exact congrArg _ (funext fun b => ih b l)
  | ask mv k ih =>
    cases mv with
    | round1 a j msg =>
      show Prod.fst <$> Prog.bind (callers (.inl (.round1 a j msg)) ((j, a.1.rid.run, a.1.req.signers, msg) :: l))
        (fun r => (approving (k r.1)).serve callers r.2) = _
      simp only [callers, refusal, List.mem_cons_self, if_true]
      exact congrArg _ (funext fun v => ih v _)
    | _ => exact congrArg _ (funext fun v => ih v l)
/-- **Each play of the engine's game is a play of this one.** -/
theorem lifted (𝒜 : Engine.Adversary p L) : toEngine (approving 𝒜) = 𝒜 := lifted_from 𝒜 []

/-- The play of the game. -/
def play (𝒜 : Adversary p L) : Prog Empty (fun _ => Unit) (Table p L × (Run p × Bytes × Sig) × List (Word p) × State p L) := do
  let ω ← sample (unif (Table p L))
  (ω, ·) <$> aside Oracle.law (𝒜.serve (host H E sl ω) ([], State.empty))
theorem play_eq (𝒜 : Adversary p L) :
    Engine.play (Q := Empty) (R := fun _ => Unit) H E sl (toEngine 𝒜) = (fun z => (z.2.1, z.2.2.2, z.1)) <$> play H E sl 𝒜 := by
  simp only [Engine.play, play, joined, aside, serve_map, _root_.map_bind, Functor.map_map, bind_pure_comp]
theorem play_leaves {I : List (Word p) × State p L → Prop} {𝒜 : Adversary p L}
    (h : ∀ ω, Leaves (fun y => I y.2) (𝒜.serve (host (Q := Empty) (R := fun _ => Unit) H E sl ω) ([], State.empty))) :
    ∀ z ∈ ((Layer.W H E).env.law (play H E sl 𝒜)).support, I z.2.2 := fun z hz => by
  have hX : Leaves (fun z => I z.2.2) (play H E sl 𝒜) := fun ω => leaves_map _ (leaves_map Prod.fst (serve_fst _ _ _ (h ω)))
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  exact lawWith_leaves hX t w hw

/-- **The relay signs on an approved message**, as often as in the engine's game. -/
theorem signs (w : Own p L) (r : Run p) (t : TaskNo p) (S : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ)
    (msg : Bytes) : signChance H E sl w r t S level senders l msg ≤ (Layer.W H E).Pr
      ((fun z => SignedEnd H E r S l msg z.2.1 z.2.2.2 z.1 ∧ Approved z.2.2.1 r msg) <$>
        play H E sl (approving (relaySigner H E sl w r t S level senders l msg))) := by
  have e : signChance H E sl w r t S level senders l msg = (Layer.W H E).Pr ((fun z => SignedEnd H E r S l msg z.2.1 z.2.2.2 z.1) <$>
      play H E sl (approving (relaySigner H E sl w r t S level senders l msg))) := by
    unfold signChance
    conv_lhs => rw [← lifted (relaySigner H E sl w r t S level senders l msg)]
    refine congrArg _ ((congrArg (Prog.bind · _) (play_eq H E sl _)).trans (Law.map_bind ..))
  rw [e]
  exact Env.pr_mono_map _ _ fun z hz h => ⟨h, signed_approved (play_leaves H E sl (I := Inv) (fun ω => serve_inv (host_inv H E sl ω) _ _
    ⟨LabelInv.empty, fun _ _ _ h => by simp [State.empty] at h⟩) z hz) h.2.2.2.2.1⟩

theorem plain_from {α : Type} (𝒜 : Prog (Move p L) Move.Reply α) (h : 𝒜.Calls (fun mv => mv matches .round1 ..) 0) :
    (𝒜.via move).serve callers [] = (·, []) <$> 𝒜 := by
  induction 𝒜 with
  | ret => rfl
  | draw _ k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask mv k ih =>
    cases mv with
    | round1 => exact absurd h.1 (by simp)
    | _ => exact congrArg _ (funext fun v => ih v (h.2 v))
theorem plain_log {α : Type} (ω : Table p L) : ∀ (𝒜 : Prog (Move p L) Move.Reply α) u, u.1 = [] →
    Leaves (fun y => y.2.1 = []) ((𝒜.via move).serve (host (Q := Empty) (R := fun _ => Unit) H E sl ω) u)
  | .ret _, _, h => h
  | .draw _ k, u, h => fun b => plain_log ω (k b) u h
  | .ask mv k, u, h => by
    refine leaves_bind (p := host H E sl ω (.inl mv) u) (leaves_mono (P := fun y => y.2.1 = []) ?_ fun y hy => plain_log ω (k y.1) y.2 hy)
    simp only [host]
    split
    · exact h
    · exact leaves_map _ (leaves_all _ fun _ => h)

/-- **The game can be won**, with no approval, by the forger that relays one key generation and searches. -/
theorem winnable (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32) (w : Own p L) (r : Run p) (n : ℕ) :
    (99 / 100 : ℝ) ≤ (Layer.W H E).Pr (game H E sl 1 n ((relayForger H E sl w r).via move)) := by
  have c : (relayForger H E sl w r).Calls (fun mv => mv matches .round1 ..) 0 :=
    (relayForger_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) coins_key r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp)
  have e0 : toEngine ((relayForger H E sl w r).via move) = relayForger H E sl w r := by
    rw [toEngine, plain_from _ c, Functor.map_map]; exact id_map _
  refine (relay_wins H E sl hp hM hd w r le_rfl n).2.1.trans ?_
  let φ (z : Table p L × (Run p × Bytes × Sig) × List (Word p) × State p L) (a : Prop) : Prop :=
    Accepted H (PK.of (keyOf E z.1 z.2.2.2 z.2.1.1).1 (keyOf E z.1 z.2.2.2 z.2.1.1).2) z.2.1.2.1 z.2.1.2.2 ∧ z.2.1.1 ∈ z.2.2.2.born ∧ ¬ a ∧
      z.2.2.2.born.length ≤ 1 ∧ ∀ r' ∈ z.2.2.2.born, (z.2.2.2.lanes r').length ≤ n
  have e1 : Engine.game H E sl 1 n (relayForger H E sl w r) = (fun z => φ z (z.2.2.2.Signed z.2.1.1 z.2.1.2.1)) <$>
      play H E sl ((relayForger H E sl w r).via move) := by
    conv_lhs => rw [← e0]
    refine ((congrArg (Prog.bind · _) (play_eq H E sl _)).trans (Law.map_bind ..)).trans ?_
    exact congrArg _ (funext fun z => congrArg (· >>= _) (accepts_eq (H := H) _ _ _))
  have e2 : game H E sl 1 n ((relayForger H E sl w r).via move) = (fun z => φ z (Approved z.2.2.1 z.2.1.1 z.2.1.2.1)) <$>
      play H E sl ((relayForger H E sl w r).via move) := by
    refine congrArg (Prog.draw _) (funext fun ω => Eq.trans ?_ (Law.map_bind ..).symm)
    exact congrArg _ (funext fun z => congrArg (· >>= _) (accepts_eq (H := H) _ _ _))
  rw [e1, e2]
  refine Env.pr_mono_map _ _ fun z hz h => ⟨h.1, h.2.1, fun ⟨S, hS, hA⟩ => ?_, h.2.2.2⟩
  have hl := play_leaves H E sl (I := fun u => u.1 = []) (fun ω => plain_log H E sl ω _ _ rfl) z hz
  obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card (s := p.Cs) (t := S) (hS ▸ hp.2.2.2.2.2.1)
  simpa [hl] using hA j (mem_sdiff.2 ⟨hj, hc⟩)

/-- **Approvals for unlike sets do not add up.** At 2 of 3 with no corrupt party, holder 0 approves for `{0, 1}` and holder 1 for
`{1, 2}`: the message is not approved, and holder 1 refuses round 1 on each attempt of `{0, 1}`. Once holder 1 approves for
`{0, 1}` too, the message is approved and that request passes. -/
theorem split (r : Run setupB) (m : Bytes) (a : Name setupB) (ha : a.1.rid.run = r ∧ a.1.req.signers = ({0, 1} : Finset (Fin 3))) :
    let l : List (Word setupB) := [((0 : Fin 3), r, ({0, 1} : Finset (Fin 3)), m), ((1 : Fin 3), r, ({1, 2} : Finset (Fin 3)), m)]
    let l' : List (Word setupB) := ((1 : Fin 3), r, ({0, 1} : Finset (Fin 3)), m) :: l
    (¬ Approved l r m ∧ refusal (L := L) l (.round1 a (1 : Fin 3) m) = some none) ∧
      Approved l' r m ∧ refusal (L := L) l' (.round1 a (1 : Fin 3) m) = none := by
  intro l l'
  refine ⟨⟨?_, ?_⟩, ⟨({0, 1} : Finset (Fin 3)), rfl, fun j hj => ?_⟩, ?_⟩
  · rintro ⟨S, hS, h⟩
    refine no_set S hS fun j hj => (List.mem_cons.1 (h j (mem_sdiff.2 ⟨hj, notMem_empty j⟩))).imp
      (fun e => ⟨congrArg (·.1) e, congrArg (·.2.2.1) e⟩) fun e => ?_
    have e := List.mem_singleton.1 e
    exact ⟨congrArg (·.1) e, congrArg (·.2.2.1) e⟩
  · refine if_neg fun h => ?_
    rw [ha.1, ha.2] at h
    rcases List.mem_cons.1 h with h | h
    · exact absurd (show (1 : Fin 3) = 0 from congrArg (·.1) h) (by decide)
    · have e : ({0, 1} : Finset (Fin 3)) = {1, 2} := congrArg (·.2.2.1) (List.mem_singleton.1 h)
      exact absurd (e ▸ mem_insert_self (0 : Fin 3) {1} : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) (by simp)
  · rcases mem_insert.1 (mem_sdiff.1 hj).1 with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain rfl := mem_singleton.1 h
      exact List.mem_cons_self
  · exact if_pos (by rw [ha.1, ha.2]; exact List.mem_cons_self)
end GyreHelped.Approved.Witness
