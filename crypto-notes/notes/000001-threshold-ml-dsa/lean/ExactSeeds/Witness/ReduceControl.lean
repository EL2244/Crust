import ExactSeeds.Proof.RulesBase
import ExactSeeds.Proof.RulesMarks
import Common.Tools.Law
import Common.Tools.Norm
/-! # A control for the reduction to the online game

With more corrupt parties than the profile bears, Mark runs on an attempt that has taken no message. The online game refuses
this step, and the reduction fails. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Protocol Proof

/-- One holder, no corrupt party borne, and a low part that always overflows. -/
abbrev alone : Profile where
  N := 1
  f := 0
  M := 1
  T := 1
  approvers := 1
  σ := { design with low := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩ }
  fixed := false
  carry := false
  fast := false
  approval := false
  late := false
  Opens O _ P := P = O
theorem alone_valid : alone.Valid where
  online := by decide
  approvers := by decide
  meet := .inr (by decide)
  fast := nofun
  approval := nofun
  late := nofun
  opens O _ := ⟨rfl, fun P _ P' _ h e e' => by rw [show P = O from e, show P' = O from e', inter_self, h]; decide⟩
  small := by decide
/-- A rule with no coins. -/
abbrev noCoins : Rule := ⟨Unit, Unit, fun _ _ => .pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩
/-- A constant function in place of the hash. -/
abbrev flatWorld : World := LowerBounds.Exact.plainWorld (fun _ => 0) fun _ => 0
/-- A batch of one attempt. -/
def oneBatch : BatchReq 1 := ⟨univ, none, 1, 1, 0, [((0, 0), (0, 0))]⟩
/-- A run on this attempt. -/
def oneRun : RunReq 1 := ⟨[], univ, univ, [(0, 0)], [], false⟩
/-- The first mark of the low part is 1. -/
def Marked : Answer noCoins → Prop
  | .value (.marks φ) => φ .low 0 = 1
  | _ => False
/-- One ask of the forger. -/
def askOf (x : Ask 1 noCoins) : Prog (Empty ⊕ Ask 1 noCoins) (Two (fun _ => Unit) fun _ => Answer noCoins) (Answer noCoins) :=
  call (R := Two (fun _ => Unit) fun _ => Answer noCoins) (Sum.inr x)
/-- The forger reads Shift and Mark with no message, and forges only if the first mark is 1. -/
def marker : Forger flatWorld alone noCoins := fun _ =>
  askOf (.name oneBatch) >>= fun _ => askOf (.go 0 () 0) >>= fun _ => askOf (.look oneRun [.tops 0] 0 0) >>= fun _ =>
    askOf (.look oneRun [.tops 0, .shifts 0] 0 0) >>= fun y =>
      pure ([], ⟨if Marked y then take 48 0 else [], 0, fun _ => false⟩)

section Run
variable {Q τ α β : Type} {R : Q → Type} (up : Empty → Prog Q R Unit) (pk : Online.Key) (val : Values Q R 1 noCoins τ) (t : τ)
theorem leaves_of_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
/-- The challenge that the views of the forger give. -/
def oneChal : Chal := (chalOf alone (fun _ => 0) pk oneRun (some (.tops 0)) 0).2
/-- The output of the forger and the signed messages, from three reads of the values. -/
def reads : Prog Q R ((Bytes × Sig) × List Bytes) :=
  val.go 0 oneBatch () 0 t >>= fun t => val.shift (0, 0) false (oneChal pk) 0 t >>= fun y =>
    val.mark (0, 0) false 0 (oneChal pk) 0 y.2 >>= fun z =>
      pure (([], ⟨if z.1 .low 0 = 1 then take 48 0 else [], 0, fun _ => false⟩), [])
theorem marker_run : (fun r => (r.1, r.2.signed)) <$>
    (marker pk).serve (host alone noCoins univ 1 up (fun _ => pure 0) pk val) (State.start t) = reads pk val t := by
  simp [reads, oneChal, marker, askOf, host, State.start, oneBatch, oneRun, challenges_eq alone pk fun _ => rfl, Sent, partsOf,
    Marked, topsIn]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (· <$> _) (funext fun z => ?_)))
  by_cases e : z.1 .low 0 = 1 <;> simp only [e, if_true, if_false]
/-- A program with no calls leaves the state of its host as it is. -/
theorem quiet_serve {Q' σ : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α}
    (c : p.Calls (fun _ => true) 0) (s : σ) : Leaves (fun r => r.2 = s) (p.serve h s) := by
  induction p with
  | ret a => exact rfl
  | draw _ _ ih => exact fun b => ih b (c b)
  | ask _ _ _ => exact absurd c.1 (by simp)
theorem quiet_slots (σ : Slots) (S : Part → Prop) : (uniformSlots σ S : Prog Q R _).Calls (fun _ => true) 0 :=
  have e n : (several n (unif Fp) 0 : Prog Q R _).Calls (fun _ => true) 0 := (Prog.Calls.each fun _ => .sample _ 0).map
  (e _).bind fun _ => (e _).bind fun _ => (e _).bind fun _ => .pure _ 0
end Run

theorem flat_accepts (k : PK) (ct : Bytes) : Leaves (fun P : Prop => P ↔ ct = take 48 0)
    (accepts flatWorld.hash 55 k [] ⟨ct, 0, fun _ => false⟩) := by
  refine ⟨fun h => h.1.2, fun h => ⟨⟨?_, h⟩, ?_⟩⟩
  · have : size (centred (0 : Vec 5 Fq)) ≤ 0 := size_le_iff.2 fun i => by simp [centred]
    exact lt_of_le_of_lt this (by decide)
  · simp [weight]
theorem leaves_ret {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
attribute [local irreducible] Leaves
theorem true_reads (pk : Online.Key) (A : Mat) (s : Pair) : Leaves (· = (([], ⟨take 48 0, 0, fun _ => false⟩), []))
    (reads pk (trueValues (Q := Empty) (R := fun _ => Unit) 1 noCoins alone.σ A s) (Held.empty noCoins)) := by
  simp only [reads, trueValues, pure_bind, bind_assoc]
  refine leaves_then fun k => leaves_then fun f => leaves_then fun g => leaves_then fun ω => leaves_then fun ζ => ?_
  refine leaves_ret (congrArg (fun ct => ((([] : Bytes), (⟨ct, 0, fun _ => false⟩ : Sig)), ([] : List Bytes))) (if_pos ?_))
  refine (if_pos ⟨by simp [OnSide], one_pos⟩).trans ?_
  simp [Held.slots, slotOf, mark_idle]
theorem marker_wins : Leaves (fun P : Prop => P) (game flatWorld alone noCoins univ 1 false marker) := by
  unfold game
  refine leaves_then fun a => leaves_then fun s => ?_
  have t := true_reads (a, image a.2 s) a.2 s
  rw [← marker_run (fun y => call y)] at t
  dsimp only
  refine leaves_bind (leaves_of_map t) ?_
  rintro ⟨_, st⟩ e
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact leaves_bind (flat_accepts _ _) fun v hv => leaves_ret ⟨hv.2 rfl, by simp [show st.signed = [] from e]⟩
theorem sim_reads (pk : Online.Key) (a : Rho × Mat) (s : Pair) : Leaves (fun r => r.1.1 = ([], ⟨[], 0, fun _ => false⟩))
    ((reads pk (simValues flatWorld 1 noCoins alone.σ) (Sim.empty noCoins)).serve
      (Online.host alone.setting (fun y => call y) (Online.real flatWorld.hash alone.setting a s)) ⟨[], []⟩) := by
  simp [reads, simValues, ask, oneBatch, Sim.empty, Online.host, Online.real]
  refine leaves_then fun k => leaves_then fun f => ?_
  refine leaves_bind (quiet_serve (quiet_slots _ _) _) fun r e => ?_
  rw [e]
  refine leaves_ret ?_
  simp [onSlots]
theorem marker_loses : Leaves (fun P : Prop => ¬ P)
    (Online.game flatWorld alone.setting false (toOnline flatWorld alone noCoins univ 1 marker)) := by
  unfold Online.game
  refine leaves_then fun a => leaves_then fun s => ?_
  dsimp only
  refine leaves_bind (P := fun r => r.1 = ([], ⟨[], 0, fun _ => false⟩)) ?_ ?_
  · have e : toOnline flatWorld alone noCoins univ 1 marker (a, image a.2 s) =
        Prod.fst <$> reads (a, image a.2 s) (simValues flatWorld 1 noCoins alone.σ) (Sim.empty noCoins) := by
      rw [← marker_run (fun y => call (R := Two flatWorld.R Online.Ask.Reply) (Sum.inl y)), Functor.map_map]; rfl
    rw [e, serve_map]
    exact leaves_map (sim_reads _ a s) fun _ h => h
  · rintro ⟨_, st⟩ rfl
    refine leaves_bind (flat_accepts _ _) fun v hv => leaves_ret fun w => ?_
    have := congrArg List.length (hv.1 w.1)
    rw [take, List.length_take, List.length_ofFn] at this
    exact absurd this (by decide)
/-- Control: the bound on the corrupt set is needed. Under a valid profile that bears no corrupt party, with its one holder
corrupt, a forger wins among the parties with chance 1, and its image in the online game wins with chance 0. -/
theorem reduces_needs_bound : alone.Valid ∧ flatWorld.Pr (game flatWorld alone noCoins univ 1 false marker) = 1 ∧
    flatWorld.Pr (Online.game flatWorld alone.setting false (toOnline flatWorld alone noCoins univ 1 marker)) = 0 := by
  refine ⟨alone_valid, ?_, ?_⟩
  · rw [World.Pr, Env.pr_eq_mean, mean_congr _ fun s _ => (mean_congr _ fun r hr =>
      ind_pos (lawWith_leaves (h := flatWorld.env.answer) marker_wins s r hr)).trans (mean_const _ _), mean_const,
      ENNReal.toReal_one]
  · rw [World.Pr, Env.pr_eq_mean, mean_congr _ fun s _ =>
      (mean_ind_eq_zero _ _).2 (lawWith_leaves (h := flatWorld.env.answer) marker_loses s), mean_const, ENNReal.toReal_zero]
/-- Control: the claim of the reduction is false without its bound on the corrupt set. -/
theorem reduces_fails_unbounded : ¬ ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (cap : ℕ) (strong : Bool) (B : Forger (.plain H expandA) Γ ρ), Γ.Valid →
    (World.plain H expandA).Pr (game _ Γ ρ C cap strong B) ≤
      (World.plain H expandA).Pr (Online.game _ Γ.setting strong (toOnline _ Γ ρ C cap B)) := fun h => by
  have := (reduces_needs_bound.2.1.symm.trans_le (h _ _ alone noCoins univ 1 false marker alone_valid)).trans_eq
    reduces_needs_bound.2.2
  norm_num at this
end ExactSeeds.Witness
