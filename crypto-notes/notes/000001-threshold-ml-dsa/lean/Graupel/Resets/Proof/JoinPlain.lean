import Graupel.Resets.Proof.JoinFrame
/-! # The join under copies: oracles, commitments, openings and the gate -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law digestV run_digest run_via noDraw_read testedAll_more kind_coin kind_w handle_eq)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed left_seal noDraw_ask gate_route)
variable {E : Evaluator} {G : Scene E} {m : Memory E} {w : Left E} {s : Store E} {t : Low} {l : List Bytes} {α β : Type}

/-! ## Oracles, apart from the coin's -/
theorem Inv.reads (z : G.Inv m w s t) {p p'} {a : α} (f : α → β) (h : G.L.run p a) (h' : (G.R t).run p' a) :
    G.J t ((fun r => (r.1, m, r.2)) <$> ((fun y => (f y, w)) <$> p))
      ((fun r => (r.1, { m with freed := l }, r.2)) <$> ((fun y => (f y, s)) <$> p')) G.Post :=
  .both (G.L.map _ (G.L.map _ h)) ((G.R t).map _ ((G.R t).map _ h')) (z.still _)
theorem Inv.commit (z : G.Inv m w s t) (st o) : ∃ a, G.L.run (G.codeL.commit st o w) a ∧ (G.R t).run (G.codeR.commit st o s) a := by
  have a := G.L.via left_seal (noDraw_read w.seals st o); have b := (G.R t).via (right_seal t) (noDraw_read s.seals st o)
  rw [Commit.read_via] at a b
  exact ⟨_, a, (G.R t).same b (by rw [z.tied.seals])⟩
/-- The answer of the gate's oracle. -/
def gateV (G : Scene E) (γ : Gate.State) (d : Digest) (i : Party) (κ : Key) (a : Attempt) : Opener :=
  eval (V := fun _ => Opener) (fun c => G.g (.gate c)) (γ.ask call d i κ a)
theorem run_ask {Z : Type} {R : Z → Type} {r : Runs R} {c : Gate.Cell → Prog Z R Opener} (h : ∀ z, r.run (c z) (G.g (.gate z)))
    (γ : Gate.State) (d i κ a) : r.run (γ.ask c d i κ a) (G.gateV γ d i κ a) := by
  have := r.via (V := fun _ => Opener) (e := fun z => G.g (.gate z)) h (noDraw_ask γ d i κ a)
  rwa [Gate.ask_route, ← gate_route] at this
theorem left_gate (w : Left E) (d i κ a) : G.L.run (G.codeL.gate d i κ a w) (G.gateV w.gate d i κ a) :=
  G.L.map Prod.fst (G.L.map (·, w.gate) (run_ask (c := fun z => table (.gate z)) (fun _ => rfl) ..))
theorem right_gate (z : G.Inv m w s t) (d i κ a) : (G.R t).run (G.codeR.gate d i κ a s) (G.gateV w.gate d i κ a) :=
  z.tied.gate ▸ run_ask (c := fun z => cell (.gate z)) (fun c => G.right_cell t (.gate c)) s.gate d i κ a
theorem goal_oracle (G : Scene E) (q : Oracle) (n : ∀ tid L p, q ≠ .coin tid L p) : G.Goal (.ora q) := fun m w s t l z => by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
  any_goals exact z.reads id (G.left_top _ trivial) (G.right_top ..)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.1)) h h'
  · exact absurd rfl (n _ _ _)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.2)) h h'
  · exact z.reads id (left_gate w d i κ a) (right_gate z d i κ a)

/-! ## Commitments and openings -/
variable (G)
theorem goal_coin (x) : G.Goal (.coin x) := fun m w s t l z => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  split
  · exact z.no _
  swap; · exact z.spoiled _
  rename_i h e q
  refine J.ite Iff.rfl (fun _ => z.spoiled _) fun n => ?_
  have new := (z.sealed.new h (z.good.coin_new q)).1
  simp only [codeL, codeR, waiting, imitating, z.tied.seals, Commit.lot_new new (kind_coin q ..), _root_.map_bind, map_pure]
  refine .draw _ fun c => .draw _ fun b => .ret ?_
  by_cases cl : (w.seals.sealAt h (.coin (G.P.tid x.task) x.party) c).clash
  · exact .inl cl
  exact .inr ⟨rfl, ⟨l, rfl⟩, z.frame (.coin c g.1 g.2 e q n) (.of rfl rfl rfl rfl rfl rfl)
    ⟨rfl, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (z.sealed.lot z.good q e cl)
    fun _ _ _ _ _ _ u => u.sealAt z.sealed.apart new cl (.inr nofun)⟩
theorem J.bare {h st c} (x tid) (d : s.seals = w.seals) (e : w.seals.stage h = .sealed st c) :
    G.J t (G.codeL.bare h x tid w) (G.codeR.bare h x tid s) fun a b t' => ∃ v o,
      a = (o, { w with seals := w.seals.openAt h st (c, v) o, coins := w.coins.draw v.1 }) ∧
      b = (o, { s with seals := w.seals.openAt h st (c, v) o }) ∧ t' = t := by
  simp only [codeL, codeR, waiting, imitating, d, Toss.host, Commit.opens_sealed e, bind_map_left, Functor.map_map]
  exact J.pair fun a b => (J.sample _).map fun o _ _ ⟨u, v⟩ => ⟨(a, b), o, rfl, u ▸ rfl, v⟩
theorem goal_reveal (x L) : G.Goal (.reveal x L) := fun m w s t l z => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i y h e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨y, e, h, q, rfl, rfl⟩ := e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine J.ite Iff.rfl (fun _ => z.no _) fun kp => J.ite Iff.rfl (fun _ => z.spoiled _) fun cap => ?_
  have kp := Option.not_isSome_iff_eq_none.1 kp
  have cap := not_not.1 cap
  refine J.ite Iff.rfl (fun o => .ret (.inr ⟨rfl, ⟨l, rfl⟩, z.calm (.keep e q g.1 g.2 kp cap o) (.of rfl rfl rfl rfl rfl rfl) z.keeps
    rfl rfl (fun _ _ _ _ => id) rfl rfl rfl⟩)) fun o => ?_
  refine .left (left_tests ..) (.right (right_tests ..) ?_)
  obtain ⟨more, named⟩ := testedAll_more G.seals (.coin (G.P.tid x.task)) L (fun _ => none) x.task.signers.sort w.seals
  have k := z.sealed.more more
  have at' := (if_neg o).mp (k.coin e q)
  refine (J.bare G x _ (by rw [z.tied.seals]) at').bind ?_
  rintro _ _ _ ⟨v, r, rfl, rfl, rfl⟩
  have st := Step.reveal (P := G.P) r e q g.1 g.2 kp cap o
  exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, z.frame st (.of rfl rfl rfl rfl rfl rfl)
    ⟨rfl, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (k.opens (z.good.grows st) at' (.inl ⟨x, y, e, q⟩) rfl (fun _ _ _ _ => id) rfl rfl rfl (by simp [k.plain h (handle_eq q).1]) o
      (List.forall_mem_cons.2 ⟨fun i u => named i ((mem_sort _).2 u), k.named⟩))
    fun _ _ _ _ _ _ u => (more.stays.2 u).openAt k.apart at' r⟩)
theorem goal_fix (j B a) : G.Goal (.fix j B a) := fun m w s t l z => by
  simp only [Code.serve]
  split
  · exact z.no _
  swap; · exact z.no _
  rename_i u n e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨b, e1, block, e2, h, e3, rfl⟩ := e
  have new := (z.sealed.new h (z.good.fix_new n e1 e2 e3)).1
  simp only [codeL, codeR, waiting, imitating, z.tied.seals, Commit.lot_new new (kind_w e3 ..), _root_.map_bind, map_pure]
  refine .draw _ fun c => .draw _ fun v => .ret ?_
  by_cases cl : (w.seals.sealAt h (.w (B.rid G.P) a j) c).clash
  · exact .inl cl
  exact .inr ⟨rfl, ⟨l, rfl⟩, z.frame (.fix (c, (v.getD 0).2) n e1 e2 e3) (.of rfl rfl rfl rfl rfl rfl)
    ⟨rfl, by rw [← z.tied.body], z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (z.sealed.fix (c := (c, (v.getD 0).2)) z.good n e1 e2 e3 cl) fun _ _ k i _ _ u => u.sealAt z.sealed.apart new cl
      (.inr fun c => (mem_sdiff.1 (z.good.signer e1).1).2 ((Up.Stem.w.inj c).2.2 ▸ i))⟩
theorem goal_ask (j B x I msg) : G.Goal (.ask j B x I msg) := fun m w s t l z => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine .both (G.L.map _ (run_digest G.left_top ..)) ((G.R t).map _ (run_digest (fun _ _ => G.right_top ..) ..)) ?_
  split_ifs with q
  · exact z.spoil.still _
  refine .inr ⟨rfl, ⟨l, rfl⟩, z.calm (.ask (W := ⟨B, x, I, _⟩) msg g.1 g.2 q) ⟨rfl, rfl, rfl, rfl, fun h => ?_, fun _ => .inl⟩ z.keeps
    rfl rfl (fun _ _ _ _ => id) rfl rfl rfl⟩
  rcases upd_cases h with ⟨e, rfl⟩ | ⟨-, h⟩
  · cases e
    cases m.asked (j, ⟨B, x, I, digestV G.top G.P.T.pk msg⟩)
    exacts [.inr (by simp only [Option.getD_none]), .inl rfl]
  · exact .inl h
theorem J.unseal (z : G.Inv m w s t) {h st c} (u) (e : w.seals.stage h = .sealed st c) :
    G.J t (G.codeL.unseal h u w) (G.codeR.unseal h u s) fun a b t' => ∃ o,
      a = (o, { w with seals := w.seals.openAt h st (c, (w.stream h).getD 0) o }) ∧
      b = (o, { s with seals := w.seals.openAt h st (c, (w.stream h).getD 0) o }) ∧ t' = t := by
  simp only [codeL, codeR, waiting, imitating, z.tied.seals, congrFun z.tied.stream h, Commit.opens_sealed e, Functor.map_map]
  exact (J.sample _).map fun o _ _ ⟨u, v⟩ => ⟨o, rfl, u ▸ rfl, v⟩
theorem goal_unseal (j W a) : G.Goal (.unseal j W a) := fun m w s t l z => by
  simp only [Code.serve, freed_at']
  split; swap; · exact z.no _
  rename_i u h c e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  obtain ⟨st, none⟩ := (if_neg g.1).mp (z.sealed.w e).2
  dsimp only at st none
  simp only [none, Option.elim]
  refine (J.unseal G z u st).bind ?_
  rintro _ _ _ ⟨o, rfl, rfl, rfl⟩
  have step := Step.unseal (P := G.P) o e g.1 g.2 (by simp [none])
  exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, z.frame step (.of rfl rfl rfl rfl rfl rfl)
    ⟨rfl, z.tied.body, congrArg (Gate.State.free · _ j a o) z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (z.sealed.opens (z.good.grows step) st (.inr ⟨j, _, a, _, e, rfl⟩) rfl (fun _ _ _ _ => id) rfl rfl rfl
      (fun y q => by rw [Option.mem_def.1 q]; rfl) g.1 z.sealed.named) fun _ _ _ _ _ _ u => u.openAt z.sealed.apart st o⟩)

/-! ## The message of step W1 -/
/-- The masked openers of the only honest signer. -/
def aloneV (m : Memory E) (γ : Gate.State) (j : Party) (W : Content E) : ByAttempt Opener := fun a =>
  if a ∈ W.I then some (xor (((m.at' j W.toFixed a).bind fun y => m.opener y.2.1).getD 0)
    (G.gateV γ (W.view G.P) j (G.P.shift (W.view G.P) W.t.signers j) a)) else none
theorem run_alone {Z σ : Type} {R : Z → Type} {r : Runs R} (c : Code R E σ) (m : Memory E) (j W) (u : σ) {γ}
    (h : ∀ d i κ a, r.run (c.gate d i κ a u) (G.gateV γ d i κ a)) : r.run (c.alone G.P m j W u) (G.aloneV m γ j W) :=
  r.each fun _ => r.ite (fun _ => r.map _ (h ..)) fun _ => r.ret none
theorem J.emit (z : G.Inv m w s t) (j str W) : G.J t (G.codeL.emit j str W w) (G.codeR.emit j str W s) fun a b t' =>
    a.1 = b.1 ∧ t' = t ∧ ∃ γ, a.2 = { w with gate := γ } ∧ b.2 = { s with gate := γ } := by
  have sh := J.shared (G := G) (w := t) (r := fun z => table (.gate z)) (r' := fun z => cell (.gate z)) (V := fun _ => Opener)
    (fun c => G.g (.gate c)) (fun _ => rfl) (fun c => G.right_cell t (.gate c))
    (w.gate.send call (W.view G.P) j (G.P.honest W.t.signers) W.I)
  rw [Gate.send_route, Gate.send_route, ← gate_route, ← gate_route] at sh
  simp only [codeL, codeR, waiting, imitating, sending, Shifted.lateHost, z.tied.gate, Functor.map_map]
  refine sh.map ?_
  rintro a _ _ ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, _, rfl, rfl⟩
attribute [local irreducible] Code.alone aloneV in
theorem goal_emit (j W) : G.Goal (.emit j W) := fun m w s t l z => by
  simp only [Code.serve]
  split
  · exact z.no _
  swap; · exact z.no _
  rename_i b n e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine J.map (mid := fun a b t' => a.1 = b.1 ∧ t' = t ∧ ∃ γ, a.2 = { w with gate := γ } ∧ b.2 = { s with gate := γ })
    (J.ite Iff.rfl (fun _ => J.emit G z j b.1 W) fun _ => .both (G.L.map _ (run_alone G _ m j W w (left_gate w)))
      ((G.R t).map _ (run_alone G _ { m with freed := l } j W s (right_gate z))) ⟨?_, rfl, w.gate, rfl, by rw [← z.tied.gate]⟩) ?_
  · unfold aloneV; rfl
  rintro ⟨r, _⟩ ⟨_, _⟩ _ ⟨rfl, rfl, γ, rfl, rfl⟩
  exact .inr ⟨rfl, ⟨l, rfl⟩, z.calm (.emit _ n (Option.isSome_of_mem e) g.1 g.2) (.of rfl rfl rfl rfl rfl rfl)
    ⟨z.tied.seals, z.tied.body, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl⟩
end Graupel.Resets.Wide.Scene
