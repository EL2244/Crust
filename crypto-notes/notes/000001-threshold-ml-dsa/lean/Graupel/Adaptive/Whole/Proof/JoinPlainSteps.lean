import Graupel.Adaptive.Whole.Proof.JoinPlainOracle
/-! # The join: commitments, openings, the gate and the two ends of a corruption -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} (G : Scene E) {m : Memory E} {w : Left E} {s : Store E} {t : Low} {l : List Bytes}

theorem slot_old {j s₀ y y'} (e : m.slot j s₀ = some y) (h : y'.B = y.B) {k s' z B} (a : (m.setSlot j s₀ y').slot k s' = some z)
    (b : z.B = some B) : ∃ z, m.slot k s' = some z ∧ z.B = some B := by
  rcases slot_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨y, e, h ▸ b⟩, ⟨z, u, b⟩]
theorem J.pair {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β → Prog _ (Two Nothing Table'.Ans) γ}
    {f' : α × β → Below δ} {post} (k : ∀ a b, G.J t (f a b) (f' (a, b)) post) :
    G.J t (Common.sample (unif α) >>= fun a => Common.sample (unif β) >>= f a) (Common.sample (unif (α × β)) >>= f') post :=
  Sim.congr (Sim.draw _ fun a _ => Sim.draw _ fun b _ => k a b) rfl (Reprogram.unif_prod fun u => lawWith G.right (f' u) t)
theorem J.bare {h st c} (j string tid) (d : s.seals = w.seals) (e : w.seals.stage h = .sealed st c) :
    G.J t (G.codeL.bare h j string tid w) (G.codeR.bare h j string tid s) fun a b t' => ∃ x o,
      a = (o, { w with seals := w.seals.openAt h st (c, x) o, coins := w.coins.draw x.1 }) ∧
      b = (o, { s with seals := w.seals.openAt h st (c, x) o }) ∧ t' = t := by
  simp only [codeL, codeR, waiting, imitating, d, Toss.host, Commit.opens_sealed e, bind_map_left, Functor.map_map]
  exact J.pair G fun a b => (J.sample _).map fun o _ _ ⟨u, v⟩ => ⟨(a, b), o, rfl, u ▸ rfl, v⟩
theorem goal_coin (j string x) : G.Goal (.coin j string x) := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i h q
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have new := (z.sealed.new h (z.good.coin_new q)).1
  simp only [codeL, codeR, waiting, imitating, z.tied.seals, Commit.lot_new new (kind_coin q ..), _root_.map_bind, map_pure]
  refine .draw _ fun c => .draw _ fun b => .ret ?_
  by_cases cl : (w.seals.sealAt h (.coin (G.P.tid x) j) c).clash
  · exact .inl (.inr (.inr (.inl cl)))
  refine .inr ⟨rfl, ⟨l, rfl⟩, z.frame (.coin c q g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) ⟨.refl _, rfl, rfl, fun _ _ _ => rfl, .inl, fun a b => ?_⟩
    ⟨rfl, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl, z.tied.book, rfl, rfl⟩ (z.sealed.lot z.good q g.2.1 cl)
    fun _ _ _ _ _ _ u => u.sealAt z.sealed.apart new cl (.inr nofun)⟩
  rcases slot_cases a with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [(nomatch b), ⟨_, u, b⟩]
theorem goal_reveal (j string L) : G.Goal (.reveal j string L) := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i y e
  split; swap; · exact z.no _
  rename_i h q
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine .left (plain_testsL ..) (.right (plain_testsR ..) ?_)
  obtain ⟨more, named⟩ := testedAll_more G.seals (.coin (G.P.tid y.t)) L (fun _ => none) y.t.signers.sort w.seals
  have k := z.sealed.more more
  have at' := (if_neg g.2.2.1).mp (k.coin e q)
  refine (J.bare G j string _ (by rw [z.tied.seals]) at').bind ?_
  rintro _ _ _ ⟨x, o, rfl, rfl, rfl⟩
  have st := Step.reveal (P := G.P) o e q g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  refine .ret (.inr ⟨rfl, ⟨l, rfl⟩, z.frame st ⟨.refl _, rfl, rfl, fun _ _ _ => rfl, .inl, slot_old (y' := { y with L := some L }) e rfl⟩
    ⟨by rw [z.tied.seals], z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl, z.tied.book, rfl, rfl⟩
    (k.opens (z.good.grows st) at' (.inl ⟨j, string, y, e, q⟩) (fun _ _ _ u => ?_)
      (fun _ _ _ _ u => (at'_slot (y' := { y with L := some L }) e rfl).symm.trans u) rfl rfl rfl (by simp [k.plain h (handle_eq q).1]) g.2.2.1
      (List.forall_mem_cons.2 ⟨fun i u => named i ((mem_sort _).2 u), k.named⟩))
    fun _ _ _ _ _ _ u => (more.stays.2 u).openAt k.apart at' o⟩)
  rcases slot_cases u with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩; exacts [⟨_, e⟩, ⟨_, u⟩]
theorem goal_bare (j string) : G.Goal (.bare j string) := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i y h e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨y, e, h, q, rfl, rfl⟩ := e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have at' := (if_neg g.2).mp (z.sealed.coin e q)
  refine (J.bare G j string _ z.tied.seals at').map ?_
  rintro _ _ _ ⟨x, o, rfl, rfl, rfl⟩
  have st := Step.bare (P := G.P) o e q g.1 g.2
  exact .inr ⟨rfl, ⟨l, rfl⟩, z.frame st (.of (.refl _) rfl rfl rfl rfl)
    ⟨rfl, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl, z.tied.book, rfl, rfl⟩
    (z.sealed.opens (z.good.grows st) at' (.inl ⟨j, string, y, e, q⟩) (fun _ _ _ u => ⟨_, u⟩) (fun _ _ _ _ => id) rfl rfl rfl
      (by simp [z.sealed.plain h (handle_eq q).1]) g.2 z.sealed.named) fun _ _ _ _ _ _ u => u.openAt z.sealed.apart at' o⟩
theorem goal_bind (j string) : G.Goal (.bind j string) := fun m w s t l z _ => by
  refine .ret (.inr ⟨rfl, ?_⟩)
  dsimp only
  cases e : (m.slot j string).bind (·.B) with
  | none => exact ⟨⟨l, rfl⟩, z⟩
  | some B =>
    simp only [Option.elim]
    by_cases g : m.Free j ∧ (∀ b ∈ B.blocks, E.passes b) ∧ ∀ B', (m.bound j B').isSome → B'.rid G.P ≠ B.rid G.P
    swap; · rw [if_neg g, if_neg (by exact g)]; exact ⟨⟨l, rfl⟩, z⟩
    rw [if_pos g, if_pos (by exact g)]
    have st := Step.bind (P := G.P) e g.1 g.2.1 g.2.2
    refine ⟨⟨l, rfl⟩, z.calm st (.of (.refl _) rfl rfl rfl rfl) (z.keeps z.tied.book) rfl rfl (fun k B' a u h => ?_) rfl rfl rfl⟩
    obtain ⟨s', y, f', h', e1, e2, e3, e4⟩ := Memory.at'_eq.1 h
    obtain ⟨s'', d⟩ := Option.isSome_iff_exists.1 (z.good.chain.fixed e3).1
    exact Memory.at'_eq.2 ⟨s', y, f', h', d.trans (((z.good.grows st).bound _ _ _ d).symm.trans e1), e2, e3, e4⟩
theorem goal_fix (j B a) : G.Goal (.fix j B a) := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i u e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨string, e1, y, e2, b, e3, h, e4, rfl⟩ := e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have new := (z.sealed.new h (z.good.fix_new e1 e2 e3 e4 g.1 g.2)).1
  simp only [codeL, codeR, waiting, imitating, z.tied.seals, Commit.lot_new new (kind_w e4 ..), _root_.map_bind, map_pure]
  refine .draw _ fun c => .draw _ fun v => .ret ?_
  by_cases cl : (w.seals.sealAt h (.w (B.rid G.P) a j) c).clash
  · exact .inl (.inr (.inr (.inl cl)))
  refine .inr ⟨rfl, ⟨l, rfl⟩, z.frame (.fix c e1 e2 e3 e4 g.1 g.2) ⟨.refl _, rfl, rfl, fun k B' a' => ?_, fun h => .inl ?_, fun a b => ⟨_, a, b⟩⟩
    ⟨rfl, by rw [← z.tied.body], z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl, z.tied.book, rfl, rfl⟩ (z.sealed.fix z.good e1 e2 e3 e4 g.1 g.2 cl)
    fun _ _ k i _ _ u => u.sealAt z.sealed.apart new cl (.inr fun c => g.1.2 ((Up.Stem.w.inj c).2.2 ▸ i))⟩
  · rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; rfl, rfl]
  · rw [Memory.put_tries] at h; split_ifs at h with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact h, h]
theorem goal_ask (j B x I msg) : G.Goal (.ask j B x I msg) := fun m w s t l z _ => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine .both (G.L.map _ (run_digest G.left_top ..)) ((G.R t).map _ (run_digest (fun _ _ => G.right_top ..) ..)) (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)
  show G.Inv (m.many j B I fun y => { y with asked := some (⟨B, x, I, digestV G.top G.P.T.pk msg⟩, msg) }) w s t
  refine z.calm (.ask msg _ g.1 g.2.1 g.2.2) ⟨.refl _, rfl, rfl, fun k B' a => ?_, fun h => ?_, fun a b => ⟨_, a, b⟩⟩ (z.keeps z.tied.book) rfl rfl
    (fun _ _ _ _ h => (at'_many (by intro; rfl)).symm.trans h) rfl rfl rfl
  · rw [Memory.many_tries]; split_ifs <;> rfl
  · rw [Memory.many_tries] at h; split_ifs at h; exacts [.inr (by rw [← Option.some.inj h]), .inl h]
theorem goal_emit (j W) : G.Goal (.emit j W) := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have sh := J.shared (G := G) (w := t) (r := fun z => table (.gate z)) (r' := fun z => cell (.gate z)) (V := fun _ => Opener)
    (fun c => G.g (.gate c)) (fun _ => rfl) (fun _ => G.right_cell ..) (w.gate.send call (W.view G.P) j W.t.signers W.I)
  rw [Gate.send_route, Gate.send_route, ← gate_route, ← gate_route] at sh
  simp only [codeL, codeR, waiting, imitating, Gate.lateHost, z.tied.gate, Functor.map_map]
  refine sh.map ?_
  rintro a _ _ ⟨-, rfl, rfl⟩
  refine .inr ⟨rfl, ⟨l, rfl⟩, ?_⟩
  show G.Inv (m.many j W.toFixed W.I fun y => { y with sent := true }) { w with gate := a.2 } { s with gate := a.2 } _
  refine z.calm (.emit g.1 g.2.1 g.2.2) ⟨.refl _, rfl, rfl, fun k B' a => ?_, fun h => .inl ?_, fun a b => ⟨_, a, b⟩⟩
    ⟨z.tied.seals, z.tied.body, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, z.tied.book, rfl, rfl⟩ rfl rfl
    (fun _ _ _ _ h => (at'_many (by intro; rfl)).symm.trans h) rfl rfl rfl
  · rw [Memory.many_tries]; split_ifs <;> rfl
  · rw [Memory.many_tries] at h; split_ifs at h <;> exact h
theorem goal_mark (i) : G.Goal (.mark i) := fun m w s t l z _ => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  have st := Step.mark (P := G.P) g.1 g.2
  have r := z.good.grows st
  have d := z.tied; have f := z.flags
  have law : lawWith G.right (below (.fall i)) t = _ := (G.below_law ..).trans (law_fall (t := t.1) (l := t.2) (f.fallen ▸ ⟨g.1.2, g.2⟩))
  simp only [codeR, imitating, Functor.map_map]
  refine J.right (q := pure _) law (.ret (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩))
  show G.Inv { m with book := m.book.mark i, falling := some i } { w with pads := (w.pads.1.mark i, w.pads.2) }
    { s with share := update s.share i (G.κ.2 i) } ({ t.1 with fallen := insert i t.1.fallen }, t.2)
  refine ⟨z.good.step st, z.sealed.calm r (fun _ _ _ h => ⟨_, h⟩) (fun _ _ _ _ => id) rfl rfl rfl rfl,
    { d with book := by rw [← d.book], share := fun k h => ?_ }, { z.blocks with },
    z.picks.grows z.good r rfl (fun _ _ _ _ _ _ => id) (fun _ _ _ => rfl) .inl, { f with fallen := congrArg (insert i) f.fallen }⟩
  by_cases c : k = i
  · subst c; exact update_self ..
  · exact (update_of_ne c ..).trans (d.share k ((mem_insert.1 h).resolve_left c))
theorem sum_sorted {M : Type} [AddCommMonoid M] (D : Finset Party) (f : Party → M) : (D.sort.map f).sum = ∑ k ∈ D, f k := by
  rw [← sum_map_toList, ((sort_perm_toList ..).map f).sum_eq]
theorem J.unseal (z : G.Inv m w s t) {j B a u h c} (e : m.at' j B a = some (u, h, c)) (st : w.seals.stage h = .sealed (.w (B.rid G.P) a j) c)
    (g : j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j) : G.J t (G.codeL.unseal h u w) (G.codeR.unseal h u s) fun a' b t' => ∃ x o,
      a' = (o, { w with
        seals := w.seals.openAt h (.w (B.rid G.P) a j) (c, x) o
        pads := (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads G.P j B a, w.pads.2) }) ∧
      b = (o, { s with seals := w.seals.openAt h (.w (B.rid G.P) a j) (c, x) o }) ∧ t' = t ∧ ∀ y ∈ w.stream h, y = x := by
  have d := z.tied
  obtain ⟨u1, u2, u3, -⟩ := at'_data e
  have k := (z.sealed.w e).1
  dsimp only at u1 u2 u3 k
  simp only [codeL, codeR, waiting, imitating, Store.unseal, d.seals, congrFun d.stream h, congrFun d.body h, Commit.opens_sealed st, Functor.map_map]
  cases q : w.stream h with
  | some x =>
    rw [if_pos (k.1 (Option.isSome_of_mem q)), ← d.book]
    simp only [Option.elim, pure_bind]
    exact (J.sample _).map fun o _ _ ⟨u, v⟩ => ⟨x, o, rfl, u ▸ rfl, v, fun _ h => (Option.some.inj h).symm⟩
  | none =>
    have out : j ∉ (m.settled B a).getD ∅ := fun i => by simpa [q] using k.2 i
    have i : j ∈ m.book.marked := z.good.pads.falling j (g.resolve_left out)
    have S : j ∈ B.t.signers := (z.good.slots.signer (at'_data e).2.2.2.1).1
    simp only [Option.elim]
    refine .left (G.L.seq (run_nonce (fun p _ => G.left_read p) rfl) (G.L.seq (left_edges ..) (G.L.ret _))) (.right (w' := t) ((G.R t).seq
      (run_nonce (fun p h => G.right_look (z.flags.fallen ▸ h ▸ i)) u1) ((G.R t).seq ((G.R t).among right_pad ..) ((G.R t).ret _))) ?_)
    rw [sum_sorted, d.edge, d.book, u1, u2, u3, d.share j i, if_neg out]
    exact (J.sample _).map fun o _ _ ⟨u, v⟩ => ⟨_, o, rfl, u ▸ rfl, v, nofun⟩
theorem goal_unseal (j B a) : G.Goal (.unseal j B a) := fun m w s t l z _ => by
  simp only [Code.serve, freed_at']
  split; swap; · exact z.no _
  rename_i u h c e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  obtain ⟨st, none⟩ := (if_neg g.1).mp (z.sealed.w e).2
  dsimp only at st none
  simp only [none, Option.elim]
  refine (J.unseal G z e st g.2).bind ?_
  rintro _ _ _ ⟨x, o, rfl, rfl, rfl, hx⟩
  have step := Step.unseal (P := G.P) o e g.1 g.2 (by simp [none])
  have same : Same m.book (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads G.P j B a) := by
    obtain ⟨v, -, q⟩ := m.reads_eq (P := G.P) j B a; rw [q]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have fin (γ : Gate.State) (γ' : Gate.State) (q : γ' = γ) := z.frame (w' := { w with
      seals := w.seals.openAt h (.w (B.rid G.P) a j) (c, x) o, gate := γ
      pads := (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads G.P j B a, w.pads.2) })
    (s' := { s with seals := w.seals.openAt h (.w (B.rid G.P) a j) (c, x) o, gate := γ' }) step (.of same rfl rfl rfl rfl)
    ⟨rfl, z.tied.body, q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (z.sealed.opens (z.good.grows step) st (.inr ⟨j, B, a, _, e, rfl⟩) (fun _ _ _ u => ⟨_, u⟩) (fun _ _ _ _ => id) rfl rfl rfl hx g.1 z.sealed.named)
    fun _ _ _ _ _ _ u => u.openAt z.sealed.apart st o
  cases (m.tries j B a).asked with
  | none => exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, fin _ _ z.tied.gate⟩)
  | some v => exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, fin _ _ (congrArg (Gate.State.free · _ j a o) z.tied.gate)⟩)
theorem J.each {α : Type} : ∀ {n : ℕ} {f : Fin n → Prog _ (Two Nothing Table'.Ans) α} {f' : Fin n → Below α} {q : Fin n → α → Prop},
    (∀ i, G.J t (f i) (f' i) fun a b t' => q i a ∧ a = b ∧ t' = t) → G.J t (each n f) (each n f') fun a b t' => (∀ i, q i (a i)) ∧ a = b ∧ t' = t
  | 0, _, _, _, _ => .ret ⟨fun i => i.elim0, rfl, rfl⟩
  | _ + 1, _, _, _, h => (h 0).bind (by
      rintro _ _ _ ⟨a, rfl, c⟩
      rw [c]
      exact (J.each fun i => h i.succ).bind fun _ _ _ ⟨a', b', c'⟩ => .ret ⟨Fin.forall_fin_succ.2 ⟨a, a'⟩, b' ▸ rfl, c'⟩)
theorem goal_finish : G.Goal .finish := fun m w s t l z _ => by
  simp only [Code.serve]
  split; swap; · exact z.no _
  rename_i i e
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  refine (J.each G (q := fun j v => ∀ k ∈ m.keys (min i j, max i j), v = k) fun j => ?_).map ?_
  · cases m.keys (min i j, max i j)
    · exact (J.sample _).mono fun _ _ h => ⟨nofun, h⟩
    · exact .ret ⟨fun _ h => Option.some.inj h, rfl, rfl⟩
  rintro K _ _ ⟨h, rfl, rfl⟩
  exact .inr ⟨rfl, ⟨l, rfl⟩, z.calm (.finish K e g.1 g.2 h) (.of (.refl _) rfl rfl rfl rfl) (z.keeps z.tied.book) rfl rfl
    (fun _ _ _ _ => id) rfl rfl rfl⟩
end Graupel.Falls.Wide.Scene
