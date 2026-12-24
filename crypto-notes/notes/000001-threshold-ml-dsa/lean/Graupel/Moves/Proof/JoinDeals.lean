import Graupel.Moves.Proof.JoinFrame
import Graupel.Moves.Proof.NatVault
/-! # Across resharing, the join: corruptions and requests on runs of resharing -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m : Memory E L} {w : Left E L} {s : Store E L} {t : Low L}
  {ρ : Deal.Record L × Deal.Stock L}

/-! ## Other values of resharing -/
theorem Blocks.after {c made l} (b : G.Blocks m c made l) : (G.after ρ).Blocks m c made l := ⟨b.length, b.rows, b.apart, b.room, b.valid⟩
section
variable (g : Good G.P m) (same : ∀ i, (m.held i).isSome → ρ.2.share i = G.ρ.2.share i)
include g same
theorem first_after (B a k) : (G.after ρ).first m B a k = G.first m B a k := by
  unfold first
  cases e : m.at' k B a with
  | none => simp only [Option.elim_none]
  | some u => exact congrArg (fun v => modq (u.1.nonceV G.coins G.P v).1) (same _ (bound_held g (at'_bound e)))
theorem worth_after {r x k} (h : k ∈ (m.book r).sent x) : (G.after ρ).worth m x k = G.worth m x k :=
  let ⟨_, e⟩ := sent_at g h; congrArg (m.worthV G.top G.coins G.P · x k) (same _ (bound_held g (at'_bound e)))
theorem Picks.after {v f k} (p : G.Picks m v f k) : (G.after ρ).Picks m v f k :=
  ⟨fun h => let ⟨W, x, α, e, q⟩ := p.fix h
    ⟨W, x, α, e, q.view, q.own, q.other, by simp only [first_after g same]; exact q.kept, q.τ, q.set, q.who, q.block, q.pick, q.home⟩,
    p.steered, p.mu⟩
end
/-- Shares change only at machines that held none, and nobody is corrupted. -/
theorem Inv.move (z : G.Inv m w s t) {f} (grow : ∀ i, ∀ v ∈ m.held i, v ∈ f i) (fallen : ρ.1.fallen = G.ρ.1.fallen)
    (held : ∀ i, (f i).isSome → ρ.1.held i) (same : ∀ i, (m.held i).isSome → ρ.2.share i = G.ρ.2.share i) :
    (G.after ρ).Inv { m with held := f } w s ({ t.1 with deal := ρ.1 }, ρ.2, t.2.2) := by
  have st : Step G.P m { m with held := f } := .hold f grow
  have d := z.tied; have q := z.flags; have p := z.picks.after z.good same
  exact ⟨z.good.step st, z.sealed.calm (z.good.grows st) (fun _ _ _ h => ⟨_, h⟩) (fun _ _ _ _ => id) rfl rfl rfl rfl,
    ⟨d.seals, d.body, d.stream, d.gate, d.kept, d.edge, d.book,
      fun k B a b => (d.share k B a b).trans (same _ (bound_held z.good a)).symm,
      fun r x k a b => (d.inner r x k a b).trans (congrArg (· + _) (worth_after z.good same a).symm)⟩,
    { z.blocks.after (ρ := ρ) with }, p.grows z.good (z.good.grows st) rfl (fun _ _ _ _ _ _ _ => id) (fun _ _ _ => rfl) .inl,
    ⟨q.count, q.used, q.opened, q.told, q.locked, q.sealed, q.closed, q.taken, q.mus, q.freed,
      fun r => (congrFun fallen r).trans (q.deal ▸ q.fallen r), rfl, rfl, held⟩⟩

/-! ## A corruption -/
theorem left_mark (π : Ideal E L) (c i) : G.U.run (padding G.P (.run c (.mark i)) π) ((), update π.1 c ((π.1 c).mark i), π.2) :=
  padding_run π c _ ▸ G.U.same (G.U.map _ (G.U.ret _)) (by simp only [merge_self, update_eq_self])
theorem goal_mark (G : Scene E L) (i) : G.Marks i := fun m w s t l z => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => ?_) fun _ => .ret (z.still _)
  have st := Step.mark (P := G.P) g.1 g.2
  have r := z.good.grows st
  have d := z.tied; have f := z.flags
  have law : lawWith G.right (below (.fall i)) t = _ := (G.below_law ..).trans
    (law_fall f.stock ⟨f.fallen _ ▸ g.1.2, f.fallen _ ▸ g.2⟩)
  simp only [codeR, imitating, Functor.map_map]
  refine J.left (f := fun r => pure _) (G.U.map _ (left_mark ..)) (J.right (q := pure _) law (.ret (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)))
  set m' : Memory E L := { m with book := m.booked i.1 (·.mark i.2), falling := some i }
  show (G.after (G.ρ.1.fall i, G.ρ.2)).Inv m' { w with pads := (update w.pads.1 i.1 ((w.pads.1 i.1).mark i.2), w.pads.2) }
    { s with share := update s.share i (G.κ.2 i) } ({ t.1 with deal := t.1.deal.fall i }, t.2)
  have e {α : Type} (φ : Book (Input E L) → α) (h : φ ((m.book i.1).mark i.2) = φ (m.book i.1)) (c) : φ (m'.book c) = φ (m.book c) :=
    books_eq φ rfl h c
  have e1 := e (·.seen) rfl; have e2 := e (·.out) rfl; have e3 := e (·.sent) rfl
  have mk (c) : (m'.book c).marked = update (fun c => (m.book c).marked) i.1 (insert i.2 (m.book i.1).marked) c := by
    simp only [m', Memory.booked_apply, update_apply]; split_ifs <;> rfl
  have p := (z.picks.after (ρ := (G.ρ.1.fall i, G.ρ.2)) z.good fun _ _ => rfl).grows z.good r rfl (fun _ _ _ _ _ _ _ => id)
    (fun _ _ _ => rfl) .inl
  refine ⟨z.good.step st, z.sealed.calm r (fun _ _ _ h => ⟨_, h⟩) (fun _ _ _ _ => id) rfl rfl rfl rfl,
    ⟨d.seals, d.body, d.stream, d.gate, d.kept, d.edge, by rw [d.book]; rfl, fun k B a b => ?_, fun c x k a b => ?_⟩,
    { z.blocks.after with }, p,
    ⟨f.count, f.used, f.opened, fun τ q => (f.told τ q).imp fun _ u => ⟨u.1, u.2.1, u.2.2.grows r⟩,
      fun τ q => (f.locked τ q).imp fun _ u => ⟨u.1, u.2.1, u.2.2.grows r⟩,
      fun τ K q => (f.sealed τ K q).imp fun x u => ⟨u.1, u.2.1, u.2.2.1.grows r, fun k a => u.2.2.2 k (by rwa [Book.honest, e2] at a)⟩,
      fun c x a b => f.closed c x a (by simpa only [Closed, Book.honest, e1, e2, e3] using b), f.taken, f.mus, f.freed, fun c => ?_,
      congrArg (·.fall i) f.deal, f.stock, f.held⟩⟩
  · by_cases c : (B.t.c, k) = i
    · rw [c]; exact update_self ..
    · refine (update_of_ne c ..).trans (d.share k B a ?_)
      rw [mk, update_apply] at b; split_ifs at b with q; swap; · exact b
      exact q ▸ (mem_insert.1 b).resolve_left fun u => c (Prod.ext q u)
  · rw [e3] at a; rw [Book.honest, e2] at b; exact d.inner c x k a b
  · rw [mk, ← funext f.fallen, ← f.fallen]; rfl

/-! ## A request on a run -/
theorem fixed_route {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {e : (z : Z') → V' z}
    {r : (z : Z') → Prog Z V (V' z)} (h : ∀ z, fixed g (r z) = .pure (e z)) (p : Prog Z' V' α) : fixed g (p.via r) = fixed e p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask z k ih => exact (fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem goal_deal (G : Scene E L) (y) : G.Deals y := fun m w s t z => by
  let p := Deal.serve G.P.T (call (R := Deal.Cell.Ans)) none y G.ρ
  have route {Z : Type} {V : Z → Type} (c : (z : Deal.Cell L) → Prog Z V z.Ans) : Deal.serve G.P.T c none y G.ρ = p.via c := by
    simp only [p, Deal.serve_route, via_call, Option.map_none]
  have law : lawWith G.right (below (.deal y)) t =
      (fixed (fun z => G.g (.deal z)) p).map fun r => (r.1, { t.1 with deal := r.2.1 }, r.2.2, t.2.2) := by
    rw [below_law, sums, Sums.Code.serve, fixed_map]
    simp only [real, Sums.real, fixed_map, z.flags.deal, z.flags.stock, route, PMF.map_comp]
    rw [fixed_route fun _ => rfl]; rfl
  unfold J
  rw [law, route, fixed_route (e := fun z => G.g (.deal z)) fun _ => rfl]
  refine Sim.congr (Sim.map (f := id) (Sim.same _ fun a u => ⟨rfl, ?_⟩)) (PMF.map_id _).symm rfl
  obtain ⟨fallen, h⟩ := fixed_leaves (Deal.serve_gives G.P.T call none y G.ρ) a u
  have held (i) (q : (m.held i).isSome) : G.ρ.1.held i := z.flags.deal ▸ z.flags.held i q
  simp only [id, stored_eq]
  cases e : y.kept a.1 with
  | none =>
    rw [e] at h
    exact z.move (f := m.held) (fun _ _ => id) fallen (fun i q => h.1 ▸ held i q) fun _ _ => congrFun h.2 _
  | some u =>
    rw [e] at h
    obtain ⟨h1, -, h2, v, h3⟩ := h
    have ne {i} (q : (m.held i).isSome) : i ≠ u.1 := fun c => h1 (c ▸ held i q)
    refine z.move (fun i x q => ?_) fallen (fun i q => ?_) fun i q => ?_
    · exact (update_of_ne (ne (Option.isSome_of_mem q)) ..).trans q
    · rw [h2, update_apply]; split_ifs with c; exacts [rfl, held i (by rwa [update_of_ne c] at q)]
    · rw [h3, update_of_ne (ne q)]
end Graupel.Reshare.Moves.Wide.Scene
