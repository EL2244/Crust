import Graupel.Moves.Proof.MirrorQuiet
import Graupel.Moves.Proof.MirrorVaultClean
/-! # Across resharing: oracle calls get equal values on both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

namespace Aid
variable {F : Prims E L kem.CT} {T : (z : Spot L kem.CT) → z.Ans} {O : (z : Oracles) → z.Ans}
theorem beneath_grows (x) (s : Shelf L kem) : s.2 <:+ (beneath F T O x s).2.2 := by
  cases x
  exacts [List.suffix_append .., List.suffix_rfl]
theorem ledger_grows (p : Over L kem α) : ∀ s : Shelf L kem, s.2 <:+ (go (beneath F T O) p s).2.2 := by
  induction p with
  | ret a => exact fun _ => List.suffix_rfl
  | draw q k ih => exact ih _
  | ask x k ih => exact fun s => (beneath_grows x s).trans (ih _ _)
/-- The ledger gets the new events of the log. -/
theorem ledger_events {l : List (Mark L kem.CT)} {v v' : Vault L kem} (h : ∀ e ∈ v.log, .event e ∈ l) (s : v.log <:+ v'.log) (x y) :
    ∀ e ∈ v'.log, .event e ∈ ledger F l v v' x y := fun e u => by
  obtain ⟨t, q⟩ := s
  unfold ledger
  rw [← q, List.length_append, Nat.add_sub_cancel, List.take_left]
  rcases List.mem_append.1 (q ▸ u) with u | u
  exacts [List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem u))), List.mem_append_right _ (h e u)]
end Aid
open Aid
namespace World
variable {G : World E L kem} {Cov : L.Place → Prop} {l : List (Mark L kem.CT)} {hs : List (Hashed E L)} {A : Set (Digest × Attempt)}
  {v v' : Vault L kem} {m : Memory E L} {b : Base L}
/-- An event that is no read under a hidden key. -/
theorem Tie.aside {wait} (h : G.Tie Cov l hs wait v m b) {e : Event L kem.CT} (n : ∀ h k x, e ≠ .used h k x true) :
    G.Tie Cov l hs wait (v.note e) m b :=
  have old {h k x} (u : .used h k x true ∈ (v.note e).log) : .used h k x true ∈ v.log :=
    (List.mem_cons.1 u).resolve_left fun q => n _ _ _ q.symm
  ⟨fun s o k x t u => h.coin s o k x t (old u), fun c o i j k y u => h.pair c o i j k y (old u),
    fun a k rid lo hi pad u => h.point a k rid lo hi pad (old u), h.pads, h.values, h.full, h.stock⟩
theorem shelf_known (k x) : shelf G.F G.D.spot (.ask k x) (v, l) =
    (G.D.known v k x, v.note (.asked k x), ledger G.F l v (v.note (.asked k x)) (.ask k x) (G.D.known v k x)) := by
  have : eval G.D.spot (stores G.F (tabled call) (.ask k x) v) = (G.D.known v k x, v.note (.asked k x)) := by
    simp only [stores, Vault.ask, eval_map, Data.known]; cases v.shown k x <;> rfl
  simp only [shelf, this]
variable (G Cov hs A m) in
/-- What holds between two oracle calls. -/
structure Level (v : Vault L kem) (l : List (Mark L kem.CT)) (v' : Vault L kem) (b : Base L) : Prop where
  (same : v.Same v') (events : ∀ e ∈ v.log, .event e ∈ l) (tie : G.Tie Cov l hs (fun _ _ _ _ => False) v' m b)
  low : G.Low hs A v'.claimed m b
section
variable (T : Tools) (apart : G.Apart hs) (tidy : Tidy m) (calm : m.falling = none)
include T apart tidy calm
theorem Level.ask (h : G.Level Cov hs A m v l v' b) (clean : Clean l) (z : Query kem.CT) :
    let r := go (beneath G.F G.D.spot G.D.oracles) (oracles z) (v, l)
    ∃ u b', go G.reply (querying z v') (m, b) = ((r.1, u), m, b') ∧ b.Near b' ∧ G.Level Cov hs A m r.2.1 r.2.2 u b' ∧ v.Twin r.2.1 ∧
      v'.log ⊆ u.log := by
  rcases z with (z | z) | ⟨k, x⟩
  · exact ⟨v', b, (go_map ..).trans (congrArg (fun r => ((r.1, v'), r.2)) (G.ans_ora m b z)), .refl b, h, .refl v, List.Subset.refl _⟩
  · exact ⟨v', b, rfl, .refl b, h, .refl v, List.Subset.refl _⟩
  obtain ⟨γ, e, low⟩ := T.asks _ _ _ G Cov l hs A _ v v' m b k x apart clean h.events h.same h.tie h.low tidy calm
  have left : go (beneath G.F G.D.spot G.D.oracles) (oracles (.inr (k, x))) (v, l) = _ := shelf_known k x
  have w (u : Vault L kem) : u.Twin (u.note (.asked k x)) := u.twin_note nofun
  have c : (v'.note (.asked k x)).claimed = v'.claimed := Vault.claimed_note nofun
  rw [left]
  refine ⟨_, _, e, ⟨γ, rfl⟩, ⟨⟨((w v).symm.trans h.same.toTwin).trans (w v'), fun a c y u => ?_, fun a c y u => ?_⟩,
    ledger_events h.events (List.suffix_cons ..) _ _, (h.tie.frame (b' := { b with gate := γ }) (led' := ledger G.F l v (v.note (.asked k x)) (.ask k x) (G.D.known v k x)) (fun _ => id)
      (List.suffix_append ..).subset (List.Subset.refl _) h.tie.full
      rfl rfl rfl rfl).aside (e := .asked k x) nofun, c.symm ▸ low⟩, w v, List.subset_cons_self ..⟩
  · exact (h.same.covers a c y ((List.mem_cons.1 u).resolve_left nofun)).mono (List.subset_cons_self ..)
  · exact List.mem_cons_of_mem _ (h.same.back a c y ((List.mem_cons.1 u).resolve_left nofun))
theorem Level.run {p : Prog (Query kem.CT) Query.Ans α} (n : NoDraw p) : ∀ {v l v' b}, G.Level Cov hs A m v l v' b →
    let r := go (beneath G.F G.D.spot G.D.oracles) (p.via oracles) (v, l)
    Clean r.2.2 → ∃ u b', go G.reply (p.serve querying v') (m, b) = ((r.1, u), m, b') ∧ b.Near b' ∧ G.Level Cov hs A m r.2.1 r.2.2 u b' ∧
      v.Twin r.2.1 ∧ v'.log ⊆ u.log := by
  induction p with
  | ret a => exact fun h _ => ⟨_, _, rfl, .refl _, h, .refl _, List.Subset.refl _⟩
  | draw q k ih => exact n.elim
  | ask z k ih =>
    intro v l v' b h r clean
    have e : r = _ := go_bind _ (oracles z) _ (v, l)
    obtain ⟨u, b₁, e₁, n₁, h₁, t₁, s₁⟩ := h.ask T apart tidy calm (clean.mono (ledger_grows _ (v, l))) z
    rw [e] at clean ⊢
    obtain ⟨u₂, b₂, e₂, n₂, h₂, t₂, s₂⟩ := ih _ (n _) h₁ clean
    exact ⟨u₂, b₂, (go_bind _ (querying z v') _ _).trans (by rw [e₁]; exact e₂), n₁.trans n₂, h₂, t₁.trans t₂, List.Subset.trans s₁ s₂⟩
end
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right}
theorem Rel.level (r : G.Rel Γ s t) (sane : Sane Γ s) :
    G.Level (Covered s.g.log) s.g.trace.hashed (attempts s.g.log) t.m s.v s.l t.h.vault t.b :=
  ⟨r.same, fun e => (sane.events e).2, r.tie, r.low⟩
theorem Rel.apart (r : G.Rel Γ s t) (c : s.Calm) : G.Apart s.g.trace.hashed := ⟨c.1.1, r.alike.keys.2.1 ▸ c.1.2.2⟩
/-- The relation after oracle calls. -/
theorem Rel.reads (r : G.Rel Γ s t) (h : G.Level (Covered s.g.log) s.g.trace.hashed (attempts s.g.log) t.m v l v' b) (near : t.b.Near b)
    (twin : s.v.Twin v) (sub : t.h.vault.log ⊆ v'.log) : G.Rel Γ ⟨s.g, v, l⟩ ⟨{ t.h with vault := v' }, t.m, b⟩ := by
  obtain ⟨γ, rfl⟩ := near
  exact ⟨⟨r.alike.1, r.alike.2, r.alike.3, r.alike.4, r.alike.5, r.alike.6, r.alike.7⟩, r.core, h.same, h.tie, h.low, r.tidy, r.calm, r.under,
    { r.signs with
      coins := fun j z y e n u x => ((r.signs.coins j z y e n u x).mono sub).congr twin.fallen (by rw [twin.origin]) (by rw [twin.ring]) },
    { r.deals with }⟩
end World
end Graupel.Reshare.Moves.Mirror
