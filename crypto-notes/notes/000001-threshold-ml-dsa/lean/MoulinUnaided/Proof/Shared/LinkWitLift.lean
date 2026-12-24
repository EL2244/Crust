import Moulin.Proof.Chain.GateInst
import MoulinUnaided.Proof.Shared.LinkWitCopy
import MoulinUnaided.Proof.Shared.LinkWitPath
import MoulinUnaided.Proof.Shared.LinkWitSim
import MoulinUnaided.Proof.Whole.Channels.LateRingEarly
import MoulinUnaided.Proof.Whole.Channels.LateWitGate
open Common Common.Hop Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset MoulinUnaided.Join MoulinUnaided.Whole.Parts.Ring
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T top Board inside zero empty)
open _root_.Common (Tab lazyT Agrees ofCoins)
variable {G : Box.Setup} {α : Type} {k : Kit G} {last : α → State G → Box.X Bool} {OK : (y : Box.Ora) → y.Ans}
  {OG : Point (E G) → Val (E G)} {b₀ : CrsLayer.Block} {s : Crs (E G)} {𝒯 : Moulin.Engine.Task (E G) → Prop} {g₀ : List (Option (ℕ × Piece × ℕ))}
  {x x₁ : (Late.linked (late k) Late.Wit.idle).σ} {dr : Pairwise.Drawn k.N} {z z₁ : (W G).K.σ} {X X₁ : Board (late k)}

abbrev Spot (k : Kit G) (last : α → State G → Box.X Bool) := (game k last).σ × Tab (game k last).V
variable (k last OK OG b₀) in
abbrev answers (y : (game k last).Z) : (game k last).V y := top' k last OK OG b₀ (.inr y)
theorem answers_mem (y) : answers k last OK OG b₀ y ∈ ((game k last).ν y).support := by
  rcases y with (y | y | y) | y
  exacts [Wit.table_mem OK y, PMF.mem_support_uniformOfFintype (OG y), PMF.mem_support_uniformOfFintype b₀,
    PMF.mem_support_uniformOfFintype (α := y.Reply) _]
theorem walk_up {β : Type} {p} {a : β} (h : Walk (top' k last OK OG b₀) p a) : Walk (answers k last OK OG b₀) (raise p) a :=
  Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := answers k last OK OG b₀) z) h
variable (OK OG b₀ s g₀) in
def Both (x : (Late.linked (late k) Late.Wit.idle).σ) (y : Spot k last) : Prop :=
  Beside k last s g₀ x y.1 ∧ Agrees y.2 (answers k last OK OG b₀)
variable {y : Spot k last}
theorem Follows.trans {a b c : Spot k last} (h : Follows k last a b) (h' : Follows k last b c) : Follows k last a c := by
  induction h' with
  | refl => exact h
  | step x _ m ih => exact .step x ih m
theorem Follows.reached {a b : Spot k last} (h : Follows k last a b) (h' : Ring.Reached k last a) : Ring.Reached k last b := by
  induction h with
  | refl => exact h'
  | step x _ m ih => exact .step x ih m
theorem start_walk (w m) : ∃ i x', Walk (top' k last OK OG b₀) ((game k last).first ()) (i, x') ∧
    Beside k last s [] (Late.Wit.pack 0 (.of k.K w m) s (zero 0) (empty (late k))) x' := by
  let z' : CheckKeys.Post G := ([], (zero (G := G) 0).2)
  have low : Walk (Carry.mid (K := ProtocolLayer.bound true last) OK OG b₀) ((below k last true).first ())
      ((), Carry.lay k.D .empty ⟨[], [], [], []⟩ z') := .ret _
  exact ⟨_, _, ((Walk.unif (w, m)).map _).bind ((Path.walk_inside (Λ := digests k last) (low.map _)).bind (.ret _)),
    _, rfl, rfl, _, _, _, _, z', rfl, rfl, ⟨rfl, ⟨rfl, rfl, nofun⟩, fun _ _ h => (by simp [empty] at h), le_rfl, fun _ h => (by cases h), .nil⟩, List.nil_prefix⟩
theorem reached_start (w m) : ∃ y, Ring.Reached k last y ∧ Both OK OG b₀ s [] (Late.Wit.pack 0 (.of k.K w m) s (zero 0) (empty (late k))) y := by
  obtain ⟨i, x', p, q⟩ := start_walk (last := last) (OK := OK) (OG := OG) (b₀ := b₀) (s := s) w m
  obtain ⟨T, m, h⟩ := (walk_up p).tabled answers_mem (fun _ => none) nofun
  exact ⟨(x', T), Reached.first m, q, h⟩
section
variable (hb : b₀.1 = 0) (hT : Takes k b₀ s 𝒯 g₀)
include hb hT
theorem steps_over (h : Late.Wit.Steps (top OK OG (late k)) x x₁) (f : Within k 𝒯 x₁) : Within k 𝒯 x ∧
    ∀ y : Spot k last, Both OK OG b₀ s g₀ x y → ∃ y₁, Follows k last y y₁ ∧ Both OK OG b₀ s g₀ x₁ y₁ := by
  induction h with
  | refl => exact ⟨f, fun y B => ⟨y, .refl _, B⟩⟩
  | tail _ h ih =>
    obtain ⟨a, r, w⟩ := h
    obtain ⟨f', c⟩ := step_over (last := last) hb hT w f
    refine ⟨(ih f').1, fun y B => ?_⟩
    obtain ⟨y₁, q, B₁⟩ := (ih f').2 y B
    obtain ⟨x', l, rfl | ⟨a', r', w'⟩⟩ := c _ B₁.1
    · exact ⟨y₁, q, l, B₁.2⟩
    · obtain ⟨T, m, h⟩ := (walk_up w').tabled answers_mem y₁.2 B₁.2
      exact ⟨(x', T), .step a' q m, l, h⟩
end

theorem chain_eq : Hold.chain k.A (stack k last) = Hold.chain k.A (Late.stack (late k) Late.Wit.idle) :=
  Carry.chain_twin (Carry.twin (W := W G) (K := ProtocolLayer.bound true last) k.D (BaseLayer.side k.pk) (side k.pk).refinal
    (side k.pk).pads (side k.pk).repad)
variable {x' : (game k last).σ}
theorem Beside.shape (h : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) x') : ∃ v l, x' = (dr, X.u, (),
    (X.b, Carry.lay (K := ProtocolLayer.bound true last) k.D v (Carry.world X.w) (l, z.2)), X.v) ∧
    Carry.Sound k.D (fun no => (recOf no).run) X.w.runs v (X.b.gates.map (·.d.1)) ∧ g₀ <+: v.gates := by
  obtain ⟨⟨_, _⟩, rfl, rfl, u, w, z₀, v, ⟨l, _⟩, e, rfl, ⟨-, ⟨-, rfl, -⟩, S⟩, g⟩ := h
  cases e
  exact ⟨v, l, rfl, S, g⟩
theorem Beside.inner (h : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) x') : Ring.inner x' = Late.Wit.inside z := by
  obtain ⟨v, l, rfl, -⟩ := h.shape; rfl
theorem Beside.flagged (h : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) x') :
    Flagged x' ↔ Moulin.Proof.Ring.Flagged (k := late k) (last := Late.Wit.idle) (Late.Wit.pack 0 dr s z X) := by
  obtain ⟨v, l, rfl, -⟩ := h.shape
  unfold Flagged Book.Lost
  erw [chain_eq]
  rfl
theorem Beside.regrow {g₁} (h : Beside k last s g₀ x x') (e : g₁ <+: (ledger x').gates) : Beside k last s g₁ x x' := by
  obtain ⟨z', rfl, a, u, w, z₀, v, l, e1, e2, B, -⟩ := h
  exact ⟨z', rfl, a, u, w, z₀, v, l, e1, e2, B, by
    rw [show v.gates = z'.2.1.1.gates from (congrArg (·.1.1.gates) e2).symm]; exact e⟩

def Asks (x' : (game k last).σ) (o : (game k last).Z) : Prop :=
  ∃ a, ∃ f : (game k last).V o → _, raise ((game k last).host a x') = .ask o fun v => .ret (f v, x')
theorem asks_of {a o} {f : (below k last true).V o → _} (h : (stack k last).free a = true)
    (e : (below k last true).host a x'.2.2.2.1.2 = .ask (.inr o) fun v => .ret (f v, x'.2.2.2.1.2)) : Asks x' (.inl o) := by
  obtain ⟨d, u, m, ⟨b, t⟩, v⟩ := x'
  have h2 := Late.Wit.dig_asks (A := k.A) (nb := k.nb) (B := stack k last) (b := b) h e
  have h3 := Late.Wit.keyed_asks (B := net k last) (Λ := digests k last) (S := DigestLayer.sight k.A (stack k last)) (K := k.K) (nb := k.nb)
    (g := k.A.through k.f) (x := .free a) (d := d) (u := u) (m := m) (v := v) h h2
  exact ⟨.ora (.free a), _, (congrArg raise h3).trans rfl⟩
theorem Beside.asks (h : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) x') :
    (∀ o : Box.Ora, Asks x' (.inl (.inl o))) ∧ ∀ o, Asks x' (block o) := by
  obtain ⟨v, l, rfl, -⟩ := h.shape
  refine ⟨fun o => asks_of (a := .move (.base (.inl (.up ⟨.ora o, trivial⟩)))) (f := fun v => (some ((v, none), []), [])) rfl ?_,
    fun o => asks_of (a := .move (.base (.inr o))) (f := fun v => (some v, [])) rfl rfl⟩
  have e (w) : Engine.Shared.answer (F := SeedLayer.lower (ProtocolLayer.face G) (ComKeys (E G)) Unit) (rules G k.nb) (fun _ => noStr)
      (Engine.Shared.real (rules G k.nb)) (.base (.up ⟨.ora o, trivial⟩, none)) w = (fun r => (some r, w)) <$>
      Coin.call (Top.base (F := SeedLayer.lower (ProtocolLayer.face G) (ComKeys (E G)) Unit) (.up ⟨.ora o, trivial⟩, none)) :=
    if_pos ⟨_, rfl⟩
  change _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _ ((ofCoins (Engine.Shared.answer _ _ _ _ _)).serve _ _)) _) _ = _
  rw [e]
  rfl
theorem asks_all (l : List (game k last).Z) (B : Both OK OG b₀ s g₀ x y) (h : ∀ o ∈ l, Asks y.1 o) : ∃ T,
    Follows k last y (y.1, T) ∧ Both OK OG b₀ s g₀ x (y.1, T) ∧ ∀ o ∈ l, T o = some (answers k last OK OG b₀ o) := by
  induction l with
  | nil => exact ⟨y.2, .refl _, B, nofun⟩
  | cons o l ih =>
    obtain ⟨T₁, a, b, d⟩ := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    obtain ⟨c, f, e⟩ := h o List.mem_cons_self
    obtain ⟨T₂, m, b', at'⟩ := Walk.asked answers_mem o (fun v => (f v, y.1)) T₁ b.2
    refine ⟨T₂, a.trans (Follows.step (r := ((f _, y.1), T₂)) c (.refl _) (e ▸ m)), ⟨B.1, b'⟩,
      fun u hu => (List.mem_cons.1 hu).elim (· ▸ at') fun hu => (Late.Wit.Carry.fixed_of_lazy _ _ _ m).1 u _ (d u hu)⟩
end MoulinUnaided.Whole.Parts.Link.Wit
