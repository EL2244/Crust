import MoulinUnaided.Proof.Shared.LinkWitGate
import MoulinUnaided.Proof.Shared.LinkWitLift
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredRound
open Moulin.Engine Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.Parts.Layouts
noncomputable section
namespace MoulinUnaided.Whole.Parts.Link.Wit
open Classical Finset MoulinUnaided.Join MoulinUnaided.Whole.Parts.Ring
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T top zero empty task seatsOf began Board Beyond Goes)
open MoulinUnaided.Box.Wit (duet duet_ok on_zero)
open MoulinUnaided.Engine.Shared.Carry (Reads)
open MoulinUnaided.Whole.KeyStore (Covered)
variable {G : Box.Setup} {α : Type} {k : Kit G} {last : α → State G → Box.X Bool} {OK : (y : Ora) → y.Ans}
  {OG : Point (E G) → Val (E G)} {b₀ : CrsLayer.Block} {s : Crs (E G)} {g₀ : List (Option (ℕ × Piece × ℕ))} {dr : Pairwise.Drawn k.N}
  {z : (W G).K.σ} {X : Board (late k)} {y : Spot k last}

theorem first_gate {ρ₀ sl cs L x'} (h : Beyond (late k) ρ₀ dr sl cs L X) (B : Beside k last s g₀ (Late.Wit.pack 0 dr s z X) x') :
    ∃ σ c, (ledger x').gates = [some (ρ₀, σ, 0)] ∧ (ledger x').totals.lookup c = some σ := by
  obtain ⟨v, l, rfl, S, -⟩ := B.shape
  have g := S.gates
  rw [h.gates.1] at g
  obtain ⟨_, _, ⟨c, n, a, ha, h1, h2, h3, rfl, h5⟩, g', e⟩ := List.forall₂_cons_left_iff.1 g
  cases List.forall₂_nil_left_iff.1 g'
  have seat {c : ℕ} {a : Moulin.Engine.Run (E G)} (ha : X.w.runs[c]? = some a) : (seatsOf ρ₀)[c]? = some a.party ∧ a.dg.1 = task ρ₀ := by
    have lt : c < (seatsOf (G := G) ρ₀).length := h.world.1 ▸ (List.getElem?_eq_some_iff.1 ha).1
    have := h.world.2 c _ (List.getElem?_eq_getElem lt)
    rw [LatticeCommit.seenOf, List.getElem?_map, ha] at this
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj this)
    exact ⟨e1 ▸ List.getElem?_eq_getElem lt, congrArg (·.1.1) e2⟩
  obtain rfl : n = 0 := h5.resolve_right fun ⟨c, c', ne, ⟨a, ha, p⟩, a', ha', p'⟩ => by
    rw [Run.Leads, (seat ha).2] at p
    rw [Run.Leads, (seat ha').2, p] at p'
    exact ne ((List.getElem?_inj (List.getElem?_eq_some_iff.1 (seat ha).1).1 (Enter.seats_nodup (task ρ₀))).1
      ((seat ha).1.trans ((congrArg some (Option.some.inj p')).trans (seat ha').1.symm)))
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 ((S.runs c a ha).total h2 (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? h3))).1)
  exact ⟨σ, c, e.trans (by rw [hσ]; rfl), hσ⟩
theorem keyed_over {ρ₀ sl cs L w m} (hb : b₀.1 = 0) (rd : Carry.Reads (Layouts.rules G k.nb) b₀ s (task ρ₀))
    (cov : KeyStore.Covered (G := eng G) k.D false ρ₀) (g : Goes 0 (.of k.K w m) OK OG s (zero 0) (empty (late k)) z X)
    (h : Beyond (late k) ρ₀ (.of k.K w m) sl cs L X) (key : StoredShare) (e : key.run = 0 ∧ key.home = ρ₀) :
    ∃ (y : Spot k last) (σ : Piece), Reached k last y ∧ y.2 (expand key) = some (OK (.a key.rho)) ∧ Strung y key σ ∧
      Both OK OG b₀ s [some (ρ₀, σ, 0)] (Late.Wit.pack 0 (.of k.K w m) s z X) y := by
  have hT : Takes k b₀ s (· = task ρ₀) [] := by
    rintro _ rfl
    exact ⟨rd, fun v _ => fit_make cov _ v⟩
  obtain ⟨y₁, r₁, B₁⟩ := reached_start (last := last) (OK := OK) (OG := OG) (b₀ := b₀) (s := s) w m
  obtain ⟨y₂, q₂, B₂⟩ := (steps_over hb hT g fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 (h.runs ▸ hy); rfl).2 y₁ B₁
  obtain ⟨T, q₃, B₃, at'⟩ := asks_all [expand key] B₂ fun o ho => List.mem_singleton.1 ho ▸ B₂.1.asks.1 _
  obtain ⟨σ, c, e1, e2⟩ := first_gate h B₃.1
  exact ⟨_, σ, (q₂.trans q₃).reached r₁, at' _ List.mem_cons_self, ⟨0, c, by rw [e1, e.1, e.2]; rfl, e2⟩,
    B₃.1.regrow (e1 ▸ List.prefix_rfl), B₃.2⟩
theorem source_batch {P ρ₀ no n σ} (h : (recOf no).run = 0) (v : Carry.Ledger (E G)) (e : [some (ρ₀, σ, 0)] <+: v.gates) :
    v.source k.D (fun no => (recOf no).run) ⟨.batch P ρ₀ no n⟩ = some (.string σ 0) := by
  obtain ⟨l, e⟩ := e
  simp [Book.source, ← e, h]
theorem takes_two {t : Moulin.Engine.Task (E G)} {ρ₀} (rd : ∀ x : Moulin.Engine.Task (E G), x.old ⊆ G.on ρ₀ → Carry.Reads (Layouts.rules G k.nb) b₀ s x)
    (cov : KeyStore.Covered (G := eng G) k.D false ρ₀) (sub : t.old ⊆ G.on ρ₀) {σ}
    (src : ∀ v : Carry.Ledger (E G), g₀ <+: v.gates → v.source k.D (fun no => (recOf no).run) t = some (.string σ 0)) :
    Takes k b₀ s (fun x => x = task ρ₀ ∨ x = t) g₀ := by
  rintro _ (rfl | rfl)
  exacts [⟨rd _ subset_rfl, fun v _ => fit_make cov _ v⟩, ⟨rd _ sub, fun v h => ⟨_, src v h, rfl⟩⟩]
end MoulinUnaided.Whole.Parts.Link.Wit
