import MoulinHelped.Adaptive.Proof.MoreNeatFacts
import MoulinHelped.Adaptive.Proof.MoreNeatWorld
import MoulinHelped.Adaptive.Proof.MoreNeatSend
/-! # The shape of the state after the commit point -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

attribute [local instance] noBad

theorem neat_start : Neat g (.init : Stand G) :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, .nil, nofun, ⟨.nil, fun _ => ⟨nofun, nofun⟩, nofun⟩, rfl⟩, ⟨nofun, nofun⟩, nofun⟩
/-- A move after the commit point. -/
theorem Neat.late {L op} (h : Neat g z) (sh : Shape g z.fallen (crowds z.w) s₁ L op) (fl : Flows z.s s₁) (pre : z.links <+: L) :
    Neat g { z with s := s₁, links := L, opened := op } ∧ Onward z { z with s := s₁, links := L, opened := op } :=
  ⟨⟨sh, h.roster, fun b hb => let ⟨a, ha, e, e'⟩ := fl.among b hb; e ▸ e' ▸ h.came a ha⟩, List.prefix_rfl, fl.marks, pre, fl.stay, subset_rfl,
    fun a ha q => .inr (fl.ready a ha q)⟩
theorem turn_neat {r : t.move.Reply} (h : Neat g z) (go : Goes (box G g) (moveAt ω D t.move z n) l τ ((r, z₁), n₁) l₁) : Neat g z₁ ∧ Onward z z₁ := by
  obtain ⟨τ₂, -, q⟩ := goes_turn go
  clear go
  cases q with
  | idle => exact ⟨h, .refl z⟩
  | @stop u e =>
    obtain ⟨C, b, -⟩ := h.begun e
    obtain ⟨c1, c2, c3⟩ := called_same (g := g) u.s u.a u.p
    exact h.late (b.shape.same c1 c2 c3) (b.flows.trans (.of_eq c1 (by rw [c3]))) List.prefix_rfl
  | @send u f k τ v s L n₁ l₁ e hd go =>
    obtain ⟨C, b, -⟩ := h.begun e
    obtain ⟨c1, c2, c3⟩ := called_same (g := g) u.s u.a u.p
    obtain ⟨rfl, pad⟩ := goes_pad.1 go
    have link : u.a.transcript ∈ z.links.map (·.1) ∧ (linked u.a z.links n).2.1 = z.links ∨
        u.a.transcript ∉ z.links.map (·.1) ∧ ∃ π, (linked u.a z.links n).2.1 = z.links ++ [(u.a.transcript, π)] := by
      unfold linked
      rcases q : z.links.lookup u.a.transcript with _ | π
      · refine .inr ⟨fun m => ?_, _, rfl⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 m
        exact absurd (List.lookup_eq_none_iff.1 q y hy) (by simp [e])
      · obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 q
        exact .inl ⟨by rw [e]; simp, rfl⟩
    obtain ⟨sh, fl⟩ := (b.shape.same c1 c2 c3).send (v := v) (c1 ▸ prelude_get e) b.crowd b.short b.up b.log (h.roster.one _ _ b.crowd).2.2.2.2.2
      (c3 ▸ b.free) (b.flow ▸ hd) (s₂ := s) (by cases pad <;> first | exact .inl ⟨‹_›, rfl⟩ | exact .inr ⟨_, rfl⟩) link
    refine h.late sh (b.flows.trans ((Flows.of_eq c1 (by rw [c3])).trans fl)) ?_
    rcases link with ⟨-, q⟩ | ⟨-, π, q⟩ <;> rw [q]
    exact List.prefix_append _ _
theorem online_neat {x : OnlineMove G} {r : x.Reply} (h : Neat g z) (go : Goes (box G g) (moveAt ω D (.online x) z n) l τ ((r, z₁), n₁) l₁) :
    Neat g z₁ ∧ Onward z z₁ := by
  have form (x : OnlineMove G) (e : moveAt ω D (.online x) z n = (fun y => ((y.1.1, { z with s := y.1.2 }), y.2)) <$>
      @State.answer (Bad.of z.fallen) G _ _ (Sim.hooksAt D) x z.s n) {r : x.Reply} (go : Goes (box G g) (moveAt ω D (.online x) z n) l τ ((r, z₁), n₁) l₁) :
      ∃ s₁, Goes (box G g) (@State.answer (Bad.of z.fallen) G _ _ (Sim.hooksAt D) x z.s n) l τ ((r, s₁), n₁) l₁ ∧ z₁ = { z with s := s₁ } := by
    rw [e] at go
    obtain ⟨⟨⟨r', s₁⟩, n'⟩, g₁, q⟩ := goes_map.1 go
    cases q; exact ⟨s₁, g₁, rfl⟩
  have host (x : OnlineMove G) : StateT.run ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
      @host (Bad.of z.fallen) G (Sims G) _ (givenAt ω z.fallen D) (.online x) (z.w, z.s)) n = (fun y => ((y.1.1, { z with s := y.1.2 }), y.2)) <$>
      @State.answer (Bad.of z.fallen) G _ _ (Sim.hooksAt D) x z.s n := by
    simp only [Adaptive.host, answer, StateT.run_map, Functor.map_map]; rfl
  cases x with
  | fastSign c ts msg x => exact turn_neat (t := .sign c ts msg x) h go
  | fastNext c r' x => exact turn_neat (t := .reply c r' x) h go
  | sign c ts msg =>
    obtain ⟨⟨⟨r', s₁⟩, n'⟩, g₁, q⟩ := goes_map.1 go
    cases q
    obtain ⟨sh, fl⟩ := h.toShape.open g₁
    exact h.late sh fl List.prefix_rfl
  | next c r' p =>
    obtain ⟨s₁, g₁, rfl⟩ := form (.next c r' p) (host (.next c r' p)) go
    obtain ⟨sh, fl⟩ := h.toShape.next g₁
    exact h.late sh fl List.prefix_rfl
  | ora q =>
    obtain ⟨s₁, g₁, rfl⟩ := form (.ora q) (host (.ora q)) go
    obtain ⟨_, -, e⟩ := goes_map.1 g₁
    cases e; exact ⟨h, .refl z⟩
  | look =>
    obtain ⟨s₁, g₁, rfl⟩ := form .look (host .look) go
    cases (goes_pure.1 g₁).2.1; exact ⟨h, .refl z⟩
  | peek c r' =>
    obtain ⟨s₁, g₁, rfl⟩ := form (.peek c r') (host (.peek c r')) go
    rw [@answer_peek (Bad.of z.fallen)] at g₁
    split at g₁
    · obtain ⟨_, -, e⟩ := goes_map.1 g₁
      cases e; exact ⟨h, .refl z⟩
    · cases (goes_pure.1 g₁).2.1; exact ⟨h, .refl z⟩
theorem move_neat {x : Move G} {r : x.Reply} (fit : G.Fit) (tidy : z.Tidy) (h : Neat g z)
    (go : Goes (box G g) (moveAt ω D x z n) l τ ((r, z₁), n₁) l₁) : Neat g z₁ ∧ Onward z z₁ := by
  by_cases early : ∀ y, x ≠ .online y
  swap
  · obtain ⟨y, e⟩ := not_forall.1 early
    obtain rfl := not_not.1 e
    exact online_neat h go
  have st := go.steps
  have tidy₁ := tidy.step st
  have gr := tidy.grows st
  have ro := roster_of_tidy fit tidy₁
  have pre := crowds_grow fit tidy tidy₁ gr
  have sh := h.toShape.more pre (fun no C e => (ro.one no C e).1) ro.apart
  rcases world_form fit tidy early go with e | ⟨e, C, n₂, l₂, τ₂, r₂, s₁, en, g₁, q⟩
  · rw [e]
    exact ⟨⟨sh, ro, fun a ha => (h.came a ha).grows gr⟩, pre, List.suffix_rfl, List.prefix_rfl, fun a ha => ⟨a, ha, rfl, rfl, .refl _, List.suffix_rfl⟩,
      subset_rfl, fun a ha q => .inr ⟨a, ha, rfl, rfl, q⟩⟩
  · obtain ⟨sh₁, stay, among, marks, ready⟩ := sh.enter en.crowd en.under en.told en.seat (fun b hb p no => en.came.2 (p ▸ no ▸ h.came b hb)) en.word g₁
    rw [q]
    refine ⟨⟨sh₁, ro, fun b hb => ?_⟩, pre, marks, List.prefix_rfl, stay, subset_rfl, fun a ha q => .inr (ready a ha q)⟩
    rcases among b hb with ⟨a, ha, p, no⟩ | ⟨p, no⟩
    exacts [p ▸ no ▸ (h.came a ha).grows gr, p ▸ no ▸ en.came.1]
theorem fall_neat (_tidy : z.Tidy) (h : Neat g z) (i : Party G) : Neat g (z.without i) ∧ Onward z (z.without i) := by
  obtain ⟨sh, stay, among, left⟩ := h.toShape.fall i
  refine ⟨⟨by rw [Stand.fallen_without, crowds_without]; exact sh, roster_without h.roster, fun b hb => ?_⟩,
    by rw [crowds_without], List.suffix_rfl, List.prefix_rfl, stay, by rw [Stand.fallen_without]; exact subset_insert _ _, fun a ha q => ?_⟩
  · obtain ⟨a, ha, p, no⟩ := among b hb
    exact came_without.2 (p ▸ no ▸ h.came a ha)
  · by_cases e : a.party = i
    · exact .inl (by rw [Stand.fallen_without, e]; exact mem_insert_self _ _)
    · exact .inr ⟨a, left a ha e, rfl, rfl, q⟩
theorem Neat.start (h : Neat g z) (e : prelude z t = some u) : ∃ C, Starts g z t u C :=
  let ⟨C, b, mv⟩ := h.begun e; ⟨C, b.starts h e mv⟩
end MoulinHelped.Adaptive.More
