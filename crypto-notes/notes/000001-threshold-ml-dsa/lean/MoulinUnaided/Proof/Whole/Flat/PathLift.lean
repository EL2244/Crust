import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Shared.LinkWitSim
import MoulinUnaided.Proof.Whole.Channels.LateWitSignWave
import MoulinUnaided.Proof.Whole.Committees.PathGateStart
import MoulinUnaided.Proof.Whole.Committees.PathSeats
import MoulinUnaided.Proof.Whole.Committees.PlayStill
import MoulinUnaided.Proof.Whole.Flat.PathJoin
import MoulinUnaided.Proof.Whole.Flat.PathOverStart
import MoulinUnaided.Proof.Whole.Flat.WitSpec
open Common Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Marking MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Lines.Wit.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board inside zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Even (Site Level Begins)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)

structure Plan (G : Box.Setup) (α : Type) where
  (s : Places) (k : Committees.Kit G) (last : α → State G → Box.X Bool) (ρ : ℕ) (keys : List Bytes)
  (d : OnHosts.Drawn k.N) (N₀ : Pairwise.Hosts (E G)) (dr : Pairwise.Drawn N₀) (H : Box.Party G → Host k.N)
  (OK : (y : Box.Ora) → y.Ans) (OG : Point (E G) → Val (E G)) (b₀ : CrsLayer.Block) (str : Crs (E G)) (L : List (Started (E G)))
variable {G : Box.Setup} {α : Type} (π : Plan G α)
abbrev Plan.l (_ : Plan G α) : Fin (0 + 1) := 0
abbrev Plan.link : Parts.Kit G := ⟨π.k.nb, π.N₀, ∅, π.k.K, π.k.A π.d.pk, π.k.f, π.k.pk⟩
abbrev Plan.site : Site (world π.s π.k π.last).B α 0 :=
  ⟨π.k.N, π.k.A, π.k.nb, fun _ _ => some 0, one π.s π.k π.last, (world π.s π.k π.last).S, π.l, π.k.K, Committees.through π.k, π.d, π.N₀, π.dr,
    Carry.mid (K := ProtocolLayer.bound true π.last) π.OK π.OG π.b₀, Wit.hosts π.d.pk π.ρ π.keys⟩
abbrev Plan.top := Wit.Gate.outer (W₀ := Nothing) (fun _ => ()) π.site.high
abbrev Plan.ans (z : (whole π.s π.k π.last).Z) : (whole π.s π.k π.last).V z := π.top (.inr z)
abbrev Plan.Old := (Late.linked (late π.link) Late.Wit.idle).σ
abbrev Plan.low := Late.Wit.top π.OK π.OG (late π.link)
abbrev Plan.at (z : (W G).K.σ) (X : Board (late π.link)) : π.Old := Late.Wit.pack 0 π.dr π.str z X
abbrev Plan.Fits := Lines.Even.Fits π.site π.L π.H (G.on π.ρ) π.ρ
abbrev Plan.taken : (OneWorld.taking (β := α) π.k (world π.s π.k π.last)).σ := (π.d.pk, [(π.ρ, π.keys)])
variable (𝒯 : Moulin.Engine.Task (E G) → Prop) (g₀ : List (Option (ℕ × Piece × ℕ)))
def Three (x : π.Old) (y : Spot π.s π.k π.last) : Prop := ∃ x' t, Beside π.link π.last π.str g₀ x x' ∧
  Level π.site π.L π.H (G.on π.ρ) π.ρ x' t ∧ y.1 = (π.taken, t) ∧ Agrees y.2 π.ans
def Ahead (x : π.Old) : Prop := Link.Wit.Within π.link 𝒯 x ∧ x.2.2.2.1.1.runs <+: π.L
def Takes : Prop := Link.Wit.Takes π.link π.b₀ π.str 𝒯 g₀ ∧ ∀ t, 𝒯 t → ∀ v : Carry.Ledger (E G),
  CrsLayer.Any.source true (fun no => (recOf no).run) Marking.Whole (Early π.s G) v t = v.source ∅ (fun no => (recOf no).run) t
variable {π 𝒯 g₀} {x x₁ : π.Old} {y : Spot π.s π.k π.last}
theorem ans_mem (z) : π.ans z ∈ ((whole π.s π.k π.last).ν z).support := by
  rcases z with z | (z | z | z) | z
  exacts [z.elim, Wit.table_mem π.OK z, PMF.mem_support_uniformOfFintype (π.OG z), PMF.mem_support_uniformOfFintype π.b₀,
    PMF.mem_support_uniformOfFintype (α := z.Reply) _]
theorem walk_up {β : Type} {p} {a : β} (h : Walk π.top p a) : Walk π.ans (Hop.raise p) a :=
  Walk.via (fun | .inl e => e.elim | .inr z => Walk.call (O := π.ans) z) h
theorem moves_of {a r t t'} (e : (OneWorld.taking (β := α) π.k (world π.s π.k π.last)).host (.act a) π.taken =
      (·, π.taken) <$> call (Sum.inl a)) (w : Walk π.site.high (π.site.new.host a t) (r, t')) (h : y.1 = (π.taken, t))
    (hT : Agrees y.2 π.ans) : ∃ T, Moves y (.act a) r ((π.taken, t'), T) ∧ Agrees T π.ans := by
  have := under_call.1 (Wit.Gate.comp_walk (L := OneWorld.taking (β := α) π.k (world π.s π.k π.last)) (Γ := OneWorld.linked π.k (world π.s π.k π.last))
    (O₀ := fun _ => ()) e w)
  obtain ⟨T, m, q⟩ := (walk_up this).tabled ans_mem y.2 hT
  exact ⟨T, by unfold Moves; rw [h]; exact m, q⟩
theorem listed (F : π.Fits) {t : Moulin.Engine.Task (E G)} (h : t.old ∪ t.new ⊆ G.on π.ρ) (key) : Committees.Listed π.taken.2 t (0, 0) key :=
  ⟨rfl, fun i hi => ⟨_, by rw [(mem_filter.1 (h hi)).2]; exact List.lookup_cons_self, fun c => (disjoint_left.1 F.apart (h hi) c).elim⟩⟩
theorem start_same {j t name e r} (w : Walk π.low ((Late.linked (late π.link) Late.Wit.idle).host (.go (.start j t name) e) x) (r, x₁))
    (h : x₁.2.2.2.1.1.runs = x.2.2.2.1.1.runs) : x₁ = x := by
  obtain ⟨d, u, ⟨⟩, ⟨b, z⟩, v⟩ := x
  obtain ⟨d₁, u₁, ⟨⟩, ⟨b₁, z₁⟩, v₁⟩ := x₁
  obtain ⟨e₀, w⟩ := Carry.of_keyed w
  have sees {x v x₁} := Carry.sees (W := W G) (ρ := Layouts.rules G π.k.nb) (OK := π.OK) (OG := π.OG) (x := x) (x₁ := x₁) (v := v)
    (BaseLayer.side π.k.pk)
  obtain ⟨e₁, ⟨e₂, e₃, e₄⟩ | B⟩ := Lines.Even.of_start (E := Eq) (fun _ _ _ => Eq.trans)
    (fun _ _ _ => Carry.look_still fun _ _ _ w => by cases w; rfl) (fun _ _ _ _ _ _ _ l a l' no => Carry.start_still a (by
      rw [(sees l).1, (sees l').1, ← (sees l).2] at no
      simpa only [LatticeCommit.seenOf, List.length_map] using no)) w
  · cases e₀; cases e₁; cases e₂; cases e₃; cases e₄; rfl
  · obtain ⟨_, e⟩ := B.runs
    simpa using h.symm.trans e
section
variable (hb : π.b₀.1 = 0) (hT : Takes π 𝒯 g₀) (F : π.Fits)
include hb hT
theorem back {a r} (w : Walk π.low ((Late.linked (late π.link) Late.Wit.idle).host a x) (r, x₁)) (f : Ahead π 𝒯 x₁) : Ahead π 𝒯 x :=
  ⟨(Link.Wit.step_over (last := π.last) hb hT.1 w f.1).1,
    Lines.Over.runs_back (Link.Wit.carried (last := π.last) (OK := π.OK) (OG := π.OG) hb hT.1).free w f.2⟩
theorem go_over {a e r} (w : Walk π.low ((Late.linked (late π.link) Late.Wit.idle).host (.go a e) x) (r, x₁))
    (f : Link.Wit.Within π.link 𝒯 x₁) (x') (b : Beside π.link π.last π.str g₀ x x') :
    ∃ x₁', Walk π.site.low (π.site.old.host (.go a e) x') (r, x₁') ∧ Beside π.link π.last π.str g₀ x₁ x₁' :=
  (Pairwise.Carry.go_both (Carry.Carries.keys (nb := π.k.nb) (Λ := Late.below (late π.link) Late.Wit.idle true)
    (Λ' := flat π.s π.k.nb π.last true) (π.k.A π.d.pk)
    (Carry.Even.carries (τ := (true, Marking.Whole, Early π.s G)) _ _ _ _ (Link.Wit.pair π.link π.last π.OK π.b₀ hb)
      (Link.Wit.sides π.link π.last) hT.1 hT.2 fun _ _ _ _ => Link.Wit.free_still π.link π.OK π.OG)) w f).2 x' b
include F
theorem called {a e r} (ha : ¬ Begins a) (w : Walk π.low ((Late.linked (late π.link) Late.Wit.idle).host (.go a e) x) (r, x₁))
    (f : Ahead π 𝒯 x₁) (B : Three π g₀ x y) : ∃ y₁, Moves y (.act (.go (π.l, a) e)) r y₁ ∧ Three π g₀ x₁ y₁ := by
  obtain ⟨x', t, b, l, e₁, q⟩ := B
  obtain ⟨x₁', w', b₁⟩ := go_over hb hT w f.1 x' b
  obtain ⟨t₁, w'', l₁⟩ := Lines.Even.go_up F ha w' (by
    obtain ⟨_, rfl, e, -⟩ := b
    exact e ▸ (back hb hT w f).2) l
  obtain ⟨T, m, q₁⟩ := moves_of (by cases a <;> first | rfl | exact (ha trivial).elim) w'' e₁ q
  exact ⟨_, m, x₁', t₁, b₁, l₁, rfl, q₁⟩
theorem stepped {a r} (w : Walk π.low ((Late.linked (late π.link) Late.Wit.idle).host a x) (r, x₁))
    (f : Ahead π 𝒯 x₁) (B : Three π g₀ x y) : ∃ y₁, Follows y y₁ ∧ Three π g₀ x₁ y₁ := by
  by_cases h : ∀ b e, a ≠ .go b e
  · exact ⟨y, .refl, Lines.Over.other_still (Link.Wit.carried (last := π.last) (OK := π.OK) (OG := π.OG) hb hT.1).free h w ▸ B⟩
  obtain ⟨a, e, rfl⟩ : ∃ b e, a = .go b e := by simpa using h
  by_cases ha : Begins a
  swap
  · exact (called hb hT F ha w f B).imp fun _ h => ⟨.single ⟨_, _, h.1⟩, h.2⟩
  obtain ⟨j, t, name, rfl⟩ : ∃ j t name, a = .start j t name := by cases a <;> first | exact ⟨_, _, _, rfl⟩ | cases ha
  by_cases more : x₁.2.2.2.1.1.runs = x.2.2.2.1.1.runs
  · exact ⟨y, .refl, start_same w more ▸ B⟩
  obtain ⟨x', t', b, l, e₁, q⟩ := B
  obtain ⟨x₁', w', b₁⟩ := go_over hb hT w f.1 x' b
  have book {x x'} (b : Beside π.link π.last π.str g₀ x x') : x'.2.2.2.1.1 = x.2.2.2.1.1 := by obtain ⟨_, rfl, e, -⟩ := b; exact e
  obtain ⟨sub, r', t₁, w'', l₁⟩ := Lines.Even.start_up F w' (book b₁ ▸ f.2) (by rw [book b₁, book b]; exact more) l
  obtain ⟨T, m, q₁⟩ := moves_of (a := .go (π.l, .start j t (name.1, name.2.1, 0, 0)) e) (if_pos (listed F sub _)) w'' e₁ q
  exact ⟨_, .single ⟨_, _, m⟩, x₁', t₁, b₁, l₁, rfl, q₁⟩
theorem steps_over (h : Late.Wit.Steps π.low x x₁) (f : Ahead π 𝒯 x₁) : Ahead π 𝒯 x ∧
    ∀ y, Three π g₀ x y → ∃ y₁, Follows y y₁ ∧ Three π g₀ x₁ y₁ := by
  induction h with
  | refl => exact ⟨f, fun y B => ⟨y, .refl, B⟩⟩
  | tail _ h ih =>
    obtain ⟨a, r, w⟩ := h
    refine ⟨(ih (back hb hT w f)).1, fun y B => ?_⟩
    obtain ⟨y₁, q, B₁⟩ := (ih (back hb hT w f)).2 y B
    obtain ⟨y₂, q', B₂⟩ := stepped hb hT F w f B₁
    exact ⟨y₂, q.trans q', B₂⟩
variable {z z₁ : (W G).K.σ} {X X₁ : Board (late π.link)}
theorem shows_over {a o} (ha : ¬ Begins a) (h : Late.Wit.Later.Calls 0 π.dr π.OK π.OG π.str a o z X z₁ X₁)
    (f : Ahead π 𝒯 (π.at z₁ X₁)) : Ahead π 𝒯 (π.at z X) ∧ ∀ y, Three π g₀ (π.at z X) y →
      ∃ y₁, Shows y a o y₁ ∧ Three π g₀ (π.at z₁ X₁) y₁ := by
  obtain ⟨e, b, t, w⟩ := h
  exact ⟨back hb hT w f, fun y B => (called hb hT F ha w f B).imp fun _ h => ⟨⟨e, b, t, h.1⟩, h.2⟩⟩
theorem adds_over {a a' v} (ha : ¬ Begins a) (ha' : ¬ Begins a') (h : Late.Wit.Later.Two 0 π.dr π.OK π.OG π.str a a' v z X z₁ X₁)
    (f : Ahead π 𝒯 (π.at z₁ X₁)) : Ahead π 𝒯 (π.at z X) ∧ ∀ y, Three π g₀ (π.at z X) y →
      ∃ y₁, Adds y a a' v y₁ ∧ Three π g₀ (π.at z₁ X₁) y₁ := by
  obtain ⟨z₂, X₂, q, q', c, c', e⟩ := h
  have s' := shows_over hb hT F ha' c' f
  have s := shows_over hb hT F ha c s'.1
  refine ⟨s.1, fun y B => ?_⟩
  obtain ⟨y₂, a, B₂⟩ := s.2 y B
  obtain ⟨y₃, a', B₃⟩ := s'.2 y₂ B₂
  exact ⟨y₃, ⟨y₂, q, q', a, a', e⟩, B₃⟩
end
end MoulinUnaided.Whole.Lines.Wit.Play
