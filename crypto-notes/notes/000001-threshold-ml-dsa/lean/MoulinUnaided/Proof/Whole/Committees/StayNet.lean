import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Whole.Committees.LinesNet
import MoulinUnaided.Proof.Whole.Committees.StayBase
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
variable {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop} {view : ∀ x, Λ.σ x → View G It}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

abbrev bare (z : P × (P × All G It Λ) × Tab Λ.V) : P × (P × St G It Λ) × Tab Λ.V := (z.1, (z.2.1.1, z.2.1.2.lines), z.2.2)
variable (A nb route S Good view Has) in
def marks : Ghost (Sight.tabled (τ := Tab Λ.V) (sight B A Λ S)) :=
  let g := Lines.marks A nb (fun _ => 0) S Good view Has
  { Good := fun z => (z.1 = z.2.1.1 ∧ Fit A nb (placed route z.2.1.2.born) S Good Has z.2.1.1 z.2.1.2.lines) ∧
      Born z.2.1.2.born z.2.1.2.lines
    lost := fun z => g.lost ((z.1.1, z.1.2.lines), z.2)
    Aims := fun z => g.Aims (bare z)
    born := fun z => g.born (bare z), rid := fun z => g.rid (bare z), root := fun z => g.root (bare z)
    met := fun z => g.met (bare z), passed := fun z => g.passed (bare z)
    stored := fun z => g.stored (bare z) }
variable {rt : ℕ → Fin (n + 1)} {s : All G It Λ} {T : Tab Λ.V} {x : Fin (n + 1)}
theorem went_up {z z' a d} (h : (Lines.marks A nb rt S Good view Has).Went (bare z) a d (bare z'))
    (hz : (marks A nb route S Good view Has).Good z') : (marks A nb route S Good view Has).Went z a d z' :=
  ⟨⟨hz, h.root, h.logged, h.sealed⟩, h.started, h.born, h.first, h.rid, h.met, h.echo, h.gated, h.passed, h.wave, h.stored⟩
theorem still_up {z z'} (h : (Lines.marks A nb rt S Good view Has).Still (bare z) (bare z'))
    (hz : (marks A nb route S Good view Has).Good z') : (marks A nb route S Good view Has).Still z z' :=
  ⟨⟨hz, h.root, h.logged, h.sealed⟩, h.born, h.rid, h.met, h.passed, h.stored⟩
theorem fit_births {t : St G It Λ} {l y} {d : Done (chained G It Pad Share Long)} (h : Fit A nb (placed route l) S Good Has q t)
    (hb : Born (births B l y d) t) : Fit A nb (placed route (births B l y d)) S Good Has q t :=
  ⟨h.fine, h.rooted, fun x z hz ρ e => (placed_births (hb x z hz ρ e)).trans (h.routed x z hz ρ e), h.apart⟩
variable (B) in
def lift (s : All G It Λ) (y : Turn G It B.Other)
    (o : ((Option B.Out × Book G It) × Done (chained G It Pad Share Long)) × P × (P × St G It Λ) × Tab Λ.V) :
    ((Option B.Out × Book G It) × Done (chained G It Pad Share Long)) × P × (P × All G It Λ) × Tab Λ.V :=
  (o.1, o.2.1, (o.2.2.1.1, next B s y o.1.2 o.2.2.1.2), o.2.2.2)
theorem goes_pass {γ : Type} {Γ : Game (P × Unit) (Call.Reply (n := n) B) γ} (u : P) (y off z) :
    (net (n := n) B A).goes (Pairwise.below Γ) 0 (x, y) off (u, z) = (Γ.law (.pass x y off) z).map fun r => (r.1, u, r.2) := by
  show PMF.map _ (run Γ ((·, u) <$> Coin.call (Call.pass x y off)) z) = _
  rw [run_map, run_call]; exact PMF.map_comp ..
theorem goes_yes {y} (h : Admits B A route Λ q s x y) (u : P) (off) :
    (net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (u, (q, s), T) =
      ((net (n := n) B A).goes (Pairwise.below (Lines.starting B A nb (placed route s.born) Λ p)) 0 (x, y) off
        (u, (q, s.lines), T)).map (lift B s y) := by
  rw [goes_pass, goes_pass, law_pass_yes h, PMF.map_comp, PMF.map_comp]; rfl
theorem goes_no {y} (h : ¬ Admits B A route Λ q s x y) (u : P) (off) :
    (net (n := n) B A).goes (Pairwise.below (starting B A nb route Λ p)) 0 (x, y) off (u, (q, s), T) =
      .pure (((none, (s.lines x).1), .nothing), u, (q, s), T) := by
  rw [goes_pass, law_pass_no h]; exact PMF.pure_map ..
theorem bind_up {γ δ : Type} {μ : PMF γ} {K : γ → PMF γ} {K' : δ → PMF δ} {f : γ → δ} (h : μ = μ.bind K)
    (e : ∀ o, K' (f o) = (K o).map f) : μ.map f = (μ.map f).bind K' := by
  rw [PMF.bind_map]
  exact (congrArg (PMF.map f) h).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun o => (e o).symm)))
variable (hG : G.Ok) (hS : ∀ q, Splits (A q) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hG hS hB
theorem lawful_stay : Lawful (Pairwise.below (starting B A nb route Λ p)) 0 (marks A nb route S Good view Has) := by
  have old (rt) := lawful_lines (nb := nb) (route := rt) (p := p) hG hS hB
  have good (z) (hz : (marks A nb route S Good view Has).Good z) : ∃ q s T, z = (q, (q, s), T) ∧
      Fit A nb (placed route s.born) S Good Has q s.lines ∧ Born s.born s.lines := ⟨_, _, _, Prod.ext hz.1.1 rfl, hz.1.2, hz.2⟩
  refine ⟨fun r hr => ?_, fun y ⟨⟨q, s⟩, T⟩ hz r hr => ?_,
    fun y t k π r z hz => (old fun _ => 0).stays' y t k π r ((z.1.1, z.1.2.lines), z.2) hz,
    fun ⟨x, y⟩ z hz => ?_, fun ⟨x, y⟩ v z a hz ha => ?_, fun y z hz => ?_, fun ⟨x, y⟩ v z a hz ha => ?_,
    fun y t k π π' o h => ?_, fun y t k π o => (old fun _ => 0).fits y t k π (o.1, bare o.2), fun ⟨x, y⟩ v z a hz ha => ?_⟩
  · have e : distM 0 (Pairwise.below (starting B A nb route Λ p)).init = .pure ((p, ()), (p, ⟨[], start Λ⟩), fun _ => none) := by
      simp only [Pairwise.below, Bridge.lawM_ofLaw]; exact PMF.pure_map ..
    rw [e] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    have h := (old (placed route [])).init ((p, ()), (p, start Λ), fun _ => none) (by
      simp only [Pairwise.below, Bridge.lawM_ofLaw]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨(((p, ()), p, start Λ), fun _ => none), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩)
    exact ⟨⟨h.1, fun _ => nofun⟩, h.2⟩
  · rcases law_cases (A := A) (nb := nb) (route := route) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
    · have e := e r (of_below hr)
      obtain ⟨_, _, _⟩ := r
      cases e; exact hz
    obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, of_below hr, rfl⟩)
    obtain ⟨e, le⟩ := grows_lines hB _ r' hr'
    rw [← e']
    exact hz.imp (fun h => e ▸ h.mono le) fun ⟨x, h⟩ => ⟨x, e ▸ (le x).lost h⟩
  any_goals obtain ⟨q, s, T, rfl, h, hb⟩ := good z hz
  · intro r hr
    replace hr : r ∈ (run (starting B A nb route Λ p) ((fun z : Book G It × View G It => (z.1.aim (A q) B z.2 y).map (spread x)) <$>
      Coin.call (Call.book x)) ((q, s), T)).support := hr
    rw [run_map, run_call, law_book hB, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    refine (Classical.em _).imp_right fun hl => ⟨still_up (still_same h) hz, rfl, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    have := aimed_lines (T := T) h (aimed (Λ := Λ.at x) hG (h.fine x).sound (fun l => hl (.inr ⟨x, (lost_on _ _ _).1 l⟩)) ((aim_on ..).trans hb))
    exact ⟨this.born, this.test⟩
  · intro o ho
    by_cases ad : Admits B A route Λ q s x y
    · rw [goes_yes ad] at ho
      replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain ⟨o, ho, rfl⟩ := ho
      refine ((old (placed route s.born)).go (x, y) v (q, (q, s.lines), T) a ⟨rfl, h⟩ ha o ho).imp_right fun h' => went_up h' ?_
      have hb' : Born (births B s.born y o.1.2) o.2.2.1.2 := by
        rw [goes_pass] at ho
        obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact hb.step hB r hr
      exact ⟨⟨h'.good.1, fit_births h'.good.2 hb'⟩, hb'⟩
    · rw [goes_no ad] at ho
      cases (PMF.mem_support_pure_iff _ _).1 ho
      exact .inr (went_up (went_nothing h a) hz)
  · intro hy r hr
    cases y <;> try cases hy
    obtain ⟨_, _, T'⟩ := r
    cases law_free hB _ _ (of_below hr)
    exact .inr (still_up (still_same h) hz)
  · by_cases ad : Admits B A route Λ q s x y
    · rw [goes_yes ad]
      refine bind_up ((old (placed route s.born)).fresh (x, y) v (q, (q, s.lines), T) a ⟨rfl, h⟩ ha) fun o => ?_
      have e : (marks A nb route S Good view Has).drew (q, (q, s), T) (lift B s y o).1.2 =
        (Lines.marks A nb (placed route s.born) S Good view Has).drew (q, (q, s.lines), T) o.1.2 := by
        show Ghost.drew _ _ o.1.2 = _
        cases o.1.2 <;> rfl
      rw [e]
      cases (Lines.marks A nb (placed route s.born) S Good view Has).drew (q, (q, s.lines), T) o.1.2
      exacts [(PMF.pure_map ..).symm, .symm ((PMF.map_comp ..).trans rfl)]
    · rw [goes_no ad, PMF.pure_bind]; rfl
  · exact congrArg (fun r => (r.1, r.2.1, (r.2.2.1.1, { o.2.2.1.2 with lines := r.2.2.1.2 }), r.2.2.2))
      ((old fun _ => 0).reads y t k π π' (o.1, bare o.2) h)
  · intro o ho hl k d hd π
    by_cases ad : Admits B A route Λ q s x y
    · rw [goes_yes ad] at ho
      replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain ⟨o, ho, rfl⟩ := ho
      have := (old (placed route s.born)).stores (x, y) v (q, (q, s.lines), T) a ⟨rfl, h⟩ ha o ho hl k d hd π
      exact ⟨this.1, fun π₀ h0 hπ => congrArg (fun r => (r.1, r.2.1, (r.2.2.1.1, next B s y o.1.2 r.2.2.1.2), r.2.2.2)) (this.2 π₀ h0 hπ)⟩
    · rw [goes_no ad] at ho
      cases (PMF.mem_support_pure_iff _ _).1 ho; cases hd
omit hG hS hB

theorem netted : Netted := fun G It Pad Share Long P Q α σ₀ n R _ _ _ _ _ _ B A nb route Λ S hG hA hB p => by
  choose Good view Has hB using hB
  refine ⟨marks A nb route S Good view Has, lawful_stay hG (fun q => (hA q).2) hB, fun a z hz => ?_⟩
  have hz : Cross B A z.1.1 (z.1.2.lines · |>.1) ∨ ∃ x, (z.1.2.lines x).1.Lost (A z.1.1) B := hz
  simp only [Game.fin, raise_map, lazy_map, hz, decide_true, Bool.or_true, map_true, indB, if_true]
  exact avg_const _ _
end MoulinUnaided.Whole.DigestLayer.Lines.Stay
