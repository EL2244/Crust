import MoulinUnaided.Proof.Whole.Committees.ToldBase
import MoulinUnaided.Proof.Whole.Committees.ToldNetSide
open Common.Coin Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares lost_on)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P} {keep : Bool}
open MoulinUnaided.Whole.DigestLayer.Handed.Side (start Fit lawful_lines grows_lines still_same aimed_lines went_nothing aim_on cross_mono)

abbrev bare (z : P × (P × All G It Λ) × Tab Λ.V) : P × (P × Side.St G It Λ) × Tab Λ.V := (z.1, (z.2.1.1, z.2.1.2.lines), z.2.2)
variable (A Y nb route S Good view Has) in
def marks : Ghost (Sight.tabled (τ := Tab Λ.V) (sight B A Y Λ S)) :=
  let g := Side.marks A Y nb (fun _ => 0) S Good view Has
  { Good := fun z => (z.1 = z.2.1.1 ∧ Fit A nb (placed route z.2.1.2.born) S Good Has z.2.1.1 z.2.1.2.lines) ∧
      Born z.2.1.2.born z.2.1.2.lines
    lost := fun z => g.lost ((z.1.1, z.1.2.lines), z.2)
    Aims := fun z y a => ∀ c ∈ y.2, y.1 ∉ z.2.1.2.ended → g.Aims (bare z) (y.1, c) a
    born := fun z => g.born (bare z), rid := fun z => g.rid (bare z), root := fun z => g.root (bare z)
    met := fun z => g.met (bare z), passed := fun z => g.passed (bare z)
    stored := fun z => g.stored (bare z) }
variable {rt : ℕ → Fin (n + 1)} {s : All G It Λ} {T : Tab Λ.V} {x : Fin (n + 1)}
theorem went_up {z z' a d} (h : (Side.marks A Y nb rt S Good view Has).Went (bare z) a d (bare z'))
    (hz : (marks A Y nb route S Good view Has).Good z') : (marks A Y nb route S Good view Has).Went z a d z' :=
  ⟨⟨hz, h.root, h.logged, h.sealed⟩, h.started, h.born, h.first, h.rid, h.met, h.echo, h.gated, h.passed, h.wave, h.stored⟩
theorem still_up {z z'} (h : (Side.marks A Y nb rt S Good view Has).Still (bare z) (bare z'))
    (hz : (marks A Y nb route S Good view Has).Good z') : (marks A Y nb route S Good view Has).Still z z' :=
  ⟨⟨hz, h.root, h.logged, h.sealed⟩, h.born, h.rid, h.met, h.passed, h.stored⟩
theorem fit_births {t : Side.St G It Λ} {l y} {d : Done (chained G It Pad Share Long)} (h : Fit A nb (placed route l) S Good Has q t)
    (hb : Born (births B l y d) t) : Fit A nb (placed route (births B l y d)) S Good Has q t :=
  ⟨h.fine, h.rooted, fun x z hz ρ e => (placed_births (hb x z hz ρ e)).trans (h.routed x z hz ρ e), h.apart⟩
variable (B) in
def lift (s : All G It Λ) (y : Seeded.Turn G It B.Other)
    (o : ((Option B.Out × Seeded.Book G It) × Done (chained G It Pad Share Long)) × P × (P × Side.St G It Λ) × Tab Λ.V) :
    ((Option B.Out × Seeded.Book G It) × Done (chained G It Pad Share Long)) × P × (P × All G It Λ) × Tab Λ.V :=
  (o.1, o.2.1, (o.2.2.1.1, next B s y o.1.2 o.2.2.1.2), o.2.2.2)
theorem goes_pass {Γ : Game (P × Unit) (Call.Reply B Λ) α} (u : P) (y off z) : (net B A Y Λ).goes (Pairwise.below Γ) 0 (x, some y) off (u, z) =
    (Γ.law (.pass x y off) z).map fun r => (r.1, u, r.2) := by
  show PMF.map _ (run Γ ((·, u) <$> call (Call.pass x y off)) z) = _
  rw [run_map, run_call]; exact PMF.map_comp ..
theorem goes_yes {y} (h : Admits B A route Λ q s x y) (u : P) (off) :
    (net B A Y Λ).goes (Pairwise.below (starting B A Y nb route Λ keep p)) 0 (x, some y) off (u, (q, s), T) =
      ((Side.net (n := n) B A Y).goes (Pairwise.below (Side.starting B A Y nb (placed route s.born) Λ p)) 0 (x, y) off
        (u, (q, s.lines), T)).map (lift B s y) := by
  rw [goes_pass, law_pass_yes h]
  show _ = PMF.map _ (PMF.map _ (run _ ((·, u) <$> call (Side.Call.pass x y off)) _))
  rw [run_map, run_call, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem goes_cases (y : Option (Seeded.Turn G It B.Other)) : (∃ c, y = some c ∧ Admits B A route Λ q s x c) ∨ ∀ u off, ∃ r e,
    (net B A Y Λ).goes (Pairwise.below (starting B A Y nb route Λ keep p)) 0 (x, y) off (u, (q, s), T) =
      .pure ((r, .nothing), u, (q, { s with ended := e }), T) := by
  rcases y with _ | y
  · refine .inr fun u off => ⟨(s.lines x).2, insert x s.ended, ?_⟩
    show PMF.map _ (run (starting B A Y nb route Λ keep p) ((fun s => ((s, Done.nothing), u)) <$> call (Call.drop x)) ((q, s), T)) = _
    rw [run_map, run_call, law_drop, PMF.pure_map]; exact PMF.pure_map ..
  by_cases h : Admits B A route Λ q s x y
  · exact .inl ⟨y, rfl, h⟩
  · exact .inr fun u off => ⟨(none, (s.lines x).1), s.ended, by rw [goes_pass, law_pass_no h]; exact PMF.pure_map ..⟩
theorem bind_up {γ δ : Type} {μ : PMF γ} {K : γ → PMF γ} {K' : δ → PMF δ} {f : γ → δ} (h : μ = μ.bind K)
    (e : ∀ o, K' (f o) = (K o).map f) : μ.map f = (μ.map f).bind K' := by
  rw [PMF.bind_map]
  exact (congrArg (PMF.map f) h).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun o => (e o).symm)))
theorem aim_empty {C : Codes G It Pad Share Long} {b : Seeded.Book G It} {y a} (h : a ∈ aim C B Y b ⟨[], fun _ _ => [], []⟩ y) : a.step = .start := by
  have sees (c) : b.1.sees ⟨[], fun _ _ => [], []⟩ c = none := by simp [Book.sees]
  have through (r j) : b.1.through ⟨[], fun _ _ => [], []⟩ r j = none := by simp [Book.through, sees]
  cases y <;> simp [aim, Turn.bare, Book.aim, sees, through] at h
  rw [← h]
variable (hG : G.Ok) (hS : ∀ q, Splits (A q) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hG hS hB
theorem lawful_ends : Lawful (Pairwise.below (starting B A Y nb route Λ keep p)) 0 (marks A Y nb route S Good view Has) := by
  have old (rt) := lawful_lines (Y := Y) (nb := nb) (route := rt) (p := p) hG hS hB
  have good (z) (hz : (marks A Y nb route S Good view Has).Good z) : ∃ q s T, z = (q, (q, s), T) ∧
      Fit A nb (placed route s.born) S Good Has q s.lines ∧ Born s.born s.lines := ⟨_, _, _, Prod.ext hz.1.1 rfl, hz.1.2, hz.2⟩
  refine ⟨fun r hr => ?_, fun y ⟨⟨q, s⟩, T⟩ hz r hr => ?_, fun ⟨x, y⟩ t k π r z hz => ?_,
    fun ⟨x, y⟩ z hz => ?_, fun ⟨x, y⟩ v z a hz ha => ?_, fun y z hz => ?_, fun ⟨x, y⟩ v z a hz ha => ?_,
    fun ⟨x, y⟩ t k π π' o h => ?_, fun ⟨x, y⟩ t k π o => ?_, fun ⟨x, y⟩ v z a hz ha => ?_⟩
  · have e : distM 0 (Pairwise.below (starting B A Y nb route Λ keep p)).init = .pure ((p, ()), (p, ⟨[], ∅, start Λ⟩), fun _ => none) := by
      simp only [Pairwise.below, Bridge.lawM_ofLaw]; exact PMF.pure_map ..
    rw [e] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    have h := (old (placed route [])).init ((p, ()), (p, start Λ), fun _ => none) (by
      simp only [Pairwise.below, Bridge.lawM_ofLaw]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨(((p, ()), p, start Λ), fun _ => none), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩)
    exact ⟨⟨h.1, fun _ => nofun⟩, h.2⟩
  · rcases law_cases (A := A) (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
    · obtain ⟨_, -, e⟩ := e r (of_below hr)
      obtain ⟨_, _, _⟩ := r
      cases e; exact hz
    obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, of_below hr, rfl⟩)
    obtain ⟨e, le⟩ := grows_lines hB _ r' hr'
    rw [← e']
    exact hz.imp (fun h => e ▸ cross_mono le h) fun ⟨x, h⟩ => ⟨x, e ▸ (le x).lost h⟩
  · rcases y with _ | y
    exacts [hz, (old fun _ => 0).stays' (x, y) t k π r ((z.1.1, z.1.2.lines), z.2) hz]
  any_goals obtain ⟨q, s, T, rfl, h, hb⟩ := good z hz
  · intro r hr
    rcases y with _ | y
    · replace hr : r ∈ (run (starting B A Y nb route Λ keep p) (pure none) ((q, s), T)).support := hr
      rw [run_pure] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      exact .inr ⟨still_up (still_same h) hz, nofun, nofun⟩
    replace hr : r ∈ (run (starting B A Y nb route Λ keep p) ((fun z : Seeded.Book G It × View G It => (aim (A q) B Y z.1 z.2 y).map (Side.spread x)) <$>
      call (Call.book x)) ((q, s), T)).support := hr
    rw [run_map, run_call, law_book hB, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    refine (Classical.em _).imp_right fun hl => ⟨still_up (still_same h) hz, fun c hc hx => ?_, fun a ha => ?_⟩
    · cases hc; rw [if_neg hx]; rfl
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    dsimp only at hb
    split_ifs at hb
    · have e : (Side.spread x b).step = .start := aim_empty (a := b) hb
      exact ⟨fun h => (h e).elim, fun _ _ _ h => by rw [e] at h; cases h⟩
    · have := aimed_lines (T := T) h (Seeded.aimed (Λ := Λ.at x) hG (h.fine x).sound (fun l => hl (.inr ⟨x, (lost_on _ _ _).1 l⟩)) ((aim_on ..).trans hb))
      exact ⟨this.born, this.test⟩
  · intro o ho
    rcases goes_cases (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) (q := q) (s := s) (x := x) (T := T) y with ⟨c, rfl, ad⟩ | e
    · rw [goes_yes ad] at ho
      replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain ⟨o, ho, rfl⟩ := ho
      refine ((old (placed route s.born)).go (x, c) v (q, (q, s.lines), T) a ⟨rfl, h⟩ (ha c rfl ad.1) o ho).imp_right fun h' => went_up h' ?_
      have hb' : Born (births B s.born c o.1.2) o.2.2.1.2 := by
        have e : (Side.net (n := n) B A Y).goes (Pairwise.below (Side.starting B A Y nb (placed route s.born) Λ p)) 0 (x, c) v
          (q, (q, s.lines), T) = PMF.map _ (run _ ((·, q) <$> call (Side.Call.pass x c v)) _) := rfl
        rw [e, run_map, run_call, PMF.map_comp] at ho
        obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact hb.step hB r hr
      exact ⟨⟨h'.good.1, fit_births h'.good.2 hb'⟩, hb'⟩
    · obtain ⟨r, e', e⟩ := e q v
      rw [e] at ho
      cases (PMF.mem_support_pure_iff _ _).1 ho
      exact .inr (went_up (went_nothing h a) hz)
  · intro hy r hr
    cases y <;> try cases hy
    obtain ⟨_, _, T'⟩ := r
    cases law_free hB _ _ (of_below hr)
    exact .inr (still_up (still_same h) hz)
  · rcases goes_cases (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) (q := q) (s := s) (x := x) (T := T) y with ⟨c, rfl, ad⟩ | e
    · rw [goes_yes ad]
      refine bind_up ((old (placed route s.born)).fresh (x, c) v (q, (q, s.lines), T) a ⟨rfl, h⟩ (ha c rfl ad.1)) fun o => ?_
      have e : (marks A Y nb route S Good view Has).drew (q, (q, s), T) (lift B s c o).1.2 =
        (Side.marks A Y nb (placed route s.born) S Good view Has).drew (q, (q, s.lines), T) o.1.2 := by
        show Ghost.drew _ _ o.1.2 = _
        cases o.1.2 <;> rfl
      rw [e]
      cases (Side.marks A Y nb (placed route s.born) S Good view Has).drew (q, (q, s.lines), T) o.1.2
      exacts [(PMF.pure_map ..).symm, .symm ((PMF.map_comp ..).trans rfl)]
    · obtain ⟨r, e', e⟩ := e q v
      rw [e, PMF.pure_bind]; rfl
  · rcases y with _ | y; · rfl
    exact congrArg (fun r => (r.1, r.2.1, (r.2.2.1.1, { o.2.2.1.2 with lines := r.2.2.1.2 }), r.2.2.2))
      ((old fun _ => 0).reads (x, y) t k π π' (o.1, bare o.2) h)
  · rcases y with _ | y
    exacts [⟨rfl, rfl, rfl⟩, (old fun _ => 0).fits (x, y) t k π (o.1, bare o.2)]
  · intro o ho hl k d hd π
    rcases goes_cases (Y := Y) (nb := nb) (route := route) (keep := keep) (p := p) (q := q) (s := s) (x := x) (T := T) y with ⟨c, rfl, ad⟩ | e
    · rw [goes_yes ad] at ho
      replace ho := (PMF.mem_support_map_iff _ _ _).1 ho
      obtain ⟨o, ho, rfl⟩ := ho
      have := (old (placed route s.born)).stores (x, c) v (q, (q, s.lines), T) a ⟨rfl, h⟩ (ha c rfl ad.1) o ho hl k d hd π
      exact ⟨this.1, fun π₀ h0 hπ => congrArg (fun r => (r.1, r.2.1, (r.2.2.1.1, next B s c o.1.2 r.2.2.1.2), r.2.2.2)) (this.2 π₀ h0 hπ)⟩
    · obtain ⟨r, e', e⟩ := e q v
      rw [e] at ho
      cases (PMF.mem_support_pure_iff _ _).1 ho; cases hd

end MoulinUnaided.Whole.DigestLayer.Handed
