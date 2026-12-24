import MoulinUnaided.Proof.Whole.Committees.OnePathLift
import MoulinUnaided.Proof.Whole.Committees.OnePathTop
import MoulinUnaided.Proof.Whole.Flat.OnePathGate
import MoulinUnaided.Proof.Whole.Flat.OnePathLift
import MoulinUnaided.Proof.Whole.Flat.WitTop
open Common Common.ExpandA Common.Hop MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.Wit MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (atopHost atop_host)
open MoulinUnaided.Whole.Pairwise.OnHosts.Carry (Level Both go_both store_runs both_svc)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even (Equal Quiet carries_same reads_same free_same)
open MoulinUnaided.Whole.Committees.Wit (idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut under walk_right eval_walk comp_call comp_pure Fixed matrix Kinds turn_up listed_on listed_cut)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {α : Type} {s : Places} {k : Kit G} {last : α → State G → Moulin.Proof.Box.X Bool} {t : Pairwise.KemCode.Table}
  {Ω : Fixed (old s k last t)} {ρ : ℕ}
open _root_.Common (Tab lazyT Agrees)
open MoulinUnaided.Whole.Lines.Wit (oracle block)
open MoulinUnaided.Whole.Lines.Wit.Play (SigningAt stored_bare signs_bare)
open MoulinUnaided.Whole.Parts.Sizes.Path (Short of_lazy chosen chosen_h chosen_a stream few_of)
open MoulinUnaided.Box.More (Unfixed table49)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

variable (s k last t) in
abbrev Mark := Wit.Spot s (settled k t) last
variable (Ω ρ) in
def Sound (z : Mark s k last t) : Prop := Agrees z.2 (fun y => Ω (.inr y)) ∧ Fine ρ z.1
variable (Ω) in
def Near (z : Mark s k last t) (z' : Spot s k last) : Prop := Beside z.1 z'.1 ∧ Agrees z'.2 fun y => raised Ω (.inr y)
def Covers (z : Mark s k last t) (z' : Spot s k last) : Prop :=
  (∀ y o, z.2 (Wit.oracle y) = some o → drawn t z'.2 (Wit.oracle y) = some o) ∧ ∀ x c, z.2 (Wit.block x) = some c → drawn t z'.2 (Wit.block x) = some c
variable (Ω ρ) in
structure Ground : Prop where
  tabled : Tabled Ω
  ok : k.Ok
  few : #(G.on ρ) ≤ 255
  mem : ∀ y, Ω (.inr y) ∈ ((old s k last t).ν y).support
variable {z z₁ : Mark s k last t} {z' : Spot s k last}
theorem walk_of {x r} (m : Wit.Moves z x r z₁) (h : Sound Ω ρ z₁) : Walk Ω ((old s k last t).host x z.1) (r, z₁.1) ∧ Sound Ω ρ z :=
  have w := Path.of_raise ((of_lazy m).2.2 _ h.1)
  ⟨w, fun y v e => h.1 y v ((of_lazy m).1 y v e), fine_back w h.2⟩
theorem sound_back (p : Wit.Follows z z₁) (h : Sound Ω ρ z₁) : Sound Ω ρ z := by
  induction p with
  | refl => exact h
  | tail _ m ih => obtain ⟨_, _, m⟩ := m; exact ih (walk_of m h).2
theorem short_on (p : Wit.Follows z z₁) (h : Short z.2) : Short z₁.2 := by
  induction p with
  | refl => exact h
  | tail _ m ih => obtain ⟨_, _, m⟩ := m; exact (of_lazy m).2.1 ih
theorem shows_on {x y} (p : Wit.Shows z x y z₁) : Wit.Follows z z₁ := let ⟨_, _, _, m⟩ := p; .single ⟨_, _, m⟩
theorem adds_on {x x' v} (p : Wit.Adds z x x' v z₁) : Wit.Follows z z₁ :=
  let ⟨_, _, _, a, b, _⟩ := p; (shows_on a).trans (shows_on b)
variable (g : Ground Ω ρ)
include g
theorem moved {x r u} (w : Walk (raised Ω) ((game s k last).host x z'.1) (r, u))
    (a : Agrees z'.2 fun y => raised Ω (.inr y)) :
    ∃ T, Moves z' x r (u, T) ∧ Agrees T fun y => raised Ω (.inr y) :=
  (to_raise w).tabled (raised_mem g.mem) _ a
theorem follows_up (p : Wit.Follows z z₁) (h : Sound Ω ρ z₁) (n : Near Ω z z') : ∃ z₁', Follows z' z₁' ∧ Near Ω z₁ z₁' := by
  induction p with
  | refl => exact ⟨z', .refl, n⟩
  | tail _ m ih =>
    obtain ⟨_, _, m⟩ := m
    obtain ⟨w, h'⟩ := walk_of m h
    obtain ⟨y, q, n'⟩ := ih h'
    obtain ⟨u, b, rfl | ⟨x', r', w'⟩⟩ := any_step g.tabled g.ok g.few w h.2 n'.1
    · exact ⟨y, q, b, n'.2⟩
    · obtain ⟨T, m', a⟩ := moved g w' n'.2
      exact ⟨(u, T), q.tail ⟨_, _, m'⟩, b, a⟩
theorem shows_up {x y} (p : Wit.Shows z x y z₁) (h : Sound Ω ρ z₁) (n : Near Ω z z') :
    ∃ z₁', Shows z' (turn x) y z₁' ∧ Near Ω z₁ z₁' := by
  obtain ⟨e, b, a, m⟩ := p
  obtain ⟨w, h'⟩ := walk_of m h
  obtain ⟨r', u, w', e', b'⟩ := go_step g.tabled g.ok g.few w h'.2 n.1
  obtain ⟨T, m', a'⟩ := moved g w' n.2
  rcases r' with _ | ⟨⟨o, b₁, xs⟩, a₁⟩
  · cases e'
  cases e'
  exact ⟨(u, T), ⟨_, _, _, m'⟩, b', a'⟩
theorem adds_up {x x' v} (p : Wit.Adds z x x' v z₁) (h : Sound Ω ρ z₁) (n : Near Ω z z') :
    ∃ z₁', Adds z' (turn x) (turn x') v z₁' ∧ Near Ω z₁ z₁' := by
  obtain ⟨y, c, c', a, b, e⟩ := p
  obtain ⟨y', a', n'⟩ := shows_up g a (sound_back (shows_on b) h) n
  obtain ⟨z₁', b', n₁⟩ := shows_up g b h n'
  exact ⟨z₁', ⟨y', c, c', a', b', e⟩, n₁⟩
theorem opens_up {d b} (p : Wit.Opens d b ρ z) (h : Sound Ω ρ z) :
    Short z.2 ∧ ∃ z' : Spot s k last, Opens d b ρ z' ∧ Near Ω z z' := by
  obtain ⟨i, z₀, m₀, rfl, m⟩ := p
  obtain ⟨w, h₀⟩ := walk_of m h
  obtain ⟨i', u₀, w₀, b₀⟩ := first_step g.tabled g.ok (Path.of_raise ((of_lazy m₀).2.2 _ h₀.1))
  obtain ⟨T₀, m₀', a₀⟩ := (to_raise w₀).tabled (raised_mem g.mem) (fun _ => none) nofun
  obtain ⟨u, w', b'⟩ := take_step g.tabled g.ok w b₀
  obtain ⟨T, m', a⟩ := moved (z' := (u₀, T₀)) g w' a₀
  refine ⟨(of_lazy m).2.1 ((of_lazy m₀).2.1 ⟨[], nofun⟩), (u, T), ⟨i', (u₀, T₀), m₀', ?_, m'⟩, b', a⟩
  obtain ⟨_, e, -⟩ := b₀.2
  exact congrArg (·.1) e
omit g
def Calls (u : (game s k last).σ) (c : (game s k last).Z) : Prop :=
  ∃ x, ∃ f : (game s k last).V c → _, raise ((game s k last).host x u) = .ask c fun v => .ret (f v, u)
def cells : (old s k last t).Z → List (game s k last).Z
  | .inr (.inl (.inl (.h y))) => [cell (.inl y)]
  | .inr (.inl (.inl (.a rho))) => (univ : Finset (Fin 6 × Fin 5)).toList.map fun p => cell (.inr (rho, p))
  | .inr (.inl (.inl (.tie a b))) => [.inr (.inl (.inr (.inl (.tie a b))))]
  | .inr (.inl (.inr (.inr x))) => [.inr (.inl (.inr (.inr (.inr x))))]
  | _ => []
theorem calls {z : (old s k last t).σ} {u} (b : Beside z u) (y) : ∀ c ∈ cells (t := t) y, Calls u c := by
  obtain ⟨h1, -, h3, h4, -, h6, -⟩ := host G s k α last u
  rcases y with e | ((y | rho | ⟨a, b⟩) | p | x) | y <;> intro c hc
  · cases hc
  · cases List.mem_singleton.1 hc; exact ⟨_, _, congrArg raise (h3 y)⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc; exact ⟨_, _, congrArg raise (h1 (rho, p))⟩
  · cases List.mem_singleton.1 hc; exact ⟨_, _, congrArg raise (h4 a b)⟩
  · cases hc
  · cases List.mem_singleton.1 hc
    obtain ⟨y', e, l⟩ := b.2
    have v : values u.2.2.2.2.1 x = none := by rw [e]; exact congrFun (l.2.2.2 0).2.2 x
    have := h6 x
    rw [v] at this
    exact ⟨_, _, congrArg raise this⟩
  · cases hc
include g
theorem call_all (l : List (game s k last).Z) (h : ∀ c ∈ l, Calls z'.1 c) (a : Agrees z'.2 fun y => raised Ω (.inr y)) :
    ∃ T, Follows z' (z'.1, T) ∧ (Agrees T fun y => raised Ω (.inr y)) ∧ ∀ c ∈ l, T c = some (raised Ω (.inr c)) := by
  induction l with
  | nil => exact ⟨z'.2, .refl, a, nofun⟩
  | cons c l ih =>
    obtain ⟨T, p, a', q⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨x, f, e⟩ := h c List.mem_cons_self
    obtain ⟨T', m, a₁, q'⟩ := Engine.Witness.Walk.asked (raised_mem g.mem) c (fun v => (f v, z'.1)) T a'
    refine ⟨T', p.tail ⟨x, _, (congrArg (fun p => _ ∈ (lazyT _ p T).support) e).mpr m⟩, a₁, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    exacts [q', (of_lazy m).1 _ _ (q d hd)]
theorem fill (f : Short z.2) (h : Sound Ω ρ z) (n : Near Ω z z') : ∃ z₁', Follows z' z₁' ∧ Near Ω z z₁' ∧ Covers z z₁' := by
  obtain ⟨l, hl⟩ := f
  obtain ⟨T, p, a, q⟩ := call_all g (l.flatMap cells) (fun c hc => let ⟨y, _, e⟩ := List.mem_flatMap.1 hc; calls n.1 y c e) n.2
  have q' {y v} (e : z.2 y = some v) (c) (hc : c ∈ cells y) := q c (List.mem_flatMap.2 ⟨y, hl y v e, hc⟩)
  refine ⟨(z'.1, T), p, ⟨n.1, a⟩, fun y o e => ?_, fun x c e => (q' e _ (List.mem_singleton_self _)).trans (congrArg some (h.1 _ _ e))⟩
  rcases y with y | rho | ⟨a, b⟩
  · exact (q' e _ (List.mem_singleton_self _)).trans (congrArg some (h.1 _ _ e))
  · have all (r c) : T (cell (.inr (rho, r, c))) = some (t.2 (rho, r, c)) := q' e _ (List.mem_map.2 ⟨(r, c), by simp, rfl⟩)
    refine (dif_pos fun r c => (congrArg Option.isSome (all r c)).trans rfl).trans (congrArg some (Eq.trans ?_ ((g.tabled.a rho).symm.trans (h.1 _ _ e))))
    funext r c
    simp only [all, matrix]
    rfl
  · exact (q' e _ (List.mem_singleton_self _)).trans (congrArg some (h.1 _ _ e))
theorem follows_fill (p : Wit.Follows z z₁) (f : Short z.2) (h : Sound Ω ρ z₁) (n : Near Ω z z') :
    ∃ z₁', Follows z' z₁' ∧ Near Ω z₁ z₁' ∧ Covers z₁ z₁' := by
  obtain ⟨y, q, n'⟩ := follows_up g p h n
  obtain ⟨y', q', r⟩ := fill g (short_on p f) h n'
  exact ⟨y', q.trans q', r⟩
omit g in
theorem Near.clean (n : Near Ω z z') (c : Wit.Clean z.1) : Unflagged z'.1 := n.1.clean c
theorem made_up {d b key x} (m : Wit.Made d b ρ z key x) (h : Sound Ω ρ z) :
    Short z.2 ∧ ∃ z' : Spot s k last, Made t d b ρ z' key x ∧ Near Ω z z' := by
  obtain ⟨⟨z₀, o, p⟩, ⟨c, s1, s2, s3, s4, A, hA, s5⟩, st, e⟩ := m
  obtain ⟨f, y₀, o', n₀⟩ := opens_up g o (sound_back p h)
  obtain ⟨y, p', n, cv⟩ := follows_fill g p f h n₀
  refine ⟨short_on p f, y, ⟨⟨y₀, o', p'⟩, n.clean c, ?_, ?_, e⟩, n⟩
  · rw [view, n.1.plainly]; exact ⟨c, s1, s2, s3, s4, A, cv.1 _ _ hA, s5⟩
  · rw [view, n.1.plainly]; exact st
theorem signing_up {dr b key x n i j msg} (md : Wit.Made dr b ρ z key x)
    (h : SigningAt (Sound Ω ρ) ρ n i j msg z key x) :
    ∃ z' : Spot s k last, Made t dr b ρ z' key x ∧ Signing t ρ n i j msg z' key x := by
  obtain ⟨no, a1, z₂, f, z₃, d, dw, ts, a2, a3, a4, a5, z₄, tie, b1, b2, b3, b4, b5, z₅, z₆, z₇, z₈, W, gv, sm, vv,
    c1, c2, c3, c4, z₉, d1, s₉, d2, d3, d4⟩ := h
  have s₈ := sound_back d1 s₉
  have s₇ := sound_back (adds_on c4) s₈
  have s₆ := sound_back (adds_on c3) s₇
  have s₅ := sound_back (adds_on c2) s₆
  have s₄ := sound_back (adds_on c1) s₅
  have s₃ := sound_back b1 s₄
  have s₂ := sound_back (shows_on a4) s₃
  obtain ⟨f₁, y₁, md', n₁⟩ := made_up g md (sound_back a3 s₂)
  have f₃ := short_on (a3.trans (shows_on a4)) f₁
  have f₈ := short_on (b1.trans ((adds_on c1).trans ((adds_on c2).trans ((adds_on c3).trans (adds_on c4))))) f₃
  obtain ⟨y₂, p₂, n₂⟩ := follows_up g a3 s₂ n₁
  obtain ⟨y₃, p₃, n₃⟩ := shows_up g a4 s₃ n₂
  obtain ⟨y₄, p₄, n₄, v₄⟩ := follows_fill g b1 f₃ s₄ n₃
  obtain ⟨y₅, p₅, n₅⟩ := adds_up g c1 s₅ n₄
  obtain ⟨y₆, p₆, n₆⟩ := adds_up g c2 s₆ n₅
  obtain ⟨y₇, p₇, n₇⟩ := adds_up g c3 s₇ n₆
  obtain ⟨y₈, p₈, n₈⟩ := adds_up g c4 s₈ n₇
  obtain ⟨y₉, p₉, n₉, v₉⟩ := follows_fill g d1 f₈ s₉ n₈
  have e₄ : within t y₄ = Wit.inner z₄.1 := congrArg (Wit.inner) n₄.1.plainly
  have e₉ : within t y₉ = Wit.inner z₉.1 := congrArg (Wit.inner) n₉.1.plainly
  rw [← e₄] at b3 b4 b5
  rw [← e₉] at d3
  have took : Wit.Took (view t y₄) ⟨.batch {i, j} ρ no 4⟩ x := by
    obtain ⟨c₀, b₀, t1, t2, t3⟩ := b2
    rw [view, n₄.1.plainly]
    exact ⟨c₀, b₀, v₄.2 _ _ t1, v₄.2 _ _ t2, t3⟩
  exact ⟨y₁, md', no, a1, y₂, f, y₃, d, dw, ts, a2, p₂, p₃, a5, y₄, tie, p₄, took, b3, b4, b5, y₅, y₆, y₇, y₈, W, gv, sm, vv,
    p₅, p₆, p₇, p₈, y₉, p₉, n₉.clean d2, d3, fun O hO => d4 O fun y o e => hO y o (v₉.1 y o e)⟩
omit g

def ending [Unfixed] (T : Tab (old s k last t).V) : Fixed (old s k last t)
  | .inl e => e.elim | .inr (.inr (.inl (.inl y))) => table49 y | .inr y => (T y).getD ((old s k last t).ν y).support_nonempty.some
theorem ground [Unfixed] {z : Mark s k last chosen} (ok : k.Ok) (few : #(G.on ρ) ≤ 255) (b : Wit.Play.Bare ρ z) :
    Ground (ending z.2) ρ ∧ Sound (ending z.2) ρ z := by
  refine ⟨⟨⟨fun _ => rfl, fun rho => ?_⟩, ok, few, fun y => ?_⟩, fun y v e => ?_, b.2.1, b.2.2⟩
  · funext r c
    rw [matrix, chosen, rej_fill, ExpandA.intt_ntt]
    rfl
  · rcases y with e | (y | p | x) | y
    exacts [e.elim, Wit.table_mem table49 y, PMF.mem_support_uniformOfFintype (α := Val (eng G)) _,
      PMF.mem_support_uniformOfFintype (α := CrsLayer.Block) _, PMF.mem_support_uniformOfFintype (α := y.Reply) _]
  · rcases y with y | (y | y) | y
    · exact y.elim
    · exact (b.1 y v e).symm
    all_goals exact (congrArg (fun o => Option.getD o _) e).trans (Option.getD_some ..)
theorem stored : Stored := ⟨stream, fun H => letI : Unfixed := ⟨H⟩; ⟨chosen, ⟨chosen_h, chosen_a⟩, fun G α l k last w v b r ok h h0 => by
  obtain ⟨z, key, x, md, br⟩ := stored_bare G α l (settled k chosen) last w v b r h h0
  obtain ⟨g, so⟩ := ground ok (few_of h) br
  obtain ⟨-, z', md', -⟩ := made_up g md so
  exact ⟨z', key, x, md'⟩⟩⟩
theorem signs : Signs := ⟨stream, fun H => letI : Unfixed := ⟨H⟩; ⟨chosen, ⟨chosen_h, chosen_a⟩, fun G α l k last w v b r ok h h0 pr i hi j hj lt msg => by
  obtain ⟨z₁, key, x, md, no, a1, z₂, f, z₃, d, dw, ts, a2, a3, a4, a5, z₄, tie, b1, b2, b3, b4, b5, z₅, z₆, z₇, z₈, W, gv, sm, vv,
    c1, c2, c3, c4, z₉, d1, br, d2⟩ := signs_bare G α l (settled k chosen) last w v b r h h0 pr i hi j hj lt msg
  obtain ⟨g, s₉⟩ := ground ok (few_of h) br
  obtain ⟨z', q⟩ := signing_up g md ⟨no, a1, z₂, f, z₃, d, dw, ts, a2, a3, a4, a5, z₄, tie, b1, b2, b3, b4, b5, z₅, z₆, z₇, z₈, W, gv,
    sm, vv, c1, c2, c3, c4, z₉, d1, s₉, d2⟩
  exact ⟨z', key, x, q⟩⟩⟩
theorem likely : Likely := fun _ _ s k last _ _ _ _ _ _ _ ⟨_, z₀, a, _, b⟩ h e =>
  Game.likely (game s k last) (z := z₀) a (.head ⟨_, _, b⟩ h) e
end MoulinUnaided.Whole.Real.Path
