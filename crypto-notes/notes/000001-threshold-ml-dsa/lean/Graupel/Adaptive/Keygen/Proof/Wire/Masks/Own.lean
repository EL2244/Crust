import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Gather
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.OwnSend
/-! # The layer hides the secrets of h: an order to h below round 31 keeps the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View Draw Reply follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Whole.Mirror (bind_same)
open Graupel.Keygen.Links (Tools Seat Order Part Steps Message among prim)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Keygen.Links.Trim (Near Calm leaves_all)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P : Stand} {k : Desk Λ} {z : Solo} {g g' : Config (scheme F T N)} {l l' : List Entry} {t : Answers × Notes Λ} {n : Notes Λ}
  {x y : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ} {o : Order Λ}
  {u v : Point} {early : Option (Option Keygen.Whole.Message)} {b₁ : Lone T N F}
abbrev nil : Draw := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- An order that h ignores. -/
theorem idle_pair (tied : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') t.2) (points : Points N h P k z x L)
    (hu : u = x h ∨ L h = none) : Coupled (Alike T N h F P) 1 0
      (lawWith tables (midTail T N h F e k g l h (settle N h k h o ((none, none, k.seats h), k.vault))) t)
      (lawWith tables ((simTail T N h F e (veiled h k x y L) h o none v (settle N h (veiled h k x y L) h o
        ((none, none, bare (k.seats h) nil u), regive y k.vault))).serve (lifted T N h F c) (m, K, z, g', l')) t) := by
  rw [settle_none, settle_none, update_eq_self]
  refine Coupled.pure ⟨rfl, rfl, { tied with cover := ⟨update x h u, y, L, ?_, { points with got := fun j a q => ?_, other := fun j a q => ?_ }⟩ }⟩
  · have a : bare (k.seats h) nil u = veil h h (k.seats h) u := (if_pos rfl).symm
    rw [a, veiled_update, update_eq_self]
    simp only [noted, veiled, veil_round, show ¬ ((k.seats h).round = 28 ∧ (k.seats h).round = 29) by omega, if_false]
  · by_cases p : j = h
    · subst p; rw [update_self, hu.resolve_right (by simp [q])]; exact points.got j a q
    · rw [update_of_ne p]; exact points.got j a q
  · rw [update_of_ne a]; exact points.other j a q
/-- A test that h fails in both games. -/
theorem fail_pair (tied : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') t.2) (points : Points N h P k z x L)
    (r : 22 ≤ (k.seats h).round ∧ (k.seats h).round ≤ 31) (names : Same k.vault w .names) (given : Same k.vault w .given)
    (pad : Same k.vault w .pad) (hu : u = x h ∨ L h = none) : Coupled (Alike T N h F P) 1 0
      (lawWith tables (midTail T N h F e k g l h (settle N h k h o ((none, none, { k.seats h with round := 0 }), w))) t)
      (lawWith tables ((simTail T N h F e (veiled h k x y L) h o none v (settle N h (veiled h k x y L) h o
        ((none, none, { bare (k.seats h) nil u with round := 0 }), regive y w))).serve (lifted T N h F c) (m, K, z, g', l')) t) := by
  rw [settle_none, settle_none]
  refine Coupled.pure ⟨rfl, rfl, ?_⟩
  have a : bare (k.seats h) nil u = veil h h (k.seats h) u := (if_pos rfl).symm
  rw [a]
  erw [noted_stop w u]
  exact tied_stop tied points r names given pad (hu.imp_right fun a => ⟨rfl, a⟩) _ (.inl rfl)
/-- The tests pass in both games. -/
theorem pass_pair (fit : Plays.Fit T N h) (keep : P.keep) (tied : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') t.2)
    (points : Points N h P k z x L) {p s τ} {y₁ y₂ : Point} {v' : View}
    (ready : Poised T N h P k z t x (.reply p s τ) (Seat.after { k.seats h with points := y₁ } (p.cut N) s v') w y₂ v)
    (before : early = none ∧ b₁ = (m, K, z, g', l') ∨ (k.seats h).round = 25 ∧ ∃ ω s' τ', (.reply p s τ : Order Λ) = .reply (.coin ω) s' τ' ∧
      let Z := sends T N h k.fallen z (.reply p s τ : Order Λ) 25 v' 0 0; early = some (some Z.1) ∧ b₁ = (m, K, Z.2, g', l'))
    (pass : Seat.Passes T N loads { k.seats h with points := y₁ } v' (k.seats h).round)
    (pass' : Seat.Passes T N loads (bare (k.seats h) nil y₂) v' (k.seats h).round) : Coupled (Alike T N h F P) 1 0
      (lawWith tables ((Keygen.Links.Counts.finish T N loads (k.seats h) y₁ (p.cut N) s v').serve (guarded N h call k.fallen e P) w >>= fun r =>
        midTail T N h F e k g l h (settle N h k h (.reply p s τ) r)) t)
      (lawWith tables ((Keygen.Links.Counts.finish T N loads (bare (k.seats h) nil u) y₂ (p.cut N) s v').serve (guarded N h call k.fallen e (zeros v)) (regive y w) >>=
        fun r => (simTail T N h F e (veiled h k x y L) h (.reply p s τ) early v (settle N h (veiled h k x y L) h (.reply p s τ) r)).serve
          (lifted T N h F c) b₁) t) := by
  have r := ready.range
  unfold Keygen.Links.Counts.finish
  dsimp only
  rw [if_neg (not_not.2 pass), if_neg (not_not.2 pass'), if_neg (show ¬ (k.seats h).round = 31 by omega),
    if_neg (show ¬ (k.seats h).round = 31 by omega), serve_map, serve_map, bind_map_left, bind_map_left]
  by_cases q : (k.seats h).round = 23
  · have := deal_pair (e := e) (c := c) (f := nil) (y₁ := y) fit keep tied points ready before q
    rwa [show 24 = (k.seats h).round + 1 by omega] at this
  · exact send_pair (f := nil) fit keep tied points ready before q
/-- The points that come to h. -/
theorem gather_own {a : Seat Λ} (me : a.me = h) : ∃ q : Steps Λ (Party → Point), Calm (Neutral h) q ∧
    (∀ f, Calm (¬ Moves h f ·) q) ∧ ∀ u, (bare a nil u).gather T N = (fun y => u + ∑ j, y j) <$> q ∧ a.gather T N = (fun y => a.points + ∑ j, y j) <$> q := by
  subst me
  refine ⟨among (fun j => j.val < T ∧ j ≠ a.me) fun j => if a.me ∈ follows T N j then prim (.point a.me j false a.dealt)
    else prim (.decrypt a.me j a.dealt (a.sealed j)), Near.each fun j => Near.ite (fun s => ?_) fun _ => trivial,
    fun f => Near.each fun _ => calm_ite (calm_ite (Near.call ?_) (Near.call ?_)) trivial, fun _ => ⟨rfl, rfl⟩⟩
  · exact calm_ite ⟨.inr ⟨s.2, nofun⟩, fun _ => trivial⟩ ⟨s.2, fun _ => trivial⟩
  · cases f <;> simp [Moves]
  · cases f <;> exact id
theorem hear_vows (a : Seat Λ) (τ) (p : Part) : Leaves (fun ok : Prop => ok → ∀ y, p = .vows y → y a.me = a.vow) (a.hear N τ p) := by
  by_cases q : ∃ y, p = .vows y
  · obtain ⟨y, rfl⟩ := q
    exact leaves_map (leaves_all _) fun _ _ ok _ q => by cases q; exact ok.1
  · exact leaves_mono (leaves_all _) fun _ _ _ y a => absurd ⟨y, a⟩ q
/-- The tests of h other than that on its widths are the same in both games, and they give those of the game with one party. -/
theorem passes_bare {a : Seat Λ} {y₁ y₂ : Point} {v' : View} (ne : a.round ≠ 25) (list : a.round = 29 → a.view.list y₁ = a.view.list y₂) :
    (Seat.Passes T N loads { a with points := y₁ } v' a.round ↔ Seat.Passes T N loads (bare a nil y₂) v' a.round) ∧
      (Seat.Passes T N loads { a with points := y₁ } v' a.round → z.Passes T v' a.round) := by
  generalize a.round = ι at *
  constructor
  · unfold Seat.Passes
    split
    exacts [.rfl, .rfl, absurd rfl ne, .rfl, .rfl, and_congr_left' (by dsimp only; rw [list rfl]), .rfl]
  · unfold Solo.Passes
    split
    exacts [id, absurd rfl ne, id, id, fun _ => trivial]

section
variable (fit : Plays.Fit T N h) (keep : P.keep) (tied : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') t.2)
  (points : Points N h P k z x L) (last : (k.seats h).round ≠ 31)
variable (T N h loads F e P k g l t) in
/-- The order o to h in the game with true secrets. -/
abbrev midLaw (o : Order Λ) := lawWith tables (((k.seats h).step T N loads o).serve (guarded N h call k.fallen e P) k.vault >>= fun r =>
  midTail T N h F e k g l h (settle N h k h o r)) t
variable (T N h loads F c e k x y L m K z g' l' t) in
/-- The order o to h in the layer, with no early test and with u and v for the points. -/
abbrev simLaw (o : Order Λ) (u v : Point) := lawWith tables (((bare (k.seats h) nil u).step T N loads o).serve
  (guarded N h call k.fallen e (zeros v)) (regive y k.vault) >>= fun r => (simTail T N h F e (veiled h k x y L) h o none v
    (settle N h (veiled h k x y L) h o r)).serve (lifted T N h F c) (m, K, z, g', l')) t
include fit keep tied points last
/-- The coin after round 25, where the test on the widths comes first. -/
theorem early_pair {ω s τ whole} (q : (k.seats h).round = 25) : Coupled (Alike T N h F P) 1 0
    (lawWith tables (middle Λ T N h loads F whole e P (.inl (.order h (.reply (.coin ω) s τ))) (k, g, l)) t)
    (lawWith tables ((serving Λ T N h loads F e whole (.inl (.order h (.reply (.coin ω) s τ))) (veiled h k x y L)).serve
      (lifted T N h F c) (m, K, z, g', l')) t) := by
  have me : (k.seats h).me = h := tied.order.me h
  have seat : (veiled h k x y L).seats h = bare (k.seats h) nil (x h) := if_pos rfl
  have hh : h ∈ honest N k.fallen := tied.lead fit
  rw [middle_order, serving_order, if_neg (not_not.2 hh), if_neg (show ¬ h ∉ honest N (veiled h k x y L).fallen from not_not.2 hh),
    show (veiled h k x y L).fallen = k.fallen from rfl, show (veiled h k x y L).vault = regive y k.vault from rfl,
    Hide.early, if_pos (show h = h ∧ ((veiled h k x y L).seats h).round = 25 from ⟨rfl, by rw [seat]; exact q⟩)]
  have round : z.round = 25 := (tied.sync.round (by dsimp only; omega) (by dsimp only; omega)).trans q
  have view : z.view = (k.seats h).view := tied.sync.view (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨next, hn⟩ : ∃ next, (k.seats h).view.take 25 (.coin ω) = some next := ⟨_, rfl⟩
  have C : fallen T N F g' = k.fallen := (Plays.fallen_eq tied.games.log).trans tied.fallen.symm
  have hn' : (k.seats h).view.take (k.seats h).round ((Part.cut N (.coin ω)).reply 0 0 0 0 0) = some next := by rw [q]; exact hn
  rw [step_some _ _ hn', serve_map, serve_reply,
    One.step_some (by omega) (show z.view.take z.round (.coin ω) = some next by rw [view, round, hn]), onOver_map]
  simp only [Seat.hear, Part.cut, pure_bind, not_true, if_false, if_neg (show ¬ (k.seats h).round = 28 by omega), serve_seq, serve_views,
    bind_map_left, Functor.map_map, LawfulMonad.bind_assoc]
  rw [lawWith_seq, lawWith_seq, law_onOver, PMF.bind_map, PMF.bind_map]
  refine bind_same _ fun r hr => ?_
  have takes := One.takes_of_mem hn hr
  have tied' : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') (r.2, t.2).2 := tied
  have draw : (k.seats h).draw = z.draw := (tied.sync.errors (by dsimp only; omega)).trans tied.sync.draw.symm
  dsimp only [comp_apply]
  rw [One.after, round, C]
  by_cases p : z.Passes T r.1 25
  · rw [if_pos p]
    dsimp only
    rw [if_neg nofun, serve_fetch, seat, if_neg (show ¬ (k.seats h).round = 28 by omega), pure_bind,
      if_neg (show ¬ (True ∧ (k.seats h).round = 28) by omega), step_some (s := bare (k.seats h) nil (x h)) _ _ hn']
    simp only [Seat.hear, Part.cut, pure_bind, not_true, if_false, if_neg (show ¬ (k.seats h).round = 28 by omega), serve_seq, serve_views,
      bind_map_left, LawfulMonad.bind_assoc]
    rw [lawWith_seq (p := onOver Λ _), law_onOver, One.law_of_takes takes hn, PMF.pure_map, PMF.pure_bind]
    refine pass_pair (p := .coin ω) fit keep tied' points ⟨by omega, q ▸ takes, q ▸ p, ⟨me, rfl, rfl, rfl⟩, by omega, fun _ => ⟨rfl, rfl⟩,
      by omega, (if_neg (by omega)).symm, fun _ => rfl, tied.order.out, rfl, rfl⟩ (.inr ⟨q, ω, s, τ, rfl, rfl, rfl⟩) ?_ ?_ <;> rw [q]
    exacts [fun _ => draw ▸ p, fun _ => Plays.fits_zero _]
  · rw [if_neg p, Keygen.Links.Counts.finish, if_pos (by
      rw [q]; exact fun a => p (show Keygen.Whole.Fits _ from draw ▸ a (show (k.seats h).me.val < T by rw [me]; exact fit.2.2)))]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    have := tied_stop (i := h) (w := k.vault) tied' points (by omega) rfl rfl rfl (.inl rfl) y (.inr ⟨rfl, last, rfl⟩)
    rwa [← noted_stop (v := 0) k.vault (x h), noted, if_neg (by rw [seat]; dsimp only; omega)] at this
variable (hu : u = if (k.seats h).round = 28 then v else x h) (hv : v = if (k.seats h).round = 28 then (z.list h).elim 0 listed else 0)
  (free' : u = x h ∨ L h = none)
include hu free'
omit last in
theorem begin_pair {name past names keys} : Coupled (Alike T N h F P) 1 0 (midLaw T N h loads F e P k g l t (.begin name past names keys))
    (simLaw T N h loads F c e k z g' l' t x y L m K (.begin name past names keys) u v) := by
  have me : (k.seats h).me = h := tied.order.me h
  unfold midLaw simLaw
  have low : (k.seats h).me.val < T := by rw [me]; exact fit.2.2
  unfold Seat.step
  dsimp only
  by_cases q : (k.seats h).round = 22
  swap
  · rw [if_pos q, if_pos q, serve_pure, serve_pure, pure_bind, pure_bind]; exact idle_pair tied points free'
  rw [if_neg (not_not.2 q), if_neg (not_not.2 q), if_pos low, if_pos low]
  have out := serve_out (N := N) (h := h) (e := e) (P := P) (prim (.link (k.seats h).me names keys)) k.vault tied.order.out
  obtain ⟨w, link, link', a1, a2⟩ : ∃ w : Vault Λ, ((prim (.link (k.seats h).me names keys)).serve (guarded N h call k.fallen e P) k.vault : Base Λ _) =
      pure ((), w) ∧ ((prim (.link (k.seats h).me names keys)).serve (guarded N h call k.fallen e (zeros v)) (regive y k.vault) : Base Λ _) =
      pure ((), regive y w) ∧ w.given = k.vault.given ∧ w.pad = k.vault.pad := ⟨_, rfl, rfl, rfl, rfl⟩
  rw [link] at out
  simp only [me, serve_seq, serve_map, serve_prim (.masks ..), guarded, if_true]
  erw [link, link']
  simp only [pure_bind, map_pure, bind_map_left]
  have := send_pair (e := e) (c := c) (f := Keygen.Links.masks 0) (y₁ := y) (o := .begin name past names keys) (u := u) (v := v)
    (b := { k.seats h with hist := (name, past.map .inl), draw := Keygen.Links.masks P.masks }) fit keep tied points
    ⟨by omega, q ▸ .begin, q ▸ trivial, ⟨me, rfl, rfl, rfl⟩, by omega, fun a => ⟨rfl, hu.trans (if_neg a)⟩, by omega, (if_pos q).symm,
      (absurd q ·), out, a1, a2⟩ (.inl ⟨rfl, rfl⟩) (by omega)
  rw [q] at this
  simpa only [me] using this
include hv
theorem reply_pair {p s τ} (first : ¬ ∃ ω s' τ', (.reply p s τ : Order Λ) = .reply (.coin ω) s' τ' ∧ (k.seats h).round = 25) :
    Coupled (Alike T N h F P) 1 0 (midLaw T N h loads F e P k g l t (.reply p s τ))
      (simLaw T N h loads F c e k z g' l' t x y L m K (.reply p s τ) u v) := by
  have me : (k.seats h).me = h := tied.order.me h
  unfold midLaw simLaw
  rcases q : (k.seats h).view.take (k.seats h).round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q, step_none (s := bare (k.seats h) nil u) _ _ q, serve_pure, serve_pure, pure_bind, pure_bind]
    exact idle_pair tied points free'
  have r := Keygen.Whole.Order.take_range q
  have late : (k.seats h).round ≠ 25 := fun a => first (by rw [a] at q; cases p <;> first | exact ⟨_, _, _, rfl, a⟩ | cases q)
  have hear : (bare (k.seats h) nil u).hear N τ (p.cut N) = (k.seats h).hear N τ (p.cut N) := by cases p <;> rfl
  rw [step_some _ _ q, step_some (s := bare (k.seats h) nil u) _ _ q, hear, serve_seq, serve_seq]
  rw [serve_neutral (P := P) (P' := zeros v) (calm_mono (plain_hear τ (p.cut N)) fun _ a => a.1) y k.vault]
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, bind_map_left, lawWith_seq, lawWith_seq]
  refine bind_same _ fun ⟨⟨ok, w⟩, t₁⟩ h₁ => ?_
  have same (f) (a : f ≠ .opened) : Same k.vault w f := lawWith_leaves (serve_same f (calm_hear _ (fun _ _ _ _ _ => by cases f <;> exact id)
    (fun _ => by cases f <;> first | exact id | exact absurd rfl a) τ _) _) _ _ h₁
  have mine := lawWith_leaves (Keygen.Links.Trim.leaves_serve (hear_vows (N := N) (k.seats h) τ (p.cut N)) _ _) _ _ h₁
  have tied₁ := tied.holds (holds_law (reads_serve _ _) t _ h₁).2
  dsimp only at mine tied₁ ⊢
  by_cases ok' : ¬ ok
  · rw [if_pos ok', if_pos ok', serve_pure, serve_pure, pure_bind, pure_bind]
    exact fail_pair (t := t₁) tied₁ points r (same _ nofun) (same _ nofun) (same _ nofun) free'
  rw [if_neg ok', if_neg ok']
  obtain ⟨G, neutral, still, eq⟩ := gather_own (T := T) (N := N) me
  obtain ⟨G', neutral', still', e₁, e₂⟩ : ∃ G' : Steps Λ Point, Calm (Neutral h) G' ∧ (∀ f, Calm (¬ Moves h f ·) G') ∧
      (if (k.seats h).round = 28 then (k.seats h).gather T N else pure (k.seats h).points) = ((k.seats h).points + ·) <$> G' ∧
      ((if (k.seats h).round = 28 then (bare (k.seats h) nil u).gather T N else pure u) = (u + ·) <$> G' ∧
        Leaves (fun a => (k.seats h).round ≠ 28 → a = 0) G') := by
    by_cases a : (k.seats h).round = 28
    · exact ⟨(fun y => ∑ j, y j) <$> G, calm_map _ neutral, fun f => calm_map _ (still f), by rw [if_pos a, (eq u).2, Functor.map_map],
        by rw [if_pos a, (eq u).1, Functor.map_map], leaves_mono (leaves_all _) fun _ _ b => absurd a b⟩
    · exact ⟨pure 0, trivial, fun _ => trivial, by rw [if_neg a, map_pure, add_zero], by rw [if_neg a, map_pure, add_zero], fun _ => rfl⟩
  rw [e₁, e₂.1, bind_map_left, bind_map_left, serve_seq, serve_seq, serve_neutral (P := P) (P' := zeros v) neutral' y w, LawfulMonad.bind_assoc,
    LawfulMonad.bind_assoc, bind_map_left, lawWith_seq, lawWith_seq]
  refine bind_same _ fun ⟨⟨S, w₂⟩, t₂⟩ h₂ => ?_
  have same₂ (f) (a : f ≠ .opened) : Same k.vault w₂ f := by
    have := lawWith_leaves (serve_same f (still' f) _) _ _ h₂
    have := same f a
    cases f <;> first | exact absurd rfl a | exact Eq.trans ‹_› ‹_›
  have zero := lawWith_leaves (Keygen.Links.Trim.leaves_serve e₂.2 _ _) _ _ h₂
  have tied₂ := tied₁.holds (holds_law (reads_serve _ _) t₁ _ h₂).2
  dsimp only at zero tied₂ ⊢
  rw [serve_seq, serve_seq, serve_views, serve_views, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, bind_map_left, bind_map_left,
    lawWith_seq, lawWith_seq, law_onOver, PMF.bind_map, PMF.bind_map]
  refine bind_same _ fun r' hr => ?_
  have takes := One.takes_of_mem q hr
  have tied₃ : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') (r'.2, t₂.2).2 := tied₂
  have iff := passes_bare (T := T) (N := N) (loads := loads) (z := z) (v' := r'.1) (y₁ := (k.seats h).points + S) (y₂ := u + S) late fun a => by
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (points.late h 29 le_rfl (by
      have := tied.order.now h (by dsimp only; omega) (by dsimp only; omega); dsimp only at this; rw [a] at this; rw [this]; rfl))
    obtain ⟨-, -, a3, a4⟩ := points.got h Y hY
    have := congrArg (k.seats h).view.list (show (k.seats h).points + Y = x h + z.given h by rw [a3 tied.safe]; abel)
    rw [Plays.list_add, Plays.list_add, a4 a] at this
    rw [zero (by omega), add_zero, add_zero, hu, if_neg (by omega)]
    exact add_right_cancel this
  dsimp only [comp_apply]
  by_cases pass : Seat.Passes T N loads { k.seats h with points := (k.seats h).points + S } r'.1 (k.seats h).round
  swap
  · rw [Keygen.Links.Counts.finish, if_pos pass, Keygen.Links.Counts.finish, if_pos (mt iff.1.2 pass), serve_pure, serve_pure,
      pure_bind, pure_bind]
    exact fail_pair (t := (r'.2, t₂.2)) tied₃ points r (same₂ _ nofun) (same₂ _ nofun) (same₂ _ nofun) free'
  refine pass_pair fit keep tied₃ points ⟨by omega, takes, iff.2 pass, ⟨me, rfl, rfl, rfl⟩, fun a => ?_, fun a => ?_, fun a => ?_,
    (if_neg fun a => by rw [a] at q; cases p <;> cases q).symm, fun _ => same₂ _ nofun,
    fun j => (congrFun (congrArg (·.2.2) (same₂ .names nofun)) j).le.trans (tied.order.out j), same₂ _ nofun, same₂ _ nofun⟩
    (.inl ⟨rfl, rfl⟩) pass (iff.1.1 pass)
  · obtain ⟨Y, rfl⟩ := take_vows (a ▸ q)
    exact ⟨Y, s, τ, rfl, fun j lt => if_pos lt, (if_pos (fit.2.2.trans_le fit.1)).symm.trans (me ▸ mine (not_not.1 ok') _ rfl)⟩
  · rw [zero a, add_zero, add_zero]; exact ⟨rfl, hu.trans (if_neg a)⟩
  · have sent := tied.sync.list _ (by have := tied.order.now h (by dsimp only; omega) (by dsimp only; omega); dsimp only at this; rwa [a] at this)
    have value : v = listed ((k.seats h).view.list (z.given h)) := by
      rw [hv, if_pos a, Solo.list, show z.sent 28 = _ from sent]; rfl
    have weights : r'.1.weights = (k.seats h).view.weights := by
      rw [a] at takes
      generalize (p.cut N).reply 0 0 0 0 0 = R, r'.1 = v' at takes
      cases takes; rfl
    refine ⟨by rw [value]; rfl, ?_, ?_⟩
    · show (k.seats h).points + S = _
      rw [points.own (points.early h (by omega) a.le) (by omega), hu, if_pos a]; abel
    · show r'.1.list v = r'.1.list _
      rw [Plays.list_congr weights, value, Plays.list_listed]
end

theorem own : Own := by
  rintro Λ T N h loads E F c e P fit keep free o whole ⟨k, g, l⟩ k' ⟨m, K, z, g', l'⟩ t tied last
  obtain ⟨x, y, L, rfl, points⟩ := tied.cover
  dsimp only at points last ⊢
  have hh : h ∈ honest N k.fallen := tied.lead fit
  have seat : (veiled h k x y L).seats h = bare (k.seats h) nil (x h) := if_pos rfl
  by_cases first : ∃ ω s τ, o = .reply (.coin ω) s τ ∧ (k.seats h).round = 25
  · obtain ⟨ω, s, τ, rfl, q⟩ := first
    exact early_pair fit keep tied points last q
  rw [middle_order, serving_order, if_neg (not_not.2 hh), if_neg (show ¬ h ∉ honest N (veiled h k x y L).fallen from not_not.2 hh),
    show (veiled h k x y L).fallen = k.fallen from rfl, show (veiled h k x y L).vault = regive y k.vault from rfl]
  have none' : early T N h F (veiled h k x y L) h o = pure none := by
    unfold early; split
    exacts [if_neg fun a => first ⟨_, _, _, rfl, by rw [seat] at a; exact a.2⟩, rfl]
  rw [none', serve_pure, pure_bind, if_neg nofun, serve_fetch, pure_bind, seat]
  dsimp only
  generalize hv : (if (k.seats h).round = 28 then (z.list h).elim 0 listed else 0) = v
  obtain ⟨u, hu, seat'⟩ : ∃ u, u = (if (k.seats h).round = 28 then v else x h) ∧ (if h = h ∧ (k.seats h).round = 28 then
      { bare (k.seats h) nil (x h) with points := v } else bare (k.seats h) nil (x h)) = bare (k.seats h) nil u := by
    refine ⟨_, rfl, ?_⟩
    by_cases q : (k.seats h).round = 28
    · rw [if_pos ⟨rfl, q⟩, if_pos q]
    · rw [if_neg fun a => q a.2, if_neg q]
  have free' : u = x h ∨ L h = none := by
    by_cases q : (k.seats h).round = 28
    exacts [.inr (points.early h (by omega) q.le), .inl (hu.trans (if_neg q))]
  rw [seat']
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, s, τ⟩
  exacts [begin_pair fit keep tied points hu free', reply_pair fit keep tied points last hu hv.symm free' first]
end Graupel.Adaptive.Keygen.Wire.Hide
