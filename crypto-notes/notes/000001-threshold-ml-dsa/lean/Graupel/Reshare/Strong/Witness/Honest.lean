import Graupel.Reshare.Strong.Witness.Last
import Graupel.Reshare.Strong.Witness.Picks
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: after a move, a lucky honest run ends with a valid signature that is excused -/
noncomputable section
namespace Graupel.Reshare.Strong.Control.Dealt
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_pure sure_serve_bind sure_each Causing Noted within_round within_asks)
open Graupel.Control.Trace (plays_shows noted_last)
open Graupel.Live (Lucky dealtBy firstRounds lastRound random_le fixed_le fixed_one fixed_zero)
open Graupel.Release.Marks.Up (spot)
open Graupel.OneMore.Up (Fine yields_accepts)
open Graupel.Reshare.Control hiding Rings
open Graupel.Reshare.Release (Entry Released)
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}
  {κ : Keys} {a₀ : Fin (L.t 0 - 1) → RQ} {W : Conf F} {l' : List (Entry L)} {S : Finset Party} {r : L.Place} {t : Task}
  {I : Finset Attempt} {msg : Bytes} {n m : ℕ}
attribute [local irreducible] rings Proof.Signer.least offsetPoint firstGood

/-! ## Honest signers -/
theorem played_eq {p : Graupel.Control.Player F.base (L.t r) (L.n r) α} (tame : Tame S p n) (honest : ∀ j ∈ S, (r, j) ∉ C) (own) :
    p.serve (playing F C r) own = (·, own) <$> carried F r p := by
  induction p generalizing n with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext fun b => ih b (tame b))
  | ask x k ih => cases x with
    | oracle z => exact congrArg (Prog.ask _) (funext fun y => ih y (tame y))
    | corrupt | ideal => exact tame.elim
    | step j ρ x =>
      show playing F C r (.step j ρ x) own >>= _ = _
      rw [playing, if_pos (honest j tame.1)]
      exact congrArg (Prog.ask _) (funext fun y => ih _ (tame.2.2.2 _))
theorem noted_carried (fits : Fits C) (honest : ∀ j ∈ t.signers, (r, j) ∉ C) {p : Graupel.Control.Player F.base (L.t r) (L.n r) α} {P}
    (tame : Tame t.signers p n) (named : Causing (Reshare.Control.Named t False) p) {F' : Primitives E} {b K v l old own pub}
    (h : Tied C κ a₀ W l' t.signers r (n + m) v l (dealtBy F' (L.t r) (L.n r) κ b K) old own) (steady : Steady C κ a₀ pub (Ordered r t) W)
    (whole : Whole g W l') (run : Noted (inner g) p v l P) : Sure g ((carried F r p).serve (host F) (W, l')) fun z =>
      (∃ v' l₁, Tied C κ a₀ z.2.1 z.2.2 t.signers r m v' l₁ (dealtBy F' (L.t r) (L.n r) κ b K) old own ∧ P (z.1, v', l₁)) ∧
        Steady C κ a₀ pub (Ordered r t) z.2.1 ∧ Whole g z.2.1 z.2.2 ∧ Stable W.log z.2.1.log := by
  have := (noted_played fits tame h run).and (noted_moves (K := fun _ => True) (fun _ _ _ u => u.1 _ _ _ rfl) (fun _ _ _ _ _ _ _ => trivial)
    (asks_played named own) steady fun _ _ => trivial)
  rw [played_eq tame honest, Text.serve_map] at this
  exact ((sure_map.1 this).and (whole.serve _)).mono fun _ u => ⟨u.1.1, u.1.2.1, u.2⟩
theorem lucky_at {F : Primitives E} {T N g rec a} {w w' : Graupel.Control.Conf F T N} (same : ∀ j ∈ t.signers, w.state j = w'.state j) :
    Lucky F g κ t rec w a ↔ Lucky F g κ t rec w' a := by
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => exists₃_congr fun kept α view =>
    and_congr (forall₂_congr fun j m => by rw [same j m]; rfl) (and_congr .rfl (and_congr ?_ ?_))
  · simp +contextual only [Live.Scene.Quiet, Live.Scene.coins, Live.Scene.block, Live.sceneOf, same]
  · simp +contextual only [Live.Scene.Fits, Live.Scene.narrow, Live.Scene.coins, Live.Scene.block, Live.sceneOf, same]
theorem sure_valid (w : Log (scheme F)) (f : Forgery (types L kem.EK)) : Sure g ((model F).valid w 4 f)
    (· = (Fine (fun y => inner g (.H y)) f.origin.key f.msg f.sig ∧ (model F).Protects w true f.origin)) :=
  Sure.next (Graupel.Control.Trace.sure_of fun _ m => (PMF.mem_support_pure_iff ..).1 ((yields_accepts (v := fun y => inner g (.H y))
    (hash := fun y => baseOracle (.H y)) (ev := fixed g) (fun _ _ => rfl) f.origin.key f.msg f.sig).fixed ▸ m)) rfl

/-! ## The move -/
/-- After the move, the signers stand as the parties of a dealer's sharing of the same key, for any number of signers. -/
theorem sure_moved (h : Moved C S r t I) {k} (m : Matched k) (short : Short κ ∨ ∀ z, g (.inr z) = fun _ _ => 128) :
    Sure g ((movingL F C κ.table S r 0 fun s => (Reshare.Control.shown C (start F C k κ a₀).state s).getD (dflt F κ.table)).serve (host F)
      (start F C k κ a₀, [])) fun y => Reached C κ a₀ r t y.2.1 y.1 ∧ Steady C κ a₀ (κ.table, k.1) (Ordered r t) y.2.1 ∧ y.2.2 = [] := by
  obtain ⟨h, most, many, good, -⟩ := h
  have asks := asks_reaching (F := F) (C := C) (S := S) (r := r) (t := t) True κ.table
    fun s => (Reshare.Control.shown C (start F C k κ a₀).state s).getD (dflt F κ.table)
  rw [reaching, if_neg h.later.ne'] at asks
  refine Sure.mono (Sure.and (noted_moves (K := fun _ => False) (fun _ _ _ u => u.1 _ _ _ rfl) (fun w x _ u _ e m => ?_) asks (steady_start k)
    fun _ m => by cases m) (plays_hosted (Sure.and (plays_stored h m 0 fun s m => by simp [Reshare.Control.shown, m]) movingL_later))) ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact u.2 trivial _ _ _ rfl
  rintro ⟨loc, w, l⟩ ⟨⟨steady, empty⟩, ⟨sh, u, e, -⟩, free⟩
  refine ⟨?_, steady, List.eq_nil_iff_forall_not_mem.2 empty⟩
  dsimp only at sh e free steady ⊢
  let s : Scene F := ⟨k, κ, a₀, S, r, u⟩
  obtain ⟨i₀, m₀⟩ : t.signers.Nonempty := card_pos.1 ((h.pos r).trans_le many)
  have hold i (m : i ∈ t.signers) := e.holds h short most i (good i m).1 (good i m).2
  have same i (m : i ∈ t.signers) : cur C w loc (r, i) = w.state (r, i) := if_neg (good i m).2
  obtain ⟨b, poly⟩ := low_coefficients ((s.total_low' h).map (LinearMap.fst ZQ _ _)) (h.pos r) ((h.fits.2 r).2.1.trans (h.fits.2 r).2.2)
  let held (i : Party) := (w.state (r, i)).2.1.held
  let K (p : Party × Party) : Key := if p.1 ≠ p.2 ∧ p.2.val < L.n r then
    F.prf (s.key (newNo p.1) (newNo p.2)) (.stored s.rid p.1 p.2) else held p.1 p.2
  have keys i (mi : i ∈ t.signers) : (fun j => K (min i j, max i j)) = held i := funext fun j => by
    have lt := (good i mi).1
    rcases lt_trichotomy i j with l | rfl | l
    · simp only [K, min_eq_left l.le, max_eq_right l.le]
      split_ifs with c
      · exact Eq.symm (((hold i mi).2.2.2.2 j l.ne' c.2).trans (by rw [min_eq_left l.le, max_eq_right l.le]))
      · rfl
    · simp [K]
    · simp only [K, min_eq_right l.le, max_eq_left l.le]
      rw [if_pos ⟨l.ne, lt⟩, Scene.key_symm m fun e => l.ne (by simpa only [party_new] using congrArg Number.party e)]
      exact Eq.symm (((hold i mi).2.2.2.2 j l.ne (lt_trans l lt)).trans (by rw [min_eq_right l.le, max_eq_left l.le]))
  refine ⟨⟨_, ⟨s.name (Reshare.Control.marked (·.val < L.n r) fun j => s.list g (point j)), b, K, rfl⟩, beside_start (fun i mi => (same i mi).symm ▸
    ⟨_, (hold i mi).2.1, ?_, (hold i mi).2.2.1, (hold i mi).2.2.2.1, rfl, rfl⟩) (congrArg (·.1) sh.pub).symm⟩, steady.2,
    ⟨_, _, sh.more (by omega) fun _ => id, nofun⟩, free, fun w' grow => ?_⟩
  · have share := poly (point i)
    rw [show (LinearMap.fst ZQ _ _) (s.total 0) = ringElement κ.ok from congrArg Prod.fst (s.total_zeroL h)] at share
    show Graupel.Control.Dealt.state E _ _ _ i = lowered (held i) _
    rw [← keys i mi, show (s.total (point i)).1 = _ from share]
    rfl
  have up {c run x} (z : w.log.Started c run x) : w'.log.Started c run x := z.imp fun _ z => z.imp fun _ z => grow z
  refine .next .first ⟨.inr (S, Reshare.first F κ.table), h.many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j v => mem_coe.2
    (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (h.old j v).1⟩, .inl ⟨_, rfl, 0, up ?_⟩⟩)) fun _ _ _ _ x => congrArg (·.2) x)⟩
    (c' := (r, i₀)) (mem_filter.2 ⟨mem_univ _, rfl, (good i₀ m₀).1⟩) ⟨_, rfl, 0, .inr (S, Reshare.first F κ.table), up ?_, ?_⟩
  · exact seat_old (q := s.q) j ▸ e.started _ (.inl (old_iff.2 v)) (by rw [seat_old]; exact (h.old j v).2)
  · exact seat_new (q := s.q) i₀ ▸ e.started _ (.inr (new_iff.2 (good i₀ m₀).1)) (by rw [seat_new]; exact (good i₀ m₀).2)
  · obtain ⟨_, _, _, z, n⟩ := (hold i₀ m₀).1
    exact ⟨_, _, _, grow z, n⟩

/-! ## The signing run -/
theorem sure_excused (h : Moved C S r t I) (tol : Tolerated C r) {k} (m : Matched k) (short : Short κ ∨ ∀ z, g (.inr z) = fun _ _ => 128) (alike : E.Alike)
    (exact : Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below) (key : κ.table.t = _root_.Common.image κ.table.A κ.s)
    (opens : ∃ s, Graupel.Control.Opens κ.table.pk s) :
    Sure g ((movedFirst F C S r t I msg ((κ.table, k.1), Reshare.Control.shown C (start F C k κ a₀).state)).serve (host F) (start F C k κ a₀, []))
      fun y => (∃ a, Lucky F.base (inner g) κ t y.1 (signersAt F r y.2.1) a) → Sure g ((carried F r (lastRound F.base _ _ κ.table.pk t y.1)).serve
        (host F) y.2 >>= fun z => validExcused msg F z.2.2 z.1 z.2.1.log) id := by
  have moved := sure_moved (F := F) (g := g) (a₀ := a₀) h m short
  obtain ⟨h, -, many, good, any, has⟩ := h
  have fits := h.fits
  have few : #(∅ : Finset Party) < L.t r := by simpa using h.pos r
  have fine j (mj : j ∈ t.signers) : j.val < L.n r ∧ j ∉ (∅ : Finset Party) := ⟨(good j mj).1, notMem_empty _⟩
  have honest j (mj : j ∈ t.signers) := (good j mj).2
  obtain ⟨j₀, m₀, least⟩ := exists_min_image t.signers id (card_pos.1 ((h.pos r).trans_le many))
  refine sure_serve_bind.2 ((moved.and ((whole_start k κ a₀).serve _)).mono ?_)
  rintro ⟨loc, W₀, _⟩ ⟨⟨reached, steady, ⟨⟩⟩, whole, -⟩
  obtain ⟨D, stands⟩ := reached.stands
  have tied := reached.tied (l' := []) stands
  obtain ⟨hd, b, K, rfl⟩ := stands.1
  refine (noted_carried (m := 128 + 1152) fits honest (tame_first ..) (named_first ..) tied steady whole (Graupel.Control.Plays.lift
    ((Live.plays_first (msg := msg) _ few many fine any has).and (plays_shows few many fine any has _)) .start)).mono ?_
  rintro ⟨rec, W₁, l₁⟩ ⟨⟨v₁, u₁, tied, ⟨state, shows⟩, held, -⟩, steady, whole, -⟩ ⟨a, luck⟩
  dsimp only at tied state shows held steady whole luck ⊢
  have machine j (mj : j ∈ t.signers) : ∃ st, (W₁.state (r, j)).1.held = some st ∧ v₁.state j = lowered (W₁.state (r, j)).2.1.held st := by
    obtain ⟨U, near, shadow⟩ := tied.beside
    obtain ⟨st, hd, e, -⟩ := near.state j mj
    rw [shadow.state j mj, cur, if_neg (honest j mj)] at hd e
    exact ⟨st, hd, e⟩
  replace luck := (lucky_at (w' := v₁) fun j mj => by
    obtain ⟨st, hd, e⟩ := machine j mj
    rw [e]; show Option.elim _ _ _ = _; rw [hd]; rfl).1 luck
  rcases state with failed | ⟨view', kept, told⟩
  · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  obtain ⟨filed, view, x, o, -, at', first⟩ := shows ⟨_, _, told⟩
  have bodies : bodiesOf W₁.log (r, j₀) rec.rid = some x := by
    obtain ⟨st, hd, e⟩ := machine j₀ m₀
    obtain ⟨_, _, _, _, ready⟩ := told.alive j₀ m₀
    obtain rfl := Option.some.inj ((filed.ready _ _ _ _ _ _ ready).symm.trans (first j₀ m₀).1)
    obtain ⟨_, kept⟩ := whole.1.kept
    rw [e] at ready
    exact kept.ready _ _ _ _ _ _ (by unfold batches; rw [hd]; exact ready)
  refine (noted_carried fits honest (tame_last ..) (LastMessage.Does.then (within_round _ fun _ _ _ _ => by exact not_false) fun _ => within_asks _)
    tied steady whole (noted_last told held few (fits.2 r).2.2 many fine exact alike key luck)).bind ?_
  rintro ⟨σ, W₂, l₂⟩ ⟨⟨v₂, u₂, tied, grows, live, third, ⟨z, att, got⟩, y, pick, s, hs, ok, same⟩, steady, whole, stable⟩
  dsimp only at tied grows third got hs steady whole stable ⊢
  have did j (mj : j ∈ t.signers) : Released l₂ W₂.log (view, o, rec.values) z (r, j) (requestAt κ.table.pk r t rec.rid I msg) ∧
      ∃ u, Event.step (S := scheme F) (r, j) 2 (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares u)) [] ∈ W₂.log.events := by
    obtain ⟨-, ⟨_, _, s⟩, ⟨_, o', _, ev, note⟩, _, second⟩ := first j mj
    obtain ⟨_, last⟩ := third j mj
    obtain ⟨_, _, s, -⟩ := (tied.up _ _ _ _ _ (grows s)).2 (honest j mj)
    obtain ⟨_, _, second, e⟩ := (tied.up _ _ _ _ _ (grows second)).2 (honest j mj)
    obtain rfl := e nofun
    obtain ⟨_, _, last, e⟩ := (tied.up _ _ _ _ _ last).2 (honest j mj)
    obtain rfl := e nofun
    obtain ⟨rfl, up⟩ := tied.up _ _ _ _ _ (grows ev)
    obtain ⟨_, _, ev, e⟩ := up (honest j mj)
    obtain ⟨_, _, rfl⟩ : ∃ k k', o' = Output.openers view k k' := by
      cases o' <;> simp [Graupel.notes] at note
      exact ⟨_, _, by rw [note]⟩
    obtain rfl := e nofun
    exact ⟨⟨⟨⟨a, live⟩, 2, _, _, ⟨_, _, s⟩, ⟨_, _, _, ev, List.mem_singleton_self _⟩, second, last⟩, 2, ⟨_, _, s⟩,
      tied.record _ (got j mj) (honest j mj)⟩, _, second⟩
  obtain ⟨_, sh⟩ := steady.1
  have pub : W₂.log.pub.1 = κ.table := congrArg (·.1) sh.pub
  have free : ReleasedOn l₂ W₂.log (requestAt κ.table.pk r t rec.rid I msg) o a := ⟨view, rec.values, z, att,
    many.trans (card_le_card_of_injOn (Prod.mk r) (fun j mj => mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (good j mj).1⟩,
      .inl (did j mj).1⟩)) fun _ _ _ _ e => congrArg Prod.snd e), fun c mc _ => by
    obtain ⟨j, mj, rfl⟩ := mem_image.1 mc; exact (did j mj).1⟩
  have inside : spot (inner g) κ.table.pk msg s ∈ pickedVal (inner g) l₂ W₂.log msg ⟨κ.table.pk, committee 0⟩ := by
    obtain ⟨-, _, second⟩ := did j₀ m₀
    obtain ⟨_, _, s, -⟩ := (tied.up _ _ _ _ _ (grows (first j₀ m₀).2.1.choose_spec.choose_spec)).2 (honest j₀ m₀)
    refine mem_points (r := requestAt κ.table.pk r t rec.rid I msg) whole.1.once ⟨_, _, s⟩ rfl second (stable _ _ _ bodies)
      ⟨reached.line W₂ tied.grow, rfl, free, ⟨mem_image_of_mem _ m₀, (honest_iff sh ..).2 (honest j₀ m₀)⟩, fun c u => ?_⟩ ?_
    · obtain ⟨j, mj, rfl⟩ := mem_image.1 u.1
      exact ⟨le_rfl, least j mj⟩
    · rw [pub, same, show (requestAt (kem := kem) κ.table.pk r t rec.rid I msg).signers.image (·.2) = t.signers from image_image.trans image_id']
      exact at' a y pick
  have safe : (model F).Protects W₂.log true ⟨κ.table.pk, committee 0⟩ := by
    obtain ⟨_, v, -⟩ := (sure_bind.1 (sure_bind.1 (sure_breaker.1
      (sure_counts (g := g) (pub := (κ.table, k.1)) (msg := msg) fits tol steady opens (.inl rfl))))).may.exists
    exact v.1.2
  refine sure_map.2 ((sure_each (P := fun b (ok : Prop) => b = a → ok) fun b => ?_).mono fun ok u => ⟨a, u a rfl⟩)
  by_cases e : b = a
  swap; · exact sure_all _ fun _ u => (e u).elim
  subst e
  rw [show σ b = some s from hs, Option.elim_some, pub]
  refine (sure_valid ..).next (sure_map.2 ((sure_point _).mono fun _ e _ => ⟨⟨ok, safe⟩, e ▸ ?_⟩))
  rintro ⟨-, ⟨_, m, -, off⟩ | ⟨_, a, _, b, -, -, ne, -⟩⟩
  · cases List.mem_singleton.1 m; exact off inside
  · exact ne ((List.mem_singleton.1 a).trans (List.mem_singleton.1 b).symm)
theorem honestLoses : HonestLoses := fun E L kem F C S r t I msg ε opened h tol pos right alike => by
  let inexact (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (Graupel.setup E (L.t r) (L.n r) ∅) κ.below
  let after (B : Keys → Prop) : Prog Oracles Oracles.Ans Prop := (rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ => pure (B κ)
  have drop {β : Type} (p : Player F β) (w) : p.serve (model F).answer w = (fun r => (r.1, r.2.1)) <$> p.serve (host F) (w, []) :=
    (Graupel.Out.serve_onto (H := host F) (h := (model F).answer) Prod.fst (fun _ _ => (Text.map_twice ..).trans (id_map _)) p (w, [])).symm
  have one : luckAfter F C S r t I msg ≤ (Strong.Dealt.course F C (Strong.Dealt.onCiphertexts F)).success (validExcused msg)
      (fun y => movedFirst F C S r t I msg y >>= fun x => carried F r (lastRound F.base _ _ y.1.1.pk t x)) +
      (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) := by
    rw [luckAfter, success_noted]
    refine random_le _ fun g => ?_
    simp only [openingAfter, dealtThen, drop, Text.serve_then, LawfulMonad.bind_assoc, bind_map_left]
    refine fixed_le ((sure_rings opened).mono fun k m => fixed_le ((sure_keyed.and sure_dealer).mono fun κ ⟨key, opens⟩ => ?_))
    by_cases bad : inexact κ ∨ ¬ Short κ
    · rw [fixed_one (p := pure (inexact κ ∨ ¬ Short κ)) bad]; exact (PMF.coe_le_one ..).trans le_add_self
    obtain ⟨exact, short⟩ := not_or.1 bad
    refine (fixed_le (f'' := fun _ => pure False) (sure_all _ fun a => ?_)).trans (add_le_add le_rfl
      ((fixed_zero (sure_skip fun _ => id)).trans_le zero_le))
    refine (fixed_le (f'' := fun _ => pure False) ((sure_excused h tol m (.inl (not_not.1 short)) alike (not_not.1 exact) key opens).mono ?_)).trans
      (add_le_add le_rfl ((fixed_zero (sure_skip fun _ => id)).trans_le zero_le))
    rintro ⟨rec, w, l⟩ u
    by_cases luck : ∃ a, Lucky F.base (inner g) κ t rec (signersAt F r w) a
    · exact (PMF.coe_le_one ..).trans (le_add_right (fixed_one (u luck)).ge)
    · exact (fixed_zero ((sure_luck κ rec w).mono fun _ u v => luck (u.1 v))).trans_le zero_le
  have two : (Env.random Oracles.dist).Pr (after fun κ => inexact κ ∨ ¬ Short κ) ≤
      (Env.random Oracles.dist).Pr (after inexact) + (Env.random Oracles.dist).Pr (after fun κ => ¬ Short κ) := by
    refine random_le _ fun g => fixed_le (sure_all _ fun _ => fixed_le (sure_all _ fun κ => ?_))
    by_cases a : inexact κ
    · rw [fixed_one (p := pure (inexact κ)) a]; exact (PMF.coe_le_one ..).trans le_self_add
    by_cases b : Short κ
    · exact (fixed_zero (p := pure (inexact κ ∨ ¬ Short κ)) fun u => u.elim a (· b)).trans_le zero_le
    · rw [fixed_one (p := pure (¬ Short κ)) b]; exact (PMF.coe_le_one ..).trans le_add_self
  have three : (Env.random Oracles.dist).Pr (after inexact) ≤ ε + 2 ^ (-193 : ℝ) := (dealer_law _).trans_le
    (ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _))
      (Live.inexact_le (h.1.fits.2 r).2.1 (h.1.fits.2 r).2.2 (by simpa using h.1.pos r) pos right))
  have four := long_le (L := L) (kem := kem) E
  unfold honestExcused
  linarith
theorem honestLost : HonestLost := by
  obtain ⟨E, prf, κ, g₀, α, right, alike, draw, streams, passes, hashes, exact, scene⟩ := example_after
  let toy : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  have opened : Opened toy := fun _ _ _ => rfl
  refine ⟨E, toy, right, alike, opened, fun L => ?_⟩
  let F : Prims E L toy.CT := ⟨fun _ => 0, fun k x => match x with
    | .base x => prf k x
    | .pair .. | .tag _ | .point .. | .capsule .. | .coinKey .. | .stored .. | .draw _ _ .nonce _ | .draw _ _ .blinds _
    | .draw _ _ .bytes _ => 0⟩
  refine ⟨F, fun C S r t I msg h tol => ?_⟩
  let g : (z : Oracles) → z.Ans | .inl z => g₀ z | .inr _ => fun _ _ => 128
  have full (z) : g z ∈ (Oracles.dist z).support := by
    rcases z with z | z
    exacts [Graupel.Control.law_full g₀ z, PMF.mem_support_uniformOfFintype _]
  have same : Live.named F.base 0 = ⟨fun _ => 0, prf⟩ := congrArg (Primitives.mk · _) (funext fun x => by cases x <;> rfl)
  obtain ⟨a, inside⟩ := h.2.2.2.2.1
  have good j (mj : j ∈ t.signers) : j.val < L.n r ∧ j ∉ (∅ : Finset Party) := ⟨(h.2.2.2.1 j mj).1, notMem_empty _⟩
  obtain ⟨k, m, rings⟩ := (sure_rings (L := L) (g := g) opened).may.exists
  have dealt : Graupel.Control.May g dealer (· = κ) := May.via (a := g₀) (fun _ => rfl) draw
  obtain ⟨_, rfl, key, opens⟩ := Live.May.meets dealt (sure_keyed.and sure_dealer)
  rw [honestExcused, success_noted]
  refine Graupel.Control.chance_pos _ full ?_
  simp only [dealtThen, Text.serve_then, LawfulMonad.bind_assoc]
  refine rings.next (dealt.next ⟨0, PMF.mem_support_uniformOfFintype _, Sure.may ((sure_bind (p := Prog.serve (host F) _ _)).2
    (((sure_excused h tol m (.inr fun _ => rfl) alike (exact ..) key opens).and
      (plays_hosted (plays_movedFirst h m (.inr fun _ => rfl)))).mono ?_))⟩)
  rintro ⟨rec, w, l⟩ ⟨u, x, b, K, ⟨log, _, shared⟩, near, rfl, ⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩⟩
  · exact (fails (streams id ▸ passes :)).elim
  refine u ⟨a, ?_⟩
  obtain ⟨blk, u, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
  rw [show inner g (.streams id) = α from streams id] at eb
  obtain ⟨y, pick⟩ : ∃ y, rec.picks a = some y := by
    refine Option.isSome_iff_exists.1 ?_
    rw [show rec.picks a = _ from picks, Option.isSome_map, Live.offsetOf, Option.isSome_map]
    exact Live.firstGood_some (hashes _)
  obtain ⟨v', value⟩ : ∃ v', rec.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
  obtain ⟨formed, -, -, -⟩ := told.scene' (v' := v') (α := α) h.2.2.1 good pick fun j m => ⟨made j m, eb⟩
  refine ⟨y, pick, v', value, _, α, view, fun j m => ⟨eb, _, told.run j m, ?_⟩, scene _ _ _ rfl rfl (same ▸ formed)⟩
  dsimp only
  rw [made j m, pick]
  rfl
end Graupel.Reshare.Strong.Control.Dealt
