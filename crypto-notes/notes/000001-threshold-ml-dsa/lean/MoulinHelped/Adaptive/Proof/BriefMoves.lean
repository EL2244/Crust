import MoulinHelped.Adaptive.Proof.BriefBuffer
import MoulinHelped.Adaptive.Proof.BriefLie
/-! # The box takes over the MAC keys and masks, and its flag shows a lie -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Caller Hosts boxL boxR)
open MoulinHelped.Adaptive.Gap
open scoped ENNReal
variable {G : Setup} {β σ : Type} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G}
  {b b' : Brief.Box G} {fl : Bool} {h h' : Held G}

section
omit [Bad]
theorem mean_ret (H : Hosts G σ) (r : β) (t : σ) (F : β × σ → ℝ≥0∞) : avg (lawWith H (.ret r : Caller G β) t) F = F (r, t) := Up.mean_pure ..
theorem mean_sample (H : Hosts G σ) (x : PMF β) (t : σ) (F : β × σ → ℝ≥0∞) :
    avg (lawWith H (sample x : Caller G β) t) F = avg x fun r => F (r, t) := Up.mean_map ..
theorem mean_ask (H : Hosts G σ) (x : Brief.Ask G) (k : Option Vals → Caller G β) (t : σ) (F : β × σ → ℝ≥0∞) :
    avg (lawWith H (.ask x k : Caller G β) t) F = avg (H x t) fun r => avg (lawWith H (k r.1) r.2) F := Up.mean_bind ..
end

/-! ## A loss and a split stay -/
def Void (y : Stage G × Brief.Box G) : Prop := y.1.2.lost = true ∨ y.1.2.s.Torn
theorem after_keeps {z : Bool} {H : Brief.Host G} {x : OnlineMove G} (k : Kind x) :
    ∀ r ∈ (lawWith H (after g z h k) b).support, h.s.Holds r.1.2.s := by
  intro r hr
  cases k with
  | plain y f =>
    rw [after, lawWith_map] at hr
    obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨ρ, m⟩ := late_mem m
    exact holds_answered (fits_fixedPad g ρ) y _ m
  | frees i v f =>
    rw [after] at hr
    rcases e : due h i with _ | e <;> rw [e] at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ .refl
    · obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact holds_entered y m'
  | idle v => exact (PMF.mem_support_pure_iff ..).1 hr ▸ .refl
theorem void_stays {z : Bool} {aim : Aim G} {H : Brief.Host G} (x : Move G) (y : Stage G × Brief.Box G) (d : Void y) :
    ∀ r ∈ (kernel g z aim H x y).support, Void r.2 := by
  obtain ⟨⟨w, h⟩, b⟩ := y
  intro r hr
  rw [kernel_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 m ▸ d
  | late y f =>
    rw [rest] at m
    split_ifs at m with l
    · obtain ⟨_, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨y, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
      exact .inl ((held_after g _ _ _ h y m₂).2.trans l)
    · rw [lawWith_map] at m
      obtain ⟨r, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact .inr ((after_keeps _ r m₁).torn (d.resolve_left l))
  | pass w' a κ f =>
    rw [rest] at m
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    split_ifs at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ .inl rfl
    · obtain ⟨_, -, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
      exact d

theorem guessed_less (W : Well w g s ds) (J : Tied g w s ds p γ b b') : (less s γ).Guessed ↔ s.Guessed := by
  have e : (less s γ).runs.filter (·.tests) = s.runs.filter (·.tests) := by
    rw [less, List.filter_map]
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    obtain ⟨ha, k⟩ := List.mem_filter.1 ha
    obtain ⟨C, hC, F⟩ := W.tidy.runs a ha
    have n : C.no = a.own.1 := (W.tidy.crowds.2 _ C hC).1
    have z := J.plain C (List.mem_of_getElem? hC) (by
      rw [← F.under.1.t]; change a.tests = true at k; revert k; unfold OnlineRun.tests; cases a.transcript.task <;> simp)
    rw [Gap.lower, ← n, z, Pi.zero_apply, sub_zero, n]; rfl
  exact ⟨(·.congr e.symm rfl), (·.congr e rfl)⟩

/-! ## A move at the runs -/
variable (lasts : Lasts) (caught : Caught) (hG : G.Ok) (W : Well w g s ds) (J : Tied g w s ds p γ b b') (flag : Watch g s (w.crowds ds) fl)
include lasts caught hG W J flag
theorem late_le (y : OnlineMove G) (Φ : (y.Reply × State G) × Brief.Box G → ℝ≥0∞) (Φ' : (y.Reply × State G) × Brief.Box G × Bool → ℝ≥0∞)
    (rel : ∀ r s' γ' e e' fl', Well w g s' ds → Tied g w s' ds p γ' e e' → Up.Among s s' → Watch g s' (w.crowds ds) fl' →
      Φ ((r, s'), e) ≤ Φ' ((r, less s' γ'), e', fl')) :
    avg (lawWith boxL (late g false s y) b) Φ ≤ avg (lawWith watched (late g true (less s γ) y) (b', fl)) Φ' := by
  have c := calm_of truth G g w s ds p γ b b' y hG W J
  have good (ρ r) (m : r ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad ρ)) y s)).support) :
      Well w g r.2 ds ∧ Up.Among s r.2 ∧ Onward s r.2 :=
    ⟨((kept_holds G g hG).2 w s ds W).2.2.2 y _ _ (fits_fixedPad g ρ) r m, (Up.answer_tidy W.tidy W.shorts hG _ (fits_fixedPad g ρ) y r m).2.2,
      (lasts G g s _ _ (fits_fixedPad g ρ)).1 y r m⟩
  have quiet (e : flightOf g s y = none) : avg (fixed g (State.answer mute y s)) (fun r => Φ (r, b)) ≤
      avg (fixed g (State.answer mute y (less s γ))) fun r => Φ' (r, b', fl) := by
    obtain ⟨-, r, s', γ', e1, e2, J'⟩ := c e
    obtain ⟨g1, g2, g3⟩ := good none (r, s') (e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    rw [e1, e2, Up.mean_pure, Up.mean_pure]
    exact rel _ _ _ _ _ _ g1 J' g2 (List.append_nil (w.crowds ds) ▸ flag.onward g3 fun j d m => .inl ((J.keys j d).1 ((J'.keys j d).2 m)))
  have lands_le {o o' : Flying G ⊕ State G} (Φ : (Response G × State G) × Brief.Box G → ℝ≥0∞) (Φ' : (Response G × State G) × Brief.Box G × Bool → ℝ≥0∞)
      (fo : flightOf g s y = o.getLeft?) (fo' : flightOf g (less s γ) y = o'.getLeft?)
      (quiet : flightOf g s y = none → avg (landing g (fixedPad none) o) (fun r => Φ (r, b)) ≤ avg (landing g (fixedPad none) o') fun r => Φ' (r, b', fl))
      (good : ∀ ρ, ∀ r ∈ (landing g (fixedPad ρ) o).support, Well w g r.2 ds ∧ Up.Among s r.2 ∧ Onward s r.2)
      (rel : ∀ r s' γ' e e' fl', Well w g s' ds → Tied g w s' ds p γ' e e' → Up.Among s s' → Watch g s' (w.crowds ds) fl' →
        Φ ((r, s'), e) ≤ Φ' ((r, less s' γ'), e', fl')) :
      avg (lawWith boxL (lands false o) b) Φ ≤ avg (lawWith watched (lands true o') (b', fl)) Φ' := by
    cases o with
    | inr s₁ =>
      have e := (c fo).1
      cases o' with
      | inl _ => cases e.symm.trans fo'
      | inr s₂ => exact (mean_ret ..).trans_le (((Up.mean_pure ..).ge.trans (quiet fo)).trans_eq ((Up.mean_pure ..).trans (mean_ret ..).symm))
    | inl F =>
      obtain ⟨e, hd, le⟩ := sending G g w s ds p γ b b' y F hG W J fo
      cases o' with
      | inr _ => cases e.symm.trans fo'
      | inl F' =>
        obtain rfl : F.less γ = F' := Option.some.inj (e.symm.trans fo')
        let cheat := Cheats b' (.inr ((F.less γ).call true))
        rw [lands, lands, mean_ask, mean_ask, watched, Up.mean_map]
        simp only [mean_ret]
        refine le_trans (Up.mean_mono _ (g' := fun r => if cheat ∧ r.1 = none then 0 else Φ (F.heard r.1, r.2)) fun r hr => ?_)
          (le _ (fun r => Φ' ((F.less γ).heard r.1, r.2, fl || decide cheat)) fun r e e' J' => ?_)
        · refine (if_neg fun ⟨⟨k, _⟩, n⟩ => ?_).ge
          have last : b'.last ((F.less γ).call true) = b.last (F.call false) := by rw [Brief.Box.last, J.tables.2]; rfl
          have : boxL (.inr (F.call false)) b = _ := if_pos (show (F.call false).holds (b.last (F.call false)) from last ▸ k)
          rw [this] at hr
          obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          cases n
        · dsimp only
          split_ifs with n
          · exact zero_le
          obtain ⟨g1, g2, g3⟩ := good r (F.heard r) (by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl)
          rw [heard_less]
          have g4 : Watch g (F.heard r).2 (w.crowds ds) fl := List.append_nil (w.crowds ds) ▸ flag.onward g3 fun j d m =>
            (List.append_nil (w.crowds ds)).symm ▸ logged_heard hG W fo r j d m
          refine rel _ _ _ _ _ _ g1 J' g2 ⟨g4.1, fun k => (Bool.or_eq_true_iff.1 k).elim g4.2 fun k => ?_⟩
          have k := of_decide_eq_true k
          obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (not_and.1 n k)
          exact caught G g w s ds p γ b b' y F v hG W J flag.1 fo k
  cases y with
  | fastSign n ts msg v =>
    exact lands_le Φ Φ' rfl rfl (by rw [← brief_lands, ← brief_lands]; exact quiet) (fun ρ => brief_lands g _ _ s .. ▸ good ρ) rel
  | fastNext n r v =>
    exact lands_le Φ Φ' rfl rfl (by rw [← onward_lands, ← onward_lands]; exact quiet) (fun ρ => onward_lands g _ _ s .. ▸ good ρ) rel
  | _ => exact (mean_sample ..).trans_le ((quiet rfl).trans_eq (mean_sample ..).symm)
omit lasts caught hG W J flag

variable (g) in
/-- The relation below the commit point: the right side holds the points less the dealt values, and its flag shows a lie on the left. -/
structure Beside (w : World G) (ds : List (Due G)) (p : Entries G) (h h' : Held G) (b : Brief.Box G) (b' : Brief.Box G × Bool) : Prop where
  alive : h.lost = false ∧ h'.lost = false
  well : Well w g h.s ds
  tied : ∃ γ, Tied g w h.s ds p γ b b'.1 ∧ h'.s = less h.s γ
  queued : Queued w ds p h h'
  flag : Watch g h.s (w.crowds ds) b'.2
theorem after_le (lasts : Lasts) (caught : Caught) (hG : G.Ok) (L : Beside g w ds p h h' b (b', fl)) {x : OnlineMove G} (k : Kind x)
    (Φ : (x.Reply × Held G) × Brief.Box G → ℝ≥0∞) (Φ' : (x.Reply × Held G) × Brief.Box G × Bool → ℝ≥0∞)
    (rel : ∀ r h h' e e', Beside g w ds p h h' e e' → Φ ((r, h), e) ≤ Φ' ((r, h'), e')) :
    avg (lawWith boxL (after g false h k) b) Φ ≤ avg (lawWith watched (after g true h' k) (b', fl)) Φ' := by
  obtain ⟨γ, J, e⟩ := L.tied
  cases k with
  | plain y f =>
    rw [after, after, lawWith_map, lawWith_map, Up.mean_map, Up.mean_map, e]
    exact late_le lasts caught hG L.well J L.flag y _ _ fun r s' γ' e e' fl' W' J' am fo =>
      rel _ _ _ _ _ ⟨L.alive, W', ⟨γ', J', rfl⟩, L.queued.plain am, fo⟩
  | frees i v f =>
    rw [after, after]
    rcases L.queued.due i with ⟨e1, e2⟩ | ⟨y, y', e1, e2, hy, wt, fresh⟩ <;> rw [e1, e2]
    · exact (mean_ret ..).trans_le ((rel _ _ _ _ _ L).trans_eq (mean_ret ..).symm)
    refine (mean_sample ..).trans_le (le_of_le_of_eq ?_ (mean_sample ..).symm)
    rw [Up.mean_map, Up.mean_map, e]
    refine release_tied L.well J wt fresh v _ _ fun r s' γ' m J' => ?_
    obtain ⟨W', came⟩ := release_well L.well wt fresh v _ m
    exact rel _ _ _ _ _ ⟨L.alive, W', ⟨γ', J', rfl⟩, L.queued.freed hy came, List.append_nil (w.crowds ds) ▸
      L.flag.onward ((lasts G g h.s _ _ (fits_fixedPad g none)).2 _ _ m) fun j d m => .inl ((J.keys j d).1 ((J'.keys j d).2 m))⟩
  | idle v => exact (mean_ret ..).trans_le ((rel _ _ _ _ _ L).trans_eq (mean_ret ..).symm)

variable (g) in
def Linked (y : Stage G × Brief.Box G) (y' : Stage G × Brief.Box G × Bool) : Prop :=
  ∃ ds p, y'.1.1 = { y.1.1 with committed := p } ∧ Beside g y.1.1 ds p y.1.2 y'.1.2 y.2 y'.2
theorem moves_of (lasts : Lasts) (caught : Caught) (shows : Shows) : Moves := by
  intro G g A hG
  rw [Brief.worth, val_caller, val_caller]
  refine val_le_alive (Linked g) Void (val_dead _ (fun a y d => ?_) void_stays) ?_ ?_ A _ _
    ⟨[], [], rfl, ⟨rfl, rfl⟩, (kept_holds G g hG).1,
      ⟨0, ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl⟩, Queued.start, nofun, nofun⟩
  · exact le_antisymm (((truePay_le g a y.1.2).trans (heldPay_le g a y.1.2)).trans_eq (if_pos d)) zero_le
  · rintro a ⟨⟨w, h⟩, b⟩ ⟨⟨w', h'⟩, b', fl⟩ ⟨ds, p, -, L⟩
    obtain ⟨γ, J, e⟩ := L.tied
    dsimp only at L J e ⊢
    split_ifs with k
    · exact (if_pos (shows G g w h.s ds hG L.well (L.flag.2 k))).le
    · refine (truePay_le g a h).trans_eq ?_
      show (if h.s.Guessed then 0 else lined g a (h.s, h.lost)) = if h'.s.Guessed then 0 else lined g a (h'.s, h'.lost)
      rw [e, L.alive.1, L.alive.2]
      exact if_congr (guessed_less L.well J).symm rfl ((cuts G g).1.seen a _ _ _ (seen_less L.well J)).symm
  rintro x ⟨⟨w, h⟩, b⟩ ⟨⟨w', h'⟩, b', fl⟩ F F' ⟨ds, p, e0, L⟩ live dead rel
  obtain ⟨γ, J, e⟩ := L.tied
  have W := L.well
  dsimp only at L J e e0 W
  subst e0
  obtain ⟨k1, k2, -⟩ := (kept_holds G g hG).2 w h.s ds W
  rw [kernel_eq, kernel_eq, show h'.s.takes = h.s.takes from e ▸ rfl, (parts G).2 w _ x p, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun y hy => ?_
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  rw [restOn, restOn, Up.mean_map, Up.mean_map]
  cases y with
  | said r w₁ =>
    refine (mean_ret ..).trans_le (le_of_le_of_eq ?_ (mean_ret ..).symm)
    exact rel r _ _ ⟨ds, p, rfl, L.alive, k1 w₁ fr.1 fr.2.1, ⟨γ, J.passed fr.2.1.passed, e⟩, L.queued.goes fr.2.1,
      Up.crowds_congr fr.2.1.passed ds ▸ L.flag⟩
  | late y f =>
    simp only [MoveOutcome.put, rest, L.alive.1, L.alive.2, Bool.false_eq_true, if_false]
    rw [lawWith_map, lawWith_map, Up.mean_map, Up.mean_map]
    exact after_le lasts caught hG L _ _ _ fun r h h' e e' L' => rel _ _ _ ⟨ds, p, rfl, L'⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have sane := ps.sane
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_rids I J.rids
    have len : p.length = w₁.committed.length := by simpa [ps.grows.passed] using congrArg List.length J.rids
    have cc := Up.crowds_congr ps.grows.passed ds
    simp only [MoveOutcome.put, rest, ps.run.2.2, Option.elim, look, ps.grows.passed, L.alive.1, L.alive.2, Bool.false_eq_true, false_or,
      show World.Sound Task.plan { w₁ with committed := p } a.transcript = w₁.Sound Task.plan a.transcript from rfl]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at R
      rw [if_pos c, if_pos c, mean_ret, mean_ret]
      have J' := J.passed ps.grows.passed
      refine rel _ _ _ ⟨ds, p, rfl, L.alive, R.well, ⟨γ, J', e⟩, ?_, cc ▸ L.flag⟩
      have := L.queued.add (ds' := []) hG (by rw [List.append_nil]; exact L.queued.goes ps.grows) (by rw [List.append_nil]; exact R.well)
        J'.rids ps.run ps.fresh.1
      rwa [List.append_nil] at this
    rw [if_neg c] at R sane
    rw [if_neg c, if_neg c]
    by_cases sd : w₁.Sound Task.plan a.transcript
    swap
    · rw [if_pos sd, mean_ret]
      exact (dead _ _ (.inl rfl)).trans_le zero_le
    have owes : w₁.Owes ds := by rw [World.Owes, ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts_holds G w₁ ds a κ I h.s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    have ready (aim π) : Ready (w₁.with I (w₁.added a κ aim π)) g h.s (ds ++ [w₁.due a κ h.s]) a κ I := by
      have := R sd aim π 0
      rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
        add_zero] at this
    rw [if_neg (not_not.2 sd), if_neg (not_not.2 sd), ← ps.grows.passed, len, mean_ask, mean_ask, watched, Up.mean_map]
    simp only [mean_sample, Up.mean_map, adds_eq _ index, adds_eq (w := { w₁ with committed := p }) _ index]
    refine firstly G g w w₁ h.s ds p γ b b' a κ I hG W J (fun t => live (.inr t)) ps (Option.not_isSome_iff_eq_none.1 c) sd ready
      (fun v e => F (f .quiet, (w₁.with I v, queue h ((w₁.with I v).entryAt I a κ)), e))
      (fun v e => F' (f .quiet, (World.with { w₁ with committed := p } I v,
        queue h' ((World.with { w₁ with committed := p } I v).entryAt I a κ)), e, fl || decide (Cheats b' (.inl w₁.committed.length))))
      fun aim π v' e₁ e₁' γ' J' same => ?_
    refine rel _ _ _ ⟨_, p ++ [(I, v')], rfl, L.alive, (ready aim π).well, ⟨γ', J', e.trans same.symm⟩,
      L.queued.add hG (L.queued.goes ps.grows).first (ready aim π).well J'.rids ps.run ps.fresh.1, ?_⟩
    rw [Up.crowds_with owes.length_eq, cc]
    have o := L.flag.onward (cs' := [Up.crowdOf (w₁.with I (w₁.added a κ aim π)) ds.length (w₁.due a κ h.s)]) (.refl _) fun _ _ => .inl
    exact ⟨o.1, fun k => o.2 ((Bool.or_eq_true_iff.1 k).resolve_right fun k => @of_decide_eq_true _ (propDecidable _) k)⟩
end MoulinHelped.Adaptive.Queue
