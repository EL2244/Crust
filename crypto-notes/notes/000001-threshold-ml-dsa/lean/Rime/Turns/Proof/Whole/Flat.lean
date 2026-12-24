import Rime.Proof.Sessions.Box
import Rime.Turns.Proof.Whole.Box
import Rime.Turns.Proof.Whole.Final
/-! # The third win: uniform masks, masked sums, and the step to the box -/
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Turns.Whole
open Classical Function Shared.Games Shared.GamesRime Common Rime.Share
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (B : Share.Player ρ W)

section Masks
open Rime.Share.Mk
def finM (even : Bool) (o : Dealt.Output) (s : Share.State ρ W × Tb ρ W) : ℝ≥0∞ :=
  lazy (Low.law even) (final (Share.masked inner) true o s.1) s.2 true
theorem final_same (μ μ' : Masking ρ W) (sharp o s) : final (Share.masked μ) sharp o s = final (Share.masked μ') sharp o s := rfl
theorem valued_stored (T : Tools) (even : Bool) (μ : Masking ρ W) :
    ENNReal.ofReal ((stored C' even (Share.masked μ) true).chance B) = avg (lazyT (Low.law even) begin fun _ => none) fun y =>
      Hop.val (Mk.hostL C' even μ) (finM even) (B y.1.1) (y.1.2, y.2) := by
  have e := (T.plays.1 _ · (Low.Ans (ρ := ρ) (W := W)) |>.1)
  have h : (stored C' even (Share.masked μ) true).law = Mk.hostL C' even μ := by
    funext x s; exact congrArg (fun p => (lazyT (Low.law even) p s.2).map _) (e _ _)
  have f : (stored C' even (Share.masked μ) true).fin = finM even := by
    funext o s; exact congrArg (fun p => lazy (Low.law even) p s.2 true) (e _ _)
  rw [T.valued, h, f]
  exact congrArg (fun p => avg (lazyT (Low.law even) p fun _ => none) _) (e _ _)
theorem final_calls (o) (s : Share.State ρ W) : Law.Calls Mk.isMk (final (Share.masked inner) true o s) 0 :=
  Law.calls_map.2 ((calm_closing ..).calls _)
theorem evens (T : Tools) (a : ℝ) (ha : 1 < a) : (stored C' false (redrawn true) true).chance B ≤
    maskMoment a ^ (Share.drawn ρ W / a) * (stored C' true (redrawn true) true).chance B ^ (1 - 1 / a) := by
  have p : 0 < maskMoment a := one_pos.trans_le (one_le_mask ha)
  have θ : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have θ' : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [← masked_inner, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Real.rpow_nonneg (chance_nonneg' _ _) _)),
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (chance_nonneg' _ _) θ.le,
    valued_stored C' B T, valued_stored C' B T, lazyT_same begin_calls false true]
  have f : finM (ρ := ρ) (W := W) false = finM true := by
    funext o s; simp only [finM, lazy_eq_map, lazyT_same (final_calls o s.1) false true]
  refine le_trans ?_ (mul_le_mul_right ((T.renyi a ha).2.2.2.1 _ _ _ _ θ θ') _)
  rw [avg, avg, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ (lazyT (Low.law true) (begin : L ρ W _) fun _ => none).support
  swap; · rw [(PMF.apply_eq_zero_iff _ y).2 hy]; simp
  rw [mul_left_comm, f]
  refine mul_le_mul_right ((((T.renyi a ha).2.2.2.2 _ _ _ _ _ _ (charge a) (fun s => InvT s.1 s.2) (fun x s h r hr => ?_)
    (fun x s _ => moment_host ha C' x s) _ (B y.1.1) (y.1.2, y.2) (fun _ _ => PMF.coe_le_one _ _) (invT_begin y hy)).2
    (Real.log (maskMoment a) * Share.drawn ρ W) fun t ht => ?_).trans (le_of_eq ?_)) _
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact invT_answer inner_keeps C' x h r' hr'
  · have l := Real.log_nonneg (one_le_mask ha)
    have : ((ρ.K * ρ.n : ℕ) * t.1.kept.signed.length : ℝ) ≤ Share.drawn ρ W := by
      exact_mod_cast (Nat.mul_le_mul_left _ (signed_le ht)).trans (le_of_eq (by rw [Share.drawn]; ring))
    exact (sub_le_self _ (by unfold charge; positivity)).trans (mul_le_mul_of_nonneg_left this l)
  · rw [Real.rpow_def_of_pos p, mul_div_assoc]; rfl
theorem fin_dead (o) (s : Share.State ρ W × Tb ρ W) (d : ¬ s.1.kept.Apart) : finM true o s = 0 := by
  have : Leaves (· = false) (final (Share.masked inner) true o s.1) :=
    leaves_map' (leaves_weaken ((calm_closing ..).later _) fun r y => by simp [not_apart y.2 d])
  rw [finM, lazy_eq_map, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  simpa [e] using leaves_of_path this r hr
theorem fin_put (o) (s : Share.State ρ W) (T σ) : finM true o (s.put σ, strip T) = finM true o (s, T) := by
  have : final (Share.masked inner) true o (s.put σ) = final (Share.masked inner) true o s := by
    simp only [final, State.put, (calm_closing ..).frame, Functor.map_map]; rfl
  simp only [finM, lazy_eq_map, this]
  rw [show lazyT _ _ (strip T) = _ from run_strip (final_calls o s) T, PMF.map_comp]; rfl
theorem flats (T : Tools) : (stored C' true (redrawn true) true).chance B ≤ (stored C' true Share.flat true).chance B := by
  rw [← masked_inner, ← masked_summed, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg' _ _), valued_stored C' B T, valued_stored C' B T]
  refine Share.avg_le_avg _ fun y hy => val_le_dead Mk.Rel (fun s => ¬ s.1.kept.Apart) fin_dead (fun x s d r hr => ?_)
    (fun o s s' h => ?_) (Mk.host_le C') _ _ _ ⟨invT_begin y hy, fun _ _ => none, ?_⟩
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact not_apart (leaves_of_path (Mk.answer_log C' x s.1) r' hr') d
  · obtain ⟨-, σ, rfl, -⟩ := h; exact (fin_put o s.1 s.2 σ).ge
  · have e : y.1.2.kept = .empty := leaves_of_path (P := fun r : _ × Share.State ρ W => r.2.kept = .empty) (leaves_map _ fun _ => rfl) y hy
    have n (z) : y.2 z = none := avoid_keeps (z₀ := z) (p := begin) (fun _ _ _ _ _ _ => trivial) y hy
    refine ⟨Prod.ext ?_ (funext fun z => by simp [strip, n]), ⟨0, 0, 0, 0, fun _ => none⟩, .inr (by rw [e]; rfl),
      ⟨fun _ => none, ⟨by simp, fun x h => by simp [Tb.at, n] at h⟩, by simp⟩, by simp⟩
    rw [State.put, show y.1.2.kept.put (fun _ _ => none) = y.1.2.kept by rw [e]; rfl]
end Masks

section Box
open Rime.Share.Box Finset
variable {g : Table ρ W}
/-- A content whose picks are made belongs to a session that all its honest signers bound on one message. -/
theorem picked_of {s a t G} (inv : Share.Inv g s) (tie : Box.Tie g s a t) (hG : s.base.group = some G) {K : Kept ρ W} (grown : Grown g s.kept K)
    (A : K.Apart) {msg x : Bytes} (hx : x.take 64 = take 64 (g.f (muIn g.f G.pk msg)))
    (seen : (Low.f (muIn g.f G.pk msg), head (g.f (muIn g.f G.pk msg))) ∈ K.log) (win : ¬ Complete s.base.log msg) :
    ∀ b ∈ t.contents, picked b x := by
  intro b hb hp h
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hb
  have hm' : m < a.entries.length := tie.length ▸ hm
  have both := tie.both G hG m _ _ (List.getElem?_eq_getElem hm') (List.getElem?_eq_getElem hm)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  refine win ⟨t.contents[m].S, a.entries[m].ct, fun j hj hC => ?_⟩
  obtain ⟨tok, c, o, e⟩ := both.bound j ((both.picks p hp).1 j (mem_sdiff.2 ⟨hj, hC⟩))
  obtain ⟨hS, hmu, -⟩ := both.opened j tok c o e
  obtain ⟨-, -, -, -, -, -, msg', note, mu, logged⟩ := (inv.named G hG).2.2.2.2.opened j tok c o
  rw [hS, ← e, ← same_msg A (grown.mem logged) seen (mu.symm.trans (hmu.symm.trans (h.symm.trans hx)))]
  exact note
/-- No seed opens the digest of a state that has not revealed, if marks are distinct. -/
theorem unopened {s : Share.State ρ W} {G} (inv : Share.Inv g s) (hG : s.base.group = some G) {p : Place ρ × Seed} {d}
    (w : waits (s.links p.1) = some d) (e : (readAt g s.kept.cells (.commit G.gid p.1.1 p.2)).1 = d) :
    ¬ (looked g (.commit G.gid p.1.1 p.2) s.kept).Apart := fun A => by
  have U := (inv.named G hG).2.2.2.2
  obtain ⟨u, a, l, rfl⟩ : ∃ u a, (s.links p.1).other = some ((u, a), none) ∧ a.cm = d := by
    unfold waits at w; split at w
    · next a h => exact ⟨a.1, a.2, h, Option.some.inj w⟩
    · cases w
  obtain ⟨m, -, -, -, fresh, -⟩ := U.link p.1.1 p.1.2 u a none l
  have gr := grown_looked g (.commit G.gid p.1.1 p.2) s.kept
  rcases c : s.kept.cells ((G.gid, p.1.1), p.2) with _ | v
  · have m' : (Low.s (.commit G.gid p.1.1 p.2), a.cm) ∈ (looked g (.commit G.gid p.1.1 p.2) s.kept).log := by
      simp only [readAt, c, Option.getD_none] at e
      simp [looked, Kept.written, c, Kept.note, Table.value, Share.mark, e]
    cases A _ (gr.mem m) _ m' rfl
  · obtain ⟨i, b, x, o, -, rfl⟩ := U.cells _ _ c
    simp only [readAt, c, Option.getD_some] at e
    exact fresh rfl (List.mem_map.2 ⟨_, o, Low.tok.inj (A _ (gr.mem (U.opened _ _ _ o).1) _ (gr.mem m) e)⟩)
theorem fixed_closing (o) (s : Share.State ρ W) : ∃ b K, Grown g s.kept K ∧
    fixed g (closing Share.flat o s.base (fun x => waits (s.links x)) s.kept) = .pure (b, K) ∧ (b → K.Apart → Share.Inv g s → ¬ s.base.lost ∧
      ∃ G ∈ s.base.group, ∃ x ∈ Hop.eval g.f (pointOf call G.pk (format o.1 o.2.1) o.2.2.1), ¬ Complete s.base.log (format o.1 o.2.1) ∧
        (Low.f (muIn g.f G.pk (format o.1 o.2.1)), head (g.f (muIn g.f G.pk (format o.1 o.2.1)))) ∈ K.log) := by
  unfold closing
  split_ifs with lost
  · exact ⟨false, _, .refl g _, rfl, nofun⟩
  rcases hG : s.base.group with _ | G
  · exact ⟨false, _, .refl g _, rfl, nofun⟩
  simp only [Option.elim_some]
  rcases earlyRead (ρ := ρ) o.2.2.2 with _ | p
  · refine ⟨_, _, grown_heard g _ _, fixed_onF g (fun _ => rfl) (noDraw_forged noDraw_call ..) _, fun b _ _ => ⟨lost, G, rfl, ?_⟩⟩
    simp only [forged, eval_map, decide_eq_true_eq] at b
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b.2.1
    exact ⟨x, hx, b.2.2, mem_heard g (by rw [forged, asked_map]; exact (pointOf_spec hx).2) _⟩
  simp only [Option.elim_some, probe]
  rcases w : waits (s.links p.1) with _ | d
  · exact ⟨false, _, .refl g _, rfl, nofun⟩
  · refine ⟨_, _, grown_looked g _ _, ?_, fun b A inv => (unopened inv hG w (of_decide_eq_true b) A).elim⟩
    show fixed g (look (Share.masked summed) _ _ >>= _) = _
    rw [fixed_bind, fixed_look, PMF.pure_bind]; rfl
theorem final_dead {s : Share.State ρ W} (h : ¬ s.kept.Apart) (o) : fixed g (final Share.flat true o s) true = 0 := by
  obtain ⟨b, K, gr, e, -⟩ := fixed_closing (g := g) o s
  rw [final, fixed_map, e, PMF.pure_map]
  simp [show ¬ K.Apart from fun a => h (gr.apart a)]
theorem last_le (o s a t) (inv : Share.Inv g s) (tie : Box.Tie g s a t) :
    fixed g (final Share.flat true o s) true ≤ fixed g.f (ends (format o.1 o.2.1, o.2.2.1) t) true := by
  obtain ⟨b, K, gr, e, k⟩ := fixed_closing (g := g) o s
  rw [final, fixed_map, e, PMF.pure_map, PMF.pure_apply]
  split_ifs with h
  swap; · exact bot_le
  simp only [Bool.not_true, Bool.false_or, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨lost, G, hG, x, hx, win, seen⟩ := k h.1 h.2 inv
  obtain ⟨hA, hrho, himg, -⟩ := inv.named G hG
  have pk : (⟨t.rho, t.A, high (∑ C, G.img C)⟩ : PK) = G.pk := by rw [tie.rho.2, tie.A.2, ← hA, ← hrho]; rfl
  simp only [Option.elim, ends, tie.img.2, himg, pk, fixed_map]
  rw [fixed_eval g.f (noDraw_pointOf noDraw_call ..), PMF.pure_map, PMF.pure_apply, if_pos]
  exact (decide_eq_true ⟨tie.lost ▸ lost, x, hx, picked_of inv tie hG gr h.2 (pointOf_spec hx).1 seen win⟩).symm
theorem steps (g j) : ∀ x, Box.Step C' g j x
  | .s x => step_s x | .f y => step_f y | .tries => step_tries | .deal im => step_deal im | .load i E k => step_load i E k
  | .name gid vs => step_name gid vs
  | .request i l free .offer => step_request (asked_offer i l free)
  | .request i l free (.commit u salt) => step_request (asked_commit i l free u salt)
  | .request i l free (.reveal u S cms sealed ctx M) => step_request (asked_reveal i l free u S cms sealed ctx M)
  | .request i l free (.sign u sd) => step_sign i l free u sd
theorem val_le (j : Bytes → Out) (p : Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output) {s a b} (h : Share.Inv g s) (x : Box.Tie g s a b) :
    Hop.val (fun x s => fixed g (Share.answer C' Share.flat x s)) (fun o s => fixed g (final Share.flat true o s) true) p s ≤
      Hop.val (Box.right C' g j) (fun o s => fixed g.f (ends (format o.1 o.2.1, o.2.2.1) s.2) true) p (a, b) := by
  refine val_le_dead (fun s (t : Share.Above ρ W × BS ρ W) => Share.Inv g s ∧ (s.kept.Apart → Box.Tie g s t.1 t.2)) (fun s => ¬ s.kept.Apart)
    (fun o s d => final_dead d ..) (fun x s d r hr a => d (apart_of_answer summed_keeps C' x r hr a)) ?_ ?_ p s (a, b) ⟨h, fun _ => x⟩
  · intro o s t r
    by_cases A : s.kept.Apart
    · exact last_le o s t.1 t.2 r.1 (r.2 A)
    · rw [final_dead A]; exact bot_le
  · intro x s t F F' r dead le
    by_cases A : s.kept.Apart
    swap
    · rw [Share.avg_zero _ fun y hy => dead y.1 y.2 fun a => A (apart_of_answer summed_keeps C' x y hy a)]; exact bot_le
    refine le_trans (Share.avg_le_avg _ (g := fun y => if Live g y.2 then F y else 0) fun y hy => ?_)
      (steps C' g j x s t.1 t.2 _ F' ⟨r.1, A⟩ (r.2 A) (fun y s' n => if_neg n) fun y s' a' t' tie => ?_)
    · split_ifs with l
      · exact le_rfl
      · exact (dead y.1 y.2 fun a => l ⟨inv_answer summed_keeps C' x r.1 y hy, a⟩).le
    · split_ifs with l
      · exact le y s' (a', t') ⟨l.1, fun _ => tie l⟩
      · exact bot_le
def lastJ (o : Dealt.Output) (s : Share.Above ρ W × BS ρ W) : J ρ W Bool := second (ends (format o.1 o.2.1, o.2.2.1) s.2)
theorem boxes (T : Tools) : (stored C' true Share.flat true).chance B ≤ (tries C').chance ((toSums C').run B) := by
  rw [show (tries C').chance ((toSums C').run B) = (Game.on (laws (Low.law true) fun _ => unif Out) (firstJ C') (hostJ C') lastJ).chance B from
      comp_on (toSums C') (fun _ => unif Out) opening (Sums.answer C') ends B,
    stored, ← on_via (ν' := laws (Low.law true) fun _ => unif Out) route
    (fun p => T.tables.1 _ _ _ _ _ _ _ place back p place_injective fun z => by cases z <;> exact PMF.map_id _), chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_of _ fun t => ?_)
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run, fixed_route]
  have er : (fun x s => fixed t (hostJ C' x s)) = Box.right C' (pull t) fun y => t (.inl (.f y)) := by
    funext x s; exact (fixed_map ..).trans (congrArg _ (fixed_under t C' _ _))
  have inv := inv_begin (g := pull t)
  rw [fixed_begin] at inv
  simp only [er, lastJ, fixed_second, fixed_firstJ, fixed_begin, avg_bind, avg_map]
  refine le_of_le_of_eq ?_ (mean_unif_prod _).symm
  refine Share.avg_le_avg _ fun rho h₁ => Share.avg_le_avg _ fun A h₂ => Share.avg_le_avg _ fun ks h₃ => ?_
  refine (fixed_run t _ (fun o s => (final Share.flat true o s).via route) _ _).trans_le ?_
  simp only [fixed_route]
  refine val_le C' _ _ (inv ((rho, A, fun j => (W.identity.gen (ks j)).1), _) ?_) (tie_start _ rho A ks)
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨rho, h₁, A, h₂, ks, h₃, rfl⟩
end Box
end Rime.Turns.Whole
