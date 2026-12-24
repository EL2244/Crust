import Ml87.Nilas.Proof.UHandsReveal
import Ml87.Nilas.Proof.UHandsCommitStep
-- A copy of `Nilas.Proof.UHandsOpen` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the Open of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α : Type}

/-- An Open of run `u` on the box, with run `u`'s handles deferred. -/
theorem box_open (g : Table P I) {u : ℕ} (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms)
    {s : Held P I} {r : Run I.PK P.b} (hr : s.2.runs u = some r) (hp : r.p ∉ s.2.corrupt) (b : Box P U) :
    leftAt g (ofRun P U u) (boxHost P I U (.open u S ds salt sum terms) s) b =
      (left g u ((«open» P S ds salt sum terms r).via (routeOwn P I U)) b).bind fun y => match y.1.1 with
        | .ok _ => (left g u (notes P I U (.share r.h) S ds) y.2).bind fun z =>
            (left g u (showShareBox P I U u y.1.2 s) z.2).map fun q => ((.ok q.1.1, q.1.2), q.2)
        | .error e => .pure ((.error e, s.put u y.1.2), y.2) := by
  simp only [boxHost, hr, if_neg hp]
  rw [leftAt_mine, left_bind]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨⟨e, r1⟩, b1⟩ := y
  cases e with
  | ok a => rw [left_bind]; exact congrArg _ (funext fun z => left_map ..)
  | error e => rfl
/-- A refused move of run `u` that may have lost the box. -/
theorem follows_box {n u : ℕ} {ρ : Type} {dL dR : Desk P I U} {tL tR : Signers P} (R : Same n u γ dL dR tL tR) (rp : ρ)
    (L : Prop) (hL : ¬ L → ¬ dL.b.lost) :
    Follows n u γ (.pure (rp, dL.after dL.s { dL.b with lost := L }, tL)) (.pure (rp, dR.after dR.s { dL.b with lost := L }, tR)) := by
  by_cases l : L
  · exact follows_lost fun y hy => by
      rw [PMF.mem_support_pure_iff] at hy; subst hy; exact after_lost R.fair.1 (.inl l)
  have e : ({ dL.b with lost := L } : Box P U) = dL.b := by
    have : L = dL.b.lost := propext ⟨fun k => (l k).elim, fun k => ((hL l) k).elim⟩
    rw [this]
  rw [e]
  have := follows_unmade (eL := (dL, tL)) (eR := (dR, tR)) R rp
  rw [← R.box] at this
  exact this
/-- The close of an Open of run `u`, given the new records, the box and signer `u`'s key. -/
theorem open_close {n u : ℕ} {ρ : Type} {dL dR : Desk P I U} {tL tR t : Signers P} (R : Same n u γ dL dR tL tR)
    {r qL qR : Run I.PK P.b} (hL : dL.s.2.runs u = some r) (rp : ρ) {sL sR : Held P I} {b bR : Box P U} (eb : bR = b)
    (hsL : sL = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (some qL) }))
    (hsR : sR = (dR.s.1, { dR.s.2 with runs := update dR.s.2.runs u (some qR) })) (w : wipe qR = wipe qL)
    (later : r.Later qL) (good : qL.Good P) (mk : r.made ≤ qL.made) (used : b.used = dL.b.used)
    (made : ∀ h v, b.made h = some v → dL.b.made h = some v) (known : ∀ e ∈ dL.b.known, e ∈ b.known) (wr : CellsKnown b)
    (t1 : t.1 = tR.1) (t2 : t.2.table = tR.2.table ∧ t.2.next = tR.2.next ∧ t.2.shifts = tR.2.shifts)
    (t3 : ∀ ℓ, ℓ ≠ u → t.2.slots ℓ = tR.2.slots ℓ) {T : Vec 8 Fq} {st D} (hst : t.2.slots u = some (.real st))
    (lv : LiveU (tableOf γ tL.2.table) u dL.s.1.1 qL b (some T) (dR.slots u) (dR.mus u) st D) :
    Follows n u γ (.pure (rp, dL.after sL b, tL))
      (.pure (rp, (⟨dR.s, dL.b, dR.grp, update dR.keys u (some T), dR.slots, dR.mus, dR.flag⟩ : Desk P I U).after sR bR, t)) := by
  subst eb
  obtain ⟨rR0, -, -, sR0, -⟩ := R.pair hL
  have hsR' : sR = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (some qR) }) := by
    rw [hsR, sR0]; simp only [update_idem]
  by_cases lost : bR.lost ∨ Twins sL.2
  · exact follows_lost fun y hy => by
      rw [PMF.mem_support_pure_iff] at hy; subst hy; exact raise_lost _ lost (by rw [R.fair.1]; nofun)
  have aL : dL.after sL bR = { dL with s := sL, b := bR } := if_neg fun e => lost e.2
  have aR : (⟨dR.s, dL.b, dR.grp, update dR.keys u (some T), dR.slots, dR.mus, dR.flag⟩ : Desk P I U).after sR bR = { dR with s := sR, b := bR, keys := update dR.keys u (some T) } :=
    if_neg fun e => lost (e.2.imp id fun z => by subst hsL; rw [hsR'] at z; exact twins_put (G := dL.s.2) w _ _ z)
  rw [aL, aR]
  refine follows_pure rfl (.inr (.inr (same_putU R hL _ _ t (rL' := qL) (rR' := qR) (by rw [hsL]) (by rw [hsL]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [hsL]) (by simp only [hsL, hsR', update_idem]) w ⟨later.p, later.L, later.i, later.h⟩ rfl ⟨rfl, rfl⟩
    (fun ℓ ne => ⟨rfl, update_of_ne ne ..⟩) R.slots R.mus R.fair t1 t2 t3
    (made_put R.made hL later (by rw [hsL]) rfl made known) (fun z => lost (.inr z)) ?_ good wr ⟨st, D, hst, ?_⟩)))
  · subst hsL; exact used ▸ used_put R hL mk
  · subst hsL; simpa only [update_self] using lv
/-- **The Open of run `u`.** The left box shows run `u`'s share; on the right signer `u` takes the same share at its key's
request, and the cell takes the pad that the share gives. -/
theorem onStep_open (n u : ℕ) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms)
    (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2) {r : Run I.PK P.b} (hL : eL.1.s.2.runs u = some r) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.open u S ds salt sum terms) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.open u S ds salt sum terms) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R hL ⊢
  have wr := R.written
  have gd := (R.good u r hL).2
  obtain ⟨r', hR, w, sR, hp, inG, -⟩ := R.pair hL
  have hp' : r'.p ∉ dR.s.2.corrupt := by rw [← R.state.2.1, show r'.p = r.p from (congrArg Run.p w :)]; exact hp
  obtain ⟨st, hst, -, live⟩ := R.signer
  obtain ⟨D, lv⟩ := live r hL
  generalize hg : tableOf γ tL.2.table = g at lv
  obtain ⟨L, el, er, cl⟩ := left_both (g := g) (u := u) (m := fun x => x.map fun _ => 0) (open_wipe S ds salt sum terms)
    (noDraw_open S ds salt sum terms) w dL.b
  obtain ⟨same, wq⟩ := both (o := seen g dL.b.cells) (m := id) (m' := fun x => x.map fun _ => 0) (open_wipe S ds salt sum terms) w
  rw [stepAt_eq, stepAtL_eq]
  simp only [host, hL, hR, show ¬ (u + 1 ≤ u) by omega, false_and, if_false, le_refl, inG, hp', not_false_eq_true,
    and_self, if_true]
  rw [runAt_plain _ (manyHost_hash _), hg, box_open g S ds salt sum terms hL hp, el, PMF.pure_bind]
  unfold openTarget
  rw [runAt_bind, runAt_boxed γ (manyHostL_hash _), leftAt_code (u := u), ← R.table, hg, ← R.box, er, PMF.pure_map,
    PMF.pure_bind]
  dsimp only
  have kp := leaves_fixed (seen g dL.b.cells) (keeps_open S ds salt sum terms r) _
    (by rw [fixed_eval _ (noDraw_open S ds salt sum terms r), PMF.mem_support_pure_iff])
  generalize hx : Hop.eval (seen g dL.b.cells) («open» P S ds salt sum terms r) = x at same wq kp ⊢
  generalize hx' : Hop.eval (seen g dL.b.cells) («open» P S ds salt sum terms r') = x' at same wq ⊢
  rcases eval_open (seen g dL.b.cells) S ds salt sum terms r with ⟨e, he⟩ | ⟨ho, set, len, own, he⟩ <;> rw [hx] at he <;>
    subst he
  · have e' : x'.1 = .error e := refused same
    have r2 : x'.2 = r' := by
      rcases eval_open (seen g dL.b.cells) S ds salt sum terms r' with ⟨e'', he''⟩ | ⟨-, -, -, -, he''⟩ <;> rw [hx'] at he''
      · rw [he'']
      · rw [he''] at e'; cases e'
    dsimp only
    rw [e', r2]
    simp only [runAt_pure, PMF.pure_map]
    rw [held_same hL, held_same hR]
    exact follows_box R _ L fun k => (cl k).1
  · obtain ⟨ho', -, -, own', he'⟩ : r'.opened = none ∧ SignerSet P.T r'.L S r'.i ∧ ds.length = P.T ∧
        ds[r'.place S]? = some r'.cm ∧ x' = (.ok r'.op, { r' with opened := some ⟨S, ds, salt, sum, terms,
          seen g dL.b.cells (.key r'.h S ds salt terms), seen g dL.b.cells (.turn (seen g dL.b.cells (.key r'.h S ds salt terms)))⟩ }) := by
      rcases eval_open (seen g dL.b.cells) S ds salt sum terms r' with ⟨e'', he''⟩ | ⟨a1, a2, a3, a4, he''⟩ <;> rw [hx'] at he''
      · rw [he''] at same; cases same
      · exact ⟨a1, a2, a3, a4, he''⟩
    subst he'
    have rh : r'.h = r.h := (congrArg Run.h w :)
    have ri : r'.i = r.i := (congrArg Run.i w :)
    have rc : r'.cm = r.cm := (congrArg Run.cm w :)
    have rpl : r'.place S = r.place S := by unfold Run.place; rw [ri]
    simp only [rh, ri, rc, rpl]
    obtain ⟨N, en, n1, n2⟩ := left_notes g u (.share r.h) S ds { dL.b with lost := L }
    rw [en, PMF.pure_bind]
    rw [runAt_bind, runAt_map, runAt_boxed γ (manyHostL_hash _), leftAt_notes _ u, ← R.table, hg, en]
    simp only [PMF.pure_map, PMF.pure_bind, rh]
    obtain ⟨⟨h0, eh, made⟩, t0, k0, -⟩ := lv.closed ho
    have made2 : ({ dL.b with noted := N, lost := L } : Box P U).made h0 = some ⟨.share r.h r.i, r.cm, shareBody dL.b u, P.share,
        image dL.s.1.1.2⟩ := made
    unfold showShareBox
    rw [left_bind, left_show g u eh made2]
    rw [runAt_bind, runAt_othersShare _ tL.2.table, PMF.pure_bind, runAt_bind, signer_step hst]
    have k1 : (seen g dL.b.cells (Point.key r'.h S ds salt terms) : Dig) = seen g dL.b.cells (Point.key r.h S ds salt terms) := by
      rw [rh]
    simp only [Many.lateStepWith, t0, if_true, Many.stepWith, k1, rh, rpl, R.matrix.2, ← R.table, hg]
    simp only [left_pure, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def, fixed_bind, fixed_pure,
      fixed_draw', PMF.map_comp]
    refine Follows.bind P.share fun sh _ => ?_
    unfold showAs
    simp only [runAt_bind, runAt_sample, runAt_pure, PMF.bind_map, PMF.map_bind, PMF.pure_bind, Function.comp_def, PMF.pure_map]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine Follows.bind (unif Seed) fun nn _ => ?_
    simp only [PMF.pure_map, Option.getD_some]
    have k2 : (seen g dL.b.cells (Point.turn (seen g dL.b.cells (Point.key r'.h S ds salt terms))) : Fin 128 → ZMod 512) =
        seen g dL.b.cells (Point.turn (seen g dL.b.cells (Point.key r.h S ds salt terms))) := by rw [rh]
    simp only [k1, k2, rh, ri, eh, Option.elim, add_sub_cancel_right, image_rotP, rot_neg_rot]
    rw [show shareBody (⟨dL.b.used, dL.b.made, dL.b.known, N, dL.b.cells, L⟩ : Box P U) u = shareBody dL.b u from rfl]
    have e1 := congrArg Run.nonces w
    have e2 := congrArg Run.spent w
    obtain ⟨s', op', ns, sp, rfl, hns⟩ := wipe_cases w
    have nn0 : ∀ k e, r.nonces k = some e → False := fun k e c => by
      obtain ⟨-, o, c', -⟩ := lv.nonces k e c; rw [ho] at c'; cases c'
    apply open_close (D := D) R hL
    case hsL => exact rfl
    case hsR => exact rfl
    case hst => exact update_self ..
    case eb => exact rfl
    case later => exact ⟨rfl, rfl, rfl, rfl, (fun o c => by rw [ho] at c; cases c), fun t c => c⟩
    case mk => exact le_rfl
    case used => exact rfl
    case t1 => exact R.matrix.2.symm
    case t2 => exact ⟨R.table, rfl, rfl⟩
    case t3 => exact fun ℓ ne => update_of_ne ne ..
    case w =>
      simp only [wipe] at e1 e2 ⊢
      rw [e1, e2]
    case good => exact kp.2 gd
    case made =>
      intro h v m
      by_cases e : h = h0
      · subst e; cases (update_self ..).symm.trans m
      · exact (update_of_ne e ..).symm.trans m
    case known => exact fun e m => .tail _ m
    case wr =>
      intro x' n' dg pd c
      by_cases e : (x', n') = (Label.share r.h r.i, nn)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        cases (update_self ..).symm.trans c; exact .head _
      · exact .tail _ (wr x' n' dg pd ((update_of_ne e ..).symm.trans c))
    case lv =>
      rw [hg]
      refine LiveU.mk (fun c => nomatch c) (fun o c => ?_) (fun k e c => (nn0 k e c).elim)
        (fun k _ e _ c => (nn0 k e c).elim) lv.unused lv.light lv.ledger lv.early (fun k e _ c => (nn0 k e c).elim)
      cases c
      refine ⟨own, rfl, rfl, n2, shareBody dL.b u - image dL.s.1.1.2 sh, fun j d => padNext g
        (⟨dL.b.used, dL.b.made, dL.b.known, N, dL.b.cells, L⟩ : Box P U) (.share r.h j) d, .head _, fun x m ne => ?_, ?_, rfl,
        fun t c => by rw [k0] at c; cases c⟩
      · exact (padNext_ok _ _ _).cons rfl fun c => ne (Label.share.inj c).2.symm
      · refine congrArg some ?_
        dsimp only [Run.place]
        rw [rot_sub]
        exact (by intros; abel : ∀ a b c d : Vec 8 Fq, a + (b - c - d) = b - c - (d - a)) _ _ _ _
end Nilas.U.Hands
