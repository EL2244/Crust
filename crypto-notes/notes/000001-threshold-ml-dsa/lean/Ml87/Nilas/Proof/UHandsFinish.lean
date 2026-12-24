import Ml87.Nilas.Proof.UHandsPads
import Ml87.Nilas.Proof.UPre
-- A copy of `Nilas.Proof.UHandsFinish` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the Finish of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}

/-- What Finish does after the run's own step: the party's identity key signs the vouch. -/
def signOff (keys : List (I.PK × I.SK)) (p : ℕ) : Except Abort Bytes → Code I.PK P.b (Except Abort I.Sig)
  | .ok m => (fun σ => σ.elim (.error .identity) .ok) <$> signing P I keys (.inr (p, m))
  | .error e => pure (.error e)
theorem box_finish (g : Table P I) (J) {u ops} {s : Held P I} {r} (hr : s.2.runs u = some r) (hp : r.p ∉ s.2.corrupt) (b : Box P U) :
    leftAt g J (boxHost P I U (.finish u ops) s) b = (left g u ((finish P s.1.1 ops r).via (routeOwn P I U)) b).bind fun y =>
      (left g u ((signOff s.1.2 r.p y.1.1).via (routeOwn P I U)) y.2).map fun z => ((z.1, s.put u y.1.2), z.2) := by
  simp only [boxHost]
  rw [Steps.plain, leftAt_code (u := u), Plan.step, Nilas.host, Hop.via_bind, via_onRun hr hp, hr, bind_map_left, _root_.map_bind,
    Hop.via_bind, left_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [← left_map g u _ fun z => (z, s.put u y.1.2)]
  obtain ⟨⟨_ | m, q⟩, b'⟩ := y
  · rfl
  · simp only [signOff, Hop.via_map, Functor.map_map, bind_pure_comp, signBy, Common.via_call, Option.elim_some]
    rfl
theorem onStep_finish (n u : ℕ) (ops : List Seed) (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2)
    {r : Run I.PK P.b} (hL : eL.1.s.2.runs u = some r) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.finish u ops) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.finish u ops) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R hL ⊢
  have gd := (R.good u r hL).2
  obtain ⟨r', hR, w, sR, hp, inG, -⟩ := R.pair hL
  have wp : r'.p = r.p := (congrArg Run.p w :)
  have hp' : r'.p ∉ dR.s.2.corrupt := by rw [← R.state.2.1, wp]; exact hp
  obtain ⟨st, hst, -, live⟩ := R.signer
  obtain ⟨D, lv⟩ := live r hL
  generalize hg : tableOf γ tL.2.table = g at lv
  obtain ⟨L, el, er, cl⟩ := left_both (g := g) (u := u) (m := id) (finish_wipe (a := dL.s.1.1) ops) (noDraw_finish ops) w dL.b
  obtain ⟨same, wq⟩ := both (o := seen g dL.b.cells) (m := id) (m' := id) (finish_wipe (a := dL.s.1.1) ops) w
  rw [stepAt_eq, stepAtL_eq]
  simp only [host, runAt_map]
  rw [runAt_plain _ (manyHost_hash _), runAt_plain _ (manyHostL_hash _), ← R.table, ← R.box, hg, box_finish g _ hL hp,
    box_finish g _ hR hp', ← R.held, el, er, PMF.pure_bind, PMF.pure_bind, wp, show (eval _ (finish P dL.s.1.1 ops r')).1 = _ from same]
  simp only [PMF.map_comp]
  have kp := (leaves_fixed (seen g dL.b.cells) (keeps_finish (a := dL.s.1.1) ops r) _
    (by rw [fixed_eval _ (noDraw_finish ops r), PMF.mem_support_pure_iff])).1
  generalize hx : eval (seen g dL.b.cells) (finish P dL.s.1.1 ops r) = x at wq kp ⊢
  generalize eval (seen g dL.b.cells) (finish P dL.s.1.1 ops r') = x' at wq ⊢
  refine follows_map fun z hz => ⟨rfl, ?_⟩
  obtain ⟨L', eb, up⟩ : ∃ L', z.2 = { dL.b with lost := L' } ∧ (L → L') := by
    have k : ∃ L', z.2 = { dL.b with lost := L' } := by
      by_contra c
      have := tracks_own g u (signOff dL.s.1.2 r.p x.1) { dL.b with lost := L } (fun y => if y = z then 1 else 0) (fun _ => 0)
        (fun _ b => b.elim) fun y a ⟨_, L', e⟩ => by rw [if_neg fun q => c ⟨L', by rw [← q, e]⟩]
      rw [avg_const, nonpos_iff_eq_zero, avg, ENNReal.tsum_eq_zero] at this
      exact hz (by simpa using this z)
    obtain ⟨L', e⟩ := k
    exact ⟨L', e, fun l => by have := left_lost g u _ { dL.b with lost := L } l z hz; rwa [e] at this⟩
  simp only [Function.comp_apply, eb]
  by_cases lost : L' ∨ Twins (dL.s.put u x.2).2
  · have : (dL.after (dL.s.put u x.2) { dL.b with lost := L' }).flag = .lost := raise_lost _ lost (by rw [R.fair.1]; nofun)
    exact .inl ((raise_flag _ _ _ (by rw [this]; nofun)).trans this)
  have aL : dL.after (dL.s.put u x.2) { dL.b with lost := L' } = { dL with s := dL.s.put u x.2, b := { dL.b with lost := L' } } :=
    if_neg fun c => lost c.2
  have aR : dR.after (dR.s.put u x'.2) { dL.b with lost := L' } = { dR with s := dR.s.put u x'.2, b := { dL.b with lost := L' } } :=
    if_neg fun c => lost (c.2.imp id fun t => twins_put (G := dL.s.2) wq _ _ (by simpa only [sR, Held.put, update_idem] using t))
  have lv' : r.made ≤ x.2.made ∧ LiveU g u dL.s.1.1 x.2 { dL.b with lost := L' } (dR.keys u) (dR.slots u) (dR.mus u) st D := by
    rcases eval_finish (a := dL.s.1.1) (seen g dL.b.cells) ops r with ⟨e, he⟩ | ⟨o, ho, hk, len, hd, he⟩ <;> rw [hx] at he <;> rw [he]
    · exact ⟨le_rfl, lv.closed, lv.opened, lv.nonces, lv.inj, lv.unused, lv.light, lv.ledger, lv.early, lv.recorded⟩
    refine ⟨le_rfl, fun c => ?_, fun o' c => ?_, lv.nonces, lv.inj, lv.unused, lv.light, lv.ledger, fun c => (nomatch c), lv.recorded⟩
    · cases ho.symm.trans c
    obtain rfl := Option.some.inj (ho.symm.trans c)
    obtain ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7, a8, -⟩ := lv.opened o ho
    obtain ⟨sl, rise, -, mem⟩ := (gd.2.2 o ho).1
    have clean (y) (m : y ∈ o.S.zip ops) := (cl fun l => lost (.inl (up l))).2 _ (asked_finish ho hk len m)
    have key := turned_at (val := fun j op => cellAt g dL.b.cells (.share r.h j, op)) (pad := pads) (own := pd) o.r rise mem
      (len.trans sl.symm) hd (fun y m ne => pad_seen R.written (a6 (y.1, _) (hd ▸ mem_zip_digest m) ne) (clean y m)) fun op j =>
        let ⟨e, m⟩ := own_digest mem j hd a1
        (clean _ m pd (by rw [show (cellAt g dL.b.cells (.share r.h r.i, op)).1 = r.cm from e]; exact a5)).symm
    refine ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7, a8, fun t c => a7.trans ?_⟩
    rw [← Option.some.inj c, sub_sub]
    exact congrArg (fun z => some (o.sum - z)) key.symm
  have ok (t) (c : x'.2.key = some t) : dR.keys u = some t := by
    rw [show x'.2.key = x.2.key from (congrArg Run.key wq :)] at c
    cases ho : x.2.opened with
    | none => rw [(lv'.2.closed ho).2.2.1] at c; cases c
    | some o =>
      obtain ⟨-, -, -, -, _, _, -, -, -, a8, a9⟩ := lv'.2.opened o ho
      exact a8.trans (a9 t c)
  rw [aL, aR, raise_not fun c => Nat.not_succ_le_self u c.1, raise_not fun c => c.2.2.elim fun t c => c.2 (ok t (by
    simpa only [Held.put, update_self, Option.bind_some] using c.1))]
  exact .inr (.inr (same_putU R hL { dL with s := dL.s.put u x.2, b := { dL.b with lost := L' } }
    { dR with s := dR.s.put u x'.2, b := { dL.b with lost := L' } } tR rfl ⟨rfl, rfl, rfl⟩ rfl
    (by simp only [sR, Held.put, update_idem]) wq ⟨kp.1.p, kp.1.L, kp.1.i, kp.1.h⟩ rfl ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
    R.slots R.mus R.fair rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) (made_put R.made hL kp.1 rfl rfl (fun _ _ m => m) fun _ m => m)
    (fun c => lost (.inr c)) (used_put R hL lv'.1) (kp.2 gd) R.written ⟨st, D, hst, hg ▸ lv'.2⟩))
end Nilas.U.Hands
