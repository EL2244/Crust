import Ml87.Nilas.Proof.UHandsPads
-- A copy of `Nilas.Proof.UHandsAnswer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: an Answer of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}

theorem box_answer (g : Table P I) (J) {u k ops} {s : Held P I} {r} (hr : s.2.runs u = some r) (hp : r.p ∉ s.2.corrupt) (b : Box P U) :
    leftAt g J (boxHost P I U (.answer u k ops) s) b =
      (left g u ((answer P s.1.1 k ops r).via (routeOwn P I U)) b).map fun y => ((y.1.1, s.put u y.1.2), y.2) := by
  simp only [boxHost]
  rw [Steps.plain, leftAt_code (u := u), Plan.step, Nilas.host, via_onRun hr hp, Functor.map_map, Hop.via_map, left_map]
  rfl
theorem onStep_answer (n u k : ℕ) (ops : List Seed) (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2)
    {r : Run I.PK P.b} (hL : eL.1.s.2.runs u = some r) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.answer u k ops) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.answer u k ops) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R hL ⊢
  have wr : CellsKnown dL.b := R.written
  have gd := (R.good u r hL).2
  obtain ⟨r', hR, w, sR, hp, inG, -⟩ := R.pair hL
  have hp' : r'.p ∉ dR.s.2.corrupt := by rw [← R.state.2.1, show r'.p = r.p from (congrArg Run.p w :)]; exact hp
  obtain ⟨st, hst, -, live⟩ := R.signer
  obtain ⟨D, lv⟩ := live r hL
  generalize hg : tableOf γ tL.2.table = g at lv
  obtain ⟨L, el, er, cl⟩ := left_both (g := g) (u := u) (answer_wipe (a := dL.s.1.1) k ops) (noDraw_answer k ops) w dL.b
  obtain ⟨same, wq⟩ := both (o := seen g dL.b.cells) (m := id) (answer_wipe (a := dL.s.1.1) k ops) w
  rw [stepAt_eq, stepAtL_eq]
  simp only [host, show ¬ (u + 1 ≤ u) by omega, false_and, if_false, bind_pure, le_refl, true_and, inG, runAt_bind]
  rw [runAt_plain _ (manyHost_hash _), runAt_plain _ (manyHostL_hash _), ← R.table, ← R.box, hg, box_answer g _ hL hp,
    box_answer g _ hR hp', ← R.held, el, er]
  simp only [PMF.pure_map, PMF.pure_bind]
  have kp := leaves_fixed (seen g dL.b.cells) (keeps_answer (a := dL.s.1.1) k ops r) _
    (by rw [fixed_eval _ (noDraw_answer k ops r), PMF.mem_support_pure_iff])
  generalize hx : eval (seen g dL.b.cells) (answer P dL.s.1.1 k ops r) = x at same wq kp ⊢
  generalize eval (seen g dL.b.cells) (answer P dL.s.1.1 k ops r') = x' at same wq ⊢
  by_cases lost : L ∨ Twins (dL.s.put u x.2).2
  · exact follows_lost fun y hy => by
      rw [PMF.mem_support_pure_iff] at hy; subst hy; exact raise_lost _ lost (by rw [R.fair.1]; nofun)
  have sR' : dR.s.put u x'.2 = ((dL.s.put u x.2).1, { (dL.s.put u x.2).2 with runs := update (dL.s.put u x.2).2.runs u (some x'.2) }) := by
    simp only [sR, Held.put, update_idem]
  have aL : dL.after (dL.s.put u x.2) { dL.b with lost := L } = { dL with s := dL.s.put u x.2, b := { dL.b with lost := L } } :=
    if_neg fun c => lost c.2
  have aR : dR.after (dR.s.put u x'.2) { dL.b with lost := L } = { dR with s := dR.s.put u x'.2, b := { dL.b with lost := L } } :=
    if_neg fun c => lost (c.2.imp id fun t => twins_put (G := dL.s.2) wq _ _ (by simpa only [sR, Held.put, update_idem] using t))
  have mk : r.made ≤ x.2.made := by
    rcases eval_answer (a := dL.s.1.1) (seen g dL.b.cells) k ops r with ⟨e, he⟩ | ⟨_, _, _, _, _, -, -, -, ⟨e, he⟩ | ⟨-, -, he⟩⟩ <;>
      rw [← hx, he]
  have fin (D') (lv' : LiveU g u dL.s.1.1 x.2 { dL.b with lost := L } (dR.keys u) (dR.slots u) (dR.mus u) st D') (t : Signers P)
      (t1 : t.1 = tR.1) (t2 : t.2.table = tR.2.table ∧ t.2.next = tR.2.next ∧ t.2.shifts = tR.2.shifts)
      (t3 : ∀ ℓ, t.2.slots ℓ = tR.2.slots ℓ) : Same n u γ (dL.after (dL.s.put u x.2) { dL.b with lost := L })
        (dR.after (dR.s.put u x'.2) { dL.b with lost := L }) tL t := by
    rw [aL, aR]
    exact same_putU R hL { dL with s := dL.s.put u x.2, b := { dL.b with lost := L } }
      { dR with s := dR.s.put u x'.2, b := { dL.b with lost := L } } t rfl ⟨rfl, rfl, rfl⟩ rfl sR' wq ⟨kp.1.p, kp.1.L, kp.1.i, kp.1.h⟩ rfl ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
      R.slots R.mus R.fair t1 t2 (fun ℓ _ => t3 ℓ) (made_put R.made hL kp.1 rfl rfl (fun _ _ m => m) fun _ m => m)
      (fun c => lost (.inr c)) (used_put R hL mk) (kp.2 gd) wr ⟨st, D', (t3 u).trans hst, hg ▸ lv'⟩
  have used {β : Type} {f : ℕ → Option β} {j e} (c : update f k none j = some e) : j ≠ k ∧ f j = some e := by
    by_cases ne : j = k
    · subst ne; rw [update_self] at c; cases c
    · exact ⟨ne, (update_of_ne ne ..).symm.trans c⟩
  have refuse {e} (he : x.1 = .error e) (D') (lv' : LiveU g u dL.s.1.1 x.2 { dL.b with lost := L } (dR.keys u) (dR.slots u) (dR.mus u) st D') :
      Follows n u γ (.pure (x.1, dL.after (dL.s.put u x.2) { dL.b with lost := L }, tL))
        ((runAt (manyHostL P U W (u + 1)) γ (if x'.1.isOk then do
          let z ← many P I (.signer u (.answer (dR.slots u k)))
          pure (z.elim (.error .budget) .ok, dR.after (dR.s.put u x'.2) { dL.b with lost := L })
          else pure (x'.1, dR.after (dR.s.put u x'.2) { dL.b with lost := L })) tR).map fun r => (r.1.1, r.1.2, r.2)) := by
    rw [he] at same
    rw [refused same, if_neg nofun, runAt_pure, PMF.pure_map]
    exact follows_pure he (.inr (.inr (fin D' lv' tR rfl ⟨rfl, rfl, rfl⟩ fun _ => rfl)))
  rcases eval_answer (a := dL.s.1.1) (seen g dL.b.cells) k ops r with ⟨e, he⟩ | ⟨o, y, op, cm, β, ho, hn, len, ⟨e, he⟩ | ⟨hd, rule, he⟩⟩ <;>
    rw [hx] at he
  · exact refuse (congrArg Prod.fst he) D (by
      rw [he]; exact ⟨lv.closed, lv.opened, lv.nonces, lv.inj, lv.unused, lv.light, lv.ledger, lv.early, lv.recorded⟩)
  · exact refuse (congrArg Prod.fst he) D (by
      rw [he]
      exact ⟨lv.closed, lv.opened, fun j e c => lv.nonces j e (used c).2, fun j j' e e' c hb c' hb' =>
        lv.inj j j' e e' (used c).2 hb (used c').2 hb', lv.unused, lv.light, lv.ledger, lv.early,
        fun j e β c => lv.recorded j e β (used c).2⟩)
  obtain ⟨-, o', ho', -, bound⟩ := lv.nonces k _ hn
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨a1, a2, a3, -, pd, pads, a5, a4, a6⟩ := bound β rfl
  obtain ⟨-, b2, b3, -⟩ := lv.opened o ho
  obtain ⟨sl, rise, -, mem⟩ := (gd.2.2 o ho).1
  have clean (z) (m : z ∈ o.S.zip ops) := (cl fun l => lost (.inl l)).2 _
    (asked_answer ho hn (congrArg Prod.fst (hx.trans he)) m)
  have key := turned_at (val := fun j op => cellAt g dL.b.cells (.nonce o.kid j, op)) (pad := pads) (own := pd) β.g rise mem
    (len.trans sl.symm) hd (fun z m ne => pad_seen wr (a4 (z.1, _) (hd ▸ mem_zip_digest m) ne) (clean z m)) fun op j =>
      let ⟨e, m⟩ := own_digest mem j hd a1
      (clean _ m pd (by rw [show (cellAt g dL.b.cells (.nonce o.kid r.i, op)).1 = cm from e]; exact a5)).symm
  have ch : chAt (seen g dL.b.cells) β.mu (steered P.R dL.s.1.1.2 (dec (β.sum - turned β.g
      (((o.S.zip ops).map fun x => seen g dL.b.cells (.nonce o.kid x.1 x.2)).map (·.2))))) =
      chWith g dL.s.1.1.2 o (r.place o.S) β pads pd := by
    rw [chWith, sub_sub, ch_bare]
    exact congrArg (fun z => chAt (bare g) β.mu (steered P.R dL.s.1.1.2 (dec (β.sum - z)))) key
  simp only [ch] at rule he
  generalize chWith g dL.s.1.1.2 o (r.place o.S) β pads pd = ch' at rule he a6
  have fits (j) : load st.sessions (dR.slots u k) j ≤ (signer P).B * 2 ^ 32 :=
    load_of_rule lv.light lv.ledger.1 a2 a3 a6 (lv.ledger.2.2 j) (by rw [lv.ledger.2.1]; exact rule j)
  have ok : x'.1.isOk := by
    rw [he] at same
    cases e : x'.1 with
    | error _ => rw [e] at same; cases same
    | ok _ => rfl
  rw [if_pos ok, runAt_bind, signer_step hst]
  simp only [Many.lateStepWith, Many.stepWith, a6, if_pos fits, fixed_pure, PMF.pure_map, PMF.pure_bind, runAt_pure]
  refine follows_pure (by rw [he, b2, b3]; rfl) (.inr (.inr (fin (insert (dR.slots u k) D) ?_ _ rfl ⟨rfl, rfl, rfl⟩ fun ℓ => ?_)))
  · rw [he]
    refine ⟨lv.closed, lv.opened, fun j e c => ?_, fun j j' e e' c hb c' hb' => lv.inj j j' e e' (used c).2 hb (used c').2 hb',
      lv.unused, lv.light, ⟨insert_subset (mem_range.2 a2) lv.ledger.1, by rw [card_insert_of_notMem a3, lv.ledger.2.1],
      fun j => ?_⟩, lv.early, fun j e β c => lv.recorded j e β (used c).2⟩
    · obtain ⟨l, o', ho', n1, n2⟩ := lv.nonces j e (used c).2
      refine ⟨l, o', ho', n1, fun β' hβ => ?_⟩
      obtain ⟨c1, c2, c3, c4⟩ := n2 β' hβ
      refine ⟨c1, c2, fun m => (mem_insert.1 m).elim (fun q => (used c).1 ?_) c3, c4⟩
      exact lv.inj j k e _ (used c).2 (by rw [hβ]; exact Option.some_ne_none _) hn (Option.some_ne_none _) q
    · rw [sum_insert a3, a6, Option.elim_some, add_comm]
      exact add_le_add (lv.ledger.2.2 j) le_rfl
  · show update tR.2.slots u _ ℓ = _
    rw [← hst, update_eq_self]
end Nilas.U.Hands
