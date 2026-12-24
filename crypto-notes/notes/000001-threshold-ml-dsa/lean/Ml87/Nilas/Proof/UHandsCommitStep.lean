import Ml87.Nilas.Proof.UHandsCommit
import Ml87.Nilas.Proof.UHandsOffHost
-- A copy of `Nilas.Proof.UHandsCommitStep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the step of a commitment of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}

theorem commits_commit (u : ℕ) (s : Held P I) : CommitsIn (ofRun P U u) (boxHost P I U (.commit u) s) := by
  simp only [boxHost]
  split
  next r hr =>
    by_cases hp : r.p ∈ s.2.corrupt
    · rw [if_pos hp]; trivial
    rw [if_neg hp]
    cases ho : r.opened with
    | none => trivial
    | some o =>
      dsimp only
      by_cases lt : r.made < P.cap
      · rw [if_pos lt]
        exact (CommitsIn.commitAt (fun h e => (handle_eq.1 e).1) _ _ _).bind fun _ => by split <;> trivial
      · rw [if_neg lt]; trivial
  · trivial
/-- The left and the right desk agree but for run `u`'s record. -/
theorem held_right {n u : ℕ} {dL dR : Desk P I U} {tL tR : Signers P} (R : Same n u γ dL dR tL tR) :
    dR.s = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (dR.s.2.runs u) }) := by
  obtain ⟨k1, k2, k3, k4⟩ := R.state
  refine Prod.ext R.held.symm (state_ext k1.symm k2.symm (funext fun ℓ => ?_) k3.symm k4.symm)
  by_cases e : ℓ = u
  · subst e; exact (update_self ℓ (dR.s.2.runs ℓ) dL.s.2.runs).symm
  · exact (R.runs ℓ e).symm.trans (update_of_ne e (dR.s.2.runs u) dL.s.2.runs).symm

theorem after_fair {d : Desk P I U} {s b} (_hf : d.flag = .fair) (h : ¬ (b.lost ∨ Twins s.2)) :
    d.after s b = { d with s := s, b := b } := by
  unfold Desk.after Desk.raise; rw [if_neg fun c => h c.2]
theorem after_lost {d : Desk P I U} {s b} (hf : d.flag = .fair) (h : b.lost ∨ Twins s.2) : (d.after s b).flag = .lost :=
  raise_lost _ h (by rw [hf]; exact fun c => nomatch c)

/-- A move of run `u` before run `u` is made changes nothing on either side. -/
theorem follows_unmade {n u : ℕ} {ρ : Type} {eL eR : Desk P I U × Signers P} (R : Same n u γ eL.1 eR.1 eL.2 eR.2)
    (rp : ρ) : Follows n u γ (.pure (rp, eL.1.after eL.1.s eL.1.b, eL.2)) (.pure (rp, eR.1.after eR.1.s eR.1.b, eR.2)) := by
  have e : Follows n u γ ((PMF.pure ()).map fun _ => (rp, eL.1.after eL.1.s eL.1.b, eL.2))
      ((PMF.pure ()).map fun _ => (rp, eR.1.after eR.1.s eR.1.b, eR.2)) := by
    refine follows_map fun _ _ => ⟨rfl, ?_⟩
    by_cases l : eL.1.b.lost ∨ Twins eL.1.s.2
    · exact .inl (after_lost R.fair.1 l)
    · right; right
      have l' : ¬ (eR.1.b.lost ∨ Twins eR.1.s.2) := by
        rw [← R.box, held_right R]
        intro c
        refine l (c.imp id fun k => ?_)
        exact (twins_putU (u := u) (g := eL.1.s.2) (ro := eR.1.s.2.runs u) R.runU).1 k
      dsimp only
      rw [after_fair R.fair.1 l, after_fair R.fair.2 l']
      exact R
  simpa [PMF.pure_map] using e

theorem wipe_committed {r r' : Run I.PK P.b} (w : wipe r = wipe r') (cm : Dig) :
    wipe (committed r cm) = wipe (committed r' cm) := by
  obtain ⟨s, op, ns, sp, rfl, hns⟩ := wipe_cases w.symm
  have hs : List.map wipeNonce r.spent = List.map wipeNonce sp := (congrArg Run.spent w :)
  simp only [committed, wipe, wipe_update, show (fun k => (ns k).map wipeNonce) = (fun k => (r.nonces k).map wipeNonce) from
    funext hns, hs]
theorem nonceBody_update {b : Box P U} {h0 : Handle P U} {u k : ℕ} (e : handle P U u (k + 1) = some h0) (x : Dig) (i : ℕ) (cm : Dig)
    (body : Pad P.b) (p f) (used known noted cells) (lost : Prop) :
    nonceBody (⟨used, update b.made h0 (some ⟨.nonce x i, cm, body, p, f⟩), known, noted, cells, lost⟩ : Box P U) u k = body := by
  simp only [nonceBody, e, Option.bind_some, update_self]
/-- Run `u` stays live over its commitment. -/
theorem live_commit {g : Table P I} {u : ℕ} {a : Rho × Mat} {r : Run I.PK P.b} {b : Box P U} {key slots mus st D}
    (lv : LiveU g u a r b key slots mus st D) {o : Opened} (ho : r.opened = some o) {h0 : Handle P U}
    (eh : handle P U u (r.made + 1) = some h0) (cm : Dig) (body : Pad P.b) (lost : Prop) :
    LiveU g u a (committed r cm) ⟨h0 :: b.used, update b.made h0 (some ⟨.nonce o.kid r.i, cm, body, P.nonce,
      fun y => enc P.b (image a.2 y)⟩), b.known, b.noted, b.cells, lost⟩ key slots mus st D := by
  have old (n e) (c : update r.nonces r.made (some ⟨0, 0, cm, none⟩) n = some e) (ne : n ≠ r.made) : r.nonces n = some e :=
    (update_of_ne ne ..).symm.trans c
  have bound (n e) (c : update r.nonces r.made (some ⟨0, 0, cm, none⟩) n = some e) (hb : e.bound ≠ none) :
      r.nonces n = some e := old n e c fun k => by subst k; rw [update_self] at c; cases c; exact hb rfl
  refine LiveU.mk (fun e => by simp only [committed] at e; rw [ho] at e; cases e) (fun o' e => lv.opened o' e)
    (fun n e c => ?_) (fun n n' e e' c hb c' hb' => lv.inj n n' e e' (bound n e c hb) hb (bound n' e' c' hb') hb')
    lv.unused lv.light lv.ledger lv.early
    (fun n e β c hb => lv.recorded n e β (bound n e c (by rw [hb]; exact fun k => nomatch k)) hb)
  by_cases k : n = r.made
  · subst k
    simp only [committed, update_self] at c
    cases c
    refine ⟨Nat.lt_succ_self _, o, ho, fun _ => ⟨h0, eh, by simp only [committed, update_self, nonceBody_update eh]⟩,
      fun _ e => nomatch e⟩
  · obtain ⟨l, o', ho', n1, n2⟩ := lv.nonces n e (old n e c k)
    obtain rfl := Option.some.inj (ho.symm.trans ho')
    refine ⟨Nat.lt_succ_of_lt l, o, ho, fun hb => ?_, n2⟩
    have := (n1 hb).skip (h := h0) (fun v => k (by have := (handle_eq.1 eh).2; omega)) (some ⟨.nonce o.kid r.i, cm, body, P.nonce,
      fun y => enc P.b (image a.2 y)⟩) (h0 :: b.used) b.known b.noted b.cells lost
    have nb : nonceBody (⟨h0 :: b.used, update b.made h0 (some ⟨.nonce o.kid r.i, cm, body, P.nonce,
        fun y => enc P.b (image a.2 y)⟩), b.known, b.noted, b.cells, lost⟩ : Box P U) u n = nonceBody b u n := by
      simp only [nonceBody]
      cases e' : handle P U u (n + 1) with
      | none => rfl
      | some h' =>
        have ne : h' ≠ h0 := fun c => k (by have := (handle_eq.1 e').2; have := (handle_eq.1 eh).2; subst c; omega)
        simp only [Option.bind_some, update_of_ne ne]
    rw [nb]; exact this
/-- **A commitment of run `u`.** Both sides defer it, so the box and the records match. -/
theorem onStep_commit (n u : ℕ) (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.commit u) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.commit u) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R ⊢
  rw [stepAt_eq, stepAtL_eq]
  simp only [host]
  rw [if_neg (by omega)]
  have hJ (J : Set (Handle P U)) (s : Held P I) (hs : (s.2.runs u).isSome → ∀ h ∈ ofRun P U u, (h ∈ J ↔ h ∈ ofRun P U u)) (d : Desk P I U)
      (hd : d.s = s) : plain P I J (.commit u) d = plain P I (ofRun P U u) (.commit u) d := by
    unfold plain
    cases e : s.2.runs u with
    | none =>
      have : CommitsIn (∅ : Set (Handle P U)) (boxHost P I U (.commit u) d.s) := by
        simp only [boxHost, hd, e]; trivial
      rw [boxed_J (A := ∅) (fun h m => absurd m (Set.notMem_empty h)) _ this]
    | some r =>
      rw [boxed_J (A := ofRun P U u) (hs (by rw [e]; rfl)) _ (commits_commit u d.s)]
  rw [hJ _ dR.s ?_ dR rfl]
  swap
  · intro k h m
    obtain ⟨rR, hR⟩ := Option.isSome_iff_exists.1 k
    have hR' : (dL.s.2.runs u).map wipe = some (wipe rR) := by rw [← R.runU, hR]; rfl
    obtain ⟨rL, hL, w⟩ : ∃ rL, dL.s.2.runs u = some rL ∧ wipe rL = wipe rR := by
      cases e : dL.s.2.runs u with
      | none => rw [e] at hR'; cases hR'
      | some rL => rw [e] at hR'; exact ⟨rL, rfl, Option.some.inj hR'⟩
    have gs : ∃ g, dL.grp = some g := by
      cases e : dL.grp with
      | none => rw [R.early e] at hL; cases hL
      | some g => exact ⟨g, rfl⟩
    obtain ⟨g, hg⟩ := gs
    obtain ⟨-, r0, h0, eg⟩ := R.group g hg
    rw [hL] at h0; cases h0
    have inR : dR.InGroup u := ⟨rR, hR, by
      rw [← R.grp, hg, eg, show rR.p = rL.p from (congrArg Run.p w).symm, show rR.L = rL.L from (congrArg Run.L w).symm,
        show rR.i = rL.i from (congrArg Run.i w).symm]⟩
    rw [if_pos ⟨le_rfl, inR⟩]
    exact ⟨fun _ => m, fun _ => trivial⟩
  rw [runAt_plain _ (manyHost_hash _), runAt_plain _ (manyHostL_hash _), leftAt_mine, leftAt_mine, ← R.table, ← R.box,
    PMF.map_comp, PMF.map_comp]
  have fR := R.fair
  cases hL : dL.s.2.runs u with
  | none =>
    have hR : dR.s.2.runs u = none := by have := R.runU; rw [hL] at this; exact Option.map_eq_none_iff.1 this
    have none_box (s : Held P I) (h : s.2.runs u = none) : boxHost P I U (.commit u) s = pure (.error .state, s) := by
      simp only [boxHost, h]
    rw [none_box _ hL, none_box _ hR, left_pure, left_pure, PMF.pure_map, PMF.pure_map]
    show Follows n u γ (PMF.pure ((Except.error Abort.state : (Move.commit u : Move P I).Reply), dL.after dL.s dL.b, tL))
      (PMF.pure ((Except.error Abort.state : (Move.commit u : Move P I).Reply), dR.after dR.s dL.b, tR))
    have := follows_unmade (eL := (dL, tL)) (eR := (dR, tR)) R (Except.error Abort.state : (Move.commit u : Move P I).Reply)
    rw [← R.box] at this
    exact this
  | some rL =>
    obtain ⟨rR, hR, w⟩ : ∃ rR, dR.s.2.runs u = some rR ∧ wipe rL = wipe rR := by
      have := R.runU; rw [hL] at this
      cases e : dR.s.2.runs u with
      | none => rw [e] at this; cases this
      | some rR => rw [e] at this; exact ⟨rR, rfl, (Option.some.inj this).symm⟩
    have wp : rR.p = rL.p := (congrArg Run.p w).symm
    have wo : rR.opened = rL.opened := (congrArg Run.opened w).symm
    have wm : rR.made = rL.made := (congrArg Run.made w).symm
    have wi : rR.i = rL.i := (congrArg Run.i w).symm
    have hs := held_right R
    rw [hR] at hs
    have hcor : dR.s.2.corrupt = dL.s.2.corrupt := R.state.2.1.symm
    have ha : dR.s.1 = dL.s.1 := R.held.symm
    by_cases C : rL.p ∉ dL.s.2.corrupt ∧ rL.opened.isSome ∧ rL.made < P.cap ∧ (handle P U u (rL.made + 1)).isSome
    · obtain ⟨hp, ho', lt, eh'⟩ := C
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho'
      obtain ⟨h0, eh⟩ := Option.isSome_iff_exists.1 eh'
      have free : h0 ∉ dL.b.used := fun m => by
        obtain ⟨r, hr, l⟩ := R.used h0 m
        rw [(handle_eq.1 eh).1, hL] at hr; cases hr; have := (handle_eq.1 eh).2; omega
      have hpR : rR.p ∉ dR.s.2.corrupt := by rw [wp, hcor]; exact hp
      have hoR : rR.opened = some o := wo.trans ho
      have ltR : rR.made < P.cap := wm ▸ lt
      have ehR : handle P U u (rR.made + 1) = some h0 := wm ▸ eh
      rw [commit_ok _ u dL.s dL.b hL hp ho lt eh free, commit_ok _ u dR.s dL.b hR hpR hoR ltR ehR free, PMF.map_comp,
        PMF.map_comp, wi, ha]
      refine follows_map fun v _ => ⟨rfl, ?_⟩
      simp only [Function.comp_apply]
      set b' : Box P U := ⟨h0 :: dL.b.used, update dL.b.made h0 (some ⟨.nonce o.kid rL.i, v.1, v.2, P.nonce,
        fun y => enc P.b (image dL.s.1.1.2 y)⟩), dL.b.known, dL.b.noted, dL.b.cells,
        dL.b.lost ∨ (Label.nonce o.kid rL.i, v.1) ∈ dL.b.noted⟩ with hb'
      have wc : wipe (committed rR v.1) = wipe (committed rL v.1) := wipe_committed w.symm v.1
      have sR' : dR.s.put u (committed rR v.1) =
          ((dL.s.put u (committed rL v.1)).1, { (dL.s.put u (committed rL v.1)).2 with
            runs := update (dL.s.put u (committed rL v.1)).2.runs u (some (committed rR v.1)) }) := by
        rw [hs]; simp [Held.put, update_idem]
      by_cases lost : b'.lost ∨ Twins (dL.s.put u (committed rL v.1)).2
      · exact .inl (after_lost fR.1 lost)
      right; right
      have lost' : ¬ (b'.lost ∨ Twins (dR.s.put u (committed rR v.1)).2) := by
        rw [sR']
        intro c
        refine lost (c.imp id fun k => ?_)
        have := (twins_putU (u := u) (g := (dL.s.put u (committed rL v.1)).2) (ro := some (committed rR v.1))
          (by simp [Held.put, wc])).1
        exact this k
      rw [after_fair fR.1 lost, after_fair fR.2 lost']
      obtain ⟨st, hst, -, lv0⟩ := R.signer
      obtain ⟨D, lv⟩ := lv0 rL hL
      have inGu : dL.InGroup u := by
        obtain ⟨g, hg⟩ : ∃ g, dL.grp = some g := by
          cases e : dL.grp with
          | none => rw [R.early e] at hL; cases hL
          | some g => exact ⟨g, rfl⟩
        obtain ⟨-, r0, h1, e1⟩ := R.group g hg
        rw [hL] at h1; cases h1
        exact ⟨rL, hL, by rw [hg, e1]⟩
      have inG (ℓ : ℕ) : ({ dL with s := dL.s.put u (committed rL v.1), b := b' } : Desk P I U).InGroup ℓ ↔ dL.InGroup ℓ := by
        unfold Desk.InGroup
        by_cases e : ℓ = u
        · subst e; simp only [Held.put, update_self, hL]
          constructor
          · rintro ⟨r, e1, e2⟩; cases e1; exact ⟨rL, rfl, e2⟩
          · rintro ⟨r, e1, e2⟩; cases e1; exact ⟨committed rL v.1, rfl, e2⟩
        · simp only [Held.put, update_of_ne e]
      refine same_putU R hL _ _ tR (rL' := committed rL v.1) (rR' := committed rR v.1) rfl ⟨rfl, rfl, rfl⟩ rfl sR' wc
        ⟨rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) R.slots R.mus fR rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl)
        ?_ (fun k => lost (.inr k)) ?_ (R.good u rL hL).2 R.written ⟨st, D, hst, live_commit lv ho eh v.1 v.2 _⟩
      · intro h x dg body p f m
        by_cases e : h = h0
        · subst e
          simp only [hb', update_self] at m
          cases m
          refine .inl ⟨committed rL v.1, by simp only [Held.put, (handle_eq.1 eh).1, update_self],
            (inG _).2 (by rw [(handle_eq.1 eh).1]; exact inGu), .inr ⟨o, ho, rfl⟩⟩
        · simp only [hb', update_of_ne e] at m
          rcases R.made h x dg body p f m with ⟨r, hr, g, lab⟩ | k
          · left
            by_cases e' : h.1.val = u
            · rw [e', hL] at hr; cases hr
              refine ⟨committed rL v.1, by simp only [Held.put, e', update_self], (inG _).2 (e' ▸ g), ?_⟩
              rcases lab with lab | ⟨o', ho', lab⟩
              · exact .inl lab
              · exact .inr ⟨o', ho', lab⟩
            · exact ⟨r, by simp only [Held.put, update_of_ne e']; exact hr, (inG _).2 g, lab⟩
          · exact .inr k
      · intro h m
        rcases List.mem_cons.1 m with m | m
        · subst m
          exact ⟨committed rL v.1, by simp only [Held.put, (handle_eq.1 eh).1, update_self], by
            rw [(handle_eq.1 eh).2]; exact le_refl _⟩
        · obtain ⟨r, hr, l⟩ := R.used h m
          by_cases e' : h.1.val = u
          · rw [e', hL] at hr; cases hr
            exact ⟨committed rL v.1, by simp only [Held.put, e', update_self], by simp only [committed]; omega⟩
          · exact ⟨r, by simp only [Held.put, update_of_ne e']; exact hr, l⟩
    · have C' : ¬ (rR.p ∉ dR.s.2.corrupt ∧ rR.opened.isSome ∧ rR.made < P.cap ∧ (handle P U u (rR.made + 1)).isSome) := by
        rw [wp, hcor, wo, wm]; exact C
      have ce : commitErr dR.s rR = commitErr dL.s rL := by unfold commitErr; rw [wp, hcor, wo, wm]
      rw [commit_fail _ u dL.s dL.b hL C, commit_fail _ u dR.s dL.b hR C', ce, PMF.pure_map, PMF.pure_map]
      have := follows_unmade (eL := (dL, tL)) (eR := (dR, tR)) R (Except.error (commitErr dL.s rL) : (Move.commit u : Move P I).Reply)
      rw [← R.box] at this
      exact this
end Nilas.U.Hands
