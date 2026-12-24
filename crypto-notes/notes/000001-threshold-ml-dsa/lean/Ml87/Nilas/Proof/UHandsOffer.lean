import Ml87.Nilas.Proof.UHandsOnMoves
import Ml87.Nilas.Proof.UGroups
-- A copy of `Nilas.Proof.UHandsOffer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the Offer that makes run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}

theorem state_ext {g g' : State P I} (h1 : g.keys = g'.keys) (h2 : g.corrupt = g'.corrupt) (h3 : g.runs = g'.runs)
    (h4 : g.next = g'.next) (h5 : g.log = g'.log) : g = g' := by
  cases g; cases g'; simp_all
/-- The run that an Offer makes. -/
def madeRun (p : ℕ) (L : Committee I.PK) (h : Dig) (i : ℕ) (cm : Dig) : Run I.PK P.b :=
  ⟨p, L, h, i, 0, 0, cm, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
/-- What the Offer at number `u` does on the box, with run `u`'s handles deferred. -/
theorem offer_box (g : Table P I) (u p : ℕ) (L : Committee I.PK) (i : ℕ) (s : Held P I) (b : Box P U)
    (hx : s.2.next = u) (free : ∀ h, handle P U u 0 = some h → h ∉ b.used) :
    ∀ y ∈ (left g u (boxHost P I U (.offer p L i) s) b).support,
      (y.1.1.isOk → ∃ (v : Dig × Vec 8 Fq) (h0 : Handle P U), handle P U u 0 = some h0 ∧
        y.2 = ⟨h0 :: b.used, update b.made h0 (some ⟨.share (g (.inl (.list L))) i, v.1, v.2, P.share, image s.1.1.2⟩),
          b.known, b.noted, b.cells, b.lost ∨ (Label.share (g (.inl (.list L))) i, v.1) ∈ b.noted⟩ ∧
        y.1.2 = (s.1, { s.2 with runs := update s.2.runs u (some (madeRun p L (g (.inl (.list L))) i v.1)), next := u + 1 }) ∧
        L.Ok ∧ L.t = P.T ∧ L.key i = (s.2.keys[p]?).map (·.1) ∧ p ∉ s.2.corrupt ∧ (s.2.keys[p]?).isSome) ∧
      (¬ y.1.1.isOk → y.2 = b ∧ (y.1.2 = s ∨ y.1.2 = (s.1, { s.2 with next := s.2.next + 1 }))) := by
  intro y hy
  simp only [boxHost] at hy
  split at hy
  next k hk =>
    split_ifs at hy with c
    · rw [left_bind, show left g u (routeOwn P I U (.list L)) b = .pure (g (.inl (.list L)), b) from rfl, PMF.pure_bind,
        left_bind] at hy
      dsimp only at hy
      cases eh : handle P U s.2.next 0 with
      | none =>
        rw [commitAt, eh] at hy
        dsimp only at hy
        rw [left_pure, PMF.pure_bind, left_pure, PMF.mem_support_pure_iff] at hy
        subst hy
        exact ⟨(fun k => by simp [Except.isOk, Except.toBool] at k), fun _ => ⟨rfl, .inr rfl⟩⟩
      | some h0 =>
        rw [hx] at eh
        rw [hx, left_commit_mine g u eh (free h0 eh), PMF.bind_map] at hy
        obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        rw [Function.comp_apply, left_pure, PMF.mem_support_pure_iff] at hy
        subst hy
        refine ⟨fun _ => ⟨v, h0, eh, rfl, rfl, c.2.1, c.2.2.1, by rw [hk, c.2.2.2]; rfl, c.1, by rw [hk]; rfl⟩,
          fun k => (k rfl).elim⟩
    · rw [left_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨(fun k => by simp [Except.isOk, Except.toBool] at k), fun _ => ⟨rfl, .inl rfl⟩⟩
  next =>
    rw [left_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨(fun k => by simp [Except.isOk, Except.toBool] at k), fun _ => ⟨rfl, .inl rfl⟩⟩

theorem shareBody_update {b : Box P U} {h0 : Handle P U} {u : ℕ} (e : handle P U u 0 = some h0) (x : Dig) (i : ℕ) (cm : Dig)
    (body : Vec 8 Fq) (p f) (lost : Prop) :
    shareBody (⟨h0 :: b.used, update b.made h0 (some ⟨.share x i, cm, body, p, f⟩), b.known, b.noted, b.cells, lost⟩ : Box P U) u
      = body := by
  simp only [shareBody, e, Option.bind_some, update_self]

theorem onStep_offer (n u p : ℕ) (L : Committee I.PK) (i : ℕ) (eL eR : Desk P I U × Signers P)
    (R : Same n u γ eL.1 eR.1 eL.2 eR.2) (hx : eL.1.s.2.next = u) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.offer p L i) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.offer p L i) eR)) := by
  obtain ⟨dL, tL⟩ := eL
  obtain ⟨dR, tR⟩ := eR
  dsimp only at R hx ⊢
  have nr : dL.s.2.runs u = none := by
    cases e : dL.s.2.runs u with
    | none => rfl
    | some r => have := (R.alive r e).1; omega
  have hg : dL.grp = none := by
    cases e : dL.grp with
    | none => rfl
    | some g => obtain ⟨-, r, hr, -⟩ := R.group g e; rw [nr] at hr; cases hr
  have nr' : dR.s.2.runs u = none := by
    have := R.runU; rw [nr] at this; exact Option.map_eq_none_iff.1 this
  have hs : dR.s = dL.s := by
    obtain ⟨k1, k2, k3, k4⟩ := R.state
    refine Prod.ext R.held.symm (state_ext k1.symm k2.symm (funext fun ℓ => ?_) k3.symm k4.symm)
    by_cases e : ℓ = u
    · rw [e, nr, nr']
    · exact (R.runs ℓ e).symm
  have hgR : dR.grp = none := R.grp ▸ hg
  have hxR : dR.s.2.next = u := hs ▸ hx
  rw [stepAt_eq, stepAtL_eq]
  simp only [host, hg, hgR, hx, hxR, true_and, if_true, show ¬ (u + 1 ≤ u) by omega, false_and, if_false, le_refl]
  rw [runAt_map, runAt_map, runAt_plain _ (manyHost_hash _), runAt_plain _ (manyHostL_hash _), ← R.table, ← R.box, hs,
    leftAt_offer (J := Set.univ) (J' := ofRun P U u) _ _ _ _ _ _ (fun h e => by
      rw [hx] at e; exact ⟨fun _ => (handle_eq.1 e).1, fun _ => trivial⟩), leftAt_mine, PMF.map_comp, PMF.map_comp,
    PMF.map_comp, PMF.map_comp]
  refine follows_map fun y hy => ⟨rfl, ?_⟩
  have free : ∀ h0, handle P U u 0 = some h0 → h0 ∉ dL.b.used := fun h0 e m => by
    obtain ⟨r, hr, -⟩ := R.used h0 m
    rw [(handle_eq.1 e).1, nr] at hr; cases hr
  obtain ⟨ok, nok⟩ := offer_box (tableOf γ tL.2.table) u p L i dL.s dL.b hx free y hy
  have fairL := R.fair.1
  have fairR := R.fair.2
  by_cases lost : y.2.lost ∨ Twins y.1.2.2
  · left
    simp only [Function.comp_apply]
    split_ifs <;> exact raise_lost _ lost (by rw [fairL]; exact fun c => nomatch c)
  have aft (d : Desk P I U) : d.after y.1.2 y.2 = { d with s := y.1.2, b := y.2 } := by
    unfold Desk.after Desk.raise; rw [if_neg fun c => lost c.2]
  have tw : ¬ Twins y.1.2.2 := fun c => lost (.inr c)
  right; right
  simp only [Function.comp_apply]
  by_cases k : y.1.1.isOk
  · obtain ⟨v, h0, eh, eb, es, lok, lT, lkey, np, hk⟩ := ok k
    rw [if_pos k, if_pos k, aft, aft]
    obtain ⟨⟨rep, s'⟩, b'⟩ := y
    dsimp only at eb es tw ⊢
    subst eb es
    obtain ⟨st, hst, fresh0, live0⟩ := R.signer
    obtain ⟨t0, s0, k0⟩ := fresh0 nr
    have nu : ∀ ℓ, ℓ ≠ u → (update dL.s.2.runs u (some (madeRun p L (tableOf γ tL.2.table (.inl (.list L))) i v.1)) ℓ) = dL.s.2.runs ℓ :=
      fun ℓ e => update_of_ne e ..
    refine Same.mk rfl R.matrix ⟨rfl, rfl, rfl, rfl⟩
      (fun _ _ => rfl) rfl rfl rfl R.keys R.slots R.mus ⟨fairL, fairR⟩ R.table R.many (fun e => nomatch e) ?_ ?_ ?_ tw ?_ ?_ ?_
      ?_ R.count ?_ ?_ R.written
    · intro g e; cases e
      have hk' := hk
      rw [Option.isSome_iff_exists] at hk'; obtain ⟨kk, hkk⟩ := hk'
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, rank_mem lok (by rw [lkey, hkk]; rfl)⟩, _, update_self .., rfl⟩
      have := R.count; have := (List.getElem?_eq_some_iff.1 hkk).1; omega
    · intro h x d body q f m
      dsimp only at m ⊢
      by_cases e : h = h0
      · subst e; rw [update_self] at m; cases m
        refine .inl ⟨_, by rw [(handle_eq.1 eh).1]; exact update_self .., ⟨_, by rw [(handle_eq.1 eh).1]; exact update_self .., rfl⟩,
          .inl rfl⟩
      · rw [update_of_ne e] at m
        rcases R.made h x d body q f m with ⟨r, -, ⟨r', -, g⟩, -⟩ | k
        · rw [hg] at g; cases g
        · exact .inr k
    · intro ℓ r e
      by_cases hℓ : ℓ = u
      · subst hℓ; dsimp only at e; rw [update_self] at e; cases e; exact lkey
      · dsimp only at e; rw [update_of_ne hℓ] at e; exact R.keyed ℓ r e
    · refine ⟨st, hst, fun e => ?_, fun r e => ?_⟩
      · dsimp only at e; rw [update_self] at e; cases e
      · dsimp only at e; rw [update_self] at e; cases e
        refine ⟨∅, ⟨fun _ => ⟨⟨h0, eh, by dsimp only [madeRun]; rw [shareBody_update eh, update_self]⟩, t0, rfl, k0⟩,
          (fun o e => nomatch e), (fun _ _ e => nomatch e), (fun _ _ _ _ e => nomatch e), (fun k _ => s0 k),
          (fun k e c => by rw [s0] at c; cases c), ⟨Finset.empty_subset _, rfl, fun _ => le_rfl⟩, (fun _ => rfl),
          (fun _ _ _ e => nomatch e)⟩⟩
    · intro ℓ hℓ
      obtain ⟨a1, a2, a3⟩ := R.targets ℓ hℓ
      refine ⟨a1, a2, fun r key g e kk => ?_⟩
      dsimp only at e; rw [update_of_ne (by omega)] at e
      rw [R.fresh ℓ (by omega)] at e; cases e
    · intro r e; dsimp only at e ⊢; rw [update_self] at e; cases e; exact ⟨by omega, np⟩
    · intro ℓ l; dsimp only at l ⊢; rw [update_of_ne (by omega)]; exact R.fresh ℓ (by omega)
    · intro h m; dsimp only at m ⊢
      rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨_, by rw [(handle_eq.1 eh).1]; exact update_self .., by rw [(handle_eq.1 eh).2]; exact le_refl 0⟩
      · obtain ⟨r, hr, l⟩ := R.used h m
        have ne : h.1.val ≠ u := fun c => by rw [c, nr] at hr; cases hr
        exact ⟨r, by rw [update_of_ne ne]; exact hr, l⟩
    · intro ℓ r e
      dsimp only at e ⊢
      by_cases hℓ : ℓ = u
      · subst hℓ; rw [update_self] at e; cases e; exact ⟨Nat.lt_succ_self _, lok, lT, fun o e => nomatch e⟩
      · rw [update_of_ne hℓ] at e
        obtain ⟨a, b⟩ := R.good ℓ r e
        exact ⟨by omega, b⟩
  · obtain ⟨eb, es⟩ := nok k
    rw [if_neg k, if_neg k, aft, aft, eb]
    have es' : y.1.2.2.runs = dL.s.2.runs ∧ y.1.2.1 = dL.s.1 ∧ y.1.2.2.keys = dL.s.2.keys ∧ y.1.2.2.corrupt = dL.s.2.corrupt ∧
        dL.s.2.next ≤ y.1.2.2.next := by rcases es with e | e <;> rw [e] <;> simp
    obtain ⟨r1, r2, r3, r4, r5⟩ := es'
    have r4' : y.1.2.2.keys = dL.s.2.keys := r3
    refine Same.mk rfl ⟨R.matrix.1.trans (by rw [r2]), R.matrix.2.trans (by rw [r2])⟩ ⟨rfl, rfl, rfl, rfl⟩
      (fun _ _ => rfl) rfl rfl R.grp R.keys R.slots R.mus ⟨fairL, fairR⟩ R.table R.many (fun _ => by rw [r1]; exact nr)
      (fun g e => by rw [hg] at e; cases e) ?_ (fun ℓ r e => by rw [r1] at e; first | exact R.keyed ℓ r e | (rw [r3]; exact R.keyed ℓ r e)) tw ?_ ?_
      (fun r e => by rw [r1, nr] at e; cases e) (fun ℓ l => by dsimp only at l; rw [r1]; exact R.fresh ℓ (by omega)) (by rw [r3]; exact R.count)
      (fun h m => by rw [r1]; exact R.used h m)
      (fun ℓ r e => by rw [r1] at e; obtain ⟨a, b⟩ := R.good ℓ r e; exact ⟨by dsimp only; omega, b⟩) R.written
    · intro h x d body q f m
      rcases R.made h x d body q f m with ⟨r, -, ⟨r', -, g⟩, -⟩ | k
      · rw [hg] at g; cases g
      · exact .inr k
    · obtain ⟨st, hst, fresh0, -⟩ := R.signer
      exact ⟨st, hst, fun _ => fresh0 nr, fun r e => by rw [r1, nr] at e; cases e⟩
    · intro ℓ hℓ
      obtain ⟨a1, a2, a3⟩ := R.targets ℓ hℓ
      exact ⟨a1, a2, fun r key g e kk => by unfold Desk.InGroup at g; rw [hgR] at g; obtain ⟨_, _, c⟩ := g; cases c⟩
end Nilas.U.Hands
