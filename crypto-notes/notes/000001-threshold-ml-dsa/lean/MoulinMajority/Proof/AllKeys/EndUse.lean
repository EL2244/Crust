import MoulinMajority.Proof.AllKeys.EndFitUse
import MoulinMajority.Proof.AllKeys.EndStep
import MoulinMajority.Proof.Reduction.TopBuilt
open Common.Hop Moulin.Proof.OneKey MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {α β : Type} (C : Caps) (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)

theorem fixed_map_below (f : α → β) (p : P α) (l : List KeyState) : fixed (rightOf G) ((f <$> below p).serve
    (Hop.under Nothing (boxB C)) l) = (fixed (fun y => G (.inr y)) p).map fun a => (f a, l) := by
  rw [serve_map, fixed_map, fixed_below, PMF.map_comp]; rfl

theorem hostL_use (κ : ℕ) (u : IdealSigner.Use) (s : LeftS) : fixed G (hostL C (.under κ (.use u)) s) =
    if κ ∈ s.1.2.1 then (fixed (fun y => G (.inr y)) (reply C (fun _ => .first) (.use (s.1.2.1.idxOf κ) u) s.2)).map
      (fun r => (r.1, s.1, r.2)) else .pure (none, s) := by
  simp only [hostL, Law.nest, fixed_map]
  change PMF.map (fun r : (_ × Up) × Store => (r.1.1, r.1.2, r.2)) (fixed G (((toKeys C).host (.under κ (.use u)) s.1 :
    Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (_ × Up)).serve (Hop.under Ora.Ans (reply C fun _ => .first)) s.2)) = _
  by_cases c : κ ∈ s.1.2.1
  · rw [if_pos c]
    have e : ((toKeys C).host (.under κ (.use u)) s.1 : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (_ × Up)) =
        .ask (.inl (.use (s.1.2.1.idxOf κ) u)) fun v => .ret (v, s.1) := if_pos c
    rw [e]
    refine (congrArg (PMF.map _) (fixed_below_ask G (reply C fun _ => .first) _ (fun v => (v, s.1)) s.2)).trans ?_
    rw [PMF.map_comp]; rfl
  · rw [if_neg c]
    have e : ((toKeys C).host (.under κ (.use u)) s.1 : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (_ × Up)) =
        pure (none, s.1) := if_neg c
    rw [e]; exact PMF.pure_map ..
theorem bare_use (κ : ℕ) (u : IdealSigner.Use) (ss : List Seen) (cov : Cover) :
    ((toBare C).host (.under κ (.use u)) (ss, cov) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (_ × (List Seen × Cover))) =
      match ss[κ]? with
      | some ⟨cls, rho, some (pk, T), tries⟩ => if Room C (ss.map (·.attempts)) u then
          (fun | some x => (some x.1, ss.set κ ⟨cls, rho, some (pk, T), x.2.1⟩, x.2.2) | none => (none, ss, cov)) <$>
            below (simulate C cls.row pk T u (tries, cov))
        else pure (none, ss, cov)
      | _ => pure (none, ss, cov) := by
  rcases e : ss[κ]? with _ | ⟨cls, rho, _ | ⟨pk, T⟩, tries⟩ <;> simp only [toBare, e] <;> rfl
theorem hostR_use (κ : ℕ) (u : IdealSigner.Use) (ss : List Seen) (cov : Cover) (l : List KeyState) :
    fixed (rightOf G) (hostR C (.under κ (.use u)) ((ss, cov), l)) = match ss[κ]? with
      | some ⟨cls, rho, some (pk, T), tries⟩ => if Room C (ss.map (·.attempts)) u then
          (fixed (fun y => G (.inr y)) (simulate C cls.row pk T u (tries, cov))).map (fun
            | some x => (some x.1, (ss.set κ ⟨cls, rho, some (pk, T), x.2.1⟩, x.2.2), l)
            | none => (none, (ss, cov), l))
        else .pure (none, (ss, cov), l)
      | _ => .pure (none, (ss, cov), l) := by
  simp only [hostR, Law.nest, fixed_map]
  change PMF.map (fun r : (_ × (List Seen × Cover)) × List KeyState => (r.1.1, r.1.2, r.2)) (fixed (rightOf G)
    (((toBare C).host (.under κ (.use u)) (ss, cov) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (_ × (List Seen × Cover))).serve
    (Hop.under Nothing (boxB C)) l)) = _
  rw [bare_use]
  rcases ss[κ]? with _ | ⟨cls, rho, _ | ⟨pk, T⟩, tries⟩
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · dsimp only
    split_ifs
    · refine (congrArg (PMF.map _) (fixed_map_below C G _ _ l)).trans ?_
      rw [PMF.map_comp]
      congr 1; funext r; rcases r with _ | r <;> rfl
    · exact PMF.pure_map ..

theorem reply_use (j : ℕ) (u : IdealSigner.Use) (ks : List Kept) (cov : Cover) {k : Kept} (hk : ks[j]? = some k) :
    reply C (fun _ => .first) (.use j u) (ks, cov) = (fun
      | some x => (some x.1, ks.set j { k with tries := x.2.1 }, x.2.2)
      | none => (none, (ks, cov))) <$> simulate (share C ks j) k.cls.row k.pk k.T u (k.tries, cov) := by
  simp only [reply, hk]; rfl
theorem step_use (κ : ℕ) (u : IdealSigner.Use) {l : List KeyState} {js : List ℕ} {ks : List Kept} {cov : Cover}
    {ss : List Seen} (hf : Fit l js ks cov ss) (F : (Call.under κ (.use u)).Reply × LeftS → ℝ≥0∞)
    (F' : (Call.under κ (.use u)).Reply × RightS → ℝ≥0∞) (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C (.under κ (.use u)) ((l, js, false), ks, cov))) F ≤
      avg (fixed (rightOf G) (hostR C (.under κ (.use u)) ((ss, cov), l))) F' := by
  have same : avg (PMF.pure (none, ((l, js, false), ks, cov))) F ≤ avg (PMF.pure (none, ((ss, cov), l))) F' := by
    rw [avg_pure, avg_pure]; exact hF _ _ _ ⟨rfl, rfl, rfl, hf⟩
  rw [hostL_use, hostR_use]
  dsimp only
  by_cases hj : κ ∈ js
  · rw [if_pos hj]
    have ljs : js.idxOf κ < js.length := List.idxOf_lt_length_of_mem hj
    obtain ⟨k, hk⟩ : ∃ k, ks[js.idxOf κ]? = some k := ⟨_, List.getElem?_eq_getElem (hf.klen ▸ ljs)⟩
    obtain ⟨κ', h0, x0, a, b, d, e⟩ := hf.kept _ k hk
    obtain rfl : κ' = κ := Option.some.inj (a.symm.trans (List.getElem?_idxOf hj))
    obtain ⟨c1, c2, -⟩ := hf.seen κ' h0 x0 b d
    obtain ⟨cls, rho, live, tries⟩ := x0
    dsimp only at c1 c2 e
    obtain rfl : live = some (k.pk, k.T) := c2.trans e.2.2.2
    obtain rfl : cls = k.cls := c1.trans e.1.symm
    obtain rfl : tries = k.tries := e.2.2.1.symm
    rw [d]
    dsimp only
    have lt : js.idxOf κ' < ks.length := (List.getElem?_eq_some_iff.1 hk).1
    have kk : ks[js.idxOf κ'] = k := (List.getElem?_eq_some_iff.1 hk).2
    rw [reply_use C _ u ks cov hk, simulate_less C (share C ks _) ((ks.eraseIdx (js.idxOf κ')).map (·.tries.blocks.length)).sum
      ((ks.eraseIdx (js.idxOf κ')).map (·.tries.mus.length)).sum rfl rfl]
    have eb := sum_erase (fun y : Kept => y.tries.blocks.length) ks _ lt
    have em := sum_erase (fun y : Kept => y.tries.mus.length) ks _ lt
    rw [kk] at eb em
    have room : Room C (ss.map (·.attempts)) u ↔ roomAt C (((ks.eraseIdx (js.idxOf κ')).map (·.tries.blocks.length)).sum +
        k.tries.blocks.length) (((ks.eraseIdx (js.idxOf κ')).map (·.tries.mus.length)).sum + k.tries.mus.length) u := by
      rw [room_eq, List.map_map, List.map_map]
      change roomAt C (ss.map (·.attempts.blocks.length)).sum (ss.map (·.attempts.mus.length)).sum u ↔ _
      rw [hf.blocks, hf.mus, ← eb, ← em]
    by_cases c : Room C (ss.map (·.attempts)) u
    · rw [if_pos (room.1 c), if_pos c, fixed_map, PMF.map_comp]
      refine avg_le_maps _ _ hF fun r hr => ?_
      rcases r with _ | ⟨v, t', cov'⟩
      · exact ⟨rfl, rfl, rfl, rfl, hf⟩
      · have g := Shared.Gauss.Core.support_fixed _ (simulate_grows C k.cls.row k.pk k.T u (k.tries, cov)) _ hr _ rfl
        exact ⟨rfl, rfl, rfl, rfl, fit_use hf a hk d (by simp) (g.imp id fun h => h.2)⟩
    · rw [if_neg (mt room.2 c), if_neg c]
      exact le_of_eq_of_le (congrArg (avg · F) (PMF.pure_map _ _)) same
  · rw [if_neg hj]
    rcases e : ss[κ]? with _ | ⟨cls, rho, _ | ⟨pk, T⟩, tries⟩
    · exact same
    · exact same
    · exfalso
      obtain ⟨h, hh⟩ : ∃ h, l[κ]? = some h := ⟨_, List.getElem?_eq_getElem (hf.lt e)⟩
      have c := (hf.seen κ h _ hh e).2.1
      exact hj ((hf.joined κ).2 ⟨h, hh, by rw [← c]; simp⟩)
end MoulinMajority.AllKeys.End
