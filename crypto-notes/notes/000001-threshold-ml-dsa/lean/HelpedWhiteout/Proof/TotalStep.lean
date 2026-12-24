import HelpedWhiteout.Proof.TotalTally
import HelpedWhiteout.Proof.TotalLook
/-! # At a fixed table, each step with the ideal sums gives what the step with the total gives -/
noncomputable section
namespace HelpedWhiteout.Sessions.Total
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β γ : Type} {g : (z : Pt G) → Pt.Ans z}

theorem pure_le {a : β} {a' : γ} {φ : β → ℝ≥0∞} {φ' : γ → ℝ≥0∞} (h : φ a ≤ φ' a') :
    avg (fixed g (pure a)) φ ≤ avg (fixed g (pure a')) φ' := by rwa [fixed_pure, fixed_pure, avg_pure, avg_pure]
theorem bind_le (p : On G α) {k : α → On G β} {k' : α → On G γ} {φ : β → ℝ≥0∞} {φ' : γ → ℝ≥0∞}
    (h : ∀ a, avg (fixed g (k a)) φ ≤ avg (fixed g (k' a)) φ') : avg (fixed g (p >>= k)) φ ≤ avg (fixed g (p >>= k')) φ' := by
  rw [fixed_bind, fixed_bind, avg_bind, avg_bind]; exact avg_le_avg fun a _ => h a
theorem map_le {δ : Type} {p : On G α} {p' : On G β} {f : α → γ} {f' : β → δ} {φ : γ → ℝ≥0∞} {φ' : δ → ℝ≥0∞}
    (h : avg (fixed g p) (φ ∘ f) ≤ avg (fixed g p') (φ' ∘ f')) : avg (fixed g (f <$> p)) φ ≤ avg (fixed g (f' <$> p')) φ' := by
  rwa [fixed_map, fixed_map, avg_map, avg_map]
theorem step_le {i₀ : Given G} {F : Party G → Share G} {s : Pair}
    (key : ∀ S : Finset (Party G), G.T ≤ #S → ∑ j ∈ S, lagrange S j • F j = modp s.1) (share : ∀ j ∈ G.C, i₀.share j = F j)
    (x : Call G) {L : Log G} {K : Mid G} (ow : Place → Share G) (inv : L.Inv) {part} (h : Tally (ball g) F L K part)
    {φ φ' : x.Reply × Log G × Mid G → ℝ≥0∞}
    (le : ∀ r L' K' ow' part', Tally (ball g) F L' K' part' → φ (r, L', K') ≤ φ' (r, L', { K' with owed := ow' })) :
    avg (fixed g (step (summed i₀ F) x (L, K))) φ ≤
      avg (fixed g (step (totalled cellPiece G.piece i₀ s) x (L, { K with owed := ow }))) φ' := by
  cases x with
  | h y => exact bind_le _ fun _ => pure_le (le _ _ _ _ _ h)
  | com x sd => exact bind_le _ fun _ => pure_le (le _ _ _ _ _ h)
  | lend j β k =>
    simp only [step]; split_ifs with t
    swap; · exact pure_le (le _ _ _ _ _ h)
    refine map_le (bind_le _ fun y => bind_le _ fun δ => pure_le (le _ _ _ _ _
      (h.grow (fun _ m => List.mem_cons_of_mem _ m) (fun _ u a b => ⟨u, a, b⟩) (fun _ u a b => ⟨u, a, b⟩) rfl rfl fun π => ?_)))
    dsimp only
    by_cases c : π = (β.rid, k)
    · subst c; simp only [update_self, Prod.fst_add, modp_add]; abel
    · simp only [update_of_ne c]
  | commit i β k =>
    simp only [step]; split_ifs with t
    swap; · exact pure_le (le _ _ _ _ _ h)
    have keep {x u} (v) (a : L.token x = some u) : update L.token (β.rid, k, i) v x = some u := by
      rwa [update_of_ne fun c => by rw [c, t.2.2] at a; cases a]
    exact map_le (bind_le _ fun v => pure_le (le _ _ _ _ _
      (h.grow (fun _ m => List.mem_cons_of_mem _ m) (fun _ u a b => ⟨u, keep _ a, b⟩) (fun _ u a b => ⟨u, keep _ a, b⟩) rfl rfl fun _ => rfl)))
  | bind i β rq =>
    simp only [step]
    rcases e : L.token (rq.rid, rq.k, i) with _ | t
    · exact pure_le (le _ _ _ _ _ h)
    simp only [Option.elim]; split_ifs with c
    swap; · exact pure_le (le _ _ _ _ _ h)
    exact map_le (bind_le _ fun y => bind_le _ fun sd => pure_le (le _ _ _ _ _
      (h.bind inv (π := (rq.rid, rq.k)) e c.2.2.1 rq y rfl rfl rfl rfl rfl rfl rfl)))
  | answer i β k sd =>
    simp only [step]
    rcases e : L.token (β.rid, k, i) with _ | t
    · exact pure_le (le _ _ _ _ _ h)
    obtain ⟨sent, _ | rq, spent⟩ := t
    · exact pure_le (le _ _ _ _ _ h)
    simp only [Option.elim]; split_ifs with c
    swap; · exact pure_le (le _ _ _ _ _ h)
    obtain ⟨b, mem, rid, -, -, -, bound⟩ := inv.token _ _ e
    obtain rfl : b = β := c.1.2.2.2 b mem rid
    obtain ⟨r₁, r₂, -⟩ : b.rid = rq.rid ∧ k = rq.k ∧ True := by simpa using (bound rq rfl).1
    subst r₂
    rw [r₁] at e ⊢
    obtain ⟨o, K₁, ball, look⟩ := frame_looked (g := g) i₀.a.2 b rq sd K
    have h₁ : Tally (Total.ball g) F L (put K₁ K) part := ⟨h.total, h.held, h.said, h.fresh⟩
    have quiet (ch) : Tally (Total.ball g) F { L.put (rq.rid, rq.k, i) ⟨sent, some rq, true⟩ with charged := ch } (put K₁ K) part := by
      refine h₁.grow (fun _ m => m) (fun x u a b => ?_) (fun x u a b => ?_) rfl rfl fun _ => rfl <;>
        by_cases c : x = (rq.rid, rq.k, i)
      · subst c; exact ⟨_, update_self .., rfl⟩
      · exact ⟨u, (update_of_ne c ..).trans a, b⟩
      · subst c; exact ⟨_, update_self .., by simp⟩
      · exact ⟨u, (update_of_ne c ..).trans a, b⟩
    refine map_le ?_
    simp only [summed, totalled, settling, StateT.run]
    rw [fixed_bind, fixed_bind]
    erw [look K, look { K with owed := ow }]
    rw [PMF.pure_bind, PMF.pure_bind]
    rcases o with _ | ⟨ct, ch⟩
    · exact pure_le (le _ _ _ _ _ (quiet _))
    obtain rfl : ch = Total.ball g ct := ball _ rfl
    dsimp only
    by_cases p : G.Peak (Total.ball g ct)
    swap; · rw [if_pos p, if_pos p]; exact pure_le (le _ _ _ _ _ (quiet _))
    rw [if_neg (not_not.2 p), if_neg (not_not.2 p)]
    have next (z) {L' K'} := h₁.answer (L' := L') (K' := K') (π := (rq.rid, rq.k)) e c.2 mem r₁ rq ct z
    by_cases all : ∀ j ∈ (b.S \ G.C).erase i, ((rq.rid, rq.k), j, rq, ct) ∈ K.said
    · erw [if_pos all, if_pos all, h₁.last inv (π := (rq.rid, rq.k)) e c.2 c.1 r₁ all (key _ c.1.2.1) share]
      exact pure_le (le _ _ _ _ _ (next _ rfl rfl rfl rfl rfl rfl rfl))
    · erw [if_neg all, if_neg all]
      exact bind_le _ fun z => pure_le (le _ _ _ _ _ (next z rfl rfl rfl rfl rfl rfl rfl))
end HelpedWhiteout.Sessions.Total
