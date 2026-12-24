import SeedEngine.Keyed.Witness.Laid

/-! # Pages: the call that they replace, and an honest batch -/
noncomputable section
namespace SeedEngine.Witness.Pages
open Common Finset Function Classical Setting
open scoped ENNReal

section General
variable {G : Setting} [G.Chosen] (Y : G.Paging) (X : G.Profile)

/-- **The weights come from the pages.** Let `g` answer all calls. If a party of a program with a link takes the reply to round
`r₁ + 1`, its weights are those that the program reads from the pages under the digest of the first coin in this reply. -/
theorem lam_paged (g : (c : G.Hash ⊕ Y.Raw) → Two (Hash.Ans G) Y.Ans c) {P : G.Program} (hl : P.Linked) {j : G.H} {v v' : G.View}
    {sent m : G.Msg} {e : G.Str} (hr : v.len = P.tied) (rd : X.read P (P.tied + 1) e = some m)
    (h : ((advance call X P j v sent e).via Y.expand).via (fun c => (pure (g c) : Prog Empty (fun _ => Unit) _)) = pure (some v')) :
    P.lam v'.seen = (P.expand false (Y.read fun p => g (.inr (.inr (g (.inr (.inl (v.rid, m (.coin false)))), p))))).1 := by
  have keep : P.keep (P.tied + 1) m (.coin false) = m (.coin false) :=
    if_pos ⟨by simp [Program.when, hl], by omega, by rintro ⟨b, ⟨⟩⟩, nofun⟩
  have len : v.seen.length = P.tied := (List.length_map _).trans hr
  simp only [advance, hr, rd, hl, true_and, if_true, show ¬ P.tied + 1 = P.tied + 4 by omega, if_false, keep] at h
  split_ifs at h with c
  · cases h
  simp only [via_bind, via_call, via_map, via_pure, via_each, Paging.expand, each_pure, pure_bind, map_pure] at h
  have h' := Prog.ret.inj h
  split_ifs at h'
  cases h'
  simp only [Program.lam, View.seen, List.map_append, List.map_cons, List.map_nil]
  have last (a : G.Step) : Seen.step (v.seen ++ [a]) (P.tied + 1) = a := len ▸ Proof.Honest.step_last v.seen a
  exact (congrArg (fun s : G.Step => s.opened.1) (last _)).trans (congrArg
    (fun o => (P.expand false (Y.read fun p => g (.inr (.inr (g (.inr (.inl (v.rid, o))), p))))).1) (hr.symm ▸ keep))

/-- **No other round asks for pages.** -/
theorem other_rounds {P : G.Program} {j : G.H} {v : G.View} {sent : G.Msg} {e : G.Str} (h : ¬ P.Linked ∨ v.len ≠ P.tied) :
    (advance call X P j v sent e).Calls Hash.expands 0 := by
  have ha (z : G.Hash) : (call z : Prog G.Hash (Hash.Ans G) _).Calls Hash.expands (Hash.expands z).toNat := .call _
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees call P g m l >>= fun z => pure (f z)).Calls Hash.expands 0 :=
    .bind (a := 0) (b := 0) (Proof.Pages.trees_calls ha ..) fun _ => trivial
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (a := 0) (b := 0) (ha _) fun a => ?_)
  rw [if_neg fun c => h.elim (· c.1) (· (Nat.succ_injective c.2))]
  exact .ite (.bind (a := 0) (b := 0) (.map (ha _)) fun _ => .ite (t ..) trivial) (.ite (t ..) trivial)

/-- An environment that makes no call of its own for digests and pages. -/
def plainly {α : Type} (A : Prog G.Call (Call.Ans G) α) : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α :=
  A.via fun c => call (R := Two (Call.Ans G) Y.Ans) (.inl c)

/-- **An honest batch passes with pages,** but for the chances of `PassesMostly` and the price of pages at the calls of the batch. -/
theorem paged_passes (ok : G.Ok) (N : G.Matching) (p : G.Plan) (good : p.prog.Good N X) (fits : p.Fits X) {δ : ℝ} (near : Y.Near δ) :
    mean ((Y.world (realStart X) (engine X)).law (plainly Y (p.run X))) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance + p.refusal X + .ofReal (G.pageCost ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0 δ) := by
  have all : (plainly Y (p.run X)).Calls (fun _ => true) p.calls :=
    Keyed.Proof.calls_via_one (o := fun _ => true) (fun c => .call_one _) (Proof.Honest.run_calls good.shape)
  have step := (pagedStep G _ (realStart X) _ (sparingCode G X fun _ => N).1 Y δ near _ _
    ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0 ⟨all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
      all.of_le fun _ _ => rfl, by simpa using Few.of_calls (fun _ _ _ => rfl) all ∅,
      Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ _)⟩).1
  have plain (τ : Y.Draws) : Paging.layered τ (plainly Y (p.run X)) = p.run X := by
    simp only [plainly, Paging.layered, serve_via, serve_call, Paging.layer, serve_still, via_self, Functor.map_map, id_map']
  simp only [plain, PMF.bind_const, (sameCode G X (fun _ => N) _ _).1] at step
  refine ((Coupled.of_statDist step).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  rw [one_mul]
  exact passesMostly G ok X N p good fits
end General

/-- **A batch with a link passes with pages of bits** at the sizes in use, for any known streams, but for `2⁻¹²⁹`. -/
theorem linked_passes (Z : Sizes) (pos : Fin 2 ⊕ ((Lanes.G Z).Sums × Fin 4) ⊕ (Lanes.G Z).Sums ≃ Fin 47) (m : ℕ)
    (known : (Lanes.G Z).Table) :
    let X := Sizes.profile (n := Lanes.names Z.N) (Lanes.parse Z) Z.N
    let Y := spare Z (Lanes.names Z.N) pos strings
    let p := Keyed.Witness.tiedPlan Z m known
    p.prog.Linked ∧ mean ((Y.world (realStart X) (engine X)).law (plainly Y (p.run X)))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ .ofReal (1 / 2 ^ 129) := by
  intro X Y p
  have near : Y.Near (1 / 2 ^ 260) := (spare_near Z (Lanes.names Z.N) pos strings).trans (by
    rw [Fintype.card_fin]
    set_option exponentiation.threshold 800 in norm_num)
  refine ⟨singleton_nonempty _,
    (paged_passes Y X (Lanes.lanes_ok Z).1 _ p (Lanes.good Z m _) (Keyed.Witness.tiedPlan_fits ..) near).trans ?_⟩
  have c : p.calls ≤ 2 ^ 26 := Keyed.Witness.calls_small ..
  have b := cost_at_size (Lanes.G Z) (Z.setting_sizes _).2.2.2.1 ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0
    (by dsimp only; omega) (δ := 1 / 2 ^ 260) (by positivity) le_rfl
  have z : p.refusal X = 0 := by simp only [Plan.refusal, p, ind_neg (Keyed.Witness.tiedPlan_passes Z m known _ _), mean_const]
  rw [z, add_zero]
  refine (add_le_add (Keyed.Witness.node_small Z m) (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 130) (by linarith))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end SeedEngine.Witness.Pages
