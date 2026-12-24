import RangeKeys.Proof.OuterFixed
/-! # A forgery is a forged vouch, two signatures at one point, or a forgery of the core -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ}

/-- The card holds a vouch of party `i` on a string that `i` did not vouch for. -/
def Unvouched (f : Forgery G) (s : State G) (i : Party G) : Prop :=
  f.who (f.slot i) = i ∧ (i, G.str f.pk f.terms) ∉ s.vouched
theorem slot_who (f : Forgery G) (n : Fin G.D) : f.slot (f.who n) = n := by
  have e : ∃ m, f.who m = f.who n := ⟨n, rfl⟩
  rw [Forgery.slot, dif_pos e]; exact f.who.injective e.choose_spec
theorem split_forged (hG : G.Fit E w) (H : Bytes → Out) {a : Rho × Mat} {f : Forgery G} {s : State G} (hs : Inv a s) {m : ℕ}
    (hm : f.sigs.length ≤ m) {card} (ok : Ok H a f card) (few : #(s.heldOn a f.pk f.msg) < f.sigs.length) :
    (∃ i ∈ G.Cᶜ, card (f.slot i) ∧ Unvouched f s i) ∨
      (¬ m ≤ 1 ∧ Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (H s.ct))))) ∨
      Core false a f ⟨Ok H a f card, pointsAt H f, muAt H f.pk f.msg⟩ s := by
  obtain ⟨n, hn⟩ := hG.some_honest f.who.injective
  by_cases v : (f.who n, G.str f.pk f.terms) ∈ s.vouched
  · refine .inr ?_
    by_cases d : (pointsAt H f).Nodup
    · obtain ⟨κ, t, terms, e, e'⟩ := hs.vouched _ v
      exact .inr ⟨ok, d, κ, _, t, e, (hG.names _ _ _ _ e').symm, (card_filter_le _ _).trans_lt few⟩
    · obtain ⟨κ, t, terms, -, e⟩ := hs.vouched _ v
      refine .inl ⟨fun h1 => d ?_, short_of_twice H a f ok (ok.2.1 (PK.encode_inj (hG.names _ _ _ _ e)).1) d⟩
      have : (pointsAt H f).length ≤ 1 := by rw [pointsAt, List.length_map]; omega
      match pointsAt H f, this with
      | [], _ => exact List.nodup_nil
      | [_], _ => exact List.nodup_singleton _
  · exact .inl ⟨f.who n, mem_compl.2 hn, by rw [slot_who]; exact ok.1 n hn, by rw [slot_who], v⟩
theorem body_leaves (a : Rho × Mat) (𝒜 : Adversary G) {m : ℕ} (hm : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) :
    Leaves (fun r => Inv a r.2.2 ∧ r.2.1.sigs.length ≤ m) (body a 𝒜) :=
  leaves_any _ fun _ => leaves_bind (leaves_via (leaves_and (leaves_serve_inv (I := Inv a)
    (fun x _ h => leaves_mono (host_inv x h) fun _ => And.left) _ inv_empty) (leaves_serve (hm _) _ _)) _) fun _ => id

variable (g : (z : Point G) → z.Ans) (𝒜 : Adversary G)
/-- The mean of `φ` over the matrix, the run and the verdicts on the vouches. -/
def overRun (φ : Rho × Mat → Forgery G → State G → (Fin G.D → Prop) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (fixed g (body a 𝒜)) fun r =>
    mean (each G.D (verdict (hashOf g) (fun i => (r.1 i).1) r.2.1)) (φ a r.2.1 r.2.2)
theorem over_forged : mean (fixed g (Ending.Forged <$> game 𝒜)) ind =
    overRun g 𝒜 fun a f s card => ind (Ok (hashOf g) a f card ∧ #(s.heldOn a f.pk f.msg) < f.sigs.length) := by
  simp only [game, play_eq, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_hash, mean_passes]; rfl
theorem over_core : mean (fixed g ((realGame G).play 𝒜 : O G Bool)) (fun b => ind (b = true)) =
    overRun g 𝒜 fun a f s card => ind (Core false a f ⟨Ok (hashOf g) a f card, pointsAt (hashOf g) f, muAt (hashOf g) f.pk f.msg⟩ s) := by
  rw [realGame_play]
  simp only [mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_hash, mean_facts, decide_eq_true_eq]; rfl
theorem over_msis : mean (fixed g (msisGame 𝒜)) ind =
    overRun g 𝒜 fun a f _ _ => ind (Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (hashOf g s.ct))))) := by
  have (f : Forgery G) : fixed (V := fun _ => Out) (hashOf g)
      (f.sigs.mapM fun σ => do pure (σ.z, (← recompute call f.pk f.msg σ).2.1) : P _) =
      .pure (f.sigs.map fun s => (s.z, w1At f.pk s (hashOf g s.ct))) := fixed_mapM _ (fun _ => rfl) _
  simp only [msisGame, play_eq, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_hash, mean_passes, this, mean_pure]
  rfl
theorem over_euf (i : Party G) :
    (overRun g 𝒜 fun _ f s card => ind (card (f.slot i) ∧ Unvouched f s i)) ≤ mean (fixed g (eufGame 𝒜 i)) ind := by
  simp only [eufGame, overRun, body, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_each']
  rw [mean_comm (fixed g (G.Γ.keygen.via hash))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ i]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun j => (update k i k₀ j).1) = update (fun j => (k j).1) i k₀.1 := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [← logged_fst i a.2 k k₀ _ [], mean_fixed_map, pub]
  refine mean_mono _ fun r hr => ?_
  have al := fixed_leaves g (logged_run i k₀.2 a.2 k a _) r hr
  rw [mean_coord _ (r.1.1.slot i) fun v => ind (v ∧ Unvouched r.1.1 r.1.2 i), fixed_hash]
  by_cases u : Unvouched r.1.1 r.1.2 i
  · rw [verdict, u.1, update_self]
    exact mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, fun c => (al _ c).elim u.2 fun n => n _ _ rfl⟩
  · exact (mean_le _ fun v _ => (ind_neg fun h => u h.2).le).trans zero_le

theorem outer_holds : Outer := by
  intro G E w hG 𝒜 m hm
  have key := averaged_sum Point.law G.Cᶜ (Ending.Forged <$> game 𝒜) (eufGame 𝒜) (if m ≤ 1 then pure False else msisGame 𝒜)
    ((realGame G).play 𝒜) fun g => by
    have e : mean (fixed g (if m ≤ 1 then pure False else msisGame 𝒜)) ind = overRun g 𝒜 fun a f _ _ =>
        ind (¬ m ≤ 1 ∧ Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (hashOf g s.ct))))) := by
      split
      · rename_i h; simp [overRun, h, fixed_pure, ind]
      · rename_i h; simp only [over_msis, h, not_false_eq_true, true_and]
    rw [over_forged, over_core, e]
    refine le_trans ?_ (add_le_add (add_le_add (sum_le_sum fun i _ => over_euf g 𝒜 i) le_rfl) le_rfl)
    simp only [overRun, ← mean_sum, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => mean_mono _ fun card _ => ?_
    have h := fixed_leaves g (body_leaves a 𝒜 hm) r hr
    refine (ind_mono fun x => or_assoc.2 (split_forged hG (hashOf g) h.1 h.2 x.1 x.2)).trans ((ind_or_le ..).trans ?_)
    exact add_le_add ((ind_or_le ..).trans (add_le_add (ind_exists_mem_le ..) le_rfl)) le_rfl
  have ne {α : Type} (p : PMF α) (x) : p x ≠ ⊤ := PMF.apply_ne_top _ _
  have s : ∑ i ∈ G.Cᶜ, lazy Point.law (eufGame 𝒜 i) (fun _ => none) True ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ne _ _
  have := toReal_le_add (ENNReal.add_ne_top.2 ⟨s, ne _ _⟩) (ne _ _) key
  rw [ENNReal.toReal_add s (ne _ _), ENNReal.toReal_sum fun _ _ => ne _ _] at this
  refine this.trans (le_of_eq ?_)
  rw [outer, plays.2]
  congr 2
  · exact sum_congr rfl fun i _ => (euf_eq 𝒜 i).symm
  · split
    · simp [show (pure False : O G Prop) = .ret False from rfl, lazy]
    · exact (msis_eq 𝒜).symm
end RangeKeys
