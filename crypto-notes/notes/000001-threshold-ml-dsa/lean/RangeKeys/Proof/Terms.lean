import RangeKeys.Statement.Terms
import RangeKeys.Proof.Outer
import RangeKeys.Proof.Top
/-! # A card binds its terms -/
noncomputable section
namespace RangeKeys.Terms
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ}

theorem act_vouches (a : Rho × Mat) (s : State G) (κ l) (x : Ask G) : Leaves (fun r => r.2.vouched = s.vouched ∨
    ∃ ops terms t, x = .vouch ops terms ∧ r.2.vouched = (l, G.str (PK.of a t) terms) :: s.vouched) (act s κ l a x) := by
  cases x with
  | vouch ops terms =>
    simp only [act]; split
    · split
      · refine leaves_any _ fun o => ?_
        cases o with
        | none => exact .inl rfl
        | some pad => exact .inr ⟨ops, terms, _, rfl, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  | give | echoDeal | echoPlan => simp only [act]; show _ ∨ _; split <;> exact .inl rfl
  | deal =>
    simp only [act]; split
    · exact .inl rfl
    · exact leaves_any _ fun _ => leaves_any _ fun _ => .inl rfl
  | take =>
    simp only [act]; split
    · exact leaves_any _ fun _ => .inl rfl
    · exact .inl rfl
  | spares | openKey | request | «open» =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun _ => .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact leaves_mono (respond_state ..) fun r hr => .inl (by rw [hr])
        | none =>
          refine leaves_any _ fun o => ?_
          cases o with
          | none => exact .inl rfl
          | some pad =>
            refine leaves_any _ fun c => ?_
            split
            · exact leaves_mono (respond_state ..) fun r hr => .inl (by rw [hr]; rfl)
            · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
theorem only_by_vouch (hT : G.Termed) (a) (x : Move G) (s : State G) : Leaves (fun r => ∀ l pk terms,
    (l, G.str pk terms) ∈ r.2.vouched → (l, G.str pk terms) ∈ s.vouched ∨ ∃ κ ops, x = .ask κ l (.vouch ops terms)) (host a x s) := by
  cases x with
  | hash x => exact RangeKeys.leaves_map _ fun _ _ _ _ => .inl
  | commit e op => exact RangeKeys.leaves_map _ fun _ _ _ _ => .inl
  | sign i m =>
    simp only [host]; split
    · exact RangeKeys.leaves_map _ fun _ _ _ _ => .inl
    · exact fun _ _ _ => .inl
  | ask κ l x =>
    simp only [host]; split
    · exact fun _ _ _ => .inl
    · refine leaves_via (leaves_mono (act_vouches a s κ l x) ?_) _
      rintro r (e | ⟨ops, terms, t, rfl, e⟩) l' pk terms' h <;> rw [e] at h
      · exact .inl h
      · refine (List.mem_cons.1 h).elim (fun c => .inr ?_) .inl
        obtain ⟨rfl, c'⟩ := Prod.mk.inj c
        exact ⟨κ, ops, by rw [hT _ _ _ _ c']⟩

variable (g : (z : Point G) → z.Ans) (𝒜 : Adversary G)
theorem over_event (P : Ending G → Prop) (P' : Rho × Mat → Forgery G → Prop → State G → Prop)
    (e : ∀ x, P x = P' x.a x.f x.ok x.s) : mean (fixed g (P <$> game 𝒜)) ind =
      overRun g 𝒜 fun a f s card => ind (P' a f (Ok (hashOf g) a f card) s) := by
  simp only [game, play_eq, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_hash, mean_passes, e]; rfl
theorem of_unvouched {H a} {f : Forgery G} {s : State G} {card} (ok : Ok H a f card)
    (h : ∃ i, f.who i ∉ G.C ∧ (f.who i, G.str f.pk f.terms) ∉ s.vouched) : ∃ i ∈ G.Cᶜ, card (f.slot i) ∧ Unvouched f s i :=
  let ⟨n, hn, v⟩ := h; ⟨f.who n, mem_compl.2 hn, by rw [slot_who]; exact ok.1 n hn, by rw [slot_who], v⟩
theorem sum_ne_top : ∑ i ∈ G.Cᶜ, lazy Point.law (eufGame 𝒜 i) (fun _ => none) True ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _
theorem sum_euf : (∑ i ∈ G.Cᶜ, lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal =
    ∑ i ∈ G.Cᶜ, G.Γ.euf World.rom.env (toEuf 𝒜 i) := by
  rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]; exact sum_congr rfl fun i _ => (euf_eq 𝒜 i).symm
theorem unvouched_le : chance 𝒜 Ending.Unvouched ≤ ∑ i ∈ G.Cᶜ, G.Γ.euf World.rom.env (toEuf 𝒜 i) := by
  have key := averaged_sum Point.law G.Cᶜ (Ending.Unvouched <$> game 𝒜) (eufGame 𝒜) (pure False) (pure false) fun g => by
    rw [over_event g 𝒜 Ending.Unvouched (fun _ f ok s => ok ∧ ∃ i, f.who i ∉ G.C ∧ (f.who i, G.str f.pk f.terms) ∉ s.vouched) fun _ => rfl]
    refine le_trans ?_ ((sum_le_sum fun i _ => over_euf g 𝒜 i).trans (le_self_add.trans le_self_add))
    simp only [overRun, ← mean_sum]
    exact mean_mono _ fun a _ => mean_mono _ fun r _ => mean_mono _ fun card _ =>
      (ind_mono fun x => of_unvouched x.1 x.2).trans (ind_exists_mem_le ..)
  rw [← sum_euf]
  refine ENNReal.toReal_mono (sum_ne_top 𝒜) (key.trans (le_of_eq ?_))
  simp [lazy_pure]
theorem outer_broken (hG : G.Fit E w) (m) (hm : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) :
    chance 𝒜 Ending.Broken ≤ outer 𝒜 m + (realGame G).chance 𝒜 := by
  have key := averaged_sum Point.law G.Cᶜ (Ending.Broken <$> game 𝒜) (eufGame 𝒜) (if m ≤ 1 then pure False else msisGame 𝒜)
    ((realGame G).play 𝒜) fun g => by
    have e : mean (fixed g (if m ≤ 1 then pure False else msisGame 𝒜)) ind = overRun g 𝒜 fun a f _ _ =>
        ind (¬ m ≤ 1 ∧ Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (hashOf g s.ct))))) := by
      split
      · rename_i h; simp [overRun, h, fixed_pure, ind]
      · rename_i h; simp only [over_msis, h, not_false_eq_true, true_and]
    rw [over_event g 𝒜 Ending.Broken (fun a f ok s => (ok ∧ #(s.heldOn a f.pk f.msg) < f.sigs.length) ∨
      ok ∧ ∃ i, f.who i ∉ G.C ∧ (f.who i, G.str f.pk f.terms) ∉ s.vouched) fun _ => rfl, over_core, e]
    refine le_trans ?_ (add_le_add (add_le_add (sum_le_sum fun i _ => over_euf g 𝒜 i) le_rfl) le_rfl)
    simp only [overRun, ← mean_sum, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => mean_mono _ fun card _ => ?_
    have h := fixed_leaves g (body_leaves a 𝒜 hm) r hr
    refine (ind_mono fun x => or_assoc.2 (x.elim (fun x => split_forged hG (hashOf g) h.1 h.2 x.1 x.2)
      fun x => .inl (of_unvouched x.1 x.2))).trans ((ind_or_le ..).trans ?_)
    exact add_le_add ((ind_or_le ..).trans (add_le_add (ind_exists_mem_le ..) le_rfl)) le_rfl
  have ne {α : Type} (p : PMF α) (x) : p x ≠ ⊤ := PMF.apply_ne_top _ _
  have := toReal_le_add (ENNReal.add_ne_top.2 ⟨sum_ne_top 𝒜, ne _ _⟩) (ne _ _) key
  rw [ENNReal.toReal_add (sum_ne_top 𝒜) (ne _ _), sum_euf] at this
  refine this.trans (le_of_eq ?_)
  rw [outer, plays.2]
  congr 2
  split
  · simp [show (pure False : O G Prop) = .ret False from rfl, lazy]
  · exact (msis_eq 𝒜).symm
theorem binds_of (h2 : Reshares) (h3 : Seals) (h4 : Reads) (h5 : Guards) (h6 : Guesses) (h7 : Counts) (one : BoundRules) : Binds :=
  ⟨fun _ => only_by_vouch, fun G E w hG 𝒜 => ⟨unvouched_le 𝒜, fun W eS μ fit n m v hA hv =>
    (outer_broken 𝒜 hG m hA.2).trans (add_le_add le_rfl (lift_mono G v _ (chance_nonneg _ _)
      (signer_le outer_holds h2 h3 h4 h5 h6 h7 one G E w hG W eS μ fit 𝒜 n m v hA hv)
      (core_near h2 h3 h4 h5 h6 h7 G E w hG 𝒜 n m v hA hv)))⟩,
    fun G pre e pk t pk' t' h => by
      simp only [e, List.append_assoc, List.append_cancel_left_eq] at h
      exact (List.append_inj h (by simp [PK.length_encode])).2⟩
end RangeKeys.Terms
