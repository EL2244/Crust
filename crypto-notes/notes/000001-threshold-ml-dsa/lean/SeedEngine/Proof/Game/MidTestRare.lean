import SeedEngine.Proof.Game.MidTestShift
import SeedEngine.Proof.CheckRing
/-! A target that may not pass passes with chance at most one over the size of a residue field. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track} {u : G.Table}

theorem inv_residues {k : ℕ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (hk' : k ≤ residues Λ) :
    (1 : ℝ≥0∞) / residues Λ ≤ 1 / k := ENNReal.div_le_div_left (Nat.cast_le.2 hk') _

theorem unif_hit {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (y : Λ) :
    mean (unif Λ) (fun a => ind (y + a = 0)) ≤ 1 / residues Λ := by
  have e : ∀ a, (y + a = 0) = (a = -y) := fun a => propext ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
  simp only [e]
  rw [mean_ind_eq, unif, PMF.uniformOfFintype_apply, one_div, ← Nat.card_eq_fintype_card]
  exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.card_le_card_of_surjective _ IsLocalRing.residue_surjective))

theorem unif_add {A : Type} [AddCommGroup A] [Fintype A] {Y : Type} (x : A) (f : A → Y) :
    (unif A).map (fun δ => f (x + δ)) = (unif A).map f :=
  ext_mean fun g => by rw [mean_map, mean_map]; exact mean_unif_equiv (Equiv.addLeft x) fun a => g (f a)

/-- Before Verdict is complete, a pad that nothing has read makes the kept value uniform. -/
theorem rare_early (hs : Inv X M m Γ none) (hm : ∃ u, Matches X m Γ u) (hh : Γ.hist i n = some h)
    (hn : ¬ Others h.P.preparers i (m.1.told h.v.now)) {c : G.Rg} (hc : c ∈ X.rings h.P) (y : (G.ring c).Λ) :
    mean (post X m Γ) (fun u => ind (y + h.L.toward X (tbl m u h.P) i i c = 0)) ≤ 1 / residues (G.ring c).Λ := by
  obtain ⟨B, T, -, -, r⟩ := hs.run i n h hh
  obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.1 r.honest.2.1
  unfold Others at hn
  push Not at hn
  obtain ⟨l, hl, hl'⟩ := hn
  obtain ⟨ne, hl⟩ := mem_erase.1 hl
  obtain ⟨lp, lc⟩ := mem_sdiff.1 hl
  let d : (G.ring c).Λ → G.Table := fun δ => blindMove 0 (Pi.single h.v.now (Pi.single i (Pi.single s(i, l) (Pi.single c (signed i l δ)))))
  have law := post_moves (X := X) hm (fun u => h.L.toward X (tbl m u h.P) i i c) d (fun δ u hu => matches_moves hk hu
    fun j n' h' a1 a2 a3 w a4 a5 c' => ?_) (unif _) fun u _ => ?_
  · refine le_trans (le_of_eq ?_) (unif_hit y)
    rw [← law, mean_map]
  · unfold verdictGain
    split_ifs with q
    · have z : (fun U : G.Sets => if U = G.plus then (blindMove (G := G) 0 (Pi.single h.v.now (Pi.single i (Pi.single s(i, l)
          (Pi.single c (signed i l δ)))))).blind h'.L.view.rid G.plus w c' else 0) = 0 := by
        funext U; split_ifs <;> rfl
      rw [z, map_zero, zero_add]
      refine sum_eq_zero fun l' _ => ?_
      have : (blindMove (G := G) 0 (Pi.single h.v.now (Pi.single i (Pi.single s(i, l) (Pi.single c (signed i l δ)))))).verdict
          h'.L.view.now w s(j, l') = 0 := by
        simp only [blindMove]
        by_cases e1 : h'.L.view.now = h.v.now
        · rw [e1, Pi.single_eq_same]
          by_cases e2 : w = i
          · subst e2
            rw [Pi.single_eq_same, Pi.single_eq_of_ne]
            intro e3
            rcases Sym2.eq_iff.1 e3 with ⟨e, -⟩ | ⟨e, -⟩
            · exact a5 e.symm
            · subst e
              exact hl' ((hs.told _ _).2 ⟨n', h', a1, a2, a3, e1.symm⟩)
          · rw [Pi.single_eq_of_ne e2]; rfl
        · rw [Pi.single_eq_of_ne e1]; rfl
      rw [this]; simp [signed]
    · rfl
  · have : ∀ δ, h.L.toward X (tbl m (shifted u (d δ)) h.P) i i c = h.L.toward X (tbl m u h.P) i i c + δ := fun δ => by
      rw [shift_toward hk]
      congr 1
      unfold verdictGain
      have z : (fun U : G.Sets => if U = G.plus then (d δ).blind h.L.view.rid G.plus i c else 0) = 0 := by
        funext U; split_ifs <;> rfl
      rw [if_pos hc, z, map_zero, ite_self, zero_add, sum_eq_single_of_mem l]
      · rw [if_pos (quiet_of r.honest.1 lc)]
        simp only [d, blindMove, Pi.single_eq_same, Pad.signed_signed]
      · rw [ends_eq (mem_insert_self _ _)]
        exact mem_erase.2 ⟨ne, mem_insert_of_mem lp⟩
      · intro l' _ e
        have : s(i, l') ≠ s(i, l) := fun q => e (Sym2.congr_right.1 q)
        simp only [d, blindMove, Pi.single_eq_same, Pi.single_eq_of_ne this]
        simp [signed]
    simp only [this]
    exact (unif_add (h.L.toward X (tbl m u h.P) i i c) id).trans (PMF.map_id _)

/-- On a complete view with a tested wire other than zero, the hidden blinds hide the kept value. -/
theorem Ripe.rare_late (k : Ripe X M m Γ i n h B T) (ok : G.Ok) (hX : X.Ok M) (hm : ∃ u, Matches X m Γ u) {c : G.Rg}
    (hc : c ∈ X.rings h.P) (hz : ∃ a, ∑ s, h.P.tested c none (m.2.1.world h.rid B) h.v.seen a s ≠ 0) (y : (G.ring c).Λ) :
    mean (post X m Γ) (fun u => ind (y + h.L.toward X (tbl m u h.P) i i c = 0)) ≤ 1 / residues (G.ring c).Λ := by
  obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.1 k.run.honest.2.1
  have hi := k.run.honest.1
  obtain ⟨u₀, -⟩ := id hm
  have : Nonempty (Past G) := ⟨h⟩
  choose! N H a1 a2 a3 a4 using fun j (p : j ∈ h.P.preparers ∧ j ∉ G.corrupt) => k.holds hX p.1 p.2
  let Δ : G.Tested → (G.ring c).Λ := fun a => ∑ s, h.P.tested c none (m.2.1.world h.rid B) h.v.seen a s
  let own : (G.Tested → (G.ring c).Λ) → G.H → (G.ring c).Λ := fun β j =>
    blindedHom h.P c (some j) ((H j).L.world (tbl m u₀ h.P)) h.v.seen fun U => if U = G.plus then β else 0
  let bl (β : G.Tested → (G.ring c).Λ) : G.Dg → G.Sets → G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ :=
    Pi.single h.rid (Pi.single G.plus (Pi.single i (Pi.single c β)))
  let pd (β : G.Tested → (G.ring c).Λ) : G.Dg → G.H → Sym2 G.H → G.Ver :=
    Pi.single h.v.now (Pi.single i fun a => Pi.single c
      (∑ j ∈ (h.P.preparers \ G.corrupt).erase i, if a = s(j, i) then -signed j i (own β j) else 0))
  have keeps : ∀ β u, Matches X m Γ u → Matches X m Γ (shifted u (blindMove (bl β) (pd β))) ∧
      Matches X m Γ (shifted u (back (blindMove (bl β) (pd β)))) := fun β u hu => matches_moves hk hu
    fun j n' h' b1 b2 b3 w b4 b5 c' => by
      obtain ⟨B', T', -, -, r⟩ := k.inv.run j n' h' b1
      unfold verdictGain
      rw [if_pos b2]
      split_ifs with q
      swap
      · rfl
      by_cases e : h'.rid = h.rid ∧ w = i ∧ c' = c
      · obtain ⟨e1, rfl, rfl⟩ := e
        have q' : h'.L.req = h.L.req := (k.inv.runOk b1 (e1 ▸ k.record) (e1 ▸ k.track)).record.2.1.symm.trans k.req
        have hP : h'.P = h.P := congrArg (·.prog) q'
        have jp : j ∈ h.P.preparers ∧ j ∉ G.corrupt := ⟨hP ▸ b2, r.honest.1⟩
        obtain ⟨-, rfl⟩ := k.inv.same_run hX b1 (a1 j jp) (e1.trans (congrArg View.rid (a2 j jp)).symm)
        have v : (H j).L.view = h.v := a2 j jp
        rw [v, q', hP, live_world_eq k.inv.base k.run.honest.2.1 _ u u₀, sum_eq_single_of_mem w]
        · simp only [blindMove, bl, pd, Pi.single_eq_same, if_pos (quiet_of jp.2 hi)]
          rw [sum_eq_single_of_mem j (mem_erase.2 ⟨b5.symm, mem_sdiff.2 jp⟩), if_pos rfl]
          · have : signed j w (-signed j w (own β j)) = -own β j := by unfold signed; split_ifs <;> simp
            rw [this]; exact add_neg_cancel _
          · intro l hl ne
            exact if_neg fun e => ne (Sym2.congr_left.1 e).symm
        · rw [ends_eq (mem_insert_of_mem jp.1)]
          exact mem_erase.2 ⟨b5, mem_insert_self _ _⟩
        · intro l _ ne
          have : (blindMove (bl β) (pd β)).verdict h.v.now w s(j, l) c' = 0 := by
            simp only [blindMove, pd, Pi.single_eq_same]
            refine sum_eq_zero fun l' hl' => if_neg fun e => ?_
            rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨e, -⟩
            exacts [ne e, b5 e.symm]
          rw [this]; simp [signed]
      · have z1 : (blindMove (bl β) (pd β)).blind h'.L.view.rid G.plus w c' = 0 := by
          simp only [blindMove, bl]
          by_cases e1 : h'.L.view.rid = h.rid
          · rw [e1, Pi.single_eq_same, Pi.single_eq_same]
            by_cases e2 : w = i
            · rw [e2, Pi.single_eq_same, Pi.single_eq_of_ne fun e3 => e ⟨e1, e2, e3⟩]
            · rw [Pi.single_eq_of_ne e2]; rfl
          · rw [Pi.single_eq_of_ne e1]; rfl
        have z2 : ∀ a, (blindMove (bl β) (pd β)).verdict h'.L.view.now w a c' = 0 := fun a => by
          simp only [blindMove, pd]
          by_cases e1 : h'.L.view.now = h.v.now
          · rw [e1, Pi.single_eq_same]
            have := (k.inv.same_label hX b1 k.hist le_rfl le_rfl (by rw [upto_own_len, upto_own_len]; exact e1)).2.2.2
            rw [upto_own_len, upto_own_len] at this
            by_cases e2 : w = i
            · rw [e2, Pi.single_eq_same, Pi.single_eq_of_ne fun e3 => e ⟨congrArg View.rid this, e2, e3⟩]
            · rw [Pi.single_eq_of_ne e2]; rfl
          · rw [Pi.single_eq_of_ne e1]; rfl
        simp only [z1, z2, ite_self]
        rw [show (fun _ : G.Sets => (0 : G.Tested → (G.ring c').Λ)) = 0 from rfl, map_zero, zero_add]
        exact sum_eq_zero fun l _ => Pad.signed_zero _ _
  let κ := h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v i c - m.1.toward h.P h.v i i c
  have law := post_moves (X := X) hm (fun u => h.L.toward X (tbl m u h.P) i i c) (fun β => blindMove (bl β) (pd β)) keeps
    ((unif (G.Tested → (G.ring c).Λ)).map fun β => ∑ a, β a * Δ a + κ) fun u hu => by
      rw [← unif_add (fun a => ∑ U, (tbl m u h.P).blind h.rid U i c a) fun β => ∑ a, β a * Δ a + κ]
      refine congrArg (PMF.map · _) (funext fun β => ?_)
      have o := k.own_value ok hX (keeps β u hu).1 hc
      have e : ∀ a, ∑ U, (tbl m (shifted u (blindMove (bl β) (pd β))) h.P).blind h.rid U i c a =
          ∑ U, (tbl m u h.P).blind h.rid U i c a + β a := fun a => by
        simp only [shift_blind hk, Pi.add_apply, sum_add_distrib]
        congr 1
        rw [sum_eq_single G.plus (fun U _ ne => by rw [if_neg ne]; rfl) (by simp), if_pos rfl]
        simp only [blindMove, bl, Pi.single_eq_same]
      simp only [e] at o
      simp only [Pi.add_apply, κ, Δ]
      rw [← add_sub_assoc, ← o, add_sub_cancel_right]
  have := (blinds _ _ Δ).2 (fun e => hz.elim fun a ha => ha (congrFun e a)) (-y - κ)
  refine le_trans (le_of_eq ?_) this
  have l2 := congrArg (mean · fun x => ind (y + x = 0)) law
  simp only [mean_map] at l2
  rw [l2]
  have e : ∀ β : G.Tested → (G.ring c).Λ, (y + (∑ a, β a * Δ a + κ) = 0) = (∑ a, β a * Δ a = -y - κ) := fun β =>
    propext ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
  simp only [e]
  congr!

end SeedEngine.Proof.Game
