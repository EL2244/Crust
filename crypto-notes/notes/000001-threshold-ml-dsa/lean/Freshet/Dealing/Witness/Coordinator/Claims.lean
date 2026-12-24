import Freshet.Dealing.Witness.Coordinator.Ends
import Freshet.Dealing.Witness.Coordinator.Counts
import Freshet.Dealing.Witness.Coordinator.Outline
import Freshet.Dealing.Witness.Coordinator.Schemes
/-! # The claims on the coordinator: proofs -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open ShortLived.Witness (zeroAt accepts_zero)

variable {G : Setting} {τ : Type} {κ : Fin G.U} {π : Plan G} {M : Bytes} {who : Fin G.D ↪ Party G} {bad : G.Γ.Sig}

/-! ## The coordinator -/
section
variable {entries : Entries G} {v n : Fin G.V} {w1 : Vec 6 (ZMod 16)}
/-- The end of each run of the coordinator. -/
theorem coordinator_ends (hG : G.Valid) (ho : Outline π) (he : π.Entries entries) (hv : entries v = some (n, w1))
    (hM : G.view M = G.global κ v) (g : Oracles G) {e : Ending G}
    (h : e ∈ (fixed g (game (coordinator κ π entries v M who bad))).support) :
    ∃ (k : Party G → G.Γ.PK × G.Γ.SK) (σ : Party G → Option G.Γ.Sig),
      (∀ i, k i ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support) ∧ e.pub = (fun i => (k i).1) ∧
      e.F = ⟨pkAt g e.a κ π v, List.ofFn (tabAt g e.a κ π entries) ++ G.terms κ (keyOf v), who, fun n => (σ (who n)).getD bad, M,
        saltAt g e.a κ π entries v M, sigAt g e.a κ π entries v M n w1⟩ ∧
      (∀ l ∉ G.C, σ l ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (k l).2 (G.str e.F.pk e.F.terms))).support) ∧
      Was κ (· ∉ G.C) (P7 g e.a κ π entries v M) e.s ∧ (∀ l ∉ G.C, (l, G.str e.F.pk e.F.terms) ∈ e.s.vouched) ∧
      e.ok ∈ (fixed g (passes e.a e.pub e.F)).support := by
  obtain ⟨k, hk, hpub, hr, hok⟩ := mem_game h
  obtain ⟨s1, r1, h1⟩ := prepare_leads g e.a κ entries hG ho he
  obtain ⟨s2, r2, h2⟩ := votes_leads g e.a κ hG ho hv hM h1
  obtain rfl : w1 = ((entries v).map Prod.snd).getD 0 := by rw [hv]; rfl
  have hh := thru_still fun i => (k i).2
  unfold coordinator at hr
  rw [r1.run_bind hh] at hr
  dsimp only at hr
  rw [r2.run_bind hh] at hr
  replace hr := ((assemble_leads g e.a κ (n := n) s2).run_bind hh _ ()) ▸ hr
  obtain ⟨σ, e1, -, e3, -, e5, e6⟩ := supp_vouches (P := P7 g e.a κ π entries v M) (fun l => ⟨rfl, rfl⟩) h2.toWas rfl bad hh
    (fun l σ => σ ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (k l).2 _)).support) (fun _ _ => True)
    (fun l _ u _ r hr => ⟨mem_still hr, trivial⟩) (fun _ _ _ _ => trivial) () trivial _ _ hr
  dsimp only at e1 e5 e6
  exact ⟨k, σ, hk, hpub, e1, by rw [e1]; exact e3, e5, by rw [e1]; exact e6, hok⟩
theorem finalizers_all {g : Oracles G} {a : Rho × Mat} {s : State G} (hM : G.view M = G.global κ v)
    (h : Was κ (· ∉ G.C) (P7 g a κ π entries v M) s) : s.finalizers a (pkAt g a κ π v) M = G.Cᶜ := by
  ext l
  simp only [State.finalizers, mem_filter, mem_univ, true_and, mem_compl]
  refine ⟨And.left, fun hl => ⟨hl, κ, v, _, hM.symm, by rw [h.proc l hl]; rfl, rfl, ?_⟩⟩
  rw [h.proc l hl]; exact update_self (f := fun _ => none) ..
end

theorem coordinator_runs : CoordinatorRuns := by
  intro G hG κ π entries v M who bad ho he hv hM
  obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
  refine ⟨coordinator_hash _ _ _ _ _ _ _, coordinator_other _ _ _ _ _ _ _, sure_of fun g e h => ?_⟩
  obtain ⟨k, σ, -, -, e1, -, e3, e4, -⟩ := coordinator_ends hG ho he hv hM g h
  have hf : e.s.finalizers e.a e.F.pk e.F.M = G.Cᶜ := by rw [e1]; exact finalizers_all hM e3
  refine ⟨⟨keyAt g e.a κ π, by rw [e1]; rfl, fun l hl => ⟨fun k => by rw [e3.proc l hl]; rfl, e4 l hl, ?_⟩⟩, hf, fun c => ?_⟩
  · rw [e3.proc l hl]; exact update_self (f := fun _ => none) ..
  · have := c.2
    rw [hf, card_honest hG] at this
    omega

theorem response_assembles : ResponseAssembles := by
  intro G hG hV κ π entries v n w1 M who bad ho he hv hM g e h
  obtain ⟨k, σ, -, -, e1, -⟩ := coordinator_ends hG ho he hv hM g h
  rw [e1]
  refine ⟨congrArg (PK.of e.a) (key_eq g e.a κ ho _), ?_, z_eq g e.a κ hG hV ho⟩
  dsimp only [sigAt, ctAt]

/-! ## The known key -/
theorem lot_zero (hG : G.Valid) (g : Oracles G) (e : Party G × Lot G)
    (h : (if e.2.val < G.ks then G.share else G.nonce) = .pure 0) : lotAt g κ e = 0 := by
  have := (hG.2.2.2.2.2.2.2.2.2.1 e.2).trans h
  refine (PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩)
theorem key_zero (hG : G.Valid) (h0 : G.share = .pure 0) (ho : Outline π) (g : Oracles G) (a : Rho × Mat) (k : Fin G.K) :
    keyAt g a κ π k = 0 := by
  rw [key_eq g a κ ho, sum_eq_zero fun i _ => lot_zero hG g _ ((if_pos ((ho.2.1.2 _).1 k)).trans h0), image_zero]
theorem entries_none (π : Plan G) : π.Entries fun _ => none := ⟨fun _ _ _ e => by simp at e, fun _ _ _ _ _ _ _ e => by simp at e⟩
/-- The end of each run of the forger, whatever answers requests for signatures. -/
theorem known_run (hG : G.Valid) (h0 : G.share = .pure 0) (ho : Outline π) (k : Fin G.K) (g : Oracles G) (a : Rho × Mat)
    (pub : Keys G) {h : Lower G τ} (hh : Thru h) (Q : Bytes → Party G → Option G.Γ.Sig → Prop) (I : Bytes → ℕ → τ → Prop)
    (step : ∀ m, ∀ l ∉ G.C, ∀ u, I m l.val u → ∀ r ∈ (fixed g (h (.inr (l, m)) u)).support, Q m l r.1 ∧ I m (l.val + 1) r.2)
    (skip : ∀ m, ∀ l ∈ G.C, ∀ u, I m l.val u → I m (l.val + 1) u) (u : τ) (hu : ∀ m, I m 0 u) :
    ∀ r ∈ (run g a h (knownForger κ π k M who bad (a, pub)) .empty u).support, ∃ (tab : Dig) (σ : Party G → Option G.Γ.Sig),
      r.1.1 = ⟨PK.of a 0, List.ofFn tab ++ G.terms κ k, who, fun n => (σ (who n)).getD bad, M, 0,
        zeroAt (fun x => g (.h x)) a (Core.formatted 0 M)⟩ ∧ (∀ l ∈ G.C, σ l = none) ∧
      (∀ l ∉ G.C, Q (G.str r.1.1.pk r.1.1.terms) l (σ l)) ∧ I (G.str r.1.1.pk r.1.1.terms) G.N r.2 ∧
      r.1.2.finalizers a r.1.1.pk M = ∅ := by
  intro r hr
  obtain ⟨s1, r1, h1⟩ := prepare_leads g a κ (fun _ => none) hG ho (entries_none π)
  have r2 : Leads g a (ShortLived.Witness.zeroSig hashH a (Core.formatted 0 M)) s1
      (zeroAt (fun x => g (.h x)) a (Core.formatted 0 M)) s1 := (Leads.digest _ _).bind ((Leads.hash _).bind (Leads.pure _))
  unfold knownForger at hr
  rw [r1.run_bind hh] at hr
  dsimp only at hr
  rw [r2.run_bind hh] at hr
  obtain ⟨σ, e1, e2, e3, e4, e5, -⟩ := supp_vouches (P := P5 g a κ π fun _ => none) (fun l => ⟨rfl, rfl⟩) h1.toWas rfl bad hh
    (Q _) (I _) (step _) (skip _) u (hu _) _ r hr
  rw [key_zero hG h0 ho] at e1 e3 e4
  refine ⟨_, σ, e1, e2, by rw [e1]; exact e3, by rw [e1]; exact e4, eq_empty_of_forall_notMem fun l hl => ?_⟩
  simp only [State.finalizers, mem_filter, mem_univ, true_and] at hl
  obtain ⟨hl, κ', v, t, -, -, -, hv⟩ := hl
  by_cases e : κ' = κ
  · subst e; rw [e5.proc l hl] at hv; cases hv
  · rw [e5.other κ' e] at hv; cases hv

theorem known_forged (hG : G.Valid) (h0 : G.share = .pure 0) (ho : Outline π) (k : Fin G.K)
    (hw : ∀ j ∈ G.C, j ∈ Set.range who) (hb : Rejects G.Γ bad) : forged (knownForger κ π k M who bad) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [euf_eq]
  refine never_of fun g x hx => ?_
  unfold eufGame at hx
  rw [fixed_bind', PMF.mem_support_bind_iff] at hx
  obtain ⟨k₀, -, hx⟩ := hx
  rw [fixed_bind', PMF.mem_support_bind_iff] at hx
  obtain ⟨a, -, hx⟩ := hx
  rw [fixed_bind', PMF.mem_support_bind_iff] at hx
  obtain ⟨ks, -, hx⟩ := hx
  rw [fixed_bind', PMF.mem_support_bind_iff] at hx
  obtain ⟨r, hr, hx⟩ := hx
  dsimp only at hx
  rw [ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hx
  obtain ⟨ok, hok, hx⟩ := hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  obtain ⟨tab, σ, e1, e2, -, e4, -⟩ := known_run (κ := κ) (M := M) (who := who) (bad := bad) hG h0 ho k g a _
    (h := logged i k₀.2 ks) (fun _ _ => rfl) (fun _ _ _ => True)
    (fun m j log => i ∉ G.C → i.val < j → m ∈ log.map Prod.fst)
    (fun m l _ log hI y hy => ⟨trivial, fun hi hlt => by
      simp only [logged] at hy
      split at hy <;> rw [ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hy <;> obtain ⟨z, -, hy⟩ := hy <;>
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      · exact List.mem_cons_self
      · rename_i e
        have : l.val ≠ i.val := fun e' => e (Fin.ext e')
        exact hI hi (by omega)⟩)
    (fun m l hl log hI hi hlt => hI hi (by
      have : l.val ≠ i.val := fun e' => hi (Fin.ext e' ▸ hl)
      omega)) [] (fun _ _ e => absurd e (Nat.not_lt_zero _)) r hr
  by_cases hi : i ∈ G.C
  · obtain ⟨n, rfl⟩ := hw i hi
    have hs : r.1.1.slot (who n) = n := by have := slot_who r.1.1 n; rwa [show r.1.1.who = who by rw [e1]] at this
    have hv : r.1.1.vouches n = bad := by rw [e1]; show (σ (who n)).getD bad = bad; rw [e2 _ hi]; rfl
    rw [hs, hv] at hok
    have := (fixed_hash g _).symm.trans rfl ▸ hok
    rw [hb] at this
    exact fun c => ((PMF.mem_support_pure_iff _ _).1 this).mp c.1
  · exact fun c => c.2 (e4 hi i.isLt)

theorem known_wins (hG : G.Valid) (h0 : G.share = .pure 0) (ho : Outline π) (k : Fin G.K)
    (hc : ∀ tab : Dig, G.covers (List.ofFn tab ++ G.terms κ k) (G.view M)) (hs : Correct G.Γ) (g : Oracles G) {e : Ending G}
    (h : e ∈ (fixed g (game (knownForger κ π k M who bad))).support) :
    e.Forged ∨ (∃ n, who n ∉ G.C ∧ e.F.vouches n = bad) ∧ ¬ Answers G.Γ := by
  obtain ⟨ks, hk, hpub, hr, hok⟩ := mem_game h
  obtain ⟨tab, σ, e1, -, e3, -, e5⟩ := known_run hG h0 ho k g e.a e.pub (thru_still fun i => (ks i).2)
    (fun m l σ => σ ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (ks l).2 m)).support) (fun _ _ _ => True)
    (fun _ l _ u _ r hr => ⟨mem_still hr, trivial⟩) (fun _ _ _ _ _ => trivial) () (fun _ => trivial) _ hr
  dsimp only at e1 e3 e5
  have hwho : e.F.who = who := by rw [e1]
  have hvo : ∀ n, e.F.vouches n = (σ (who n)).getD bad := fun n => by rw [e1]
  by_cases c : ∃ n, who n ∉ G.C ∧ σ (who n) = none
  · obtain ⟨n, hn, c⟩ := c
    exact .inr ⟨⟨n, hn, by rw [hvo, c]; rfl⟩, fun hA => hA _ _ _ (c ▸ e3 _ hn)⟩
  refine .inl ⟨passes_ok hok (fun n hn => ?_) ?_ ?_ ?_, ?_⟩
  · rw [hwho] at hn ⊢
    obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1 fun e0 => c ⟨n, hn, e0⟩
    rw [hvo, hs', hpub]
    exact hs _ _ (hk _) _ s (hs' ▸ e3 _ hn)
  · rw [e1]; dsimp only; exact accepts_zero (H := fun x => g (.h x)) (fun _ => rfl) _ _
  · rw [e1]; exact hc tab
  · rw [e1]; rfl
  · have hM : e.F.M = M := by rw [e1]
    have := hG.three
    rw [hM, e5, card_empty]; omega

theorem known_key_wins (hsim : Simulates) : KnownKeyWins := by
  refine ⟨fun G hG h0 κ π k M who bad ho hw hc hs hb => ⟨known_hash _ _ _ _ _ _, known_other _ _ _ _ _ _,
    known_forged hG h0 ho k hw hb, sure_of fun g e h => (known_wins hG h0 ho k hc hs g h).imp_right And.left,
    fun hA => sure_of fun g e h => (known_wins hG h0 ho k hc hs g h).resolve_right fun c => c.2 hA⟩,
    ⟨mldsa_correct, mldsa_rejects⟩, known_fit, known_calls, ?_⟩
  obtain ⟨π, ho⟩ := known_outline
  let κ : Fin known.U := ⟨0, Nat.one_pos⟩
  let k : Fin known.K := ⟨0, Nat.one_pos⟩
  have c1 := known_hash κ π k M0 knownWho none
  have c2 := known_other κ π k M0 knownWho none
  have hw : chance (knownForger κ π k M0 knownWho none) Ending.Forged = 1 := sure_of fun g e h =>
    (known_wins known_valid rfl ho k (known_covers κ k) preimage_correct g h).resolve_right fun c => c.2 preimage_answers
  have hf := known_forged (κ := κ) (M := M0) (bad := none) known_valid rfl ho k known_lists preimage_rejects
  refine ⟨κ, π, k, M0, knownWho, none, c1, c2, hw, hf, ?_⟩
  have h := hsim known known_fit _ 14 825 c1 c2
  rw [hw, hf] at h
  have := known_loss
  linarith

theorem no_vouch_loses : NoVouchLoses := by
  intro G hG κ π k M who bad ho hb
  refine never_of fun g x hx => ?_
  rw [ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hx
  obtain ⟨e, he, hx⟩ := hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx
  obtain ⟨ks, -, -, hr, hok⟩ := mem_game he
  obtain ⟨s1, r1, h1⟩ := prepare_leads g e.a κ (fun _ => none) hG ho (entries_none π)
  have r2 : Leads g e.a (ShortLived.Witness.zeroSig hashH e.a (Core.formatted 0 M)) s1
      (zeroAt (fun x => g (.h x)) e.a (Core.formatted 0 M)) s1 := (Leads.digest _ _).bind ((Leads.hash _).bind (Leads.pure _))
  have r3 (pk terms) : Leads g e.a (each (β := Option G.Γ.Sig) G.N fun l => call (Move.sign l (G.str pk terms))) s1
      (fun _ => none) s1 := Leads.each_same fun l => Leads.refused fun c =>
    c.2.elim (fun v => by rw [h1.quiet] at v; cases v) fun v => v _ _ rfl
  have hh := thru_still fun i => (ks i).2
  unfold unvouched at hr
  rw [r1.run_bind hh] at hr
  dsimp only at hr
  rw [r2.run_bind hh, (r3 _ _).run_bind hh] at hr
  have e1 := congrArg (·.1.1) ((PMF.mem_support_pure_iff _ _).1 hr)
  dsimp only at e1
  obtain ⟨n, hn⟩ := hG.some_honest e.F.who.injective
  have hv : e.F.vouches n = bad := by rw [e1]; rfl
  unfold passes at hok
  rw [fixed_bind', PMF.mem_support_bind_iff] at hok
  obtain ⟨c, hc, hok⟩ := hok
  rw [fixed_bind', PMF.mem_support_bind_iff] at hok
  obtain ⟨y, -, hok⟩ := hok
  have hc' := mem_fixed_each hc n
  rw [fixed_hash, hv, hb] at hc'
  exact fun f => ((PMF.mem_support_pure_iff _ _).1 hc').mp ((((PMF.mem_support_pure_iff _ _).1 hok).mp f.1).1 n hn)

/-! ## A finalization from honest votes -/
theorem finalization_passes : FinalizationPasses := by
  obtain ⟨π, ho, hsz⟩ := zero_outline
  let κ : Fin zero.U := ⟨0, Nat.one_pos⟩
  refine ⟨zero_fit, κ, π, fun v => if v.val = 0 then some (v, 0) else none, v0, M0, zeroWho, none, sure_of fun g e h => ?_⟩
  obtain ⟨k, σ, hk, hpub, e1, e2, e3, -, hok⟩ :=
    coordinator_ends (n := v0) (w1 := 0) zero_valid ho (entries_first π hsz 0) rfl (zero_view κ) g h
  have hl : ∀ x, lotAt g κ x = 0 := fun x => lot_zero zero_valid g x (ite_self _)
  have hpk : pkAt g e.a κ π v0 = PK.of e.a 0 := congrArg (PK.of e.a) (key_zero zero_valid rfl ho g e.a _)
  refine ⟨passes_ok hok (fun n hn => ?_) ?_ ?_ ?_, ?_⟩
  · have hwho : e.F.who = zeroWho := by rw [e1]
    have hvo : e.F.vouches n = (σ (zeroWho n)).getD none := by rw [e1]
    rw [hwho] at hn ⊢
    obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1 fun e0 : σ (zeroWho n) = none =>
      preimage_answers _ _ _ (e0 ▸ e2 _ hn)
    rw [hvo, hs', hpub]
    exact preimage_correct _ _ (hk _) _ s (hs' ▸ e2 _ hn)
  · rw [e1]
    generalize (fun v : Fin zero.V => if v.val = 0 then some (v, (0 : Vec 6 (ZMod 16))) else none) = ent
    have hz : zAt g e.a κ π ent v0 M0 v0 0 = 0 := by
      rw [z_eq g e.a κ zero_valid zero_fit.2.1 ho]
      simp only [hl, Prod.fst_zero, sum_const_zero, rot, scale_zero, add_zero, modq_zero]
    have hs : sigAt g e.a κ π ent v0 M0 v0 0 =
        zeroAt (fun x => g (.h x)) e.a (Core.formatted (saltAt g e.a κ π ent v0 M0) M0) := by
      rw [sigAt, hz, ctAt, hpk, zeroAt]
      refine congrArg _ (funext fun i => decide_eq_false fun c => c ?_)
      exact (highBits_form _ i).trans (congrFun (ShortLived.Witness.w1At_zero e.a [] _) i)
    dsimp only
    rw [hs, hpk]
    exact accepts_zero (fun _ => rfl) _ _
  · rw [e1]; exact zero_covers κ _ _
  · rw [e1]; rfl
  · rw [e1]
    exact (congrArg card (finalizers_all (zero_view κ) e3)).trans zero_card
end Freshet.Dealing.Witness.Coordinator
