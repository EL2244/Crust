import Common.Threshold.Proof.Rounds.VotesServe
import Common.Threshold.Proof.Rounds.EvidenceControls
import Common.Threshold.Proof.Rounds.Obedience
/-! # Votes and charges beside obedient corrupt parties, with a signer that may give up -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp

theorem bears_indexed {N : ℕ} {k : ℕ × Finset (Fin N)} {C : Finset (Fin N)} (h : #(k.2 ∩ C) < k.1) (X : Finset (Fin N))
    (hX : ∀ x, x ∈ X ↔ x ∈ k.2 ∧ ((∀ i, i ≠ x) ∨ ∃ i ∈ C, i = x)) : #X < k.1 ∧ #X ≤ k.1 - 1 := by
  rw [show X = k.2 ∩ C from Finset.ext fun x => by rw [hX, mem_inter]; simp]
  omega
theorem Votes.serve : Votes.Serve := by
  intro Q R N Γ code π a L C name next n hD hL hn K M B
  refine ⟨fun g sg pk => Votes.serve_sure hD hL hn g sg pk, fun G ε δ δ0 pk => pk.elim (Votes.serve_honest hD hn δ0) fun ⟨out, pk⟩ => ?_⟩
  have lift (E) : K.adv B M E ∅ n (K.served M {}) ≤ K.adv B M E C n (K.served M {}) :=
    (served_beside_corrupt _ K M E name next n C {} (fun _ _ _ x => x.elim) (fun _ _ _ _ _ => trivial) out (fun _ _ h => h.1)
      (fun pub l c => by
        intros; rename_i hc
        obtain ⟨k, m, e, h₁, h₂⟩ := pk pub l
        rw [e] at hc
        rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩ <;> cases hx
        exact ⟨by simpa using h₂, bears_indexed h₁ _ fun x => @mem_filter _ _ (_) _ _⟩)
      fun pub l h P x q => by obtain ⟨k, m, e, -⟩ := pk pub l; rw [e] at q; cases q).2
      fun pub l => by obtain ⟨k, m, e, -⟩ := pk pub l; rw [e]; rfl
  have base := Votes.serve_honest (a := a) (L := L) (name := name) (C := ∅) (next := next) (G := G) (ε := ε) hD hn δ0 fun pub l => by
    obtain ⟨k, m, e, h₁, h₂⟩ := pk pub l
    exact ⟨k, m, e, by simpa using Nat.zero_lt_of_lt h₁, h₂⟩
  exact ⟨fun g hε hδ => (base.1 g hε hδ).trans (lift _), fun ν s h c hc hε hδ sp => (base.2 ν s h c hc hε hδ sp).trans (lift _)⟩
theorem Evidence.serve : Evidence.Serve := by
  intro Q R N Γ code tag auth C name next n hD hn pk K M B
  refine ⟨fun g sg => Evidence.serve_sure hD hn pk g sg, fun G ε δ δ0 out => ?_, fun c hc x => ?_⟩
  · have lift (E) : K.adv B M E ∅ n (K.served M {}) ≤ K.adv B M E C n (K.served M {}) :=
      (served_beside_corrupt _ K M E name next n C {} (fun _ _ _ x => x.elim) (fun _ _ _ _ _ => trivial) out (fun _ _ h => h.1)
        (fun pub l c => by
          intros; rename_i hc
          obtain ⟨k, m, e, h₁, h₂⟩ := pk pub l
          rw [e] at hc
          rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩ <;> cases hx
          exact ⟨h₂, bears_indexed h₁ _ fun x => @mem_filter _ _ (_) _ _⟩)
        fun pub l h P x q => by obtain ⟨k, m, e, -⟩ := pk pub l; rw [e] at q; cases q).2
        fun pub l => by obtain ⟨k, m, e, -⟩ := pk pub l; rw [e]; rfl
    have pk₀ : Evidence.Picks ∅ next := fun pub l => by
      obtain ⟨k, m, e, h₁, h₂⟩ := pk pub l
      exact ⟨k, m, e, by simpa using Nat.zero_lt_of_lt h₁, h₂⟩
    refine ⟨fun g hε hδ => le_trans ?_ (lift _), fun ν s h c hc hε hδ sp => le_trans ?_ (lift _)⟩
    · have := (Evidence.unserved_le (auth := auth) (name := name) hD hn pk₀ g).trans
        (Votes.sum_pairs fun x => (Sigs.slip_fixed_le g hD δ0 hε hδ).trans_eq (by rw [card_singleton, pow_one]))
      rw [Env.pr_not] at this
      exact sub_le_comm.1 this
    · have := (random_le_sum ν _ _ _ (Evidence.unserved_le (auth := auth) (name := name) hD hn pk₀)).trans
        (Votes.sum_pairs fun x => (Sigs.slip_random_le ν hD hc δ0 hε hδ sp (Evidence.answer_calls M hc)).trans_eq
          (by rw [card_singleton, pow_one]))
      rw [Env.pr_not] at this
      exact sub_le_comm.1 this
  · have := Sigs.life_calls (K := K) (c := c) (L := 1) (h := c * N + c * N) (fun i run x _ st => by
        rcases x with y | y
        · dsimp only
          cases Evidence.job code tag i run y with
          | none => trivial
          | some m => exact Prog.Calls.map (one_mul c ▸ Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hc.2.1 _ _))
        · trivial)
      (fun pub s t m => ⟨Prog.Calls.map (by
        cases t with
        | sign h P m =>
          exact Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.call_one _) (b := 0) (fun _ => Prog.Calls.bind_le (Sigs.oracles_rounds _) (b := 0)
            (fun _ => Prog.Calls.bind_le (Sigs.oracles_rounds _) (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl) trivial
        | _ => trivial), Prog.Calls.map (by
        cases t with
        | sign h P m =>
          refine Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (b := c * N + c * N) (fun o => Prog.Calls.bind_le
            (Sigs.oracles_asks (Prog.Calls.each (a := c) fun j => ?_)) (b := c * N) (fun _ => Prog.Calls.bind_le
              (Sigs.oracles_asks (Prog.Calls.each (a := c) fun j => ?_)) (b := 0) (fun _ => trivial) (le_of_eq (by ring))) (le_of_eq (by ring))) (by omega)) trivial
          · dsimp only
            generalize Option.bind _ _ = w
            cases w
            exacts [trivial, hc.2.2 _ _ _]
          · dsimp only
            generalize Option.filter _ _ = w
            cases w
            exacts [trivial, hc.2.2 _ _ _]
        | _ => trivial)⟩) name next x.1 n 0 ((obedient name next).first x) (fun _ => none) []
    simp only [Fintype.card_fin] at this
    exact ⟨this.1.mono (le_of_eq (by ring)), this.2.mono (le_of_eq (by ring))⟩
set_option exponentiation.threshold 5000 in
theorem Evidence.mldsa : Evidence.Mldsa := by
  refine ⟨fun full p N code auth C n s h => ?_, by norm_num, by norm_num⟩
  intro K e hn
  obtain ⟨c, r, u⟩ := mldsa_signs_under_usual full p (h + (2 * p + 4) * (N + 2 * s)) (by nlinarith)
  have cnt : ∀ _ : Bytes, Countable Out := fun _ => inferInstance
  refine ⟨fun B inj sp => ?_, fun name next pos pk out sp => ?_⟩
  · exact (Evidence.meet Bytes (fun _ => Out) N (World.rom.mldsa full Stock.key p 55) code auth (Usual full) (1 / 2 ^ 204) (0.98 ^ p) B _ C n inj
      (mldsa_plain full Stock.key p 55) (by positivity) (Evidence.premises.2.1 _ _ _ _ _)).2 (fun _ => unif Out) s h _ c r u sp
  · exact ((Evidence.serve Bytes (fun _ => Out) N (World.rom.mldsa full Stock.key p 55) code id auth C name next n
      (mldsa_plain full Stock.key p 55) pos pk).2.1 (Usual full) (1 / 2 ^ 204) (0.98 ^ p) (by positivity) out).2 (fun _ => unif Out) s h _ c r u sp
end Common.Threshold.Rounds
