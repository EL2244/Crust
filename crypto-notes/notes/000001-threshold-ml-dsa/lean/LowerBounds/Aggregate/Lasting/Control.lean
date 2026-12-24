import LowerBounds.Aggregate.Lasting.Main
import LowerBounds.Aggregate.Seeded.Control
/-! # A listed digest must be new

One deterministic signer. Set-up asks it for the listed digest, forms the signature and hands it to the verifier. The aggregate
is the hash value `c~` alone, in 384 bits, and the verifier compares it with its own. This scheme is complete, the framing
party fails against it, and it is far shorter than the bound. It meets the premises of `Size65Lasting` at `κ = 1` only, where `p`
is negative. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 7000
variable {L : ℕ} {M : Type} [Fintype M] [Nonempty M] (msg : Fin 1 → M)

/-- Set-up has the signature on the listed message, and the aggregate is `c~`. -/
def resent (L : ℕ) : LastingDesign M 1 L where
  Ω := Tables M × Unit
  St := Option Signature
  Pub := Unit
  R := Unit
  key ω := (World.of ω.1 ω.2.1).key
  rnd _ _ := 0
  digest ω := (World.of ω.1 ω.2.1).digest
  setup ω := .seed (.inr (0, (World.of ω.1 ω.2.1).digest 0 (msg 0))) fun o =>
    .resign signer ((World.of ω.1 ω.2.1).key 0) ((World.of ω.1 ω.2.1).digest 0 (msg 0)) o.2 id
  list _ := msg
  shown _ := ()
  agg _ _ σ := .ret ((σ 0).elim [] fun s => code s.ct)
  ver st a := .ret (∃ s, st = some s ∧ a = code s.ct)
  named _ _ := univ

omit [Nonempty M] in
theorem resent_stock : StockLasting (resent msg L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem resent_holds : Holds ((resent msg L).scheme.listed msg) (lastingWorld (resent msg L) (Equiv.refl _)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The nonces that set-up derives. -/
def early (z : (resent msg L).Game Rho) (i : Fin L) : Nonce := z.ω.2.2 ((z.ω.2.1 (.inr (0, (resent msg L).mu z 0))).2, i)

theorem resent_setup (z : (resent msg L).Game Rho) :
    ((resent msg L).scheme.st z).1 = signer.sign ((resent msg L).key z.ω.1 0)
      (fun w => z.H ((resent msg L).mu z 0, w)) (early msg z) ∧
    (asked z.H ((resent msg L).scheme.setup z.ω)).length ≤ L :=
  ⟨(congrArg Prod.fst (Alg3.run_fix z.H z.ω.2 _ _)).trans (Alg3.resign_spec signer _ _ _ z.H z.ω.2 id _).1,
    (Alg3.resign_spec signer _ _ _ z.H z.ω.2 _ _).2.1⟩

omit [Nonempty M] in
theorem resent_reads : (resent msg L).Reads (L + 1) := fun ω T H H' r σ => by
  show (((resent msg L).setup ω).reads H T ++ []).length ≤ _
  rw [List.append_nil]
  exact Nat.succ_le_succ (Alg3.resign_spec signer _ _ _ H T id _).2.2

theorem resent_agg (x r σ H) : ((resent msg L).scheme.agg x r σ).run H = (σ 0).elim [] fun s => code s.ct := rfl
theorem resent_ver (st a H) : ((resent msg L).scheme.ver st a).run H = true ↔ ∃ s, st.1 = some s ∧ a = code s.ct :=
  @decide_eq_true_iff _ (_)

theorem resent_succeeds (z : (resent msg L).Game Rho)
    (ha : ((resent msg L).scheme.listed msg).AllSign signer ((resent msg L).derive z ((resent msg L).mu z))) :
    ((resent msg L).scheme.listed msg).Succeeds signer 1 L 1 384 ((resent msg L).derive z ((resent msg L).mu z)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (ha 0)
  obtain ⟨h1, h2⟩ := resent_setup msg ((resent msg L).derive z ((resent msg L).mu z))
  have o : ((resent msg L).scheme.listed msg).out ((resent msg L).derive z ((resent msg L).mu z))
      (((resent msg L).scheme.listed msg).sigs signer ((resent msg L).derive z ((resent msg L).mu z))) = code s.ct :=
    (resent_agg (L := L) msg ((), ((resent msg L).derive z ((resent msg L).mu z)).ω.2) () _ _).trans
      (by rw [hs, Option.elim_some])
  refine ⟨⟨fun j _ => ha j, ?_⟩, ?_, Nat.zero_le _, ?_, (card_fin 1).ge⟩
  · rw [o]; exact (resent_ver msg _ _ _).2 ⟨s, h1.trans hs, rfl⟩
  · show (asked _ _ ++ [] ++ []).length ≤ L
    rw [List.append_nil, List.append_nil]; exact h2
  · rw [o]; exact (enc_length _).le

theorem resent_complete : 1 - 1 / 2 ^ 52 ≤ Pr fun p : (resent msg 13107).Game Rho × (Fin 1 → Rho) =>
    ((resent msg 13107).scheme.listed msg).AllSign signer ((resent msg 13107).derive ((resent msg 13107).keyed p.1 p.2)
      ((resent msg 13107).mu ((resent msg 13107).keyed p.1 p.2))) := by
  have all : (Pr fun z : (resent msg 13107).Game Rho => ¬ ((resent msg 13107).scheme.listed msg).AllSign signer z) ≤ 3 / 2 ^ 55 :=
    Pr_mono_inst ((resent_holds msg).fails (fun ω _ => ((resent msg 13107).scheme.listed msg).mu ω 0) 0) fun z hz c =>
      hz fun i => by rw [Subsingleton.elim i 0]; exact c
  have t := ((resent msg 13107).transfer (F := Rho) (resent msg 13107).mu
    (((resent msg 13107).scheme.listed msg).AllSign signer) (fun _ => []) (Q := 0) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    fun _ _ _ h => h).trans (add_le_add le_rfl (add_le_add
      ((Pr_mono (F := fun _ => False) fun z ⟨_, hz⟩ => absurd hz List.not_mem_nil).trans Pr_false.le) le_rfl))
  rw [card_Rho, card_Dig] at t
  rw [Pr_not] at all
  have f : ∀ x : ℝ, 1 - 3 / 2 ^ 55 ≤ x + 2 * ((1 : ℕ) * (((1 : ℕ) + (0 : ℕ)) / 2 ^ 256)) +
      (0 + (1 : ℕ) * (((1 : ℕ) + (0 : ℕ)) / 2 ^ 512)) → 1 - 1 / 2 ^ 52 ≤ x := fun x hx => by
    simp only [Nat.cast_one, Nat.cast_zero] at hx
    linarith
  exact f _ ((sub_le_comm.1 all).trans t)

theorem resent_unframed {pick : Rho → M} (hp : Injective pick) :
    (Pr fun p : (resent msg 13107).Game Rho × (Fin 1 → Rho) =>
      let z := (resent msg 13107).keyed p.1 p.2
      ((resent msg 13107).scheme.listed msg).Framed signer pick 0 ((resent msg 13107).derive z
        (update ((resent msg 13107).mu z) 0 ((resent msg 13107).digest z.ω.1 0 (pick z.f))))) ≤ 1 / 2 ^ 253 := by
  let A := resent msg 13107
  let g : A.Game Rho × (Fin 1 → Rho) → A.Game Rho := fun p => A.derive (A.keyed p.1 p.2)
    (update (A.mu (A.keyed p.1 p.2)) 0 (A.digest (A.keyed p.1 p.2).ω.1 0 (pick p.1.f)))
  let mu : A.Game Rho × (Fin 1 → Rho) → Dig := fun p => A.mu (g p) 0
  let star : A.Game Rho × (Fin 1 → Rho) → Dig := fun p => A.digest (g p).ω.1 0 (pick p.1.f)
  have t := A.untie (F := Rho) (fun z => ¬ A.digest z.ω.1 0 (pick z.f) = A.mu z 0) (fun _ => []) (Q := 0) (fun _ => le_rfl)
    fun _ _ _ _ _ h => h
  rw [Pr_not, Pr_not, card_Rho] at t
  have f : (Pr fun z : A.Game Rho => A.digest z.ω.1 0 (pick z.f) = A.mu z 0) ≤ 1 / 2 ^ 255 :=
    Pr_mono_inst ((resent_holds msg).Pr_fresh (L := 13107) hp 0) fun _ h => h
  have h1 : (Pr fun p => star p = mu p) ≤ 1 / 2 ^ 255 + 2 / 2 ^ 256 := by
    have t' : 1 - _ ≤ 1 - (Pr fun p => star p = mu p) + _ := t
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_mul] at t'
    linarith
  let row : Lens (A.Game Rho × (Fin 1 → Rho)) (W1 → Seed) :=
    { get := fun p w => p.1.H (mu p, w)
      set := fun p h => ({ p.1 with H := fun q => if q.1 = mu p then h q.2 else p.1.H q }, p.2)
      get_set := fun p h => funext fun w => if_pos rfl
      set_get := fun p => by
        have : (fun q : Dig × W1 => if q.1 = mu p then p.1.H (mu p, q.2) else p.1.H q) = p.1.H := by
          funext q; split_ifs with h
          · rw [← h]
          · rfl
        simp only [this]
      set_set := fun p b b' => by
        have : (fun q : Dig × W1 => if q.1 = mu p then b' q.2 else if q.1 = mu p then b q.2 else p.1.H q) =
            fun q => if q.1 = mu p then b' q.2 else p.1.H q := by
          funext q; split_ifs <;> rfl
        exact congrArg (fun H => (({ p.1 with H := H } : A.Game Rho), p.2)) this }
  have h2 : (Pr fun p => star p ≠ mu p ∧ ∃ s, A.scheme.sigOn signer (g p) 0 (star p) = some s ∧ ∃ i,
      p.1.H (mu p, signer.commit (A.key (g p).ω.1 0) (early msg (g p) i)) = s.ct) ≤
      (13107 : ℕ) * (1 / Fintype.card Seed) := row.Pr_le fun p => by
    by_cases hne : star p = mu p
    · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
    have same : ∀ h, A.scheme.sigOn signer (g (row.set p h)) 0 (star p) = A.scheme.sigOn signer (g p) 0 (star p) :=
      fun h => signer.sign_congr _ _ fun i => if_neg hne
    cases e : A.scheme.sigOn signer (g p) 0 (star p) with
    | none =>
      refine (Pr_mono (F := fun _ => False) fun h ⟨_, s, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
      exact Option.some_ne_none s (hs.symm.trans ((same h).trans e))
    | some s =>
      refine (Pr_mono (F := fun h : W1 → Seed => ∃ i, h (signer.commit (A.key (g p).ω.1 0)
        (early msg (g p) i)) = s.ct) fun h ⟨_, s', hs, i, hh⟩ => ⟨i, ?_⟩).trans ((Pr_exists_fin _).trans
          ((sum_le_sum fun i _ => ((Lens.at _).Pr_get fun c => c = s.ct).trans_le
            (Pr_le_inv fun a b ha hb => ha.trans hb.symm)).trans (by simp)))
      obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
      exact (if_pos rfl).symm.trans hh
  rw [card_Seed] at h2
  refine (Pr_mono fun p ⟨s, hs, _, hv, _⟩ => (Classical.em _).imp_right fun hne => ⟨hne, s, hs, ?_⟩).trans
    ((Pr_or _ _).trans ((add_le_add h1 h2).trans (by norm_num)))
  obtain ⟨s0, e0, e1⟩ := (resent_ver msg _ _ _).1 hv
  rw [resent_agg, update_self, Option.elim_some] at e1
  obtain ⟨i, -, -, hh⟩ := signer.sign_some ((resent_setup msg _).1.symm.trans e0)
  rw [signer_hash] at hh
  exact ⟨i, hh.symm.trans (code_injective e1).symm⟩

/-- **Control.** All premises of `Size65Lasting` but `0 < p` hold with 384 bits and `κ = 1`, since the listed digest is never new. The value `p` would pass 1/2 without the term
in `κ`, and the conclusion fails for each such `p`. -/
theorem resent_fails {pick : Rho → M} (hp : Injective pick) :
    StockLasting (resent msg 13107) (Equiv.refl _) ∧ (resent msg 13107).Reads 13108 ∧
      (resent msg 13107).Sound signer (fun _ _ => pick) 1 13107 1 384 (1 / 2 ^ 52) (1 / 2 ^ 253) 1 ∧
      (∀ z : (resent msg 13107).Game Rho, (resent msg 13107).Old z) ∧
      (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 52 - 1 * (1 / 2 ^ 253 + 1 / 2 ^ 54) - 1 * (4 * 1 + 8) * (1 + 13107 + 13108) / 2 ^ 253 ∧
      ∀ p : ℝ, 1 / 2 ≤ p → ¬ Long 1 1 384 6140 p := by
  refine ⟨resent_stock msg, resent_reads msg, ⟨(resent_complete msg).trans (Pr_mono fun p h => resent_succeeds msg _ h),
    fun j => ?_, Pr_le_one _⟩, fun z => .inr ⟨0, List.mem_cons_self⟩, by norm_num, fun p h8 hl => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact resent_unframed msg hp
  · have := bytes (k := 0) hl one_pos (le_trans (by norm_num) h8) (by norm_num) (by norm_num)
    omega
end LowerBounds.Aggregate.MLDSA
