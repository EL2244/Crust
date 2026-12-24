import Frm.MacSumJoin
namespace Comp
open Skel Skel.Prog Skel.Dist
variable {H B A C H' B' N D H₂ B₂ A₂ C₂ : Type} {δ δ' : Rat} {n : Nat}

/-- The cost c on calls of the adversary, and no cost on honest calls. -/
abbrev advCost (H : Type) (c : A → Nat) : H ⊕ A → Nat := Sum.elim (fun _ => 0) c
/-- R ≤δ R' for distinguishers whose calls at the adversary's interface cost at most n in all. -/
def LeB (c : A → Nat) (n : Nat) (δ : Rat) (R R' : Res H B A C) : Prop :=
  ∀ (α : Type) (T : Prog (H ⊕ A) (B ⊕ C) α), Budget (advCost H c) T n → Close δ (T.out R.sys) (T.out R'.sys)

theorem budget_free {Q X α : Type} {c : Q → Nat} (h : ∀ q, c q = 0) (P : Prog Q X α) (n : Nat) : Budget c P n := by
  rw [show c = fun _ => 0 from funext h]; exact budget_zero P n
theorem LeB.trans {c : A → Nat} {R R' R'' : Res H B A C} (h : LeB c n δ R R') (h' : Le δ' R' R'') : LeB c n (δ + δ') R R'' :=
  fun α T b => (h α T b).trans (h' α T)
theorem LeB.proto {c : A → Nat} {R R' : Res H B A C} (h : LeB c n δ R R') (π : Proto H' B' N D H B) :
    LeB (Sum.elim (fun _ => 0) c) n δ (π.on R) (π.on R') := fun α T b =>
  (h α (π.absorb T) fun t _ => budget_map (Prog.Budget.via (fun t q => by
    rcases q with q | q | q
    · exact budget_map (budget_inL (budget_free (fun _ => rfl) _ _)) _
    · exact budget_map (budget_inL (budget_free (fun _ => rfl) _ _)) _
    · exact budget_map (budget_inR (budget_call _ _)) _) b t) _).congr (out_proto π R T).symm (out_proto π R' T).symm
theorem LeB.parL {c : A → Nat} {R R' : Res H B A C} (h : LeB c n δ R R') (Q : Res H₂ B₂ A₂ C₂) :
    LeB (Sum.elim c fun _ => 0) n δ (R.par Q) (R'.par Q) := fun α T b =>
  (h α (absorbRes Q T) fun t _ => budget_map (Prog.Budget.via (fun t q => by
    rcases q with (q | q) | q | q
    · exact budget_map (budget_inL (budget_free (fun _ => rfl) _ _)) _
    · exact fun _ _ => trivial
    · exact budget_map (budget_inR (budget_call _ _)) _
    · exact fun _ _ => trivial) b t) _).congr (out_par R Q T).symm (out_par R' Q T).symm
theorem LeB.of_count {c : A → Nat} {R R' : Res H B A C} (φ : Nat → R.σ → R'.σ)
    (init : ∀ G, R'.init.E G = R.init.E fun s => G (φ n s))
    (hon : ∀ m s q G, (R'.hon (φ m s) q).E G = (R.hon s q).E fun r => G (r.1, φ m r.2))
    (adv : ∀ m s q G, c q ≤ m → (R'.adv (φ m s) q).E G = (R.adv s q).E fun r => G (r.1, φ (m - c q) r.2)) : LeB c n 0 R R' := by
  intro α T b
  refine Close.of_eqv fun g => ?_
  rw [E_out, E_out]
  refine Eq.trans (E_congr _ fun s => ?_) (init _).symm
  clear init
  induction T generalizing n s with
  | ret x => simp only [E_ret]
  | coin d k ih => simp only [E_coin]; exact E_congr_supp fun x hx => ih x (b x hx) s
  | ask q k ih =>
    rw [E_ask, E_ask]
    cases q with
    | inl q => simp only [E_map]; rw [hon]; exact E_congr _ fun r => ih _ (b.2 _) r.2
    | inr q => simp only [E_map]; rw [adv _ _ _ _ b.1]; exact E_congr _ fun r => ih _ (b.2 _) r.2
theorem counter {π π' : Proto H' B' N D H B} (φ : Nat → π.τ → π'.τ) (c : N → Nat) (U : Res H B A C) (init : π'.t0 = φ n π.t0)
    (hon : ∀ m t q s G, ((π'.hon (φ m t) q).run U.hon s).E G = ((π.hon t q).run U.hon s).E fun r => G ((r.1.1, φ m r.1.2), r.2))
    (net : ∀ m t q s G, c q ≤ m →
      ((π'.net (φ m t) q).run U.hon s).E G = ((π.net t q).run U.hon s).E fun r => G ((r.1.1, φ (m - c q) r.1.2), r.2))
    (stop : ∀ m t q, m < c q → π'.net (φ m t) q = Prog.fail) :
    LeB (Sum.elim c fun _ => 0) n 0 (π.on U) (π'.on U) ∧ Le 0 (π'.on U) (π.on U) :=
  ⟨LeB.of_count (R := π.on U) (R' := π'.on U) (fun m s => (φ m s.1, s.2)) (fun G => by simp only [E_map, init])
    (fun m s q G => by simp only [wrap, E_map, hon]) fun m s q G h => by
      cases q with
      | inl q => simp only [wrap, E_map, net m s.1 q s.2 _ h]; rfl
      | inr q => simp only [E_map]; rfl,
   Le.of_sim (R := π'.on U) (R' := π.on U) (fun s' s => ∃ m, s' = (φ m s.1, s.2))
    (fun f f' hf _ => by simp only [E_map, init]; exact E_mono _ fun s => hf _ _ ⟨n, rfl⟩)
    (fun s' s q ⟨m, e⟩ f f' hf _ => by subst e; simp only [wrap, E_map, hon]; exact E_mono _ fun r => hf _ _ _ ⟨m, rfl⟩)
    fun s' s q ⟨m, e⟩ f f' hf h0 => by
      subst e
      cases q with
      | inr q => simp only [E_map]; exact E_mono _ fun r => hf _ _ _ ⟨m, rfl⟩
      | inl q =>
        by_cases h : c q ≤ m
        · simp only [wrap, E_map, net m s.1 q s.2 _ h]; exact E_mono _ fun r => hf _ _ _ ⟨_, rfl⟩
        · simp only [wrap, E_map, stop m s.1 q (Nat.lt_of_not_le h), E_run_fail]; exact E_nonneg _ fun _ => h0 _⟩
end Comp

namespace Frm.Mac
open Skel.Prog Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The honest parties, with no cap on deliveries. -/
noncomputable def partiesU (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat) :
    Proto (BH Pt L X O) (BB Pb O) (Dlv Pt R L X O) Bool (MH Pt R L X O) (MB Pt R K Pb X) where
  τ := Pt → St Pt R Pb L X O
  t0 := fun _ => {}
  hon s q := (onCall S B (s (who q)) q).map fun x => (x.1, put s (who q) x.2)
  net s q := if B.cor q.1 then .ret (false, s) else (onList S lam (s q.1) q).map fun x => (x.1, put s q.1 x.2)
/-- **The MPC layer with no cap** on a source Y of shares with MACs. -/
noncomputable def uncapped (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (partiesU S B lam).on (Y.par (tags B.cor (Msg Pt R L X O)))
/-- A delivery costs 1. -/
def deliveries : EA Pt R L X O A → Nat := Sum.elim (fun _ => 1) fun _ => 0
theorem cap_both (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    LeB deliveries n 0 (uncapped (L := L) S B lam Y) (engine S B lam n Y) ∧ Le 0 (engine (L := L) S B lam n Y) (uncapped S B lam Y) :=
  counter (π := partiesU S B lam) (π' := parties S B lam n) Prod.mk _ _ rfl
    (fun m t q s G => by simp only [parties, partiesU, E_run_map]; exact E_run_map ..) (fun m t q s G h => by
      have : m ≠ 0 := fun e => by subst e; cases h
      simp only [parties, partiesU, this, if_false]
      split <;> simp only [E_run_map, E_ret]
      · exact E_ret ..
      · exact E_run_map ..) fun m t q h => if_pos (Nat.lt_one_iff.1 h)
/-- **The cap changes nothing for an adversary that makes at most n deliveries.** -/
theorem uncapped_le (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    LeB deliveries n 0 (uncapped (L := L) S B lam Y) (engine S B lam n Y) := (cap_both S B lam n Y).1
end Frm.Mac

namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Lean.Grind
open Comp (Res Proto Le LeB E_ret)
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat}

/-- The honest parties, with no cap on deliveries. -/
noncomputable def partiesU (B : BoxPar Pt X O) (α : Al Pt K) (β : Be Pt X lam) :
    Proto (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam) (VA K X lam) (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) where
  τ := Pt → PS Pt L X O
  t0 := fun _ => ([], [])
  hon s q := ((parties B 1 α β).hon (1, s) q).map fun r => (r.1, r.2.2)
  net s q := ((parties B 1 α β).net (1, s) q).map fun r => (r.1, r.2.2)
def deliveries : VQ Pt L X O lam ⊕ A → Nat := Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0
theorem cap_both (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam)
    (U : Res (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) A C) :
    LeB deliveries n 0 ((partiesU B α β).on U) ((parties B n α β).on U) ∧ Le 0 ((parties B n α β).on U) ((partiesU B α β).on U) := by
  refine Comp.counter (π := partiesU B α β) (π' := parties B n α β) Prod.mk _ _ rfl (fun m t q s G => ?_)
    (fun m t q s G h => ?_) fun m t q h => ?_
  · cases q with
    | info i g => simp only [parties, partiesU, E_run_map]; exact E_run_map ..
    | get i r => simp only [parties, partiesU, E_run_map, E_ret]; exact E_ret ..
    | opn i r =>
      simp only [parties, partiesU, E_run_map]
      split
      · refine (E_run_bind ..).trans (Eq.trans (E_congr _ fun x => ?_) (E_run_bind ..).symm)
        split
        · exact (E_run_map ..).trans (by rw [E_run_map])
        · exact (E_ret ..).trans (by rw [E_ret])
      · exact (E_ret ..).trans (by rw [E_ret])
  · cases q with
    | inr j => simp only [parties, partiesU, E_run_map, E_ret]; exact E_ret ..
    | inl q =>
      have : m ≠ 0 := fun e => by subst e; cases h
      simp only [parties, partiesU, this, if_false, E_run_map, Nat.one_ne_zero]
      split
      · exact (E_run_map ..).trans (by rw [E_run_map]; rfl)
      · exact (E_ret ..).trans (by rw [E_ret]; rfl)
  · cases q with
    | inl q => exact if_pos (Nat.lt_one_iff.1 h)
    | inr j => cases h
/-- **The cap changes nothing for an adversary that makes at most n deliveries**, for all keys and on any resource below. -/
theorem uncapped_le (B : BoxPar Pt X O) (n : Nat) (α : Al Pt K) (β : Be Pt X lam)
    (U : Res (VH Pt L X O lam) (BB Pb (Au Pt lam O) ⊕ Bool) A C) :
    LeB deliveries n 0 ((partiesU B α β).on U) ((parties B n α β).on U) := (cap_both B n α β U).1
theorem leB_mix {W H B : Type} {c : A → Nat} {n : Nat} (d : Dist W) {R R' : W → Res H B A C} (h : ∀ ω, LeB c n 0 (R ω) (R' ω)) :
    LeB c n 0 (mix d R) (mix d R') := fun _ T b g hg => by
  rw [out_mix, out_mix, Rat.add_zero]
  exact E_mono d fun ω => Rat.le_trans (h ω _ T b g hg) (le_of_eq' (Rat.add_zero _))
end Frm.Mac.Vs
