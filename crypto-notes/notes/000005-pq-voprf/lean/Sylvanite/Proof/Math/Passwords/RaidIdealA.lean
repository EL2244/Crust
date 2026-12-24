import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.HardenIdealA
/-! From computed envelope cells to private ones, for any program of the raid that keeps the used points hidden. -/
open ENNReal
namespace Sylvanite
namespace Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp Privacy
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ Rec pt ins₁_inj ins₂_inj)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {β : Type} {L : Loss}

variable (ef blank) in
def markPt : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ → Rec → Rec
  | .inl (.inl e), s => (s.1, fun p => s.2 p ∨ ¬ e.2 p)
  | .inl (.inr (.inr p)), s => (s.1, fun p' => s.2 p' ∨ p' = p)
  | .inr (.inl q), s => ((q.1, q.2.1) :: s.1, s.2)
  | _, s => s

noncomputable abbrev lv₀ (c : MA ef blank β) : (ef.model blank).Adv ((U₂ × Z) ⊕ ℕ) (SumR (fun _ => Block) fun _ => Block) β :=
  via (byFst (RZ := fun _ : Z => Block) (RP := fun _ : ℕ => Block)) c
noncomputable abbrev lv₁ (c : MA ef blank β) : (ef.model blank).Adv (U₂ ⊕ ℕ) (SumR (fun _ => Block) fun _ => Block) β :=
  (lv₀ c).subst (keyed _ ins₂)
variable (ob hard) in
noncomputable abbrev lv₂ (c : MA ef blank β) : (ef.model blank).Adv (Triple ⊕ ℕ) (SumR (fun _ => O) fun _ => Block) β :=
  (lv₁ c).subst (keyed _ (ins₁ ob hard))

theorem real_eq (c : MA ef blank β) :
    via (realEnv ef ob blank hard) c = via (hidden ef blank pt) (lv₂ ob hard c) := by
  simp only [via, lv₂, lv₁, lv₀, subst_subst]
  congr 1; funext q
  rcases q with q | ⟨u, n, z⟩ | e
  · rfl
  · rfl
  · rfl

noncomputable abbrev wH : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ → ℕ := Sum.elim (Sum.elim (ef.model blank).cost fun _ => 1) (Sum.elim (fun _ => 1) fun _ => 0)
abbrev wN : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)

theorem keys_close (hL : Laws (ef.model blank) L) (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits))
    {c : MA ef blank β} {T N : ℕ} (hT : SCost wH c T) (hN : SCost wN c N) :
    Close (2 * L.keys T N (1 / 2 ^ num(digestBits))) (runP _ (lv₂ ob hard c)) (runP _ (lv₀ c)) := by
  have a1 : SCost (Sum.elim (Sum.elim (ef.model blank).cost fun _ => 1) fun _ => 0) (lv₁ c) T := by
    simp only [lv₁, lv₀, via, subst_subst]
    refine SP.subst ?_ hT
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have a2 : SCost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) (lv₁ c) N := by
    simp only [lv₁, lv₀, via, subst_subst]
    refine SP.subst ?_ hN
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have b1 : SCost (Sum.elim (Sum.elim (ef.model blank).cost fun _ => 1) fun _ => 0) (lv₀ c) T := by
    refine SP.subst ?_ hT
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have b2 : SCost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) (lv₀ c) N := by
    refine SP.subst ?_ hN
    rintro (q | q | e)
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
    · exact ⟨le_rfl, fun _ _ => trivial⟩
  have k1 := hL.keys (ins₁ ob hard) ob _ ins₁_inj reg (lv₁ c).prune T N a1.prune a2.prune
  have k2 := hL.keys ins₂ (first num(digestBytes)) (1 / 2 ^ num(digestBits)) ins₂_inj (fun k => by simpa using pr_first (n := num(digestBytes)) (by decide) k)
    (lv₀ c).prune T N b1.prune b2.prune
  rw [runP_subst_prune, runP_prune] at k1 k2
  rw [two_mul]
  exact k1.trans k2

theorem ideal_of (hL : Laws (ef.model blank) L) (reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits))
    {c : MA ef blank β} {T N : ℕ} (hT : SCost wH c T) (hN : SCost wN c N) {good : β → Prop}
    (hc : Tk (markPt ef blank) (fun a s => Matched s.1 ∧ (good a → ∀ j ∈ s.1, ¬ s.2 (pt j.1.1))) c ([], fun _ => False))
    (E : β → Prop) :
    let ε := 2 * L.keys T N (1 / 2 ^ num(digestBits))
    Pr (runReal ef ob blank hard c) (fun o => E o ∧ good o) ≤ Pr (runIdeal ef blank c) (fun o => E o ∧ good o) + ε ∧
    Pr (runIdeal ef blank c) (fun o => E o ∧ good o) ≤ Pr (runReal ef ob blank hard c) (fun o => E o ∧ good o) + ε ∧
    Pr (runReal ef ob blank hard c) E ≤ Pr (runIdeal ef blank c) (fun o => E o ∨ ¬ good o) + ε := by
  intro ε
  have ren : runP _ (lv₀ c) = runIdeal ef blank c := by
    refine rename_arg (RZ := fun _ : Z => Block) ?_
    refine (hc.all (fun s l => s.1 = l) ?_ rfl).mono fun o ⟨s, h, e⟩ => e ▸ h.1
    rintro ((e | x | p) | q | e) s _ rfl <;> exact All.map (All.ask fun _ => rfl)
  have al : ∀ F : β → Prop, Pr (runReal ef ob blank hard c) (fun o => F o ∧ good o) =
      Pr (runP _ (lv₂ ob hard c)) fun o => F o ∧ good o := fun F => by
    rw [runReal, real_eq]
    refine alias_eq (fun a b e => ?_) ?_ F
    · simp only [pt, Prod.mk.injEq, Index.own.injEq] at e; exact Prod.ext e.1 e.2
    · simp only [track, lv₂, lv₁, lv₀, via, subst_subst, sim_subst]
      refine (hc.all (fun s t => s.1.map (·.1.1) = t.1 ∧ s.2 = t.2) ?_ ⟨rfl, rfl⟩).mono ?_
      · rintro ((e | x | p) | q | e) s ⟨_, _⟩ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .query _ _ fun _ => .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
        · exact .query _ _ fun _ => .pure _ ⟨rfl, rfl⟩
      · rintro o ⟨s, h, e, e'⟩ g j hj
        rw [← e] at hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
        exact e' ▸ h.2 g i hi
  have cl := keys_close (hard := hard) hL reg hT hN
  rw [ren] at cl
  refine ⟨(al E).trans_le (cl _).1, (cl _).2.trans_eq (by rw [al E]), ?_⟩
  have h1 := (cl fun o => ¬ E o ∧ good o).2
  rw [← al] at h1
  set R := runReal ef ob blank hard c
  set I := runIdeal ef blank c
  have e1 : Pr R E + Pr R (fun o => ¬ E o ∧ good o) ≤ 1 :=
    (add_le_add le_rfl (Pr_mono R fun _ _ h => h.1)).trans_eq (Pr_add_not R E)
  have e2 : 1 ≤ Pr I (fun o => E o ∨ ¬ good o) + Pr I fun o => ¬ E o ∧ good o :=
    (Pr_add_not I _).ge.trans (add_le_add le_rfl (Pr_mono I fun _ _ h => by tauto))
  refine (ENNReal.add_le_add_iff_right (a := Pr R fun o => ¬ E o ∧ good o)
    (ne_top_of_le_ne_top one_ne_top (le_add_self.trans e1))).1 (e1.trans (e2.trans ?_))
  exact (add_le_add le_rfl h1).trans_eq (by ring)

end Pw.Raid
end Sylvanite
