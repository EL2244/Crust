import Aggregate.Statement.Shown
import Aggregate.Proof.Concrete
import Aggregate.Proof.Faithful
import Aggregate.Proof.Family
import Aggregate.Proof.Tabled
import Digest.Main
/-! Digests in the clear. -/
noncomputable section
namespace Aggregate
open Classical Common Function Finset Fips204 Digest Form
variable (Addr : Type) [Fintype Addr] (X : Xof) (b : Bound) (U n : ℕ) (ε : ℕ → ℝ)

theorem shownAtTables_proof : ShownAtTables Addr X b U n ε := by
  intro addr S A hrel hE hA aim
  obtain ⟨t1, t2⟩ := tabled (F := shownForm X b addr S) A n ε hE hA
  have hf := shownForm_faithful X b addr S hrel
  constructor
  · have h1 := Proof.flatDigest (F := shownForm X b addr S) A.machine addr (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⊤
      moduleBinds_proof hf
    simp only [wide_top, add_zero] at h1
    refine h1.trans ?_
    rw [show (U : ℝ) * ε n = ∑ _u : Fin U, ε n by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    exact (add_le_add (add_le_add (moduleHides_proof _) le_rfl) (t2 (aim u))).trans (add_comm _ _).le
  · have h1 := Proof.paidOnce (F := shownForm X b addr S) A.machine addr (fun _ _ => rfl) ⊤ moduleBinds_proof hf
    simp only [wide_top, add_zero] at h1
    refine h1.trans (add_le_add t1 (Finset.sum_le_sum fun u _ => ?_))
    have := moduleHides_proof (tester A.machine (aim u) (· = u) S.rel)
    exact add_le_add this le_rfl

theorem familyPaidOnce_proof (p) : FamilyPaidOnce Addr X b U n ε p := fun F A addr narrow hp hb hf hE hA =>
  (Proof.paidOnce A.machine addr hp narrow hb hf).trans (add_le_add (tabled A n ε hE hA).1 (Finset.sum_le_sum fun _ _ =>
    add_le_add_left (add_le_add_left (Proof.familyHides (Main.familyHides p) _) _) _))

theorem unread_proof {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place}
    (F : Form Γ D) : Unread U F := by
  intro hd M w₀ aim users u M'
  constructor <;> funext x <;>
    simp only [M', forger, tester, play, bind_eq, pure_eq, map_eq, serve_bind, serve_ret, bind_assoc', ret_bind, decoded,
      fun o w e => hd o w w₀ e] <;> rfl
end Aggregate

namespace Aggregate.Quantum
open Classical Common Function Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ) [Inhabited Γ.Sig]
omit [Inhabited Γ.Sig] in
theorem decodes_eq (A : Adversary F U W K) (ext : Extractor F.proof) {q d n} (hB : A.Meets q d n)
    (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e) (aim users u) :
    inWorld (A.machine ext) aim (fun k z _ r => ind (Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) r)) =
    inWorld A.shadow.machine aim (fun k z _ r => ind (Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) r)) := by
  unfold inWorld
  refine congrArg _ (funext fun k => tsum_congr fun z => congrArg _ (tsum_congr fun s => congrArg _ ?_))
  have key : ∀ r : F.Run U, Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) r ↔
      ∃ w, Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) ⟨r.sub, r.accepted, w, r.view⟩ := fun r =>
    ⟨fun h => ⟨r.wit, h⟩, fun ⟨w, e, h1, h2⟩ => ⟨e, h1, by simpa only [decoded, hd _ w r.wit] using h2⟩⟩
  beta_reduce
  rw [funext fun r => congrArg ind (propext (key r))]
  exact (play_eq hB ext k _ s fun o ok v => ∃ w, Decodes aim users u (pub k) z.1 (D.shift (aim (pub k)) z.2) ⟨o, ok, w, v⟩).symm

theorem shownTwoLayer (A : Adversary F U W K) (ext : Extractor F.proof) (ε q d n) (addr : Γ.PK → Place)
    (hp : ∀ o e, F.place o e = addr e.1) (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e)
    (hE : ∀ T s, QExtracts (F.at T s) ext ε) (hB : A.Meets q d n) :
    let M := A.machine ext
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    advantage A.shadow.machine ≤ ε q d n + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) +
      Γ.euf .closed (forger A.shadow.machine (aim u) (· = u) u) + inner (player M (aim u) (· = u))) := by
  intro M aim
  rw [recorded_claim A ext q d n hB]
  refine (Proof.split M aim (fun u => (· = u)) F.proof.rel fun r pk u e hf => ⟨u, rfl, by rw [hp, hf.2.2.1]⟩).trans
    (add_le_add (Quantum.tabled A ext ε q d n hE hB).1 (Finset.sum_le_sum fun u _ => ?_))
  refine (hop M (aim u) (· = u) F.proof.rel).trans ?_
  rw [add_assoc, add_comm (Γ.euf _ _)]
  refine add_le_add_right (le_trans (Proof.real_le (ι := Unit)
      (b := inWorld M (aim u) fun k z s r => ind (Refuted (aim u) (· = u) (pub k) z.1 (D.shift (aim u (pub k)) z.2) s r))
      (c := fun _ => inWorld M (aim u) fun k z _ r =>
      ind (Decodes (aim u) (· = u) u (pub k) z.1 (D.shift (aim u (pub k)) z.2) r)) ?_
    (inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) fun _ => inWorld_le_one _ _ fun _ _ _ _ => ind_le_one _) ?_) _
  · rw [← inWorld_sum, ← inWorld_add]
    refine inWorld_mono _ _ fun k z s r _ _ => Proof.ind_le ?_
    rintro ⟨ht, hg⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
    by_cases hv : Valid Γ y.2.1 y.2.2 (decoded z.1 (D.shift (aim u (pub k)) z.2) r.sub r.wit y.2)
    · have hu : y.1 = u := (target_spec _ _ hy).1
      exact .inr ⟨(), y.2, hu ▸ hy, hv⟩
    · exact .inl ⟨y, hy, hg, hv⟩
  · refine add_le_add (player_wins M _ _) ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [decodes_eq F U W K A ext hB hd]
    exact forger_wins _ _ _ u

theorem shown_claim : Shown F U W K := by
  intro A ext ε q d n addr hp hd hE hB M S aim uf
  have two := shownTwoLayer F U W K A ext ε q d n addr hp hd hE hB
  refine ⟨two, fun narrow hb hf => ⟨two.trans (add_le_add_right (Finset.sum_le_sum fun _ _ =>
    add_le_add_right (Proof.innerEmpty narrow hb hf _) _) _), ?_⟩⟩
  refine (Proof.flatDigest S addr hp hd narrow hb hf).trans ?_
  rw [show (U : ℝ) * ε q d n = ∑ _u : Fin U, ε q d n by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have := (Quantum.tabled A ext ε q d n hE hB).2 (aim u)
  linarith
end Aggregate.Quantum
