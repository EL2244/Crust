import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Quantum.Online
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainOnline
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.ChainOnline
/-! Quantum soundness on the linked oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Quantum Function Privacy
open Sylvanite.Comp hiding pure

variable {St Wit Coins Msg Part Leaf X D Lk α : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Nonempty D] [DecidableEq D] [Fintype Lk] [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  {r : Rbr P Rel ε a} {K : Rules St Wit Leaf D} {M : Reg (QL St Msg Leaf D Lk)}

/-- Any element. -/
noncomputable def Pick.choice (α : Type) : Pick α where
  pick s := open Classical in if h : s.Nonempty then .some h.some else none
  mem s x h := by split_ifs at h with e; cases h; exact e.some_mem
  some s x h := by simp [show s.Nonempty from ⟨x, h⟩]

variable [DecidableEq Lk] [Inhabited Lk] [DecidableEq (Q St Msg Leaf D)]
  {M : Reg (Q St Msg Leaf D)}

variable (D Lk) in
/-- The amplitude of a failed extraction, after `T` queries and `n` verifications that read `cc`
streams and `cv` digests each. -/
noncomputable def dlOf (εm : ℝ≥0∞) (cc cv T n : ℕ) : ℝ≥0∞ :=
  (4 * T + cc * n : ℕ) * rt (2 * mC Lk εm (3 * T + (cc + cv) * n)) +
    (2 * T + cv * n : ℕ) * rt (2 * mH D (3 * T + (cc + cv) * n))

theorem hot_le {St Msg Leaf D : Type} (q : Q St Msg Leaf D) : hot q ≤ 1 := by
  rcases q with (_ | _ | _ | _ | _) | _ <;> simp [hot]

theorem cost_hot {c : VProg M Part X Bool α} {T n cc : ℕ}
    (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) :
    c.Cost (weight 4 (Sum.elim hot fun _ => cc)) (4 * T + cc * n) :=
  ((hT.smul 4).add (hn.smul cc)).mono_weight fun x => by
    rcases x with (_ | _) | q | _ <;> simp [weight]
    exact (hot_le q).trans (by omega)

/-! ### Soundness -/

/-- Every run in which only statements in `G` are accepted ends in `E`. -/
def Safe (G : St → Prop) (E : α → Prop) : VProg M Part X Bool α → Prop
  | .pure a => E a
  | .sample _ k => ∀ b, Safe G E (k b)
  | .query (.inl _) k => ∀ r, Safe G E (k r)
  | .query (.inr (.inl _)) k => ∀ r, Safe G E (k r)
  | .query (.inr (.inr v)) k => Safe G E (k false) ∧ (G v.1 → Safe G E (k true))

theorem always_guard {G : St → Prop} {E : α → Prop} {c : VProg M Part X Bool α} (h : Safe G E c)
    (g L ψ) : Always ((guard g (fun e _ => G e.1.1) (marked Wit Lk P c)).sim coX L)
      (fun o _ => ∀ a, o.1 = some a → E a) ψ := by
  induction c generalizing L ψ with
  | pure a => rintro _ ⟨⟩; exact h
  | sample p k ih => exact fun b _ => ih b (h b) L ψ
  | query x k ih =>
    have e : marked Wit Lk P (.query x k) =
        (viaLinks Lk x).subst (toG Wit P) >>= fun r => marked Wit Lk P (k r) := by
      simp [marked]
    rw [e, guard_bind, sim_bind, always_bind]
    have all : (∀ r, Safe G E (k r)) → ∀ (o : Option _ × _) φ, Always ((o.1.elim (pure none) fun r =>
        guard g (fun e _ => G e.1.1) (marked Wit Lk P (k r))).sim coX o.2)
        (fun o _ => ∀ a, o.1 = some a → E a) φ := by
      rintro h ⟨_ | r, L⟩ φ
      · rintro _ ⟨⟩
      · exact ih r (h r) L φ
    rcases x with o | q | v
    · exact .of_forall _ (all h) _
    · exact .of_forall _ (all h) _
    · simp only [viaLinks, subst_ask, toG, guard_bind, guard_toE, sim_bind, sim_map, always_bind,
        always_map]
      refine .of_forall _ ?_ _
      rintro ⟨⟨b, lg⟩, L⟩ φ
      cases b
      · exact ih false h.1 L φ
      · refine (always_bind (coX (.inr (g (v, lg))) L) _ _ _).2 (.of_forall _ (fun o φ => ?_) _)
        by_cases hG : G v.1
        · simp only [hG, if_true]; exact ih true (h.2 hG) _ _
        · simp only [hG, if_false]; rintro _ ⟨⟩

/-- Soundness: with `T` queries and `n` verifications, a statement without a witness is accepted with probability
at most the square of `dlOf`. -/
theorem sound_link {l g : ℕ} {εm} (hp : PosOk P.grind P.pos P.logN l g) (hε : ∀ i < P.n, ε i ≤ εm)
    (hq : epsQuery (2 ^ P.logN) l a g ≤ εm) (r : Rbr P Rel ε a) {c : VProg M Part X Bool α}
    {T n : ℕ} (hT : c.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) T)
    (hn : c.Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) {E : α → Prop}
    (hE : Safe (fun st => ∃ w, Rel st w) E c) :
    Pr (Sylvanite.out (unif _) ((den hashL c).subst (serveBy (ver P))) []) (¬ E ·) ≤
      dlOf D Lk εm (2 * P.n + 1) (2 * P.n + l * (P.logN + 1) + 3) T n ^ 2 := by
  classical
  obtain ⟨c1, c2, c3, c4⟩ := costs_marked (Wit := Wit) (Lk := Lk) hp hT hn (cost_hot hT hn) rfl rfl εm
  let K : Rules St Wit Leaf D := ⟨.choice _, .choice _, fun _ _ => true⟩
  have := online_law (pre := accepted P) (Good := Good r fun _ => True) (rel := fun _ => True)
    (ok := fun e _ => ∃ w, Rel e.1.1 w)
    (fun e => Insens.const (r.ext e.1.1 (fun _ => none) [] []))
    (fun e L db h hg => ⟨_, test_extOf (K := K) hp h.2 (fun q o e => view_of_get (h.1 q o e) db) hg⟩)
    (fun _ h => absurd trivial h) (step_dev hp hε hq _ _) (fun _ => by simp [dev, wU, noProg])
    (skip_marked c) c1 c2 c3 c4 (tri_toG _ _) (good_empty _)
    (v := fun a => @ite _ (¬ E a) (Classical.propDecidable _) 1 0) fun a => by split_ifs <;> simp
  rw [wp_zero_of_always ((always_guard hE _ _ _).mono fun o φ h => by
    rcases o with ⟨_ | a, L⟩ <;> simp [Quantum.out, h]), ← real_eq_law, ← pr_eq_ex] at this
  simpa [rt_zero, rt_of_sq, dlOf, dlAt] using le_sq_of_rt_le this

end Sylvanite.Nizk
