import Sylvanite.Proof.Math.Protocol.Bytes.KidOmu
import Sylvanite.Spec.Lemmas.Eqns.Spec.Seeded
/-!
Lemmas toward reducing clients with the two-level key id and hashed seed expansion to the typed clients: seed
expansion from a table drawn in advance (`eager_expA`), the cost of `checkKey`, and `checkKey` under the simulator.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

theorem sumH_eq {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (h : ∀ q, σ → PMF (R q × σ))
    (h' : ∀ q, τ → PMF (R' q × τ)) : sumH h h' = prodH h h' := by
  funext q s; cases q <;> rfl

theorem run_sim_congr {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} (g : ∀ q, τ → PMF (R' q × τ))
    (e : ∀ q s t, (h q s).run g t = (h' q s).run g t) (c : Comp Q R α) (s : σ) (t : τ) :
    (c.sim h s).run g t = (c.sim h' s).run g t := by
  rw [run_sim, run_sim, show compose h g = compose h' g from
    funext fun q => funext fun s => by simp only [compose, e]]

namespace Suite
variable {S : Suite} {α : Type}

/-- Seed expansion from the table `g`. -/
def fixA (g : S.H.Seed → S.H.RA) : ∀ q : S.Q, S.M (S.R q)
  | .inl (.expA s) => .pure (g s)
  | q => ask q

def routeA : ∀ q : S.Q, Comp (S.H.Seed ⊕ S.Q) (SumR (fun _ => S.H.RA) S.R) (S.R q)
  | .inl (.expA s) => ask (Q := S.H.Seed ⊕ S.Q) (R := SumR (fun _ => S.H.RA) S.R) (.inl s)
  | q => ask (Q := S.H.Seed ⊕ S.Q) (R := SumR (fun _ => S.H.RA) S.R) (.inr q)

theorem fixA_of {g : S.H.Seed → S.H.RA} {q : S.Q} (h : ∀ s, q ≠ .inl (.expA s)) :
    fixA g q = ask q ∧ routeA q =
      ask (Q := S.H.Seed ⊕ S.Q) (R := SumR (fun _ => S.H.RA) S.R) (.inr q) := by
  rcases q with q | q
  · cases q with
    | expA s => exact absurd rfl (h s)
    | _ => exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem fixA_quiet (g : S.H.Seed → S.H.RA) {c : S.M α} (h : c.Cost wKey 0) :
    c.subst (fixA g) = c :=
  h.subst_quiet fun q e => (fixA_of (by rintro s rfl; cases e)).1

/-- The answers to seed expansion can be drawn in advance. -/
theorem eager_expA (p : S.M α) : (p.run S.rom S.noLogs).map Prod.fst =
    (uniformOfFintype (S.H.Seed → S.H.RA)).bind fun g =>
      ((p.subst (fixA g)).run S.rom S.noLogs).map Prod.fst := by
  let D : ∀ _ : S.H.Seed, PMF S.H.RA := unif fun _ => S.H.RA
  have h1 : (p.run S.rom S.noLogs).map Prod.fst =
      ((p.subst routeA).run (prodH (ro D) S.rom) ([], S.noLogs)).map Prod.fst := by
    rw [run_subst]
    refine run_fst_eq (fun L u => L.2 = u.2.2 ∧ (∀ s, L.1.get (.expA s) = u.1.get s) ∧
      ∀ q, (∀ s, q ≠ .expA s) → L.1.get q = u.2.1.get q) ?_ p ⟨rfl, by simp, by simp⟩
    rintro q L u ⟨h2, ha, hb⟩
    by_cases hq : ∀ s, q ≠ .inl (.expA s)
    · rw [(fixA_of (g := fun _ => Classical.arbitrary _) hq).2]
      erw [run_ask]
      rcases q with q | q
      · have hq' : ∀ s, q ≠ .expA s := fun s e => hq s (e ▸ rfl)
        change Lift _ 0 ((ro _ q L.1).map _) (((ro _ q u.2.1).map _).map _)
        rw [PMF.map_comp]
        refine Lift.map_iff ((lift_ro _ _ id (PMF.map_id _) (by simpa using hb q hq')).mono ?_ le_rfl)
        rintro ⟨r, M⟩ ⟨r', M'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
          subst e e1 e2
        · exact ⟨rfl, h2, ha, hb⟩
        refine ⟨rfl, h2, fun s => (Log.get_cons_ne (hq' s).symm _ _).trans (ha s), fun y k => ?_⟩
        by_cases e : y = q
        · subst e; simp
        · simp only [Function.comp_def, Log.get_cons_ne e, hb y k]
      · change Lift _ 0 ((sumH S.cl.ro S.pk.ro q L.2).map _)
          (((sumH S.cl.ro S.pk.ro q u.2.2).map _).map _)
        rw [PMF.map_comp, h2]
        exact Lift.of_map _ _ _ fun c _ => ⟨rfl, rfl, ha, hb⟩
    · push Not at hq; obtain ⟨s, rfl⟩ := hq
      simp only [routeA]
      erw [run_ask]
      change Lift _ 0 ((ro _ (HQ.expA s) L.1).map _) ((ro D s u.1).map _)
      refine Lift.map_iff ((lift_ro (unif S.HR) D (q := .expA s) id (PMF.map_id _)
        (by simpa using ha s)).mono ?_ le_rfl)
      rintro ⟨r, M⟩ ⟨r', M'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
        subst e e1 e2
      · exact ⟨rfl, h2, ha, hb⟩
      refine ⟨rfl, h2, fun s' => ?_, fun y k => (Log.get_cons_ne (k s) _ _).trans (hb y k)⟩
      by_cases e : s' = s
      · subst e
        exact (Log.get_cons_self _ _ _).trans
          (Log.get_cons_self (R := fun _ => S.H.RA) s' r u.1).symm
      · rw [Log.get_cons_ne e, Log.get_cons_ne (fun k => e (HQ.expA.inj k)), ha]
  have h2 := congrArg (PMF.map Prod.fst) (lazy_eq_eager_left D S.rom (p.subst routeA) [] S.noLogs)
  rw [PMF.map_comp, complete_nil, piPMF_uniform, PMF.map_bind] at h2
  rw [h1]; refine h2.trans ?_
  congr 1; funext g
  rw [run_subst, run_subst]
  congr 2; funext q L
  by_cases hq : ∀ s, q ≠ .inl (.expA s)
  · rw [(fixA_of (g := g) hq).1, (fixA_of (g := g) hq).2]; erw [run_ask]
  · push Not at hq; obtain ⟨s, rfl⟩ := hq
    simp only [routeA, fixA]; erw [run_ask]; rfl

theorem cost_checkKey (pk π) : (S.checkKey pk π).Cost wKid 1 := by
  refine .bind0 (quiet_hash _ rfl) fun r => ?_
  split
  · refine .bind0 ((quiet_pk _).mono_weight wKid_le) fun b => ?_
    split_ifs
    exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
  · exact .pure _ _
end Suite

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {α : Type}
theorem drop_extra (x : Z.XQ) (c : Z.M α) (L : Z.Logs) :
    ((extra x >>= fun _ => c).run Z.rom L).map Prod.fst = (c.run Z.rom L).map Prod.fst := by
  have e : ∀ (c : Z.M α) (L : Z.Logs), (c.run Z.rom L).map Prod.fst =
      (out (unif Z.XR) (c.sim (keepR S.rom) L.1) L.2).map Prod.fst := fun c L => by
    rw [out, run_keepR, rom, sumH_eq, PMF.map_comp, PMF.map_comp]; rfl
  rw [e, e, ← out_drop _ (ask x) (c.sim _ _)]; rfl

theorem regP_mem {pk π} {t t' : Z.Tab} (h : t' ∈ (regP pk π t).support) :
    regP pk π t' = PMF.pure t' := by
  simp only [regP, mem_support_bind_iff, mem_support_map_iff] at h
  obtain ⟨o, ho, o', ho', rfl⟩ := h
  rw [regP, ro_of_some _ (ro_le _ ho' _ _ (ro_get _ ho)), PMF.pure_bind,
    ro_of_some _ (ro_get _ ho'), PMF.pure_map]

theorem run_checkKey {pk π} {t : Z.Tab} (h : regP pk π t = PMF.pure t) (L : S.Logs) :
    ((S.checkKey pk π).sim hon t).run S.rom L = ((·, t) <$> S.checkKey pk π).run S.rom L := by
  simp only [checkKey, sim_bind, hon_quiet (quiet_hash (.expA _) rfl), run_bind, run_map,
    PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1; funext r
  split
  · simp only [checkKeyWith, sim_bind, hon_quiet ((quiet_pk _).mono_weight wKid_le), run_bind,
      run_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
    congr 1; funext b
    split_ifs
    · simp only [sim_bind, run_bind, PMF.map_bind]
      erw [sim_ask]
      simp [hon, run_reg, h, PMF.pure_map, PMF.bind_map, Function.comp_def]
    · simp [PMF.pure_map]
  · simp [PMF.pure_map]

end Seeding
end Sylvanite
