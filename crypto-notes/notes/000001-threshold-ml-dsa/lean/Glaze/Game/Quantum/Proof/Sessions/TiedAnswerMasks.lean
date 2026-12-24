import Glaze.Game.Quantum.Proof.Sessions.TiedSeq
import Glaze.Game.Quantum.Proof.Sessions.TiedPools
/-! # Answer: proofs under the twin, and masks -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_off update_on Widens)
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {ct ct' : Dig}

/-! ## Proofs of cheaters under the twin -/
theorem Good.again (H : Good F N led u v) (T : Tw N.twin ct ct') {id n l c o r} (hl : l ∈ F.U.1) (e : N.proved (id, n, l, ct, c, o) = some r) :
    ∃ v', lawWith (side F) (down (.ideal (some l) (.prove id n ct' c o r))) v = .pure (some true, v') ∧ Good F N led u v' ∧
      pv v'.1.1.pools = update (pv v.1.1.pools) (id, n, l, ct', c, o) (some r) := by
  obtain ⟨z₁, e1, e2, e3, e4⟩ := chk_again (H.proofs.holds _ _ _ _ _ _ _ e) ct'
  refine ⟨((⟨v.1.1.vault, z₁⟩, v.1.2), v.2), ?_, H.repool (pr := N.proved) (z₁ := u.1.pools) e3 ?_, e4⟩
  · rw [side_ideal, if_pos (by simpa using hl), rightIn_ask, e1, PMF.pure_map, PMF.pure_map]
  have P := H.proofs
  refine ⟨P.level.trans e2, P.noted, fun id n l ct c o r e => (P.holds id n l ct c o r e).grow e3, fun id' n' l' c₂ c' o' hl' k => ?_,
    fun id n l ct c o hl k => (P.left id n l ct c o hl k).imp fun _ j => ⟨j.1, e4 ▸ Sess.update_ne_none _ j.2⟩,
    fun id' n' l' c₂ c' o' hl' k => P.right id' n' l' c₂ c' o' hl' ?_⟩
  · by_cases q : (id', n', l', c₂, c', o') = (id, n, l, ct', c, o)
    · cases q; exact .inr ⟨ct, T, by simp [e]⟩
    · exact P.corrupt id' n' l' c₂ c' o' hl' (by rwa [e4, update_of_ne q] at k)
  · rwa [e4, update_of_ne fun q => hl' (by cases q; exact hl)] at k
theorem Good.again_all (H : Good F N led u v) (T : Tw N.twin ct ct') (S : Finset (Party Γ.ρ)) (id n c) (os : Party Γ.ρ → Score) :
    ∀ r ∈ (lawWith (side F) (forMembers (S ∩ F.U.1) none fun l => (N.proved (id, n, l, ct, c, os l)).elim (pure none) fun r =>
      down (.ideal (some l) (.prove id n ct' c (os l) r))) v).support, Good F N led u r.2 ∧
      ∀ l ∈ S ∩ F.U.1, N.proved (id, n, l, ct, c, os l) ≠ none → pv r.2.1.1.pools (id, n, l, ct', c, os l) ≠ none := by
  intro r hr
  have := Sess.each_inv _ (fun D v => Good F N led u v ∧ ∀ l, D l ≠ none → l ∈ S ∩ F.U.1 → N.proved (id, n, l, ct, c, os l) ≠ none →
    pv v.1.1.pools (id, n, l, ct', c, os l) ≠ none) (fun m D v _ h r hr => ?_) ⟨H, fun _ h => absurd rfl h⟩ r hr
  · exact ⟨this.1, fun l => this.2 l nofun⟩
  have idle (k : m ∈ S ∩ F.U.1 → N.proved (id, n, m, ct, c, os m) = none) (e : r.2 = v) :
      Good F N led u r.2 ∧ ∀ l, update D m (some r.1) l ≠ none → l ∈ S ∩ F.U.1 → N.proved (id, n, l, ct, c, os l) ≠ none →
        pv r.2.1.1.pools (id, n, l, ct', c, os l) ≠ none := by
    rw [e]; refine ⟨h.1, fun l d hl q => ?_⟩
    by_cases c : l = m
    · subst c; exact absurd (k hl) q
    · exact h.2 l (by rwa [update_of_ne c] at d) hl q
  split_ifs at hr with hm
  · beta_reduce at hr
    rcases e : N.proved (id, n, m, ct, c, os m) with _ | a <;> rw [e] at hr
    · exact idle (fun _ => e) (by rw [mem_lawWith_pure.1 hr])
    · obtain ⟨v', e1, e2, e3⟩ := h.1.again T (mem_inter.1 hm).2 e
      rw [Option.elim_some, e1, PMF.mem_support_pure_iff] at hr; subst hr
      refine ⟨e2, fun l d hl q => ?_⟩
      rw [e3]
      by_cases c : l = m
      · subst c; simp
      · exact Sess.update_ne_none _ (h.2 l (by rwa [update_of_ne c] at d) hl q)
  · exact idle (fun k => absurd k hm) (by rw [mem_lawWith_pure.1 hr])
/-- The check gives one verdict on both sides. -/
theorem Good.verdict (H : Good F N led u v) (T : Tw N.twin ct ct') {id n l c o}
    (again : l ∈ F.U.1 → N.proved (id, n, l, ct, c, o) ≠ none → pv v.1.1.pools (id, n, l, ct', c, o) ≠ none) :
    pv u.1.pools (id, n, l, ct, c, o) ≠ none ↔ pv v.1.1.pools (id, n, l, ct', c, o) ≠ none := by
  have P := H.proofs
  by_cases hl : l ∈ F.U.1
  · rw [P.noted _ _ _ _ _ _ hl]
    refine ⟨again hl, fun k => ?_⟩
    rcases P.corrupt _ _ _ _ _ _ hl k with e | ⟨c₂, t, e⟩
    exacts [absurd e (H.tw_spare T), H.tw_right t T ▸ e]
  · refine ⟨fun k => ?_, fun k => ?_⟩
    · obtain ⟨c₂, t, e⟩ := P.left _ _ _ _ _ _ hl k; exact H.tw_left ⟨_, t⟩ T ▸ e
    · obtain ⟨c₂, t, e⟩ := P.right _ _ _ _ _ _ hl k; exact H.tw_right ⟨_, t⟩ T ▸ e

/-! ## Masks -/
theorem widens_update {T : Sess.Table Γ} {z : Ora Γ} (h : T z = none) (a) : Widens (V := Ora.Ans) (· = z) T (update T z (some a)) := fun y => by
  by_cases c : y = z
  · exact .inr ⟨c ▸ h, c⟩
  · exact .inl (update_of_ne c ..)
/-- One new mask of a hidden pair, on both sides. -/
theorem Good.masked (H : Good F N led u v) (T : Tw N.twin ct ct') {i l n} (h : i < l) (hi : i ∉ F.U.1) (hl : l ∉ F.U.1)
    (e : u.2.masks (i, l, ct, n) = none) (e' : v.2 (.mask (F.K i l) ct' n) = none) (a : Response) :
    Good F N led (u.1, { u.2 with masks := update u.2.masks (i, l, ct, n) (some a) }) (v.1, update v.2 (.mask (F.K i l) ct' n) (some a)) := by
  have W := widens_update e' a
  refine ⟨H.key, H.pair, H.lone, H.keys, H.vault, H.ledger, H.backed, H.proofs, H.seeds.widen (W.mono fun _ k => k ▸ trivial), H.contents,
    fun i' l' c n' b h1 h2 h3 k => ?_, fun i' l' c n' b h1 h2 h3 k => ?_⟩
  · by_cases q : (i', l', c, n') = (i, l, ct, n)
    · cases q; obtain rfl : a = b := by simpa using k
      exact ⟨ct', T, update_self (Ora.mask (F.K i l) ct' n) (some a) v.2⟩
    · exact (H.masks.left i' l' c n' b h1 h2 h3 ((update_off q).symm.trans k)).imp fun _ j => ⟨j.1, (W.keep (by simp [j.2])).trans j.2⟩
  · by_cases q : (Ora.mask (F.K i' l') c n' : Ora Γ) = .mask (F.K i l) ct' n
    · obtain ⟨q1, rfl, rfl⟩ := Ora.mask.inj q
      obtain ⟨rfl, rfl⟩ := H.lone i' l' i l h1 h.le h2 h3 q1
      obtain rfl : a = b := by simpa using k
      exact ⟨ct, T, update_self ..⟩
    · refine (H.masks.right i' l' c n' b h1 h2 h3 ((update_off q).symm.trans k)).imp fun c₂ j => ⟨j.1, (update_off fun q => ?_).trans j.2⟩
      cases q; cases e.symm.trans j.2
/-- What the loop over the masks has found for the member `l`. -/
def MaskAt (F : Ctx Γ) (i : Party Γ.ρ) (ct ct' : Dig) (n : ℕ) (T : Sess.Table Γ) (l : Party Γ.ρ) (a a' : Response) : Prop :=
  if l ∈ F.U.1 then a = F.M (.mask (F.K (min i l) (max i l)) ct n) ∧ T (.mask (F.K (min i l) (max i l)) ct' n) = some a' else a = a'
theorem MaskAt.widen {i n T T' P l a a'} (h : MaskAt F i ct ct' n T l a a') (W : Widens (V := Ora.Ans) P T T') : MaskAt F i ct ct' n T' l a a' := by
  unfold MaskAt at h ⊢; split_ifs at h ⊢
  exacts [⟨h.1, (W.keep (by simp [h.2])).trans h.2⟩, h]
theorem mask_step (H : Good F N led u v) (T : Tw N.twin ct ct') {i l} (hi : i ∉ F.U.1) (ne : l ≠ i) (n : ℕ) :
    Coupled (fun r r' => Good F N led (u.1, r.2) (v.1, r'.2) ∧ Widens (V := Ora.Ans) (fun _ => True) v.2 r'.2 ∧ MaskAt F i ct ct' n r'.2 l r.1 r'.1)
      1 0 (lawWith (deskLaw F) (if l ∈ F.U.1 then desk (.look (.mask (F.K (min i l) (max i l)) ct n)) else desk (.pair i l ct n)) u.2)
      (ro Ora.law (.mask (F.K (min i l) (max i l)) ct' n) v.2) := by
  split_ifs with hl
  · refine Sess.coupled_of_supports fun r hr r' hr' => ?_
    rw [desk, lawWith_call, deskLaw, PMF.mem_support_pure_iff] at hr; subst hr
    obtain ⟨W, e⟩ := Sess.widens_ro _ hr'
    refine ⟨H.widen (W.mono fun z k => k ▸ ⟨trivial, fun i' l' c m h h1 h2 q => ?_⟩), W.mono fun _ _ => trivial, (if_pos hl).mpr ⟨rfl, e⟩⟩
    obtain ⟨a, b⟩ := H.apart h h1 h2 (Ora.mask.inj q).1
    rcases le_total i l with k | k
    · exact h2 (b ▸ (max_eq_right k).symm ▸ hl)
    · exact h1 (a ▸ (min_eq_right k).symm ▸ hl)
  have lt : min i l < max i l := min_lt_max.2 ne.symm
  have h1 : min i l ∉ F.U.1 := by rcases min_choice i l with k | k <;> rwa [k]
  have h2 : max i l ∉ F.U.1 := by rcases max_choice i l with k | k <;> rwa [k]
  rw [desk, lawWith_call, deskLaw, if_pos ⟨hi, hl, ne.symm⟩]
  rcases e : u.2.masks (min i l, max i l, ct, n) with _ | a
  · have e' : v.2 (.mask (F.K (min i l) (max i l)) ct' n) = none := by
      rcases k : v.2 (.mask (F.K (min i l) (max i l)) ct' n) with _ | a; · rfl
      obtain ⟨c, t, k⟩ := H.masks.right _ _ _ _ _ lt h1 h2 k
      cases H.tw_right t T; cases e.symm.trans k
    rw [ro_none _ e', Option.elim_none]
    refine Coupled.map ((Coupled.refl _).mono (fun a a' k => ?_) le_rfl le_rfl)
    subst k
    exact ⟨H.masked T lt h1 h2 e e' a, (widens_update e' a).mono fun _ _ => trivial, (if_neg hl).mpr rfl⟩
  · obtain ⟨c, t, k⟩ := H.masks.left _ _ _ _ _ lt h1 h2 e
    cases H.tw_left t T
    rw [ro_some _ k, Option.elim_some]
    exact Coupled.pure ⟨H, .refl _ _, (if_neg hl).mpr rfl⟩
theorem mask_loop (H : Good F N led u v) (T : Tw N.twin ct ct') {i} (hi : i ∉ F.U.1) (S : Finset (Party Γ.ρ)) (n : ℕ) :
    Coupled (fun r r' => Good F N led (u.1, r.2) (v.1, r'.2) ∧ ∀ l ∈ S.erase i, MaskAt F i ct ct' n r'.2 l (r.1 l) (r'.1 l)) 1 0
      (lawWith (deskLaw F) (forMembers (S.erase i) 0 fun l =>
        if l ∈ F.U.1 then desk (.look (.mask (F.K (min i l) (max i l)) ct n)) else desk (.pair i l ct n)) u.2)
      (lawWith (ro Ora.law) (forMembers (M := Prog (Ora Γ) Ora.Ans) (S.erase i) 0 fun l =>
        call (Ora.mask (F.K (min i l) (max i l)) ct' n)) v.2) := by
  refine (Sess.coupled_each _ _ (fun D L R => Good F N led (u.1, L) (v.1, R) ∧
    ∀ l x, D l = some x → l ∈ S.erase i → MaskAt F i ct ct' n R l x.1 x.2) (fun m D L R _ h => ?_) ⟨H, nofun⟩).mono
    (fun r r' h => ⟨h.1, fun l => h.2 l _ rfl⟩) le_rfl le_rfl
  by_cases hm : m ∈ S.erase i
  · rw [if_pos hm, if_pos hm, lawWith_call]
    refine (mask_step h.1 T hi (ne_of_mem_erase hm) n).mono (fun r r' k => ⟨k.1, fun l x e hl => ?_⟩) le_rfl le_rfl
    by_cases c : l = m
    · subst c; rw [update_self] at e; cases e; exact k.2.2
    · exact (h.2 l x (by rwa [update_of_ne c] at e) hl).widen k.2.1
  · rw [if_neg hm, if_neg hm]
    exact Coupled.pure ⟨h.1, fun l x e hl => h.2 l x (by rwa [update_of_ne fun c : l = m => hm (c ▸ hl)] at e) hl⟩
/-- The translator reads masks that the table holds. -/
theorem Good.remask (H : Good F N led u v) (S : Finset (Party Γ.ρ)) (key : Party Γ.ρ → B32) (n : ℕ) (a : Party Γ.ρ → Response)
    (has : ∀ l ∈ S, v.2 (.mask (key l) ct' n) = some (a l)) :
    ∀ r ∈ (lawWith (side F) (forMembers S 0 fun l => theirs (.mask (key l) ct' n)) v).support,
      r.2.1.2.stop ≠ none ∨ Good F N led u r.2 ∧ ∀ l ∈ S, r.1 l = a l := by
  intro r hr
  refine (Sess.each_inv _ (fun D w => w.1.2.stop ≠ none ∨ Good F N led u w ∧ w.2 = v.2 ∧ ∀ l x, D l = some x → l ∈ S → x = a l)
    (fun m D w _ h r hr => ?_) (.inr ⟨H, rfl, nofun⟩) r hr).imp_right fun h => ⟨h.1, fun l => h.2.2 l _ rfl⟩
  rcases h with h | h
  · exact .inl (lawWith_inv (Inv := fun w : RSt Γ => w.1.2.stop ≠ none) (stop_side F) _ h r hr)
  split_ifs at hr with hm
  · have e : w.2 (.mask (key m) ct' n) = some (a m) := h.2.1 ▸ has m hm
    rw [side_theirs_some F e, PMF.mem_support_pure_iff] at hr; subst hr
    refine (h.1.reread e).imp_right fun k => ⟨k, h.2.1, fun l x q hl => ?_⟩
    by_cases c : l = m
    · subst c; rw [update_self] at q; cases q; rfl
    · exact h.2.2 l x (by rwa [update_of_ne c] at q) hl
  · rw [mem_lawWith_pure.1 hr]
    exact .inr ⟨h.1, h.2.1, fun l x q hl => h.2.2 l x (by rwa [update_of_ne fun c : l = m => hm (c ▸ hl)] at q) hl⟩

end Glaze.Game.Quantum.Sessions.Pairing
