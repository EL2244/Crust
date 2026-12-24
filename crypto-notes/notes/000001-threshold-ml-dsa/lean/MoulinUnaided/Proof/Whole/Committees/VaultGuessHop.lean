import MoulinUnaided.Proof.Whole.Committees.VaultGuessBase
open _root_.Common Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Guess
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {β : Type}
variable {K : Kem} {f : Prf G T} {H : Bytes → Out} {sk : Host N → Bytes} {tab : Slot N → Bytes} {v : Vault N T}

theorem fails_mono {p : Over (Svc.Reply (N := N) (T := T)) β} {n m : ℕ} (h : Fails p n) (hm : n ≤ m) : Fails p m := by
  induction p generalizing n m with
  | ret b => trivial
  | coin c k ih => exact fun i => ih i (h i) hm
  | ask x k ih =>
    rcases x with a | y
    · exact fun r => ih r (h r) hm
    cases y
    case test => exact ⟨ih _ h.1 hm, h.2.1.trans_le hm, ih _ h.2.2 (Nat.sub_le_sub_right hm 1)⟩
    all_goals exact fun r => ih r (h r) hm
theorem fails_next {y : Svc N T} {k : y.Reply → Over (Svc.Reply (N := N) (T := T)) β} {n : ℕ}
    (h : Fails (.ask (.ora y) k) n) (r : y.Reply) : Fails (k r) n := by
  cases y
  case test => cases r; exacts [fails_mono h.2.2 (Nat.sub_le n 1), h.1]
  all_goals exact h r

def Reads (v : Vault N T) (y : Svc N T) : Prop := ∃ h e k, v.key h = .inr k ∧ (k, e) ∉ v.sent ∧
  (y = .eval h (.echo e) ∨ ∃ t, y = .test h e t)
def Sent (v : Vault N T) (y : Ora N T) : Prop := ∀ w, y = spot w → w ∈ v.sent
theorem only_opened (level a c x) : Only (Sent v) (opened f level tab a c x) := by
  unfold opened
  split_ifs <;> exact ⟨fun _ h => (by cases h), fun _ => trivial⟩
theorem only_value {h : ℕ} {x : Input G T} (hx : ∀ e k, x = .echo e → v.key h = .inr k → (k, e) ∈ v.sent) :
    Only (Sent (N := N) v) (v.value f h x) := by
  unfold Vault.value
  cases e : v.key h with
  | inl k => trivial
  | inr k => exact ⟨fun w hw => by cases hw; exact hx _ _ rfl e, fun _ => trivial⟩
theorem not_unsent {h e} (hk : ∀ k, v.key h = .inr k → (k, e) ∈ v.sent) (level : ℕ) : ¬ v.Unsent level h e :=
  fun ⟨_, k, h1, h2⟩ => h2 (hk k h1)
theorem calm {y : Svc N T} (hy : ¬ Reads v y) : vault f 2 tab y v = vault f 3 tab y v ∧ Only (Sent v) (vault f 3 tab y v) ∧
    ∀ r, Leaf (vault f 3 tab y v) r → ∀ w, w ∈ r.2.sent ↔ w ∈ v.sent := by
  have op (a c x) : opened f 2 tab a c x = opened f 3 tab a c x := by simp [opened]
  cases y with
  | pair s label ct =>
    simp only [vault]
    split
    · split_ifs
      all_goals first
        | exact ⟨rfl, trivial, fun r hr w => by rw [leaf_pure.1 hr]; rfl⟩
        | omega
    · exact ⟨rfl, trivial, fun r hr w => by rw [leaf_pure.1 hr]; rfl⟩
  | pairC j i own label ct =>
    simp only [vault, op]
    split
    · refine ⟨trivial, (only_opened ..).bind fun _ => trivial, fun r hr w => ?_⟩
      obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
      rw [leaf_pure.1 hr]; rfl
    · exact ⟨trivial, trivial, fun r hr w => by rw [leaf_pure.1 hr]; rfl⟩
  | bind h => exact ⟨rfl, trivial, fun r hr w => by rw [leaf_pure.1 hr]⟩
  | outside a ct y =>
    refine ⟨by simp only [vault, op], (only_opened ..).bind fun _ => trivial, fun r hr w => ?_⟩
    obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 hr]
  | eval h x =>
    have hx : ∀ e k, x = .echo e → v.key h = .inr k → (k, e) ∈ v.sent := fun e k e1 e2 =>
      not_not.1 fun e3 => hy ⟨h, e, k, e2, e3, .inl (e1 ▸ rfl)⟩
    refine ⟨rfl, (only_value hx).bind fun _ => trivial, fun r hr w => ?_⟩
    obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 hr]
    dsimp only
    split
    · next hk _ => exact List.mem_cons.trans ⟨fun o => o.elim (fun o => o ▸ hx _ _ rfl hk) id, .inr⟩
    · rfl
  | test h e t =>
    have hk : ∀ k, v.key h = .inr k → (k, e) ∈ v.sent := fun k e2 =>
      not_not.1 fun e3 => hy ⟨h, e, k, e2, e3, .inr ⟨t, rfl⟩⟩
    simp only [vault, if_neg (not_unsent hk _)]
    refine ⟨trivial, (only_value fun e' k e1 => by cases e1; exact hk k).bind fun _ => trivial, fun r hr w => ?_⟩
    obtain ⟨_, -, hr⟩ := leaf_bind.1 hr
    rw [leaf_pure.1 hr]
  | agree | lose => exact ⟨rfl, trivial, fun r hr w => by rw [leaf_pure.1 hr]; rfl⟩
  | read => exact ⟨rfl, trivial, fun r hr w => by rw [leaf_pure.1 hr]⟩

theorem mean_guess (t : Block) : mean (PMF.uniformOfFintype Block) (fun x => if x = t then 1 else 0) = 1 / 2 ^ 256 := by
  refine (mean_congr _ fun x _ => by congr).trans ((mean_point _ t).trans ?_)
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, one_div, Nat.cast_pow, Nat.cast_ofNat]
theorem serve_named (k : Known G T) (e : Heard G T) (g : Block → β) (F : Table N T) :
    (g <$> (Coin.call (Ora.named k (.echo e)) : Asking N T Block)).serve (random (Q' := Ask) (R' := Ask.Reply) K sk) F =
      (fun r => (g r.1, r.2)) <$> lazily (spot (k, e)) F := rfl
theorem join {γ : Type} (μ : PMF γ) {a b : γ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x ∈ μ.support, a x ≤ b x + c) :
    mean μ a ≤ mean μ b + c := (mean_mono _ h).trans_eq (by rw [mean_add, mean_const])
theorem guess (p : Over (Svc.Reply (N := N) (T := T)) Bool) {n : ℕ} (hp : Fails p n) {F : Table N T} {U : List (Spot G T)}
    (hU : U.Nodup) (hs : ∀ w ∈ U, w ∉ v.sent) (hF : ∀ w, (F (spot w)).isSome → w ∈ v.sent) :
    fill U (fun F' => worthAt K f H sk tab 2 p (v, F')) F ≤ worthAt K f H sk tab 3 p (v, F) + n / 2 ^ 256 := by
  induction p generalizing v F U n with
  | ret b =>
    exact le_add_right (fill_le fun F' => ((worthAt_ret K f H sk tab 2 b (v, F')).trans (worthAt_ret K f H sk tab 3 b (v, F)).symm).le)
  | coin c k ih => simp only [worthAt_coin]; rw [fill_mean]; exact join _ fun i _ => ih i (hp i) hU hs hF
  | ask x k ih =>
    rcases x with a | y
    · simp only [worthAt_base]; rw [fill_mean]; exact join _ fun i _ => ih i (hp i) hU hs hF
    simp only [worthAt_ora]
    by_cases hy : Reads v y
    · obtain ⟨h, e, a, hk, hn, hy⟩ := hy
      have h0 : F (spot (a, e)) = none := Option.not_isSome_iff_eq_none.1 fun o => hn (hF _ o)
      have un : v.Unsent 3 h e := ⟨le_rfl, a, hk, hn⟩
      have un2 : ¬ v.Unsent 2 h e := fun o => absurd o.1 (by omega)
      obtain rfl | ⟨t, rfl⟩ := hy
      · simp only [vault, Vault.value, hk, Sum.elim_inr, serve_named, lawM_map, mean_map]
        refine (fill_read H hU h0 fun r => worthAt K f H sk tab 2 (k r.1) ({ v with sent := (a, e) :: v.sent }, r.2)).trans_le ?_
        rw [mean_lazily, h0]
        refine join _ fun x _ => ih x (fails_next hp x) (hU.erase _) (fun w hw o => ?_) fun w hw => ?_
        · exact (List.mem_cons.1 o).elim (hU.mem_erase_iff.1 hw).1 (hs w (List.mem_of_mem_erase hw))
        · by_cases o : w = (a, e)
          · exact o ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hF w
              ((congrArg Option.isSome (Function.update_of_ne (fun o' => o (spot_inj o')) _ F)).symm.trans hw))
      · simp only [vault, if_pos un, if_neg un2, Vault.value, hk, Sum.elim_inr, serve_named, lawM_map, mean_map]
        refine (fill_read H hU h0 fun r => worthAt K f H sk tab 2 (k (decide (t = r.1))) (v, r.2)).trans_le ?_
        have step := ih false hp.2.2 (U := (a, e) :: U.erase (a, e)) (List.nodup_cons.2 ⟨hU.not_mem_erase, hU.erase _⟩)
          (fun w hw => (List.mem_cons.1 hw).elim (fun o => o ▸ hn) fun o => hs w (List.mem_of_mem_erase o)) hF
        refine (mean_mono _ (g' := fun x => (if x = t then 1 else 0) +
          fill (U.erase (a, e)) (fun F' => worthAt K f H sk tab 2 (k false) (v, F')) (put F (a, e) x)) fun x _ => ?_).trans ?_
        · by_cases o : x = t
          · rw [if_pos o]; exact le_add_right (fill_le fun _ => worthAt_le_one ..)
          · simp only [if_neg o, zero_add, decide_eq_false (Ne.symm o), le_refl]
        · rw [mean_add, mean_guess]
          refine (add_le_add_right step _).trans (le_of_eq ?_)
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hp.2.1
          rw [zero_add, Nat.add_sub_cancel, Nat.cast_add, ENNReal.add_div, Nat.cast_one, add_left_comm, add_comm (1 / _)]
          exact congrArg (· + _) (mean_pure ((false, v), F) fun r : (Bool × Vault N T) × Table N T =>
            worthAt K f H sk tab 3 (k r.1.1) (r.1.2, r.2)).symm
    · obtain ⟨e, ho, hl⟩ := calm (f := f) (tab := tab) hy
      have off : Only (fun y => ∀ w ∈ U, y ≠ spot w) (vault f 3 tab y v) := by
        generalize vault f 3 tab y v = q at ho
        induction q with
        | ret => trivial
        | coin c q ih => exact fun i => ih i (ho i)
        | ask z q ih => exact ⟨fun w hw o => hs w hw (ho.1 w o), fun r => ih r (ho.2 r)⟩
      rw [e, fill_serve K H sk off fun r => worthAt K f H sk tab 2 (k r.1.1) (r.1.2, r.2)]
      refine join _ fun r hr => ?_
      obtain ⟨h1, h2⟩ := grows_serve K H sk ho hr
      exact ih r.1.1 (fails_next hp _) hU (fun w hw o => hs w hw ((hl _ h1 w).1 o)) fun w hw =>
        (hl _ h1 w).2 ((h2 _ hw).elim (hF w) fun o => o w rfl)
end MoulinUnaided.Whole.Pairwise.OnHosts.Guess
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open scoped ENNReal
open MoulinUnaided.Whole.Pairwise.OnHosts.Guess in
theorem hopGuess : HopGuess := by
  intro G T N K f H D n hD
  have top {level} : mean (distM H (setup (N := N) K)) (fun y => let c := table K (y.1 · |>.1) y.2
      worthAt K (f (y.1 · |>.1)) H (y.1 · |>.2) (c · |>.1) level (D (y.1 · |>.1) (c · |>.1)) (Vault.empty, fun _ => none)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => worthAt_le_one ..)
  have fin : (n : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have cast : (n : ℝ) / 2 ^ 256 = ((n : ℝ≥0∞) / 2 ^ 256).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [lazy_eq, lazy_eq, cast, ← ENNReal.toReal_add fin top, add_comm]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, fin⟩) (join _ fun y _ => ?_)
  exact guess (U := []) (F := fun _ => none) _ (hD _ _) .nil (fun _ h => nomatch h) fun _ h => nomatch h
end MoulinUnaided.Whole.Pairwise.OnHosts
