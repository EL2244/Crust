import Sponge.Tree
import Sponge.Path
/-! The completed distinguisher. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)
variable {fit : XQ → Prop}

theorem covered_nil (n : Nat) : Covered [] n := ⟨[], nofun, Nat.zero_le _⟩
theorem Covered.mono {l l' : List XQ} {n n' : Nat} (h : Covered l n) (hl : ∀ p ∈ l', p ∈ l) (hn : n ≤ n') : Covered l' n' :=
  have ⟨C, a, b⟩ := h; ⟨C, fun p hp => a p (hl p hp), Nat.le_trans b hn⟩
theorem paid_zero (π : St → St) (D : Dis) (l n) (h : Paid fit π D l n) (hc : ¬Covered l n) : (under (world π) D).Pr id = 0 := by
  unfold Dist.Pr
  induction D generalizing l n with
  | ret b => exact absurd h hc
  | ask q k ih =>
    rw [Orc.under_ask]
    cases q with
    | inl p => exact ih _ _ _ h.2 fun c => hc (c.mono (fun _ => List.mem_cons_of_mem _) (Nat.le_refl _))
    | inr p => exact ih _ _ _ h.2 fun c => hc (c.mono (fun _ => id) (Nat.sub_le ..))
  | coin d k ih => rw [Orc.under_coin, E_congr_supp fun b hb => ih b _ _ (h b hb) hc, E_zero]
theorem chain_real (π : St → St) (k : Dis) (g : Bool → Rat) : ∀ p s, (under (world π) (chain k s p)).E g = (under (world π) k).E g
  | [], _ => rfl
  | _ :: p, _ => by rw [chain, Orc.under_ask]; exact chain_real π k g p _
theorem finish_real (π : St → St) (b : Bool) (g : Bool → Rat) : ∀ C, (under (world π) (finish b C)).E g = g b
  | [] => Orc.under_ret ..
  | _ :: C => (chain_real ..).trans (finish_real π b g C)
theorem E_whole {β : Type} (d : Dist β) (f : Option β → Rat) : (whole d).E f = (1 - d.mass) * f none + d.E fun b => f (some b) := by
  show lsum (_ :: _) _ = _
  rw [lsum_cons, lsum_map]; rfl
theorem prime_real (π : St → St) (D : Dis) (l n) (h : Paid fit π D l n) :
    (under (world π) D).Pr id ≤ (under (world π) (prime fit D l n)).Pr id := by
  have z : ∀ D : Dis, 0 ≤ (under (world π) D).E fun x => ind (id x) := fun D => E_nonneg _ fun _ => ind_nonneg _
  unfold Dist.Pr
  induction D generalizing l n with
  | ret b =>
    have c : Covered l n := h
    rw [prime, close, dif_pos c, finish_real, Orc.under_ret]
  | ask q k ih =>
    cases q with
    | inl p =>
      rw [prime]; split
      · rw [Orc.under_ask, Orc.under_ask]; exact ih _ _ _ h.2
      · rename_i c
        rw [Orc.under_ask]
        exact Rat.le_trans (le_of_eq' (paid_zero π _ _ _ h.2 fun x => c ⟨h.1, x⟩)) (z _)
    | inr p =>
      rw [prime]; split
      · rw [Orc.under_ask, Orc.under_ask]; exact ih _ _ _ h.2
      · rename_i c
        rw [Orc.under_ask]
        exact Rat.le_trans (le_of_eq' (paid_zero π _ _ _ h.2 fun x => c ⟨h.1, x⟩)) (z _)
  | coin d k ih =>
    rw [prime, Orc.under_coin, Orc.under_coin, E_whole]
    have a := E_mono_supp (d := d) fun b hb => ih b l n (h b hb)
    have b := Rat.mul_nonneg (show 0 ≤ 1 - d.mass by have := d.mass_le_one; grind) (z (close false l n))
    exact Rat.le_trans a (by dsimp only; grind)
/-- Every output is false or b. -/
def Only (b : Bool) : Dis → Prop
  | .ret x => x = true → b = true
  | .ask _ k => ∀ a, Only b (k a)
  | .coin _ k => ∀ a, Only b (k a)
theorem Only.le {σ : Type} (st : Step σ (XQ ⊕ PQ) (Y ⊕ St)) {b : Bool} {D : Dis} (h : Only b D) (s : σ) :
    (D.run st s).E (fun r => ind r.1) ≤ ind b := by
  induction D generalizing s with
  | ret x => rw [run, E_pure]; revert h; cases x <;> cases b <;> simp [Only] <;> decide +kernel
  | ask q k ih => rw [run, E_bind]; exact E_le_const _ (ind_nonneg _) fun r _ => ih r.1 (h r.1) r.2
  | coin d k ih => rw [run, E_bind]; exact E_le_const _ (ind_nonneg _) fun r _ => ih r (h r) s
theorem only_chain {b : Bool} {k : Dis} (h : Only b k) : ∀ p s, Only b (chain k s p)
  | [], _ => h
  | _ :: p, _ => fun | .inr y => only_chain h p y | .inl _ => nofun
theorem only_finish (b : Bool) : ∀ C, Only b (finish b C)
  | [] => id
  | _ :: C => only_chain (only_finish b C) _ _
theorem only_close (b : Bool) (l n) : Only b (close b l n) := by
  unfold close; split
  · exact only_finish ..
  · exact nofun
theorem prime_le {σ : Type} (st : Step σ (XQ ⊕ PQ) (Y ⊕ St)) (D : Dis) (l n) (s : σ) :
    ((prime fit D l n).run st s).Pr (·.1) ≤ (D.run st s).Pr (·.1) := by
  have z : ∀ (D : Dis) l n s, ((close false l n).run st s).E (fun r => ind r.1) ≤ (D.run st s).E fun r => ind r.1 := fun D l n s =>
    Rat.le_trans ((only_close false l n).le st s) (E_nonneg _ fun _ => ind_nonneg _)
  unfold Dist.Pr
  induction D generalizing l n s with
  | ret b => exact Rat.le_trans ((only_close b l n).le st s) (le_of_eq' (E_pure ..).symm)
  | ask q k ih =>
    cases q <;> rw [prime] <;> split
    · rw [run, run, E_bind, E_bind]; exact E_mono _ fun r => ih r.1 _ _ r.2
    · exact z ..
    · rw [run, run, E_bind, E_bind]; exact E_mono _ fun r => ih r.1 _ _ r.2
    · exact z ..
  | coin d k ih =>
    rw [prime, run, run, E_bind, E_bind, E_whole]
    have a := E_mono d fun b => ih b l n s
    have b := Rat.mul_le_mul_of_nonneg_left ((only_close false l n).le st s) (show 0 ≤ 1 - d.mass by have := d.mass_le_one; grind)
    rw [show ind false = 0 from rfl, Rat.mul_zero] at b
    dsimp only
    grind
theorem total_chain {k : Dis} (h : Total k) : ∀ p s, Total (chain k s p)
  | [], _ => h
  | _ :: p, _ => fun | .inr y => total_chain h p y | .inl _ => trivial
theorem total_finish (b : Bool) : ∀ C, Total (finish b C)
  | [] => trivial
  | _ :: C => total_chain (total_finish b C) _ _
theorem total_close (b : Bool) (l n) : Total (close b l n) := by
  unfold close; split
  · exact total_finish ..
  · trivial
theorem prime_total (D : Dis) (l n) : Total (prime fit D l n) := by
  induction D generalizing l n with
  | ret b => exact total_close ..
  | ask q k ih =>
    cases q <;> rw [prime] <;> split
    · exact fun a => ih a _ _
    · exact total_close ..
    · exact fun a => ih a _ _
    · exact total_close ..
  | coin d k ih =>
    rw [prime]
    refine ⟨?_, fun | some b => ih b _ _ | none => total_close ..⟩
    rw [Dist.mass, E_whole]; show _ * 1 + d.mass = 1; grind
theorem budget_chain {k : Dis} {n : Nat} (h : k.Budget isPerm n) : ∀ p s, (chain k s p).Budget isPerm (p.length + n)
  | [], _ => h.mono (by simp)
  | _ :: p, _ => ⟨by simp only [isPerm, List.length_cons]; omega, fun
    | .inr y => (budget_chain h p y).mono (by simp only [isPerm, List.length_cons]; omega)
    | .inl _ => trivial⟩
theorem budget_finish (b : Bool) : ∀ C, (finish b C).Budget isPerm (C.map calls).sum
  | [] => trivial
  | (d, M, j) :: C => (budget_chain (budget_finish b C) _ _).mono (by rw [path_length]; exact Nat.le_refl _)
theorem budget_close (b : Bool) (l n) : (close b l n).Budget isPerm n := by
  unfold close; split
  · rename_i h; exact (budget_finish ..).mono h.choose_spec.2
  · trivial
theorem prime_budget (D : Dis) (l n) (h : Covered l n) : (prime fit D l n).Budget isPerm n := by
  induction D generalizing l n with
  | ret b => exact budget_close ..
  | ask q k ih =>
    cases q <;> rw [prime] <;> split
    · rename_i c; exact ⟨Nat.zero_le _, fun a => ih a _ _ c.2⟩
    · exact budget_close ..
    · rename_i c; exact ⟨c.1, fun a => ih a _ _ c.2⟩
    · exact budget_close ..
  | coin d k ih => rw [prime]; exact fun | some b, _ => ih b _ _ h | none, _ => budget_close ..
theorem reach_chain {N : Nat} {k : Dis} {l} (h : Reach fit N k l) : ∀ p s, Reach fit N (chain k s p) l
  | [], _ => h
  | _ :: p, _ => fun | .inr y => reach_chain h p y | .inl _ => trivial
theorem reach_finish (N : Nat) (b : Bool) (l) : ∀ C, Reach fit N (finish b C) l
  | [] => trivial
  | _ :: C => reach_chain (reach_finish N b l C) _ _
theorem reach_close (N : Nat) (b : Bool) (l u n) : Reach fit N (close b u n) l := by
  unfold close; split
  · exact reach_finish ..
  · trivial
theorem prime_reach {N : Nat} (D : Dis) (l n) (hn : n ≤ N) (h : Covered l n) : Reach fit N (prime fit D l n) l := by
  induction D generalizing l n with
  | ret b => exact reach_close ..
  | ask q k ih =>
    cases q <;> rw [prime] <;> split
    · rename_i c; exact ⟨c.1, c.2.mono (fun _ => id) hn, fun a => ih a _ _ hn c.2⟩
    · exact reach_close ..
    · rename_i c; exact fun a => ih a _ _ (Nat.le_trans (Nat.sub_le ..) hn) c.2
    · exact reach_close ..
  | coin d k ih => rw [prime]; exact fun | some b => ih b _ _ hn h | none => reach_close ..

theorem Chain.mono {x y : His} (h : ∀ e ∈ x, e ∈ y) : ∀ {p s}, Chain x s p → Chain y s p
  | [], _, _ => trivial
  | _ :: _, _, ⟨z, a, b⟩ => ⟨z, h _ a, b.mono h⟩
theorem Chain.front {x : His} {q : List Bytes} : ∀ {p s}, Chain x s (p ++ q) → Chain x s p
  | [], _, _ => trivial
  | _ :: _, _, ⟨z, a, b⟩ => ⟨z, a, b.front⟩
/-- y extends x by calls of the permutation. -/
def More (x y : His) : Prop := (∀ e ∈ x, e ∈ y) ∧ ∀ p a, (.inl p, a) ∈ y → (.inl p, a) ∈ x
theorem More.cons {x y : His} {p a} (h : More ((.inr p, a) :: x) y) : More x y :=
  ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun q b hb => (List.mem_cons.1 (h.2 q b hb)).resolve_left nofun⟩
theorem leaves_chain {P : His → Prop} {k : Dis} : ∀ p s x, (∀ y, More x y → Chain y s p → Leaves (fun y => P y ∨ Wrong y) k y) →
    Leaves (fun y => P y ∨ Wrong y) (chain k s p) x
  | [], _, x, h => h x ⟨fun _ => id, fun _ _ => id⟩ trivial
  | _ :: p, _, _, h => fun
    | .inr z => leaves_chain p z _ fun y m c => h y m.cons ⟨z, m.1 _ List.mem_cons_self, c⟩
    | .inl _ => .inr ⟨_, _, List.mem_cons_self⟩
theorem leaves_finish {P : His → Prop} (b : Bool) : ∀ C x,
    (∀ y, More x y → (∀ c ∈ C, Chain y zero (path (c.1, c.2.1, (64 * c.2.2 + 63) / rate c.1))) → P y) →
    Leaves (fun y => P y ∨ Wrong y) (finish b C) x
  | [], x, h => .inl (h x ⟨fun _ => id, fun _ _ => id⟩ nofun)
  | _ :: C, _, h => leaves_chain _ _ _ fun _ m c => leaves_finish b C _ fun z m' c' =>
    h z ⟨fun e he => m'.1 e (m.1 e he), fun p a ha => m.2 p a (m'.2 p a ha)⟩ (List.forall_mem_cons.2 ⟨c.mono m'.1, c'⟩)
theorem leaves_close (b : Bool) {l n} (h : Covered l n) (x : His) (hx : ∀ p a, (.inl p, a) ∈ x → p ∈ l ∧ fit p) :
    Leaves (fun y => Complete fit y ∨ Wrong y) (close b l n) x := by
  rw [close, dif_pos h]
  refine leaves_finish b _ x fun y m c d M j a ha => ?_
  obtain ⟨h1, h2⟩ := hx _ _ (m.2 _ _ ha)
  obtain ⟨j', h3, h4⟩ := h.choose_spec.1 _ h1
  have h3 : j ≤ j' := h3
  obtain ⟨q, e⟩ := path_prefix d M (i := (64 * j + 63) / rate d) (j := (64 * j' + 63) / rate d) (Nat.div_le_div_right (by omega))
  exact ⟨h2, Chain.front (e ▸ c _ h4)⟩
theorem prime_leaves (D : Dis) (l n) (h : Covered l n) (x : His) (hx : ∀ p a, (.inl p, a) ∈ x → p ∈ l ∧ fit p) :
    Leaves (fun y => Complete fit y ∨ Wrong y) (prime fit D l n) x := by
  induction D generalizing l n x with
  | ret b => exact leaves_close b h x hx
  | ask q k ih =>
    cases q <;> rw [prime] <;> split
    · rename_i c
      refine fun a => ih a _ _ c.2 _ fun p b hb => ?_
      rcases List.mem_cons.1 hb with e | e
      · cases e; exact ⟨List.mem_cons_self, c.1⟩
      · exact ⟨List.mem_cons_of_mem _ (hx p b e).1, (hx p b e).2⟩
    · exact leaves_close _ h x hx
    · rename_i c
      exact fun a => ih a _ _ c.2 _ fun p b hb => hx p b ((List.mem_cons.1 hb).resolve_left nofun)
    · exact leaves_close _ h x hx
  | coin d k ih => rw [prime]; exact fun | some b => ih b _ _ h x hx | none => leaves_close _ h x hx
end Threshold.Sponge
