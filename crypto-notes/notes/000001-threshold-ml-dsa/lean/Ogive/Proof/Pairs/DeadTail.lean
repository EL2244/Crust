import Ogive.Proof.Pairs.DeadRun
/-! # The places of one Flags, in both runs -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} {K : Host slots Γ}
variable (A : Mat) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ) {U U' : ℕ → Prop}
def _root_.Ogive.Pairs.Sym.Run.flat (r : Run) : Run := { r with node := r.node.map Node.origin, sym := openOnly r.sym, gone := fun _ => none }
theorem openOnly_update (sym : ℕ → Option (Hash ⊕ Node)) (n : ℕ) {b : Prop} [Decidable b] (ch : Hash) :
    openOnly (update sym n (if b then none else some (.inl ch))) = update (openOnly sym) n (if b then none else some (.inl ch)) := by
  funext e; by_cases h : e = n
  · subst h; simp only [openOnly, update_self]; split_ifs <;> rfl
  · simp only [openOnly, update_of_ne h]
theorem _root_.Ogive.Pairs.Sym.Run.flat_live (r : Run) (y m flag pad key z q) : r.flat.live p w y m flag pad key z q = (r.live p w y m flag pad key z q).flat := by
  dsimp only [Run.flat, Run.live]; rw [openOnly_update]; congr 1; split_ifs <;> rfl
theorem sim_alive (live : List Bool) (l : List Place) : ∀ m (r : Run), (∀ y ∈ l, U y.1 ∧ ∀ e, r.sym y.1 ≠ some (.inr e)) → Tame r.c U r.sym r.gone →
    Sim K (alive A rest pid S p x w live l m r) (alive A rest pid S p x w live l m r.flat) fun r₁ r₁' => r₁' = r₁.flat ∧ Tame r₁.c U r₁.sym r₁.gone := by
  induction l with
  | nil => exact fun m r _ h => .pure ⟨rfl, h⟩
  | cons y l ih =>
    intro m r a h
    have e : (r.flat.node = none) = (r.node = none) := propext Option.map_eq_none_iff
    rw [show alive A rest pid S p x w live (y :: l) m r = _ from alive_cons A rest pid S p x w live y l m r r.out,
      show alive A rest pid S p x w live (y :: l) m r.flat = _ from alive_cons A rest pid S p x w live y l m r.flat r.out, e]
    refine (Sim.check' _).same fun _ => (Sim.run _).same fun pad => (sim_via ..).same fun key => Sim.same ?_ fun z => Sim.same ?_ fun q => ?_
    · exact .ite (fun _ => sim_response ..) fun _ => .pure rfl
    · exact .ite (fun _ => sim_passed ..) fun _ => .map ((Sim.run _).mono fun _ _ e => by rw [e])
    have ne {n e} (c : (r.live p w y m (live.getD y.1 false) pad key z q).sym n = some (.inr e)) : n ≠ y.1 ∧ r.sym n = some (.inr e) := by
      dsimp only [Run.live] at c
      by_cases u : n = y.1
      · rw [u, update_self] at c; split_ifs at c; cases c
      · exact ⟨u, by rwa [update_of_ne u] at c⟩
    have := ih (m + 1) (r.live p w y m (live.getD y.1 false) pad key z q)
      (fun y' i => ⟨(a y' (List.mem_cons_of_mem _ i)).1, fun e c => (a y' (List.mem_cons_of_mem _ i)).2 e (ne c).2⟩) ⟨fun n c => ?_, fun n c => ?_, fun n e c => ?_⟩
    · rw [← Run.flat_live] at this; exact this
    · by_cases u : n = y.1
      · exact u ▸ (a y List.mem_cons_self).1
      · exact h.below n (by simpa only [Run.live, update_of_ne u] using c)
    · obtain ⟨e, c⟩ := h.gone n c
      have u : n ≠ y.1 := fun u => (a y List.mem_cons_self).2 e (u ▸ c)
      exact ⟨e, by simpa only [Run.live, update_of_ne u] using c⟩
    · simpa only [Run.live, update_of_ne (ne c).1] using h.dead n e (ne c).2
variable (k : K.Plain)
include k
theorem fill_law (live : List Bool) (l : List Place) (n : ℕ) (h : l.length ≤ n) (c : Chain) (node sym gone t ℓ T) (F : Gain slots Γ Run) :
    ex K (fillOf pid S p x w c.d n >>= fun fill => alive A rest pid S p x w live l 0 ⟨0, fill, c, node, sym, gone⟩) t ℓ T F =
    ex K (fillOf pid S p x w c.d n >>= fun fill => alive A rest pid S p x w live l 0 ⟨0, fill, c, node, sym, gone⟩) t ℓ T fun r t ℓ T =>
      mean (unif Bodies) fun u => F (r.mixed w l.length n u) t ℓ T := by
  obtain ⟨ℓ₁, e⟩ : ∃ ℓ₁, ∀ G, ex K (fillOf pid S p x w c.d n >>= fun fill => alive A rest pid S p x w live l 0 ⟨0, fill, c, node, sym, gone⟩) t ℓ T G =
      mean (unif Bodies) fun v => ex K (alive A rest pid S p x w live l 0 (Run.mixed ⟨0, 0, c, node, sym, gone⟩ w 0 n v)) t ℓ₁ T G := by
    unfold fillOf; split_ifs with u
    · have z (v) : mix (ahead w 0 n) (spare w 0) v 0 = 0 :=
        bodies_ext (fun e => if_neg fun c => c.1 u) (fun e => if_neg fun c => c.1 u) fun e => if_neg fun c => by have := c.2; omega
      exact ⟨ℓ, fun G => by simp only [pure_bind, Run.mixed, z, mean_const]⟩
    · refine ⟨_, fun G => by
        rw [ex_bind, ex_map, ex_once k]
        refine congrArg (mean (unif Bodies)) (funext fun v => ?_)
        rw [fill_eq, mix_congr (P' := ahead w 0 n) (Q' := spare w 0) (fun e => by simp only [ahead]; omega) fun e => by simp only [spare]; omega]
        rfl⟩
  rw [e, e, alive_law A rest pid S p x w live n l F 0 _ t ℓ₁ T (by omega), zero_add]
/-- What the two runs leave: the same reply and chain, and the names that a flat run keeps. -/
structure Ends (U : ℕ → Prop) (r r' : Run) : Prop where
  (out : r'.out = r.out) (c : r'.c = r.c) (node : r'.node = r.node.map Node.origin) (sym : r'.sym = openOnly r.sym) (gone : r'.gone = fun _ => none)
  (tame : Tame r.c U r.sym r.gone)
omit k in
theorem Past.ends {r r₁ : Run} {l : List Place} (h : Past r l r₁) (t : Tame r.c U r.sym r.gone) (i : ∀ n, U n → U' n) (a : ∀ y ∈ l, ¬ U y.1 ∧ U' y.1) :
    Ends U' r₁ { r.flat with out := r₁.out } := by
  have split (n) : (∃ y ∈ l, y.1 = n) ∨ r₁.sym n = r.sym n ∧ r₁.gone n = r.gone n :=
    (Classical.em _).imp_right fun c => h.other n fun y m e => c ⟨y, m, e⟩
  refine ⟨rfl, h.c.symm, h.node.symm, funext fun n => ?_, rfl, fun n c => ?_, fun n c => ?_, fun n e c => ?_⟩
  · rcases split n with ⟨y, m, rfl⟩ | c
    · obtain ⟨e, c⟩ := h.named y m
      have : r.sym y.1 = none := Option.not_isSome_iff_eq_none.1 fun u => (a y m).1 (t.below _ (.inl u))
      simp only [Run.flat, openOnly, c, this]; rfl
    · simp only [Run.flat, openOnly, c.1]
  · rcases split n with ⟨y, m, rfl⟩ | u
    · exact (a y m).2
    · exact i n (t.below n (by rwa [u.1, h.c] at c))
  · rcases split n with ⟨y, m, rfl⟩ | u
    · exact h.named y m
    · rw [u.1]; exact t.gone n (u.2 ▸ c)
  · rw [h.c]
    rcases split n with ⟨y, m, rfl⟩ | u
    · exact Option.not_isSome_iff_eq_none.1 fun u => (a y m).1 (t.below _ (.inr u))
    · exact t.dead n e (u.1 ▸ c)
theorem sim_tail (live : List Bool) (lives places : List Place) (h : lives.length ≤ places.length) (c : Chain) (node sym gone)
    (a : ∀ y ∈ lives, U y.1 ∧ ∀ e, sym y.1 ≠ some (.inr e)) (t : Tame c U sym gone) (i : ∀ n, U n → U' n) (a' : ∀ y ∈ places.drop lives.length, ¬ U y.1 ∧ U' y.1)
    (late : Fin 64 → Prop) [DecidablePred late] (hl : ∀ m, late m ↔ lives.length ≤ m.val ∧ m.val < places.length) :
    Sim K ((fillOf pid S p x w c.d places.length >>= fun fill => alive A rest pid S p x w live lives 0 ⟨0, fill, c, node, sym, gone⟩) >>=
        dead pid S p x w (places.drop lives.length) lives.length)
      ((fillOf pid S p x w c.d places.length >>= fun fill =>
        alive A rest pid S p x w live lives 0 ⟨0, fill, c, node.map Node.origin, openOnly sym, fun _ => none⟩) >>= fun r =>
          (sample (unif (Word × (Fin 64 → Key))) : Below slots Γ _) >>= fun u => pure { r with out :=
            (fun m => if late m then u.1 m else r.out.1 m, fun m => if late m then u.2 m else r.out.2.1 m, r.out.2.2) }) (Ends U') := by
  refine .of fun t₀ t₀' ℓ₀ ℓ₀' T F F' n₀ c₀ z e => ?_
  rw [ex_bind, ex_bind K (_ >>= _), fill_law A rest pid S p x w k live lives _ h, fill_law A rest pid S p x w k live lives _ h c (node.map _)]
  refine ((sim_fillOf pid S p x w c.d places.length).same fun fill => sim_alive A rest pid S p x w live lives 0 ⟨0, fill, c, node, sym, gone⟩ a t).le n₀ c₀
    (fun r t ℓ T u => le_antisymm (mean_le _ fun v _ => (z.ex K _ _ t ℓ T u).le) zero_le) fun r r' t t' ℓ ℓ' T ⟨er, tm⟩ n c => ?_
  subst er
  have len : lives.length + (places.drop lives.length).length = places.length := by rw [List.length_drop]; omega
  have := dead_law k pid S p x w z (fun b => F' { r.flat with out := b } t' ℓ' T) ℓ' T (places.drop lives.length) lives.length r t ℓ c
    fun r₁ t₁ ℓ₁ b n' c' => e _ _ _ _ _ _ _ (b.ends tm i a') (n'.symm.trans n) c'
  rw [len] at this
  refine this.trans_eq ?_
  simp only [ex_bind, ex_sample, ex_pure]
  have r₁ (u) := mean_late (P := late) (fun b => F' { r.flat with out := b } t' ℓ' T)
    (r.flat.mixed w lives.length places.length u).out
  have r₂ := mean_merge (P := late) (Q := fun _ => False) (M := ahead w lives.length places.length)
    (N := spare w r.used) (fun b => F' { r.flat with out := b } t' ℓ' T) r.out
  dsimp only [Run.mixed, Run.flat] at r₁ r₂ ⊢
  simp only [r₁]
  rw [r₂]
  exact congrArg _ (funext fun v => by
    rw [mix_congr (P := fun e => late e ∨ _) (P' := fun m => lives.length ≤ m.val ∧ m.val < places.length) (Q' := spare w r.used) (fun e => by simp only [ahead, hl]; tauto)
      fun e => by simp only [false_or]])
end Ogive.Pairs.Sym.Flat
