import Graupel.Keygen.Quantum.Statement.Tools
import Common.Tools.Law
import Common.Tools.Same
import Quantum.Proof.BaseServe
/-! # Private oracles as coins of the adversary

Before a layer of calls the tree draws the private values that the routines of this layer read. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Absorb
open Classical Common Function _root_.Quantum
open scoped ENNReal
variable {I Q Z α β γ τ : Type} {R : Q → Type} {V : Z → Type} {S : Regs} {o : Q → Bool}

/-! ## Values under a host and a table -/
section
variable (g : (x : Q) → τ → PMF (R x × τ)) (ν : (z : Z) → PMF (V z))
def ev (p : Prog (Q ⊕ Z) (Two R V) β) (T : Tab V) (e : τ) (F : β → Tab V → τ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (Common.under g (keeps ν)) p (T, e)) fun r => F r.1 r.2.1 r.2.2
variable {g ν} {T : Tab V} {e : τ}
theorem ev_ret (a : β) (F) : ev g ν (.ret a) T e F = F a T e := mean_lawWith_pure ..
theorem ev_bind (p : Prog (Q ⊕ Z) (Two R V) β) (f : β → Prog (Q ⊕ Z) (Two R V) γ) (F) :
    ev g ν (p >>= f) T e F = ev g ν p T e fun a T e => ev g ν (f a) T e F := mean_lawWith_seq ..
theorem ev_draw (p : PMF β) (k : β → Prog (Q ⊕ Z) (Two R V) γ) (F) :
    ev g ν (.draw p k) T e F = mean p fun a => ev g ν (k a) T e F := mean_bind ..
theorem ev_up (x : Q) (k : R x → Prog (Q ⊕ Z) (Two R V) β) (F) :
    ev g ν (.ask (.inl x) k) T e F = mean (g x e) fun r => ev g ν (k r.1) T r.2 F := by
  refine (ev_bind (call (Sum.inl x)) k F).trans ?_
  simp only [ev, lawWith_call, Common.under, keeps, mean_map, mean_lawWith_map]
theorem ev_some {z : Z} {v : V z} (h : T z = some v) (k : V z → Prog (Q ⊕ Z) (Two R V) β) (F) :
    ev g ν (.ask (.inr z) k) T e F = ev g ν (k v) T e F := by
  refine (ev_bind (call (Sum.inr z)) k F).trans ?_
  simp only [ev, lawWith_call, Common.under, keeps, h, mean_map, mean_lawWith_pure]
theorem ev_none {z : Z} (h : T z = none) (k : V z → Prog (Q ⊕ Z) (Two R V) β) (F) :
    ev g ν (.ask (.inr z) k) T e F = mean (ν z) fun v => ev g ν (k v) (update T z (some v)) e F := by
  refine (ev_bind (call (Sum.inr z)) k F).trans ?_
  simp only [ev, lawWith_call, Common.under, keeps, h, mean_map, mean_lawWith_map, mean_lawWith_sample]
/-- A value does not change if an empty cell is drawn now. -/
def Early (ν : (z : Z) → PMF (V z)) (f : Tab V → ℝ≥0∞) : Prop :=
  ∀ T z, T z = none → f T = mean (ν z) fun v => f (update T z (some v))
theorem ev_early (p : Prog (Q ⊕ Z) (Two R V) β) (φ : β → τ → ℝ≥0∞) (e : τ) : Early ν fun T => ev g ν p T e fun a _ e => φ a e := by
  induction p generalizing e with
  | ret a => intro T z _; simp only [ev_ret, mean_const]
  | draw l k ih => intro T z h; simp only [ev_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b e T z h
  | ask x k ih =>
    intro T z h
    rcases x with x | y
    · simp only [ev_up]; rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 r.2 T z h
    · by_cases hy : y = z
      · subst hy
        beta_reduce
        rw [ev_none h]
        exact mean_congr _ fun v _ => by rw [ev_some (v := v) (update_self ..)]
      · beta_reduce
        rcases hT : T y with _ | w
        · rw [ev_none hT, mean_congr _ fun v _ => ev_none (T := update T z (some v)) (by simp [hy, hT]) _ _, mean_comm]
          refine mean_congr _ fun w _ => (ih w e _ z (by simp [Ne.symm hy, h])).trans (mean_congr _ fun v _ => ?_)
          rw [update_comm hy]
        · rw [ev_some hT, mean_congr _ fun v _ => ev_some (T := update T z (some v)) (v := w) (by simp [hy, hT]) _ _]
          exact ih w e T z h
end

/-! ## The tree -/
variable (ν : (z : Z) → PMF (V z))
/-- Follows the private calls of a routine, and draws the values that the table lacks. -/
def follow : Prog (Q ⊕ Z) (Two R V) β → Tab V → (Tab V → Tree S Q R α) → Tree S Q R α
  | .ask (.inr z) f, T, k => match T z with
    | some v => follow (f v) T k
    | none => .draw (ν z) fun v => follow (f v) (update T z (some v)) k
  | _, T, k => k T
def fill : List (Prog (Q ⊕ Z) (Two R V) β) → Tab V → (Tab V → Tree S Q R α) → Tree S Q R α
  | [], T, k => k T
  | f :: l, T, k => follow ν f T fun T' => fill l T' k
def total (T : Tab V) (z : Z) : V z := (T z).getD (ν z).support_nonempty.some
def absorb : Tree S (Q ⊕ Z) (Two R V) α → Tab V → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, T => .draw p fun b => absorb (k b) T
  | .ask (.inl x) k, T => .ask x fun r => absorb (k r) T
  | .ask (.inr z) k, T => match T z with
    | some v => absorb (k v) T
    | none => .draw (ν z) fun v => absorb (k v) (update T z (some v))
  | .act m op k, T => .act m op fun i => absorb (k i) T
  | .layer l f k, T => fill ν (Finset.univ.toList.map f) T fun T' => .layer l (fun x => fixSide (total ν T') (f x)) (absorb k T')
variable {ν}

def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem grows_update {T : Tab V} {z} (h : T z = none) (v) : Grows T (update T z (some v)) := fun y w e => by
  rwa [update_of_ne fun e' => by subst e'; rw [h] at e; cases e]
/-- The table holds each private point that the program reads on it. -/
def Covered (T : Tab V) : Prog (Q ⊕ Z) (Two R V) β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Covered T (k b)
  | .ask (.inl _) k => ∀ r, Covered T (k r)
  | .ask (.inr z) k => ∃ v, T z = some v ∧ Covered T (k v)
theorem Covered.grow {T T' : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Covered T p) (u : Grows T T') : Covered T' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z; exacts [fun r => ih r (h r), let ⟨v, a, b⟩ := h; ⟨v, u z v a, ih v b⟩]
theorem Covered.bind {T : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} {f : β → Prog (Q ⊕ Z) (Two R V) γ} (h : Covered T p)
    (hf : ∀ b, Covered T (f b)) : Covered T (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z; exacts [fun r => ih r (h r), let ⟨v, a, b⟩ := h; ⟨v, a, ih v b⟩]
theorem covered_each {T : Tab V} {n} {F : Fin n → Prog (Q ⊕ Z) (Two R V) β} (h : ∀ i, Covered T (F i)) : Covered T (each n F) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem fixSide_bind (t : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) β) (f : β → Prog (Q ⊕ Z) (Two R V) γ) :
    fixSide t (p >>= f) = fixSide t p >>= fun b => fixSide t (f b) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem fixSide_each (t : (z : Z) → V z) {n} (F : Fin n → Prog (Q ⊕ Z) (Two R V) β) :
    fixSide t (each n F) = each n fun i => fixSide t (F i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixSide_bind, ih]; rfl
variable {g : (x : Q) → τ → PMF (R x × τ)}
theorem ev_covered {T : Tab V} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Covered T p) (e : τ) (F) :
    ev g ν p T e F = mean (lawWith g (fixSide (total ν T) p) e) fun r => F r.1 T r.2 := by
  induction p generalizing e with
  | ret a => rw [ev_ret]; exact (mean_pure (a, e) fun r => F r.1 T r.2).symm
  | draw l k ih => exact (ev_draw ..).trans ((mean_congr _ fun b _ => ih b (h b) e).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | z
    · exact (ev_up x k F).trans ((mean_congr _ fun r _ => ih r.1 (h _) r.2).trans (mean_bind ..).symm)
    · obtain ⟨v, hv, c⟩ := h
      refine (ev_some hv k F).trans ((ih v c e).trans ?_)
      rw [fixSide, total, hv]; rfl
theorem plain_fixSide (t : (z : Z) → V z) {p : Prog (Q ⊕ Z) (Two R V) β} {j} (h : Leans o p j) : Law.Plain o (fixSide t p) 1 := by
  induction p generalizing j with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, one_pos, fun r => let ⟨b, e⟩ := h.2 r; (congrArg (fun p => Law.Plain o (fixSide t p) 0) e).mpr trivial⟩
    · exact ih _ (h.2 _)
variable {ψ : S.Basis → ℂ} {e : τ} {φ : α × τ → ℝ≥0∞} {val : Tab V → ℝ≥0∞}
theorem mean_follow (early : Early ν val) {p : Prog (Q ⊕ Z) (Two R V) β} {j} (h : Leans o p j) (T : Tab V) (k : Tab V → Tree S Q R α)
    (hk : ∀ T', Grows T T' → Covered T' p → val T' = mean (lawWith g ((k T').shadow ψ) e) φ) :
    val T = mean (lawWith g ((follow ν p T k).shadow ψ) e) φ := by
  induction p generalizing T j with
  | ret a => exact hk T (fun _ _ => id) trivial
  | draw => exact h.elim
  | ask x f ih =>
    rcases x with x | z
    · exact hk T (fun _ _ => id) fun r => by obtain ⟨b, e⟩ := h.2 r; rw [e]; trivial
    · rw [follow]; split
      · next v e' => exact ih v (h.2 v) T fun T' u c => hk T' u ⟨v, u z v e', c⟩
      · next e' =>
        exact (early T z e').trans ((mean_congr _ fun v _ => ih v (h.2 v) _ fun T' u c =>
          hk T' (fun y w a => u y w (grows_update e' v y w a)) ⟨v, u z v (update_self ..), c⟩).trans (mean_bind ..).symm)
theorem mean_fill (early : Early ν val) {j} (l : List (Prog (Q ⊕ Z) (Two R V) β)) (h : ∀ p ∈ l, Leans o p j) (T : Tab V)
    (k : Tab V → Tree S Q R α) (hk : ∀ T', Grows T T' → (∀ p ∈ l, Covered T' p) → val T' = mean (lawWith g ((k T').shadow ψ) e) φ) :
    val T = mean (lawWith g ((fill ν l T k).shadow ψ) e) φ := by
  induction l generalizing T with
  | nil => exact hk T (fun _ _ => id) nofun
  | cons p l ih =>
    refine mean_follow early (h p (.head _)) T _ fun T' u c => ih (fun p m => h p (.tail _ m)) T' fun T'' u' c' =>
      hk T'' (fun y w a => u' y w (u y w a)) fun p' m => ?_
    rcases List.mem_cons.1 m with rfl | m
    exacts [c.grow u', c' p' m]
theorem ev_absorb {c j} {t : Tree S (Q ⊕ Z) (Two R V) α} {q d h} (ht : t.Caps c (Leans o · j) q d h) (ψ) (T : Tab V) (e : τ) :
    ev g ν (t.shadow ψ) T e (fun a _ e => φ (a, e)) = mean (lawWith g ((absorb ν t T).shadow ψ) e) φ := by
  induction t generalizing ψ T e q d h with
  | ret a => exact (ev_ret ..).trans (mean_pure ..).symm
  | draw l k ih => exact (ev_draw ..).trans ((mean_congr _ fun b m => ih b (ht b m) ψ T e).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | z
    · exact (ev_up x _ _).trans ((mean_congr _ fun r _ => ih r.1 (ht.2 _) ψ T r.2).trans (mean_bind ..).symm)
    · rw [absorb]; split
      · next v e' => exact (ev_some e' _ _).trans (ih v (ht.2 _) ψ T e)
      · next e' => exact (ev_none e' _ _).trans ((mean_congr _ fun v _ => ih v (ht.2 _) ψ _ e).trans (mean_bind ..).symm)
  | act m op k ih => exact (ev_draw ..).trans ((mean_congr _ fun b _ => ih b (ht.2 b) _ T e).trans (mean_bind ..).symm)
  | layer l f k ih =>
    refine mean_fill (o := o) (j := j) (ev_early _ (fun a e => φ (a, e)) e) _ (fun p m => ?_) T _ fun T' _ hT => ?_
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
      exact ht.1 x
    have cov : Covered T' (every f) := Covered.bind (f := fun v => pure _)
      (covered_each fun i => hT _ (List.mem_map.2 ⟨_, by simp, rfl⟩)) fun _ => trivial
    have fx : fixSide (total ν T') (every f) = every fun x => fixSide (total ν T') (f x) :=
      (fixSide_bind ..).trans (by rw [fixSide_each]; rfl)
    simp only [Tree.shadow]
    rw [ev_bind, ev_covered cov, fx, mean_lawWith_seq]
    exact mean_congr _ fun r _ => ih ht.2.2.2 _ T' r.2
theorem caps_follow {c ok q d h} {k : Tab V → Tree S Q R α} (hk : ∀ T, (k T).Caps c ok q d h) (p : Prog (Q ⊕ Z) (Two R V) β) (T) :
    (follow ν p T k).Caps c ok q d h := by
  induction p generalizing T with
  | ret a => exact hk T
  | draw => exact hk T
  | ask x f ih =>
    rcases x with x | z
    · exact hk T
    · rw [follow]; split; exacts [ih _ T, fun v _ => ih v _]
theorem caps_fill {c ok q d h} {k : Tab V → Tree S Q R α} (hk : ∀ T, (k T).Caps c ok q d h) (l : List (Prog (Q ⊕ Z) (Two R V) β)) (T) :
    (fill ν l T k).Caps c ok q d h := by
  induction l generalizing T with
  | nil => exact hk T
  | cons p l ih => exact caps_follow ih p T
theorem caps_absorb {c : Q ⊕ Z → Bool} (hc : ∀ x, c (.inl x) = o x) {j} {t : Tree S (Q ⊕ Z) (Two R V) α} {q d h}
    (ht : t.Caps c (Leans o · j) q d h) (T : Tab V) : (absorb ν t T).Caps o (Law.Plain o · 1) q d h := by
  induction t generalizing T q d h with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (ht b m) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨hc x ▸ ht.1, fun r => hc x ▸ ih r (ht.2 r) T⟩
    · have low (v T) := (ih v (ht.2 v) T).mono (fun _ => id) le_rfl le_rfl (Nat.sub_le ..)
      rw [absorb]; split
      exacts [low _ T, fun v _ => low v _]
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) T⟩
  | layer l f k ih =>
    rw [absorb]
    refine caps_fill (fun T' => ?_) _ T
    exact ⟨fun x => plain_fixSide _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 T'⟩
/-- A quantum program whose routines lean acts, beside its private oracles, as one with none. -/
theorem acts (ν : (z : Z) → PMF (V z)) {c : Q ⊕ Z → Bool} (hc : ∀ x, c (.inl x) = o x) {j q d h}
    {ℬ : Attacker I (Q ⊕ Z) (Two R V) α} (u : ℬ.Meets c (Leans o · j) q d h) : Acts o q d h fun i => aside ν (ℬ.shadow i) :=
  ⟨⟨ℬ.S, ℬ.start, fun i => absorb ν (ℬ.tree i) fun _ => none⟩, ⟨u.1, fun i => caps_absorb hc (u.2 i) _⟩, fun i _ g s => ext_mean fun φ => by
    beta_reduce
    rw [aside, mean_lawWith_map, mean_lawWith_serve]
    exact ev_absorb (u.2 i) ℬ.start _ s⟩
end Graupel.Keygen.Quantum.Absorb
