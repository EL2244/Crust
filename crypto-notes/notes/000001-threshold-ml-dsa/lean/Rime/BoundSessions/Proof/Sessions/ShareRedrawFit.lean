import Rime.BoundSessions.Proof.Sessions.ShareHideLaw
import Rime.Proof.OpenSessions.RenewLaw
open Common
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
def many (ρ : Row) : PMF (Fin ρ.K → Pair) := each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)
theorem nonces_split (c : ℝ≥0∞) : ∃ r d : ℝ≥0∞, ∀ G : (Fin ρ.K → Pair) → ℝ≥0∞,
    avg (nonces ρ) (fun o => o.elim c G) = r * avg (many ρ) G + d := by
  let μ := (unif Strings).map (gaussianSample (32 * ρ.V, 1) (ρ.V, 1))
  refine ⟨Sess.Renew.rate μ (·.isSome) ^ ρ.K, mean (each ρ.K fun _ => μ) fun y => if ∀ k, (y k).isSome then 0 else c, fun G => ?_⟩
  have e : avg (many ρ) G = mean (each ρ.K fun _ => Common.given μ (·.isSome)) fun y => G fun k => (y k).getD 0 :=
    Sess.Renew.mean_each_map _ _ G
  rw [e, ← Sess.Renew.mean_each_given, ← mean_add, Sess.Renew.mean_each_map, Sess.Renew.each_unif, nonces, avg_map']
  exact congrArg _ (funext fun X => by split <;> simp)
theorem nonces_late (c : ℝ≥0∞) (G : (Fin ρ.K → Pair) → ℝ≥0∞) :
    avg (nonces ρ) (fun o => o.elim c G) = avg (nonces ρ) fun o => o.elim c fun _ => avg (many ρ) G := by
  obtain ⟨r, d, e⟩ := nonces_split (ρ := ρ) c
  rw [e, e]; congr 2; exact (mean_const _ _).symm
theorem avg_pairs {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (p : PMF γ) (G : γ → α × β → ℝ≥0∞) :
    avg p (fun x => avg (unif (α × β)) (G x)) = avg (unif α) fun a => avg p fun x => avg (unif β) fun b => G x (a, b) :=
  (congrArg (mean p) (funext fun x => mean_unif_prod (G x))).trans (mean_comm ..)
abbrev Wider (ρ : Row) (W : World ρ.n) : Low ρ W ⊕ ℕ → Type := Two Low.Ans fun _ => Fin ρ.K → Pair
def lowIn (z : Low ρ W) : Prog _ (Wider ρ W) z.Ans := call (Sum.inl z)
def cell (n : ℕ) : Prog _ (Wider ρ W) (Fin ρ.K → Pair) := call (Sum.inr n)
def widerLaw (ρ : Row) (W : World ρ.n) : (z : Low ρ W ⊕ ℕ) → PMF (Wider ρ W z) | .inl z => Low.law false z | .inr _ => many ρ
def ahead : Sim ρ W (Wider ρ W) where
  h x K := reads lowIn false K.cells x
  f y := lowIn (.f y)
  close A _ n := do (← sample (nonces ρ)).elim (pure none) fun _ => do
    let cm ← lowIn (.tok n); let x ← cell n; let pad ← sample (unif (Wraps ρ)); pure (some ⟨n, x, 0, cm, highs A x + pad⟩)
  shown a := (fun sd => { a with sd := sd }) <$> sample (unif Seed)
  mask i S a lab v K := (inner i S a lab v K).via lowIn
def behind : Sim ρ W (Wider ρ W) := { ahead with
  close := fun _ _ n => blank lowIn n
  shown := fun a => do let sd ← sample (unif Seed); pure { a with sd := sd, x := ← cell a.n } }
section
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Host R σ} {h' : Host R' σ'}
theorem Le.reads {low : (z : Low ρ W) → Prog Q R z.Ans} {low' : (z : Low ρ W) → Prog Q' R' z.Ans} {I : σ → σ' → Prop} {t t'}
    (l : ∀ x, Le h h' (low (.s x)) t (low' (.s x)) t' fun a v a' v' => a' = a ∧ I v v') (i : I t t') (c x) :
    Le h h' (Share.reads low false c x) t (Share.reads low' false c x) t' fun a v a' v' => a' = a ∧ I v v' := by
  cases x with
  | commit gid j sd =>
    simp only [Share.reads]
    cases c ((gid, j), sd) with
    | some v => exact .pure ⟨rfl, i⟩
    | none => exact (l _).bind fun _ _ _ _ j => .pure j
  | _ => exact l _
theorem Le.inner {low : (z : Low ρ W) → Prog Q R z.Ans} {low' : (z : Low ρ W) → Prog Q' R' z.Ans} {I : σ → σ' → Prop} {t t'}
    (l : ∀ z u u', z.isMk → I u u' → Le h h' (low z) u (low' z) u' fun a v a' v' => a' = a ∧ I v v') (j : I t t') (i q a lab v K) :
    Le h h' ((Share.inner i q a lab v K).via low) t ((Share.inner i q a lab v K).via low') t'
      fun r u r' u' => r' = r ∧ r.2.cells = K.cells ∧ I u u' :=
  (Le.over l _ (inner_calls i q a lab v K) (inner_leaves i q a lab v K) t t' j).mono fun _ _ _ _ j => ⟨j.1, by rw [j.2.1], j.2.2⟩
theorem Le.refl {α : Type} (p : Prog Q R α) (t : σ) : Le h h p t p t fun a u a' u' => a' = a ∧ u' = u :=
  fun _ _ le => avg_le_avg _ fun _ _ => le _ _ _ _ ⟨rfl, rfl⟩
end
abbrev lowHost' (ρ : Row) (W : World ρ.n) := lazyHost (Low.law (ρ := ρ) (W := W) false)
abbrev wideHost (ρ : Row) (W : World ρ.n) := lazyHost (widerLaw ρ W)
variable {T : Tab (Low.Ans (ρ := ρ) (W := W))} {U : Tab (Wider ρ W)}
theorem law_low' (z : Low ρ W) : lawWith (lowHost' ρ W) (call z) T = peek (Low.law false z) (T z) T fun v => update T z (some v) := by
  rw [law_call]; exact lazyT_call ..
theorem law_lowIn (z : Low ρ W) : lawWith (wideHost ρ W) (lowIn z) U =
    peek (Low.law false z) (U (.inl z)) U fun v => update U (.inl z) (some v) := by
  rw [lowIn, law_call]; exact (lazyT_call ..).trans (by congr!)
theorem law_cell (n : ℕ) : lawWith (wideHost ρ W) (cell n) U = peek (many ρ) (U (.inr n)) U fun v => update U (.inr n) (some v) := by
  rw [cell, law_call]; exact (lazyT_call ..).trans (by congr!)
theorem update_both {P : Low ρ W → Prop} (e : ∀ z, P z → U (.inl z) = T z) (z : Low ρ W) (v : z.Ans) (y) (p : P y) :
    update U (.inl z) (some v) (.inl y) = update T z (some v) y := by
  by_cases c : y = z
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne (fun e => c (Sum.inl.inj e)), update_of_ne c, e y p]

def First : Tie ρ (Tab (Low.Ans (ρ := ρ) (W := W))) (Tab (Wider ρ W)) := fun _ n S T U => (∀ z, z.plain → U (.inl z) = T z) ∧
  (∀ j, n ≤ j → U (.inl (.tok j)) = none ∧ U (.inr j) = none) ∧ ∀ w ∈ S, w.a' = w.a
theorem First.read {c n S} (i : First c n S T U) (z : Low ρ W) (hz : z.plain) :
    Le (lowHost' ρ W) (wideHost ρ W) (call z) T (lowIn z) U fun a T' a' U' => a' = a ∧ First c n S T' U' :=
  Le.peek (law_low' z) (by rw [law_lowIn, i.1 z hz]) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v, fun j l => by
    rw [update_of_ne (by rintro ⟨⟩; cases hz), update_of_ne (by simp)]; exact i.2.1 j l, i.2.2⟩
theorem fits_first : Fits (lowHost' ρ W) (wideHost ρ W) late ahead First where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x K n S T U i := Le.reads (fun _ => i.read _ rfl) i _ x
  f y c n S T U i := i.read _ rfl
  mask i q a lab v K n S T U j := by
    have := Le.inner (low := call) (low' := lowIn) (I := First K.cells n S)
      (fun z _ _ hz i => i.read z (by cases z <;> simp_all [Low.isMk, Low.plain])) j i q a lab v K
    rwa [via_call] at this
  close A st c n S T U i hn _ := fun F F' le => by
    have left : avg (lawWith (lowHost' ρ W) (late.close A st n) T) F = avg (nonces ρ) fun o => o.elim (F (none, T)) fun x =>
        avg (unif (Dig × Wraps ρ)) fun v => F (some ⟨n, x, 0, v.1, highs A x + v.2⟩, T) :=
      (avg_bind' ..).trans (congrArg _ (funext fun
        | none => avg_pure ..
        | some x => (avg_bind' ..).trans (congrArg _ (funext fun v => avg_pure ..))))
    rw [left, nonces_late]
    refine le_of_le_of_eq (avg_le_avg _ fun o _ => ?_) (avg_bind' ..).symm
    cases o with
    | none => exact (le _ _ _ _ (.inl ⟨rfl, rfl, i.1, fun j l => i.2.1 j (by omega), i.2.2⟩)).trans (Eq.ge (avg_pure ..))
    | some y =>
      show _ ≤ avg (lawWith _ ((lowIn (.tok n)).bind _) U) F'
      rw [lawWith_bind, law_lowIn, (i.2.1 n le_rfl).1, avg_bind', peek, Option.elim, Option.elim, avg_map']
      rw [avg_pairs]
      refine avg_le_avg _ fun cm _ => ?_
      show _ ≤ avg (lawWith _ ((cell n).bind _) _) F'
      rw [lawWith_bind, law_cell]
      dsimp only
      rw [update_of_ne (a := Sum.inr n) (by simp), (i.2.1 n le_rfl).2, avg_bind', peek, Option.elim, avg_map']
      refine avg_le_avg _ fun x _ => le_of_le_of_eq (avg_le_avg _ fun pad _ => ?_) (avg_bind' ..).symm
      have off (y) (h1 : y ≠ .inl (.tok n)) (h2 : y ≠ .inr n) :
          update (update U (.inl (.tok n)) (some cm)) (.inr n) (some x) y = U y := by rw [update_of_ne h2, update_of_ne h1]
      refine (le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_, fun j l => ?_, ?_⟩)).trans (Eq.ge (avg_pure ..))
      · exact (off _ (by rintro ⟨⟩; cases hz) (by simp)).trans (i.1 z hz)
      · have := i.2.1 j (by omega)
        exact ⟨(off _ (by simp; omega) (by simp)).trans this.1, (off _ (by simp) (by simp; omega)).trans this.2⟩
      · rintro w (rfl | hw)
        · rfl
        · exact i.2.2 w hw
  shown w c n S T U i _ hw := by
    rw [i.2.2 w hw]
    exact (Le.sample _).map fun _ _ _ _ ⟨e, e1, e2⟩ => ⟨by rw [e], e1 ▸ e2 ▸ ⟨i.1, i.2.1, fun y hy => i.2.2 y hy.1⟩⟩
end Rime.BoundSessions.Share
