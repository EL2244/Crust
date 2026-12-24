import Gyre.Async.Proof.Keys.Map
import Gyre.Async.Quantum.Proof.Rule.CoreTrade
open Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical
open Gyre.Async.Base.CoverRun (stage_ret stage_ask)
open Common (mean ind mean_congr mean_mono mean_const mean_comm mean_unif_prod mean_unif_equiv)
open scoped ENNReal

section Runs
variable {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ)
theorem ends (p : Coin.Prog Q R α) : ∀ s, Base.Plain p → ∃ n, ∀ m, n ≤ m → ∃ f, (stage h p s m).prog = .ret f := by
  induction p with
  | ret a => exact fun s _ => ⟨0, fun m _ => ⟨a, by rw [stage_ret]⟩⟩
  | coin => exact fun _ hp => hp.elim
  | ask x k ih =>
    intro s hp
    obtain ⟨n, hn⟩ := ih (h x s).1 (h x s).2 (hp _)
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [stage_ask]
    exact hn m (by omega)
theorem worth_at (g : α → σ → ℝ≥0∞) (p : Coin.Prog Q R α) : ∀ s n f, Base.Plain p → (stage h p s n).prog = .ret f →
    worth h g p s = g f (stage h p s n).st := by
  induction p with
  | ret a =>
    intro s n f _ e
    rw [stage_ret] at e ⊢
    cases e
    rfl
  | coin => exact fun _ _ _ hp => hp.elim
  | ask x k ih =>
    intro s n f hp e
    cases n with
    | zero => cases e
    | succ n =>
      rw [stage_ask] at e ⊢
      exact ih _ _ n f (hp _) e
end Runs

variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Coupling.Env L} {α σ : Type}
variable {t : Call₂ (V L) → Prop} {ψ : Place (V L) → V L}
theorem mask_ask (x : Call₂ (V L)) (k : x.Reply → Coin.Prog (Call₂ (V L)) Call₂.Reply α) : mask t ψ (.ask x k) =
    if t x then mask t ψ (k (fake ψ x)) else .ask x fun r => mask t ψ (k r) := rfl
theorem worth_mask (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (g : α → σ → ℝ≥0∞) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply α) :
    ∀ s, worth (fun x s => if t x then (fake ψ x, s) else h x s) g a s = worth h g (mask t ψ a) s := by
  induction a with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun s => mean_congr _ fun i _ => ih i s
  | ask x k ih =>
    intro s
    rw [mask_ask, worth]
    split_ifs
    · exact ih _ _
    · exact ih _ _
theorem plain_mask {a : Coin.Prog (Call₂ (V L)) Call₂.Reply α} (hp : Base.Plain a) : Base.Plain (mask t ψ a) := by
  induction a with
  | ret a => trivial
  | coin => exact hp.elim
  | ask x k ih =>
    rw [mask_ask]
    split_ifs
    · exact ih _ (hp _)
    · exact fun r => ih r (hp r)
theorem clean_mask (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply α) :
    ∀ s n, Base.Plain a → ∀ x ∈ (stage h (mask t ψ a) s n).head, ¬ t x := by
  induction a with
  | ret a =>
    intro s n _ x hx
    rw [mask, stage_ret] at hx
    cases hx
  | coin => exact fun _ _ hp => hp.elim
  | ask y k ih =>
    intro s n hp x hx
    rw [mask_ask] at hx
    split_ifs at hx with hy
    · exact ih _ s n (hp _) x hx
    · cases n with
      | zero =>
        cases hx
        exact hy
      | succ n =>
        rw [stage_ask] at hx
        exact ih _ _ n (hp _) x hx

variable [Fintype L]
theorem fibre {a : Foe L} {σ' : Type} {G} {s' : σ'} {X Y} (hE : E.Fit) (hp : Base.Plain a)
    (hS : ∀ t, Enough E I (mask t ψ a)) (hG : Side E G s' X Y) :
    avg (fun ω : Ω I => worth (realH E ω) (fun f σ => ind (X ω f σ ∧ (E.c ω).NoLuck σ))
      (mask (Hid E ω) ψ a) .init) ≤ avg fun ω => worth (G ω) (fun f g => ind (Y ω f g)) (mask (Hid E ω) ψ a) s' := by
  choose N hN using fun ω : Ω I => ends (realH E ω) (mask (Hid E ω) ψ a) .init (plain_mask hp)
  let n := Finset.univ.sup N
  choose Φ hi hΦ using fun t => exists_map hE (plain_mask (t := t) (ψ := ψ) hp) (hS t) n
  let A (ω : Ω I) : Prop := ∃ f, (realAt E ω (mask (Hid E ω) ψ a) n).prog = .ret f ∧
    X ω f (realAt E ω (mask (Hid E ω) ψ a) n).st ∧ (E.c ω).NoLuck (realAt E ω (mask (Hid E ω) ψ a) n).st
  let B (ω : Ω I) : Prop := ∃ f, (stage (G ω) (mask (Hid E ω) ψ a) s' n).prog = .ret f ∧
    Y ω f (stage (G ω) (mask (Hid E ω) ψ a) s' n).st
  have fine ω (h : A ω) : Fine E ω (mask (Hid E ω) ψ a) n :=
    ⟨h.choose_spec.2.2, fun j _ => clean_mask _ a _ j hp⟩
  have kept ω (h : A ω) : Hid E (Φ (Hid E ω) ω) = Hid E ω :=
    (hΦ _ ω (fine ω h)).elim fun _ hL => hid_env (linked_keys hL) hL.kept.2
  refine le_trans (mean_mono _ fun ω _ => ?_) ((mass_le (X := A) (Y := B) (fun ω => Φ (Hid E ω) ω)
    (fun ω h ω₂ h₂ e => ?_) fun ω h => ?_).trans (mean_mono _ fun ω _ => ?_))
  · obtain ⟨f, e⟩ := hN ω n (Finset.le_sup (Finset.mem_univ ω))
    rw [worth_at _ _ _ _ n f (plain_mask hp) e]
    exact ind_mono fun h => ⟨f, e, h⟩
  · have e' : Hid E ω = Hid E ω₂ := by rw [← kept ω h, ← kept ω₂ h₂]; exact congrArg _ e
    refine hi (Hid E ω) (fine ω h) ?_ ?_
    · rw [e']; exact fine ω₂ h₂
    · exact e.trans (by rw [e'])
  · obtain ⟨Δ, hL⟩ := hΦ _ ω (fine ω h)
    have k := hG.carry _ n ω _ Δ _ (plain_mask hp) (fine ω h) hL h.choose_spec.1 h.choose_spec.2.1
    unfold B
    rw [kept ω h]
    exact k
  · by_cases h : B ω
    · obtain ⟨f, e, hY⟩ := h
      rw [worth_at _ _ _ _ n f (plain_mask hp) e]
      exact ind_mono fun _ => hY
    · simp only [ind, h, if_false, zero_le]

theorem avgW_eq (f : Wide I → ℝ≥0∞) : avgW f = mean (Common.unif (I.S → V L)) fun ψ => avg fun ω => f (ω, ψ) :=
  (mean_unif_prod (α := Ω I) f).trans (mean_comm ..)
theorem core : Core L := fun E I a σ' G s' X Y hE hp hS hG => by
  have e1 (z : Wide I) : worth (G z.1) (fun f g => ind (Y z.1 f g)) (mask (Hid E z.1) (third z.2) a) s' =
      worth (G (swap E z).1) (fun f g => ind (Y (swap E z).1 f g)) a s' := by
    rw [← worth_mask]
    simp only [hG.still]
    exact congrArg (fun h => worth h _ a s') (funext fun x => funext fun g => (hG.trade z x g).symm)
  calc avgW (fun z : Wide I => worth (maskH E z) (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a .init)
      = avgW fun z : Wide I => worth (realH E z.1) (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ))
          (mask (Hid E z.1) (third z.2) a) .init := mean_congr _ fun z _ => worth_mask _ _ a _
    _ ≤ avgW fun z : Wide I => worth (G z.1) (fun f g => ind (Y z.1 f g)) (mask (Hid E z.1) (third z.2) a) s' := by
        rw [avgW_eq, avgW_eq]
        dsimp only
        exact mean_mono _ fun ψ _ => fibre (ψ := third ψ) hE hp (fun t => hS t _) hG
    _ = avgW fun z : Wide I => worth (G z.1) (fun f g => ind (Y z.1 f g)) a s' :=
        (mean_congr _ fun z _ => e1 z).trans (mean_unif_equiv ⟨swap E, swap E, swap_swap, swap_swap⟩
          fun z : Wide I => worth (G z.1) (fun f g => ind (Y z.1 f g)) a s')
    _ = _ := by
        rw [avgW_eq]
        dsimp only
        exact mean_const _ _
end Gyre.Async.Rule
