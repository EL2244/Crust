import Glaze.Game.Quantum.Proof.Pool.TiedLazy
/-! # The draws of world six come from tables -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (peek mem_peek)
section Kept
variable {X : Type} {W : X → Type} (g : (x : Q) → R x) (μ : (x : X) → PMF (W x))
/-- Fixed oracles, and private ones drawn as they are read. -/
abbrev kept : Host (Q ⊕ X) (Two R W) (Tab W × Unit) := under (Env.fixed g).answer (keeps μ)
theorem kept_left (x : Q) (s) : lawWith (kept g μ) (call (R := Two R W) (.inl x)) s = .pure (g x, s) := by
  simp only [lawWith_call, kept, under, keeps, lawWith_map, Env.fixed, PMF.pure_map]
theorem kept_right [d : DecidableEq X] (x : X) (s) :
    lawWith (kept g μ) (call (R := Two R W) (.inr x)) s = (peek (s.1 x) (μ x)).map fun v => (v, update s.1 x (some v), ()) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  simp only [lawWith_call, kept, under, keeps]
  rcases e : s.1 x with _ | v
  · simp only [peek, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, comp_def, Env.fixed]
  · simp only [peek, Option.elim_some, lawWith_pure, PMF.pure_map, Env.fixed]
    rw [← e, update_eq_self]
theorem law_peek {σ : Type} (h : Host Q R σ) (o : Option α) (l : PMF α) (s : σ) : lawWith h (o.elim (sample l) pure) s = (peek o l).map (·, s) := by
  cases o
  · rfl
  · exact (PMF.pure_map (·, s) _).symm
theorem onTables_aside (p : Prog (Q ⊕ X) (Two R W) Prop) :
    onTables g (aside μ p) = mean (lawWith (kept g μ) p (fun _ => none, ())) fun r => ind r.1 := by
  exact (mean_lawWith_map ..).trans (mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1)
end Kept
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

/-! ## The first kit is the world -/
theorem raise₀ (p : Work V Γ α) : kit₀.raise p = p := by
  refine Eq.trans (congrArg p.via (funext fun x => ?_)) (via_self p)
  cases x <;> rfl
theorem lift_cell {ι : Type} [d : DecidableEq ι] (t : ι → Option α) (n : ι) (l : PMF α) :
    (fun v => (v, update t n (some v))) <$> (lift ((t n).elim (sample l) pure) : Work V Γ α) = cell t n (sample l) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold cell
  rcases e : t n with _ | v
  · rfl
  · show Prog.ret (v, update t n (some v)) = Prog.ret _
    rw [← e, update_eq_self]
theorem pad₀ (s : Bureau Γ) (a b z) {β : Type} (e : ∀ k, (z k : Ora₂ Γ).Ans = β) : (kit₀ (V := V)).pad C s a b z e = s.pad C 6 a b z e := by
  unfold Kit.pad; split_ifs with c
  · rw [Bureau.pad, if_pos ⟨by norm_num, c⟩]
    show _ <$> lift ((s.pairs (z 0)).elim _ _) = _
    rcases x : s.pairs (z 0) with _ | v
    · rfl
    · show Prog.ret (_, s.padded _ v) = Prog.ret _
      rw [Bureau.padded, ← x, update_eq_self]
  · exact raise₀ _
theorem serve₀ (σ : Ext) : (kit₀ (V := V)).serve C σ = Bureau.serve C 6 := by
  funext x s
  rcases x with ⟨id, a, b, n⟩ | (z | z | ⟨a, b⟩ | ⟨a, b, ct, n⟩ | ⟨id, v, a, b⟩ | ⟨id, a, b, n⟩) | (z | ⟨l, x⟩ | l | _) | (z | _ | _) <;>
    simp only [Kit.serve, raise₀, pad₀]
  case inr.inl.mask =>
    split_ifs with c
    · simp only [Bureau.serve]
      rw [if_neg c.1, if_pos ⟨by norm_num, c.2⟩, ← lift_cell, Functor.map_map]; rfl
    · rfl
  case inr.inr.inl.make =>
    simp only [Bureau.serve, Bureau.make, Bureau.fixed, show 2 ≤ 6 by norm_num, if_true, le_refl, true_and]; rfl
  case inr.inr.inl.show =>
    have e (v : B32) : (∀ k : Fin 32, k ≠ 0 → v k = 0) = ∀ k : Fin 32, k ≠ 0 → (v k : ℕ) = 0 := by simp
    simp only [Bureau.serve, Bureau.show, Bureau.shown, e, show 2 ≤ 6 by norm_num, if_true, le_refl, true_and, ← lift_cell, Functor.map_map]; rfl
  all_goals rfl
theorem through₀ (σ : Ext) : (kit₀ (V := V)).through C Qa Qr σ = through C Qa Qr 6 := by
  funext x s; rw [Kit.through, serve₀]; rfl
theorem middle₀ : (kit₀ (V := V)).middle C Qa Qr = middle C Qa Qr 6 := by
  funext x s
  rcases x with x | y
  · cases x
    case pool i tr id x =>
      simp only [Kit.middle, middle, raise₀, through₀]
      cases s.1.seats i id
      · rfl
      · cases x <;> rfl
    all_goals simp only [Kit.middle, middle, raise₀, through₀]
  · rfl
theorem world₀ (u : Setup Γ) : (kit₀ (V := V)).world C Qa Qs Qr u = world C Qa Qs Qr 6 u := by
  simp only [Kit.world, world, middle₀]
  congr 1

/-! ## Salts, pads and masks -/
/-- The table holds the private cells of the bureau. -/
structure Cached (b : Bureau Γ) (T : Tab (Extra.Ans (Γ := Γ))) : Prop where
  lone : Lone C b.K
  salt : ∀ l, T (.salt l) = b.salts l
  hidden : ∀ z, T (.hidden z) = b.pairs z
  mask : ∀ i l ct n, i < l → i ∉ C → l ∉ C → T (.mask (.mask (b.K i l) ct n)) = b.masks (i, l, ct, n)
theorem matched₁ (g : (x : _) → Ground (Γ := Γ) V x) :
    Matched C kit₀ kit₁ (Env.fixed g).answer (kept g Extra.law) fun b _ s => Cached C b s.1 where
  gr x _ s := ⟨g x, lawWith_call .., kept_left ..⟩
  even b b' _ s e c := ⟨e.K ▸ c.lone, e.salts ▸ c.salt, e.pairs ▸ c.hidden, e.K ▸ e.masks ▸ c.mask⟩
  hid z b _ s c := .of_laws (law_peek ..) (kept_right ..) <| by
    rw [c.hidden]
    refine Cp.maps _ fun v _ => ⟨rfl, c.lone, fun l => (update_of_ne (by simp) ..).trans (c.salt l), fun y => ?_,
      fun i l ct n a x y => (update_of_ne (by simp) ..).trans (c.mask i l ct n a x y)⟩
    by_cases e : y = z
    · subst e; simp only [Bureau.padded, update_self]
    · simp only [Bureau.padded, update_of_ne e, ← c.hidden]; exact update_of_ne (by simpa using e) ..
  msk i l ct n b _ s ne hi hl c := .of_laws (law_peek ..) (kept_right ..) <| by
    have lt : min i l < max i l := min_lt_max.2 ne
    have h₁ : min i l ∉ C := by rcases min_choice i l with e | e <;> rwa [e]
    have h₂ : max i l ∉ C := by rcases max_choice i l with e | e <;> rwa [e]
    rw [Bureau.key, c.mask _ _ ct n lt h₁ h₂]
    refine Cp.maps _ fun v _ => ⟨rfl, c.lone, fun l => (update_of_ne (by simp) ..).trans (c.salt l),
      fun y => (update_of_ne (by simp) ..).trans (c.hidden y), fun i' l' ct' n' a x y => ?_⟩
    by_cases e : (i', l', ct', n') = (min i l, max i l, ct, n)
    · cases e; simp only [Bureau.masked, update_self]
    · refine (update_of_ne (fun q => e ?_) ..).trans ((c.mask _ _ _ _ a x y).trans (update_of_ne e ..).symm)
      simp only [Extra.mask.injEq, Ora.mask.injEq] at q
      obtain ⟨rfl, rfl⟩ := c.lone _ _ _ _ a lt.le x y q.1
      rw [q.2.1, q.2.2]
  slt l b _ s c := .of_laws (law_peek ..) (kept_right ..) <| by
    rw [c.salt]
    refine Cp.maps _ fun v _ => ⟨rfl, c.lone, fun y => ?_, fun y => (update_of_ne (by simp) ..).trans (c.hidden y),
      fun i l ct n a x y => (update_of_ne (by simp) ..).trans (c.mask i l ct n a x y)⟩
    by_cases e : y = l
    · subst e; simp only [Bureau.shown, update_self]
    · simp only [Bureau.shown, update_of_ne e, ← c.salt]; exact update_of_ne (by simpa using e) ..
  com _ _ l x b _ s c := .of_laws (lawWith_sample ..) (lawWith_sample ..) (Cp.maps _ fun v _ => ⟨rfl, c.lone, c.salt, c.hidden, c.mask⟩)
  lag _ _ _ _ _ _ _ c := .pure c
theorem tabled₁ : Tabled₁ := by
  intro Γ C Qa Qs Qr Z V 𝒜 u q d h M _ cnt g
  rw [onTables_aside, ← world₀]
  refine (matched₁ C g).game_le Qa Qs Qr 𝒜 u cnt ?_
  by_cases e : Lone C u.2.2
  · exact .inr ⟨e, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · exact .inl ⟨le_rfl, e⟩

/-! ## Commitments -/
theorem matched₂ (g : (x : _) → Wide (Γ := Γ) V x) : Matched C kit₁ (kit₂ C) (Env.fixed g).answer (kept g fun _ => Common.unif Dig)
    fun b _ s => ∀ x, s.1 x ≠ none → b.made x.1 ≠ none where
  gr x _ s := ⟨g (.inl x), lawWith_call .., kept_left ..⟩
  even b b' _ s e c := e.made ▸ c
  hid z b _ s c := .of_laws (lawWith_call ..) (kept_left ..) (Cp.pure ⟨rfl, c⟩)
  msk i l ct n b _ s _ _ _ c := .of_laws (lawWith_call ..) (kept_left ..) (Cp.pure ⟨rfl, c⟩)
  slt l b _ s c := .of_laws (lawWith_call ..) (kept_left ..) (Cp.pure ⟨rfl, c⟩)
  com _ e l x b _ s c := by
    have grow (v) (y : Hybrid.Point Γ) (a : b.made y.1 ≠ none ∨ y.1 = l) : (b.fixed l x v).made y.1 ≠ none := by
      by_cases q : y.1 = l
      · simp [Bureau.fixed, q]
      · simpa only [Bureau.fixed, update_of_ne q] using a.resolve_right q
    simp only [kit₁, kit₂]
    split_ifs with n
    · refine .right_pure (kept_left g _ (.inr (.salt l)) s) (.of_laws (lawWith_sample ..) (kept_right ..) ?_)
      rw [show s.1 (l, x - e, _) = none from by_contra fun a => c _ a n]
      refine Cp.maps _ fun v _ => ⟨rfl, fun y a => grow v y ?_⟩
      by_cases q : y = (l, x - e, g (.inr (.salt l)))
      · exact .inr (by rw [q])
      · exact .inl (c y (by simpa only [update_of_ne q] using a))
    · exact .of_laws (lawWith_sample ..) (lawWith_sample ..) (Cp.maps _ fun v _ => ⟨rfl, fun y a => grow v y (.inl (c y a))⟩)
  lag i id p x b _ s c := by
    have one (f : Party Γ.ρ → OnFull V Γ Ext) (e : ∀ l, ∃ v, lawWith (kept g fun _ => Common.unif Dig) (f l) s = .pure (v, s)) :
        ∃ v, lawWith (kept g fun _ => Common.unif Dig) (each _ f) s = .pure (v, s) := by
      choose v e using e; exact ⟨v, Hybrid.lawWith_each_pure e⟩
    simp only [kit₁, kit₂, forMembers]
    refine .map_right ?_
    refine (one _ fun l => ?_).elim fun v e => .both_pure e c
    split_ifs
    · exact ⟨_, by rw [lawWith_seq, floor, kept_left, PMF.pure_bind, lawWith_seq, extra, kept_left, PMF.pure_bind, lawWith_pure]⟩
    · exact ⟨_, rfl⟩
theorem tabled₂ : Tabled₂ := by
  intro Γ C Qa Qs Qr Z V 𝒜 u q d h M _ cnt g
  rw [onTables_aside]
  exact (matched₂ C g).game_le Qa Qs Qr 𝒜 u cnt (.inr fun _ e => (e rfl).elim)
end Glaze.Game.Quantum.Pool
