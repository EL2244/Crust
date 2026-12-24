import Ogive.Proof.Pairs.KeepFlagsBase
/-! # Flags at a party of B: the live places -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t₀ t : Shadow (.pairs slots) Γ} {O : Hd slots Γ → Prop}
  {d d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} {lv : List Bool}
variable (a s rest g v ℓ d d₁ r l coin lv) in
/-- The digest d of an opened list, with its live flags. -/
structure Ground : Prop where
  (coined : Coined a s rest g ℓ d d₁ r l coin) (home : Has ℓ (.home d r.pid r.S)) (lives : Lives a s rest g v d₁ r l lv)
  (placed : ∀ k < lv.length, ∀ x, l[k]? = some x → Has ℓ (.placed x.pid x.j x.w (muOf a s rest g r.msg)
    ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k).map (·.2.c)) (lv.getD k false)))
theorem Ground.mono (h : Ground a s rest g v ℓ d d₁ r l coin lv) (i : ℓ ⊆ ℓ') : Ground a s rest g v ℓ' d d₁ r l coin lv :=
  ⟨h.coined.mono i, i h.home, h.lives, fun k b x e => i (h.placed k b x e)⟩
theorem Ground.seated (h : Ground a s rest g v ℓ d d₁ r l coin lv) : Seated (.pairs slots) r.S := h.coined.1.pool.1
theorem Ground.taken (h : Ground a s rest g v ℓ d d₁ r l coin lv) {coin' k y} (p : pickAt a s rest g d₁ r l coin' k = some y) : Taken g ℓ r.S y.1 :=
  h.coined.1.taken _ (List.mem_of_getElem? (pickAt_place p))
theorem pick_lt {k y} (p : pickAt a s rest g d₁ r l coin k = some y) : k < l.length := (List.getElem?_eq_some_iff.1 (pickAt_place p)).1
/-- One live place. -/
theorem Chained.advance {k c sym gone y ch node e} {z : Kept} (h : Chained a s rest g v ℓ d₁ r l lv k c none sym gone) (b : k < lv.length)
    (p : pickAt a s rest g d₁ r l c.coin k = some y) (hz : z.x = y.1 ∧ z.pick = y.2 ∧ z.flag = lv.getD k false)
    (h₁ : node = none → Links g ℓ c.d (picked a s rest g d₁ r l c.coin 0 k + 1) ch ∧ ¬ Joint a s rest g v d₁ r l k)
    (h₂ : ∀ n, node = some n → Proper ℓ g (.ch r.pid r.S c.d n) ∧ At a s rest g d₁ r l c.coin n (k + 1) ∧ lv.length ≤ k + 1)
    (h₃ : z.flag → (e = none → Joint a s rest g v d₁ r l k) ∧ ∀ e', e = some e' → Proper ℓ g (.sho r.pid r.S c.d e' k)) :
    Chained a s rest g v ℓ d₁ r l lv (k + 1) { c with ch := ch, kept := update c.kept k (some z) } node (update sym k e) gone := by
  obtain ⟨o₁, -, o₃⟩ := h.open rfl
  refine ⟨h.piece, fun n => ⟨o₁, ?_, fun j q => ?_⟩, fun n m => ⟨(h₂ n m).1, (h₂ n m).2.1, fun _ => (h₂ n m).2.2⟩, fun j x m => ?_, fun j x m => ?_⟩
  · show Links g ℓ c.d (picked a s rest g d₁ r l c.coin 0 (k + 1)) ch
    rw [picked_succ (Nat.zero_le _), p]; exact (h₁ n).1
  · rcases (Nat.lt_succ_iff.1 q).eq_or_lt with rfl | q
    exacts [(h₁ n).2, o₃ j q]
  · by_cases q : j = k
    · subst q
      simp only [update_self, Option.some.injEq] at m ⊢
      subst m
      exact ⟨j.lt_succ_self, b, by rw [← o₁, p, hz.1, hz.2.1], hz.2.2, h₃⟩
    · simp only [update_of_ne q] at m ⊢
      exact ⟨(h.kept j x m).1.trans k.lt_succ_self, (h.kept j x m).2⟩
  · obtain ⟨q, m⟩ := h.gone j x m
    rw [update_of_ne q.ne]; exact ⟨q.trans k.lt_succ_self, m⟩
namespace Trail
variable (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (I : Inv a s rest g v ℓ₀ σ t₀) (G : Ground a s rest g v ℓ d d₁ r l coin lv) {p : Fin 4} {x : Key}
include h I G
theorem response {k y P} (q : pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k = some y) (b : k < lv.length) (f : lv.getD k false = true)
    (n : ∀ z ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t → ℓ ⊆ ℓ' → P (z, t) ℓ') : Firm a s g v (Sym.response r.S y.1 y.2.c t) ℓ P := by
  have m := G.placed k b _ (pickAt_place q)
  rw [q, f] at m
  refine tri_codeBind.2 <| h.seat I (G.taken q).pooled fun _ h₁ i₁ m₁ => tri_codeBind.2 <|
    h₁.op (.frees ..) trivial ⟨⟨_, _, i₁ m⟩, trivial⟩ fun _ h₂ i₂ _ => h₂.op (.look _) trivial ⟨trivial, fun e j => ?_, trivial⟩
      fun _ h₃ i₃ _ => n _ _ h₃ fun _ m => i₃ (i₂ (i₁ m))
  obtain rfl := List.mem_singleton.1 j; exact i₂ m₁
theorem passed {c : Chain} {y : Place} {full P} (hd : c.d = d) (q : pickAt a s rest g d₁ r l coin y.1 = some y.2)
    (w : Links g ℓ d (picked a s rest g d₁ r l coin 0 y.1) c.ch)
    (n : ∀ z t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → Has ℓ' (.link c.ch d y.1) → Has ℓ' (.bit d y.1 (flagA a rest g r y.2)) →
      (flagA a rest g r y.2 = true ∧ z.1.isSome ∧ z.2.2 = none ∨ flagA a rest g r y.2 = false ∧ z.1 = none ∧
        ∃ ch, z.2.2 = some ch ∧ Links g ℓ' d (picked a s rest g d₁ r l coin 0 y.1 + 1) ch) → P (z, t') ℓ') :
    Firm a s g v (Sym.passed a.2 rest r.pid r.S p x c y full t) ℓ P := by
  subst hd
  refine tri_codeBind.2 <| tri_codeMap.2 <| h.run (noDraw_tested _ _ _ _ _ _) (wide_askable.tested (askable_other G.seated) ..) fun t₁ _ h₁ i₁ _ => ?_
  refine tri_codeBind.2 <| h₁.bit I (G.coined.mono i₁) q (by simp only [flagA]) fun _ h₂ i₂ m₂ => tri_codeBind.2 <|
    h₂.link I (G.coined.mono fun _ m => i₂ (i₁ m)) q (w.mono fun _ m => i₂ (i₁ m)) fun ℓ₃ h₃ i₃ m₃ => ?_
  have i : ℓ ⊆ ℓ₃ := fun _ m => i₃ (i₂ (i₁ m))
  replace m₂ := i₃ m₂
  have home := i G.home
  have ef : (eval g (tested r.S a.2 (fun _ => rest) (hidden Γ + 1) y.2.1 y.2.2.c)).1 = flagA a rest g r y.2 := by simp only [flagA]
  simp only [ef]
  generalize flagA a rest g r y.2 = b at m₂ n ⊢
  rcases Bool.eq_false_or_eq_true b with rfl | rfl
  · rw [if_pos rfl]
    refine tri_codeBind.2 <| h₃.pairOf (u := .key c.d y.1 true) home (fun _ => .inr (.inr m₂)) fun _ h₄ i₄ => tri_codeBind.2 <|
      h₄.hash fun _ _ h₅ i₅ _ => tri_codeBind.2 <| h₅.hash fun _ _ h₆ i₆ _ => ?_
    have j : ℓ₃ ⊆ _ := fun _ m => i₆ (i₅ (i₄ m))
    exact n _ _ _ h₆ (List.Subset.trans i j) (j m₃) (j m₂) (.inl ⟨rfl, rfl, rfl⟩)
  · rw [if_neg Bool.false_ne_true]
    have k {cover : Slot} {ℓ₄} (h₄ : Trail a s rest g v ℓ₀ σ t₀ O ℓ₄ t₁) (i₄ : ℓ₃ ⊆ ℓ₄) : Firm a s g v ((do
        pure (none, cover, some (← Sym.run (H (.chain c.ch true (← Sym.pairOf r.pid r.S (.key c.d y.1 false)))))) :
          Code slots Γ (Option Key × Slot × Option Hash)) t₁) ℓ₄ P := by
      refine tri_codeBind.2 <| h₄.pairOf (u := .key c.d y.1 false) (i₄ home) (fun _ => .inr (.inr (i₄ m₂))) fun _ h₅ i₅ => tri_codeBind.2 <|
        h₅.hash fun _ _ h₆ i₆ m₆ => ?_
      have j : ℓ₃ ⊆ _ := fun _ m => i₆ (i₅ (i₄ m))
      exact n _ _ _ h₆ (List.Subset.trans i j) (j m₃) (j m₂) (.inr ⟨rfl, rfl, _, rfl, .next (w.mono (List.Subset.trans i j)) m₆ rfl⟩)
    refine tri_ite.2 ⟨fun _ => tri_codeBind.2 ?_, fun _ => k h₃ (List.Subset.refl _)⟩
    exact h₃.get (y := .slo _ _ _ (.inl _) _ _ _) trivial ⟨home, m₃, m₂⟩ trivial fun _ h₄ i₄ => k h₄ i₄
end Trail
/-- The live places keep the chain. -/
theorem Trail.alive (I : Inv a s rest g v ℓ₀ σ t₀) {p x w ps n N m} {R : Run} (e : groupOf p = hidden Γ)
    (cv : Covers (pickAt a s rest g d₁ r l coin) n ps N) (live : ∀ y ∈ ps, coin = trueCoin g v d₁ r ∧ y.1 < lv.length)
    (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (G : Ground a s rest g v ℓ d d₁ r l coin lv) (hd : R.c.d = d) (hc : R.c.coin = coin)
    (ch : Chained a s rest g v ℓ d₁ r l lv n R.c R.node R.sym R.gone) :
    Firm a s g v (Sym.alive a.2 rest r.pid r.S p x w lv ps m R t) ℓ fun z ℓ' => Trail a s rest g v ℓ₀ σ t₀ O ℓ' z.2 ∧ ℓ ⊆ ℓ' ∧ z.1.c.d = d ∧ z.1.c.coin = coin ∧
      Chained a s rest g v ℓ' d₁ r l lv N z.1.c z.1.node z.1.sym z.1.gone ∧ R.node.elim 0 Node.size ≤ z.1.node.elim 0 Node.size ∧
      ∀ e, R.node = some e → z.1.node = some e := by
  induction cv generalizing m R t ℓ with
  | nil b z => exact ⟨h, List.Subset.refl _, hd, hc, ch.skip b (hc ▸ z), le_rfl, fun _ => id⟩
  | @cons n y ps N b z q cv ih =>
    obtain ⟨tc, lt⟩ := live y List.mem_cons_self
    replace ch := ch.skip b (hc ▸ z)
    have nd : R.node = none := by
      cases k : R.node with
      | none => rfl
      | some n => exact absurd ((ch.shut n k).2.2 (hc.trans tc)) (by omega)
    rw [nd] at ch
    obtain ⟨-, w₀, -⟩ := ch.open rfl
    have fl := G.lives.flag y.1 lt
    rw [← tc, q, Option.elim_some] at fl
    have next {R' : Run} {t' ℓ'} (h' : Trail a s rest g v ℓ₀ σ t₀ O ℓ' t') (i : ℓ ⊆ ℓ') (hd' : R'.c.d = d) (hc' : R'.c.coin = coin)
        (ch' : Chained a s rest g v ℓ' d₁ r l lv (y.1 + 1) R'.c R'.node R'.sym R'.gone) :=
      (ih (m := m + 1) (fun y k => live y (List.mem_cons_of_mem _ k)) h' (G.mono i) hd' hc' ch').mono fun z ℓ'' k =>
        (⟨k.1, List.Subset.trans i k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, by rw [nd]; exact Nat.zero_le _, fun _ j => by rw [nd] at j; cases j⟩ :
          Trail a s rest g v ℓ₀ σ t₀ O ℓ'' z.2 ∧ ℓ ⊆ ℓ'' ∧ z.1.c.d = d ∧ z.1.c.coin = coin ∧
            Chained a s rest g v ℓ'' d₁ r l lv N z.1.c z.1.node z.1.sym z.1.gone ∧ R.node.elim 0 Node.size ≤ z.1.node.elim 0 Node.size ∧
            ∀ e, R.node = some e → z.1.node = some e)
    rw [Sym.alive]
    refine tri_codeBind.2 <| h.check ⟨nd, (pick_lt q).trans_le G.coined.1.size.2⟩ fun _ h₁ i₁ => tri_codeBind.2 <| h₁.hash fun _ _ h₂ i₂ _ =>
      tri_codeBind.2 <| h₂.via G.seated e fun key t₃ ℓ₃ h₃ i₃ => ?_
    have i : ℓ ⊆ ℓ₃ := fun _ m => i₃ (i₂ (i₁ m))
    have q' : pickAt a s rest g d₁ r l R.c.coin y.1 = some y.2 := hc ▸ q
    cases f : lv.getD y.1 false
    · simp only [Bool.false_eq_true, if_false]
      refine tri_codeBind.2 <| tri_codePure.2 <| tri_codeBind.2 <| tri_codeMap.2 <| h₃.hash fun _ ℓ₄ h₄ i₄ m₄ => ?_
      have j : ℓ ⊆ ℓ₄ := List.Subset.trans i i₄
      refine next h₄ j hd hc ((ch.mono j).advance lt q' ⟨rfl, rfl, f.symm⟩ (fun _ => ⟨.next (w₀.mono j) m₄ rfl, fun ⟨y', k, k', _⟩ => ?_⟩) nofun nofun)
      rw [← tc, q] at k; cases k; rw [← fl, f] at k'; cases k'
    · simp only [if_true]
      refine tri_codeBind.2 <| h₃.response I (G.mono i) (tc ▸ q) lt f fun _ ℓ₄ h₄ i₄ => tri_codeBind.2 <|
        h₄.passed I (G.mono (List.Subset.trans i i₄)) hd q ((hd ▸ hc ▸ w₀ :).mono (List.Subset.trans i i₄)) fun ⟨z₁, z₂, z₃⟩ t₅ ℓ₅ h₅ i₅ m₁ m₂ k => ?_
      have j : ℓ ⊆ ℓ₅ := fun _ m => i₅ (i₄ (i m))
      have home := j G.home
      subst hd hc
      rcases k with ⟨k, k₁, k₂⟩ | ⟨k, k₁, ch', k₂, k₃⟩
      · have joint : Joint a s rest g v d₁ r l y.1 := ⟨y.2, tc ▸ q, fl ▸ f, k⟩
        dsimp only at k₁ k₂; subst k₂
        refine next h₅ j rfl rfl ((ch.mono j).advance lt q ⟨rfl, rfl, f.symm⟩ nofun (fun n e => ?_) fun _ => ⟨fun _ => joint, fun _ e => ?_⟩)
        · cases e; exact ⟨⟨home, m₁, k ▸ m₂⟩, at_root _, Nat.le_of_not_lt fun c => G.lives.early _ c joint⟩
        · rw [if_pos k₁] at e; cases e
      · dsimp only at k₁ k₂; subst k₁ k₂
        refine next h₅ j rfl rfl ((ch.mono j).advance lt q ⟨rfl, rfl, f.symm⟩ (fun _ => ⟨k₃, fun ⟨y', e, _, e'⟩ => ?_⟩) nofun fun _ => ⟨nofun, fun _ e => ?_⟩)
        · rw [← tc, q] at e; cases e; rw [k] at e'; cases e'
        · cases e; exact ⟨home, m₁, k ▸ m₂⟩
end Ogive.Pairs.Sym
