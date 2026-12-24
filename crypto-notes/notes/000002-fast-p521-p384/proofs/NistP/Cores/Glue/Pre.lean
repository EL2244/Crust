import NistP.Cores.Glue.PreCheck
import NistP.Cores.Glue.Sound
import NistP.Cores.Glue.Expand
/-! # Soundness of `Glue.checkPre` -/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Word
open NistP.Arith.Net hiding subLin isLin areLin Agree need learn learnWords learnSums learnRels learnRels_ok learnDvds learnDvds_ok run check St Inv need_sound learn_sound learnWords_ok learnSums_ok run_sound check_sound subLin_val isLin_val areLin_val

theorem ok_cons {F σ t r} (h : Stmt.Ok F σ t) (k : Ok F σ r) : Ok F σ (t :: r) :=
  fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h) (k u)

variable {σ : Nat → W} [hv : Fact (Views σ)]

theorem plainFma_sound {F s np nc v b c} (hs : Glue.Inv F σ s) (h : plainFma s np nc v b c = true) :
    F64.fmaOk np nc ((Atom.c v).eval σ) (b.eval σ) (c.eval σ) = true ∧
      F64.fmaOk np nc (b.eval σ) ((Atom.c v).eval σ) (c.eval σ) = true := by
  unfold plainFma at h
  split at h
  · rename_i ka x kb y kc z hx hy hz
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := of_decide_eq_true h
    have ex : x.a.val σ = x.a.c := by
      simp only [asDouble] at hx
      split at hx
      · cases hx; rw [const_val]; rfl
      · cases hx
    obtain ⟨a1, -, -⟩ := asDouble_is hs hx
    obtain ⟨b1, b2, b3⟩ := asDouble_is hs hy
    obtain ⟨d1, d2, d3⟩ := asDouble_is hs hz
    have k1 : min (ka + kb - 1074) kc + 1074 ≤ ka + kb := by omega
    have k2 : min (ka + kb - 1074) kc ≤ kc := by omega
    generalize min (ka + kb - 1074) kc = k at *
    have z0 : (Form.const 0).a.val σ = 0 := const_val 0
    have r1 := addMul_rng (x := Form.const 0) (c := sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074)))
      (by rw [z0]; exact le_refl _) (by rw [z0]; exact le_refl _) b2 b3
    have r2 := addMul_rng (c := sgn nc * 2 ^ (kc - k)) r1.1 r1.2 d2 d3
    have ef : (fmaForm np nc x.a.c ka kb kc k y z).a.val σ = sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074)) * y.a.val σ +
        sgn nc * 2 ^ (kc - k) * z.a.val σ := by
      simp only [fmaForm, Form.addMul, NF.addMul_val]; rw [z0]; ring
    change (fmaForm np nc x.a.c ka kb kc k y z).r.lo ≤ (fmaForm np nc x.a.c ka kb kc k y z).a.val σ ∧
      (fmaForm np nc x.a.c ka kb kc k y z).a.val σ ≤ (fmaForm np nc x.a.c ka kb kc k y z).r.hi at r2
    generalize fmaForm np nc x.a.c ka kb kc k y z = f at *
    have e1 : (2 : Int) ^ ka * 2 ^ kb = 2 ^ (ka + kb - (k + 1074)) * 2 ^ (k + 1074) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel k1]
    have e2 : (2 : Int) ^ kc * 2 ^ 1074 = 2 ^ (kc - k) * 2 ^ (k + 1074) := by
      rw [← pow_add, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel k2]
    have e : fmaVal np nc ((Atom.c v).eval σ) (b.eval σ) (c.eval σ) = f.a.val σ * 2 ^ (k + 1074) := by
      have a2 : F64.val ((Atom.c v).eval σ) = x.a.c * 2 ^ ka := ex ▸ a1.2
      rw [fmaVal, a2, b1.2, d1.2, ef]
      generalize (2 : Int) ^ (k + 1074) = t at *
      generalize (2 : Int) ^ 1074 = u at *
      cases np <;> cases nc <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte]
      · linear_combination (x.a.c * y.a.val σ) * e1 + z.a.val σ * e2
      · linear_combination (x.a.c * y.a.val σ) * e1 - z.a.val σ * e2
      · linear_combination -(x.a.c * y.a.val σ) * e1 + z.a.val σ * e2
      · linear_combination -(x.a.c * y.a.val σ) * e1 - z.a.val σ * e2
    have sm : (f.a.val σ).natAbs < 2 ^ (53 + 140) := by omega
    exact ⟨fmaOk_of a1 b1 d1 c1 c2 (by omega) e sm (by omega) c3,
      fmaOk_of b1 a1 d1 c2 c1 (by omega) (by rw [← e, fmaVal, fmaVal, mul_comm (F64.val _)]) sm (by omega) c3⟩
  · cases h

theorem assertOk_sound {F fn s a} (hf : ∀ x t, Trie.get fn x = some t → Stmt.Sat F σ x t) (hs : Glue.Inv F σ s)
    (h : assertOk fn s a = true) : a.eval σ ≠ 0 := by
  simp only [assertOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · obtain ⟨p, q, r⟩ := formOf_is hs.form a
    intro e
    rw [e] at p
    have : ((0 : W).toNat : Int) = 0 := rfl
    omega
  · split at h
    · rw [evalN]
      split at h
      · rename_i hk
        rw [show σ _ = W.ofBool (F64.fmaOk ..) from hf _ _ hk, (plainFma_sound hs h).1]; decide
      · rename_i _ hk
        rw [show σ _ = W.ofBool (F64.fmaOk ..) from hf _ _ hk, (plainFma_sound hs h).2]; decide
      · cases h
    · cases h

omit hv in
theorem walk_succ (n : Nat) (s : St) : walk (n + 1) s = walk n (walk 1 s) := by
  cases e : s.body with
  | nil =>
    have : walk 1 s = s := by rw [walk, e]
    rw [this, walk, e]
    cases n with
    | zero => rfl
    | succ n => rw [walk, e]
  | cons t r => rw [walk, e, walk, e]; rfl

theorem walkOk_sound {F fn} (hf : ∀ x t, Trie.get fn x = some t → Stmt.Sat F σ x t) : ∀ (n : Nat) {s}, Glue.Inv F σ s →
    walkOk fn n s = true → Ok F σ (walk n s).body → Ok F σ s.body
  | 0, _, _, _, h => h
  | n + 1, s, hs, h, k => by
    simp only [walkOk, Bool.and_eq_true] at h
    have ih := walkOk_sound hf n (walk_sound 1 hs).1 h.2 (walk_succ n s ▸ k)
    have h1 := h.1
    cases e : s.body with
    | nil => exact fun _ h => nomatch h
    | cons t r =>
      have : (walk 1 s).body = r := by rw [walk, e]; rfl
      rw [this] at ih
      rw [e] at h1
      refine ok_cons ?_ ih
      cases t with
      | assert a => exact assertOk_sound hf hs h1
      | app => cases h1
      | _ => trivial

omit hv in
theorem stage_body {m s g f ins outs s'} (h : stage m s g f ins outs = some s') :
    s'.body = s.body ∧ need m s g.i ins f.args = true := by
  unfold stage at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, hc.1.1.2⟩
  · cases h

theorem runOk_sound {F} {m : Nat} {gs fn} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (hm : ∀ id g, gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id))
    (hp : ∀ g ∈ gs, ∀ c, g.src = .call c → ∀ x, g.i.InRange x → F.pre c x)
    (hf : ∀ x t, Trie.get fn x = some t → Stmt.Sat F σ x t) :
    ∀ {cert s}, Glue.Inv F σ s → runOk m gs fn cert s = true → Ok F σ s.body
  | [], s, _, h => by rw [List.isEmpty_iff.1 h]; exact fun _ h => nomatch h
  | c :: r, s, hs, h => by
    simp only [runOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i s' e
      have ih := runOk_sound hm hp hf (step_sound hm hf hs e).1 h2
      cases c with
      | walk n => cases e; exact walkOk_sound hf n hs h1 ih
      | call f =>
        simp only [step] at e
        split at e
        · rename_i c args k r g hb hg
          split at e
          · rename_i c' hc'
            split at e
            · rename_i hc
              obtain ⟨s1, e1, rfl⟩ := Option.map_eq_some_iff.1 e
              rw [hb]
              exact ok_cons (hp g (List.mem_of_getElem? hg) c (hc.1 ▸ hc') _
                (need_sound (v := fun _ => 0) hs (stage_body e1).2).1) ih
            · cases e
          · cases e
        · cases e
      | part f p =>
        simp only [step] at e
        split at e
        · split at e
          · split at e
            · obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
              rwa [(stage_body e).1] at ih
            · cases e
          · cases e
        · cases e
      | pick f nodes =>
        simp only [step] at e
        split at e
        · split at e
          · cases e
          split at e
          · split at e
            · cases e; exact ih
            · cases e
          · cases e
        · cases e
    · cases h2

omit hv in
/-- STATUS: if `checkPre` accepts, the assumptions of the word function (those of its calls, and that only zeros and
normal doubles occur) hold for all inputs in the stated ranges.
It is stated given stages that meet their relations and whose assumptions hold on their input ranges. -/
theorem checkPre_sound {m : Nat} {gs i fn cert} {F : Calls} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (h : checkPre m gs i fn cert = true)
    (hm : ∀ id g, gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id))
    (hp : ∀ g ∈ gs, ∀ c, g.src = .call c → ∀ x, g.i.InRange x → F.pre c x) (x : List W) (hx : i.InRange x) :
    fn.Pre F x := by
  simp only [checkPre, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, he⟩, hi⟩, h⟩ := h
  have he := of_decide_eq_true he
  split at h
  · rename_i s0 h0
    have hsat := sat_vext F _ _ _ hw he (fn.nodes_sat F x hw)
    have : Fact (Views (vext (fn.nodes F.fn x))) := ⟨views_vext _⟩
    have hb := le_trans (le_lastNode _ _) he
    have hin := side_congr hi (x := x) (y := (ins fn).map (·.eval (vext (fn.nodes F.fn x)))) (fun j hj => by
      simp [ins, List.getD_eq_getElem?_getD, hj, Atom.eval, fn.nodes_in F x j hj, vext, show j < vbase by omega]) m
    have i0 : Glue.Inv F (vext (fn.nodes F.fn x)) ⟨fn.nIn, fn.body, .nil, .nil, .nil, .nil, [], [], [], .nil, 0, gridsOf gs i⟩ :=
      ⟨hsat, fun _ _ e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e,
        fun _ _ _ _ e => by simp at e, by simp, by simp, by simp,
        fun _ _ e => by simp at e⟩
    obtain ⟨i1, -⟩ := learn_sound i0 (hin.1 hx) h0
    have ok := runOk_sound hm hp (stmtTrie_sat _ _ _ hsat fun _ _ e => by simp at e) i1 h
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h0
    have en : ∀ (l : List Stmt) (i : Nat), lastNode i l = i + bodyWidth l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons s r ih => intro i; rw [lastNode, ih, bodyWidth, Nat.add_assoc]
    exact ok_congr _ _ hw (fun j hj => vext_lt (by rw [en] at he; omega)) ok
  · cases h

end NistP.Arith.Glue
