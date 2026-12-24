import Refine.GyreHelpedBatch.Witness.KeyCrew
import Refine.GyreHelpedBatch.Main.KeyShares
/-! # Two helpers pass the test of form and end, under true MACs and with no clash -/
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)
open Pair (pair delivery)
open KeyJoin

section
variable {O : Oracles} {K : Kem} {w : Member} {j : Fin w.c.M} {y : Party w.c} {b : Bytes}
theorem pass_leaves (hj : j.val = w.me) (hp : y.phase = .circuit) (ps : (y.one.round O (y.first O w j) b).2.stage = .passed) :
    Past1 (y.round O K w b).2 := by
  have hm : w.me < w.c.M := hj ▸ j.2
  obtain rfl : j = ⟨w.me, hm⟩ := Fin.ext hj
  unfold Party.round
  simp only [hp, dif_pos hm]
  split
  · rename_i z e
    unfold Party.helps at e
    rw [hp] at e
    obtain ⟨r, -, e⟩ := relay_ok e
    rw [if_pos ps] at e
    rcases spoken (r := z.1) (y' := z.2) e with e | e <;> rw [e]
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr (.inr (.inr rfl)))
theorem first_middle {z} (t : Turn O w j y b z) (hp : z.2.phase = .middle) (hv : z.2.view = []) :
    y.phase = .circuit ∧ (y.one.round O (y.first O w j) b).2 = z.2.one ∧ z.2.one.stage = .passed := by
  cases t with
  | same e h => rcases h with h | h <;> cases h.symm.trans hp
  | early _ _ _ _ _ _ h => rcases h with rfl | rfl | rfl <;> cases hp
  | one _ h | two _ h => cases h.symm.trans hp
  | fails | deals | finish | ends => cases hp
  | drawn _ _ _ h _ ps s => rcases spoken s with rfl | rfl; exacts [⟨h, rfl, ps⟩, by cases hp]
  | middle _ y₁ _ _ e s =>
    exfalso
    have n₁ : y₁.view ≠ [] := by
      rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩
      · simp [Party.after]
      · simp [Party.after]
      · unfold sealedAs; dsimp only; split_ifs <;> simp [Party.after]
    rcases spoken s with rfl | rfl
    · rcases tosses (O := O) (j := j) y₁ with ⟨_, _, _, -, q⟩ | q <;> rw [q] at hv
      · simp [Party.after] at hv
      · exact n₁ hv
    · cases hp
end

theorem four {γ : Type} {U : List γ} {e a b c d : γ} (h : U ++ [e] <+: [a, b, c, d]) :
    U = [] ∧ e = a ∨ U = [a] ∧ e = b ∨ U = [a, b] ∧ e = c ∨ U = [a, b, c] ∧ e = d := by
  rcases U with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, U⟩⟩⟩⟩ <;> simp_all [List.cons_prefix_cons]
/-- The steps between the batches, up to the lists of rho. -/
theorem between {O : Oracles} {o : Key.Out1 Fq} {rho : Rho} {A δ} {u : Fin 2 → Party duo} (hρ : o.rho = fun b => ((rho b).val : Fq)) (hA : expand rho = some A)
    (us : ∀ a s (v : List Fq), v.length ≤ 2 ^ 26 → ∀ x : Party duo, Party.unsealed O (mem a) x a s v (sealMsg v) =
      .ok (fun _ => v, Party.absorb O (mem a) x ((ofFn fun _ : Fin 2 => v).flatMap three)))
    (hs : ∀ a (x : Party duo) v k, Party.node O (mem a) x a = .sealed v k → v.length ≤ 2 ^ 26 →
      Party.hear O (mem a) x a (sealMsg (v.map (·.1))) = .ok (sealedAs O (mem a) x v.length fun _ => v.map (·.1)))
    (dig : ∀ d b : Bytes, O.digest (label "keygen-common") [d, b] = enc (number d % 256 + 1))
    (coin : ∀ p, (fun c : Fin 16 => O.values (label "form-coin") p c) = δ)
    (nu : ∀ a, Party.node O (mem a) (u a) a = tailC (mem a) a o (zeroForms _ _ _ _ _) 0) (pu : ∀ a, (u a).phase = .middle) (vu : ∀ a, (u a).view = [])
    (gu : ∀ a, (u a).dg = ofFn (enc 1)) : ∃ (b₁ b₃ : Bytes) (y₂ y₃ y₄ y₅ : Fin 2 → Party duo), ∀ a,
      (next O a (u a) b₁ = y₂ a ∧ next O a (y₂ a) (sealMsg []) = y₃ a ∧ next O a (y₃ a) b₃ = y₄ a ∧ next O a (y₄ a) (sealMsg (ofFn o.rho)) = y₅ a) ∧
      (Party.node O (mem a) (y₂ a) a = .echo (tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ) ∧
        Party.node O (mem a) (y₃ a) a = tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ ∧ Party.node O (mem a) (y₄ a) a = tailR (mem a) a o (zeroForms _ _ _ _ _) 0 ∧
        Party.node O (mem a) (y₅ a) a = tailT (mem a) a o (zeroForms _ _ _ _ _) 0 rho) ∧
      ((y₂ a).dg = ofFn (enc 2) ∧ (y₃ a).dg = ofFn (enc 3) ∧ (y₄ a).dg = ofFn (enc 4) ∧ (y₅ a).dg = ofFn (enc 5)) ∧
      (Keeps (u a) (y₂ a) ∧ Keeps (u a) (y₃ a) ∧ Keeps (u a) (y₄ a) ∧ Keeps (u a) (y₅ a)) ∧
      ((y₂ a).phase = .middle ∧ (y₄ a).phase = .middle ∧ (y₅ a).phase = .middle) ∧ Party.seals (mem a) (y₄ a) = 0 ∧ Party.seals (mem a) (y₅ a) = 1 ∧
      (∀ δ', .coin δ' ∈ (y₅ a).view → δ' = δ) ∧ (y₅ a).rho = rho := by
  obtain ⟨v₁, hv₁⟩ : ∃ v : List (Fq × ℕ), v = (ofFn o.coins).map (·, 0) := ⟨_, rfl⟩
  obtain ⟨v₃, hv₃⟩ : ∃ v, v = formList (mem 0) (zeroForms _ _ _ _ _) δ := ⟨_, rfl⟩
  obtain ⟨v₄, hv₄⟩ : ∃ v : List (Fq × ℕ), v = (ofFn o.rho).map (·, 0) := ⟨_, rfl⟩
  have back : v₄.map (·.1) = ofFn o.rho := by rw [hv₄, List.map_map]; exact List.map_id _
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = listMsg (v₁.map (·.1)) := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ b, b = listMsg (v₃.map (·.1)) := ⟨_, rfl⟩
  let y₁ (a) : Party duo := Party.after (mem a) (Party.absorb O (mem a) (u a) b₁) [.listed (consts v₁)]
  let y₂ (a) : Party duo := Party.after (mem a) (y₁ a) [.coin δ]
  let y₃ (a) : Party duo := Party.after (mem a) (Party.absorb O (mem a) (y₂ a) []) [.echoed]
  let y₄ (a) : Party duo := Party.after (mem a) (Party.absorb O (mem a) (y₃ a) b₃) [.listed (consts v₃)]
  let y₅ (a) : Party duo := sealedAs O (mem a) (y₄ a) v₄.length fun _ => v₄.map (·.1)
  refine ⟨b₁, b₃, y₂, y₃, y₄, y₅, fun a => ?_⟩
  have step (x : Party duo) (k : ℕ) (hk : k < 9) (h : x.dg = ofFn (enc k)) (b) : (Party.absorb O (mem a) x b).dg = ofFn (enc (k + 1)) := by
    show ofFn (O.digest _ [x.dg, b]) = _
    rw [dig, h, number_enc (by omega), Nat.mod_eq_of_lt (by omega)]
  have n₁ : Party.node O (mem a) (y₁ a) a = .coin .form fun δ => .echo (tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ) := by
    rw [show Party.node O (mem a) (y₁ a) a = _ from node_absorb (w := mem a) (u a) _ _, nu, tailC, hv₁, Plan.after_list_listed, if_pos (consts_length _)]
  obtain ⟨k₁, n₀⟩ : ∃ k, Party.node O (mem a) (u a) a = .list v₁ k := ⟨_, by rw [nu, hv₁]; rfl⟩
  have t₁ : Party.toss O (mem a) (y₁ a) a = y₂ a := by
    unfold Party.toss
    rw [n₁, show Party.view (y₁ a) = (u a).view ++ [_] from rfl, List.getLast?_concat]
    simp only [coin]
    rfl
  have n₂ : Party.node O (mem a) (y₂ a) a = .echo (tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ) :=
    (node_next (w := mem a) (y₁ a) (y₁ a).dg _).trans (by rw [n₁]; rfl)
  have n₃ : Party.node O (mem a) (y₃ a) a = tailF (mem a) a o (zeroForms _ _ _ _ _) 0 δ := (node_absorb (w := mem a) (y₂ a) _ _).trans (by rw [n₂]; rfl)
  obtain ⟨k₃, n₃'⟩ : ∃ k, Party.node O (mem a) (y₃ a) a = .list v₃ k := ⟨_, by rw [n₃, hv₃]; rfl⟩
  have n₄ : Party.node O (mem a) (y₄ a) a = tailR (mem a) a o (zeroForms _ _ _ _ _) 0 := by
    rw [show Party.node O (mem a) (y₄ a) a = _ from node_absorb (w := mem a) (y₃ a) _ _, n₃, tailF, Plan.after_list_listed,
      if_pos (by rw [consts_length, hv₃]; rfl), if_pos]
    rw [hv₃, formList, List.flatMap_singleton, (comb_zero _ _ _ _ 0 δ).1, (comb_zero ..).2]
    refine laneTest_zero _ fun Q hQ => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
    rw [show (fun _ : Fin 2 => _) = fun _ => (0 : Fq) from _root_.funext fun _ => getD_zero (fun u hu => ?_) i, through_const, C_0]
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, List.mem_ofFn] at hu
    rcases hu with ⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩ <;> rfl
  obtain ⟨k₄, n₄'⟩ : ∃ k, Party.node O (mem a) (y₄ a) a = .sealed v₄ k := ⟨_, by rw [n₄, hv₄]; rfl⟩
  have s₄ : Party.seals (mem a) (y₄ a) = 0 := by simp [Party.seals, y₄, y₃, y₂, y₁, Party.after, Party.absorb, vu]
  have er : Key.rhoOf (Key.atZero 32 (consts v₄)) = rho := by rw [hv₄, at_consts, hρ]; exact Key.generates.2.1 (0, 0, rho)
  have n₅ : Party.node O (mem a) (y₅ a) a = tailT (mem a) a o (zeroForms _ _ _ _ _) 0 rho := by
    rw [show Party.node O (mem a) (y₅ a) a = _ from sealedAs_node (w := mem a) _ _, n₄, tailR, Plan.after_sealed_sealed,
      if_pos (by rw [polys_length, hv₄])]
    refine (if_pos fun b => ?_).trans (congrArg _ er)
    refine (congrArg (fun f : Fin 32 → Fq => (f b).val) (show Key.atZero 32 (consts v₄) = o.rho by rw [hv₄, at_consts])).trans_lt ?_
    rw [hρ, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (rho b).2
  obtain ⟨k1, k2, k3, -⟩ := sealed_keeps (O := O) (a := a) (x := u a) (y := y₄ a) v₄.length fun _ => v₄.map (·.1)
  have e₅ : y₅ a = { Party.after (mem a) (Party.absorb O (mem a) (y₄ a) ((ofFn fun _ : Fin 2 => v₄.map (·.1)).flatMap three)) [.sealed (consts v₄)] with
      rho := Key.rhoOf (Key.atZero 32 (consts v₄)) } := if_pos s₄
  have d₂ : (y₂ a).dg = ofFn (enc 2) := step _ 1 (by omega) (gu a) _
  have d₃ : (y₃ a).dg = ofFn (enc 3) := step _ 2 (by omega) d₂ _
  have d₄ : (y₄ a).dg = ofFn (enc 4) := step _ 3 (by omega) d₃ _
  have l₁ : v₁.length < 2 ^ 32 := by rw [hv₁]; simp
  have l₃ : v₃.length < 2 ^ 32 := by rw [hv₃, (formList_get _ _ _ 0).2.2]; norm_num
  have h₁ := heard_list n₀ l₁
  have h₃ := heard_list n₃' l₃
  have h₄ : Party.hear O (mem a) (y₄ a) a _ = .ok (y₅ a) := hs a _ _ _ n₄' (by rw [hv₄]; simp)
  rw [← hb₁] at h₁
  rw [← hb₃] at h₃
  rw [back] at h₄
  have d₅ : (y₅ a).dg = ofFn (enc 5) := (congrArg Party.dg e₅).trans (step _ 4 (by omega) d₄ _)
  have h₂ : Party.hear O (mem a) (y₂ a) a (sealMsg []) = .ok (y₃ a) := by rw [Party.hear, n₂]; simp only [us a 4 [] (by simp), Except.map]; rfl
  have ph : (y₂ a).phase = .middle ∧ (y₃ a).phase = .middle ∧ (y₄ a).phase = .middle ∧ (y₅ a).phase = .middle := by
    rw [show (y₅ a).phase = _ from k2]
    simp only [y₄, y₃, y₂, y₁, Party.after, Party.absorb, pu, and_self]
  have kp : Keeps (u a) (y₂ a) ∧ Keeps (u a) (y₃ a) ∧ Keeps (u a) (y₄ a) := by
    simp only [Keeps, y₄, y₃, y₂, y₁, Party.after, Party.absorb, and_self]
  have k₅ : Keeps (u a) (y₅ a) := k1 kp.2.2
  have r₅ : Party.seals (mem a) (y₅ a) = 1 ∧ (y₅ a).rho = rho := ⟨(k3 s₄).1, (k3 s₄).2.trans er⟩
  have cv (δ') (h : .coin δ' ∈ (y₅ a).view) : δ' = δ := by
    rw [e₅] at h
    simpa [y₄, y₃, y₂, y₁, Party.after, Party.absorb, vu] using h
  replace h₁ : Party.hear O (mem a) (u a) a b₁ = .ok (y₁ a) := h₁
  replace h₃ : Party.hear O (mem a) (y₃ a) a b₃ = .ok (y₄ a) := h₃
  clear k1 k2 k3 e₅
  clear_value y₅ y₄ y₃ y₂ y₁
  obtain ⟨v, k, n⟩ : ∃ v k, Party.node O (mem a) (y₅ a) a = .sealed v k := ⟨_, _, n₅⟩
  refine ⟨⟨mid_next (pu a) h₁ (by rw [t₁, Party.speak]; simp only [n₂]; rfl),
    mid_next ph.1 h₂ (by rw [toss_same (w := mem a) (fun _ _ e => by cases n₃'.symm.trans e), Party.speak]; simp only [n₃']; rfl),
    mid_next ph.2.1 h₃ (by rw [toss_same (w := mem a) (fun _ _ e => by cases n₄'.symm.trans e), Party.speak]; simp only [n₄', s₄]; rfl),
    mid_next ph.2.2.1 h₄ (by
      rw [toss_same (w := mem a) (fun _ _ e => by cases n.symm.trans e), Party.speak]
      simp only [n]
      rw [if_neg (by rw [r₅.2, hA]; simp)])⟩,
    ⟨n₂, n₃, n₄, n₅⟩, ⟨d₂, d₃, d₄, d₅⟩, ⟨kp.1, kp.2.1, kp.2.2, k₅⟩, ⟨ph.1, ph.2.2⟩, s₄, r₅.1, cv, r₅.2⟩
/-- The lists of t start batch 2. -/
theorem fifth {O : Oracles} {o : Key.Out1 Fq} {rho : Rho} {A a} {x : Party duo} (hA : expand rho = some A)
    (hs : ∀ v k, Party.node O (mem a) x a = .sealed v k → v.length ≤ 2 ^ 26 →
      Party.hear O (mem a) x a (sealMsg (v.map (·.1))) = .ok (sealedAs O (mem a) x v.length fun _ => v.map (·.1)))
    (n : Party.node O (mem a) x a = tailT (mem a) a o (zeroForms _ _ _ _ _) 0 rho) (hp : x.phase = .middle) (s : Party.seals (mem a) x = 1) :
    ∃ y : Party duo, next O a x (sealMsg (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2))) = { y with
        phase := .products
        two := ((Helper.new _).round O (Party.second O (mem a) y a) (Party.second O (mem a) y a).task).2 } ∧
      Keeps x y ∧ y.rho = x.rho ∧ ∀ δ, .coin δ ∈ y.view → .coin δ ∈ x.view := by
  have tl : (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)).length = 1536 := List.length_ofFn
  rw [tailT, hA, Option.getD_some] at n
  generalize ofFn (Gyre.Circuit.matAct A o.s1 + o.s2) = tv at tl n ⊢
  have e := hs _ _ n (by rw [List.length_map, tl]; norm_num)
  generalize hy : sealedAs O (mem a) x _ _ = y at e
  obtain ⟨c, c', k, n₆⟩ : ∃ c c' k, Party.node O (mem a) y a = .deal c c' k := by
    rw [← hy, sealedAs_node (w := mem a), n, Plan.after_sealed_sealed, if_pos (polys_length ..), tailB, batch, if_neg (by norm_num)]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨k1, -, -, k4⟩ := hy ▸ sealed_keeps (O := O) (a := a) (x := x) (y := x) _ _
  rw [show (tv.map (·, (mem a).c.h)).map (fun u : Fq × ℕ => u.1) = tv by rw [List.map_map]; exact List.map_id _] at e
  refine ⟨y, mid_next hp e (by
    rw [toss_same (w := mem a) (fun _ _ e => by cases n₆.symm.trans e), Party.speak]
    simp only [n₆, Party.relay, Helper.round, Helper.new, if_true, Except.bind]; rfl), k1 ⟨rfl, rfl, rfl⟩, k4 s, fun δ h => ?_⟩
  rw [← hy, sealedAs, if_neg (by omega)] at h
  simpa [Party.after, Party.absorb] using h
/-- **Names and forms.** For some points of the dealings and any set of bad coins, under some oracles, with true MACs, no clash of digests and a coin
outside the set, two honest helpers wait for the lists of `t` under one digest after the messages `n`, and end after the messages `l`. -/
theorem named_met : ∃ (c : Committee) (F : Fin c.M → Key.Forms Fq c.N c.M 284 11), 2 ≤ c.M ∧ ∀ bad : Finset (Ext Fq), #bad ≤ 2 ^ 26 →
    ∃ O K raw, ∃ (u : Crew c) (l n m₁ : Fin c.M → List Bytes),
      (∀ a m, m <+: l a → (u.after O K raw a m).phase = .middle → (u.after O K raw a m).forms O (u.member a) a = F a) ∧
      Apart O K raw u ∅ l m₁ ∧ TrueMacs O K raw u ∅ l ∧ (∀ a e, let y := u.after O K raw a (n a)
        n a <+: l a ∧ y.Waits O (u.member a) a 1 ∧ y.dg = (u.after O K raw e (n e)).dg ∧ ∀ δ, .coin δ ∈ y.view → δ ∉ bad) ∧
      ∀ a, let y := u.after O K raw a (l a)
        y.phase = .done ∧ y.forms O (u.member a) a = F a ∧ ∀ δ, .coin δ ∈ y.view → δ ∉ bad := by
  refine ⟨duo, fun _ => zeroForms _ _ _ _ _, le_rfl, fun bad hbad => ?_⟩
  obtain ⟨δ, hδ⟩ := Pair.fresh bad hbad
  obtain ⟨rho, A', hA'⟩ := GyreHelped.Witness.expands
  obtain ⟨A, hA⟩ : ∃ A, expand rho = some A := ⟨_, by rw [GyreHelpedBatch.expand, hA']; rfl⟩
  obtain ⟨Ψ, hΨ⟩ := Key.generates.1
  obtain ⟨t₀, h₀⟩ := Key.premisesExist.2
  obtain ⟨o', ho⟩ := Option.ne_none_iff_exists'.1 h₀
  have run := (hΨ t₀ (0, 0, rho)).2.1
  rw [ho, show Key.clear (Ψ (t₀, 0, 0, rho)).1 = up ∘ Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 from rfl] at run
  generalize Gyre.Circuit.nth (Ψ (t₀, 0, 0, rho)).1 = τ at run
  obtain ⟨o, hρ, uniq⟩ : ∃ o : Key.Out1 Fq, (o.rho = fun b => ((rho b).val : Fq)) ∧
      ∀ r : Option (Key.Out1 Fq), r.map (Key.Out1.map up) = (Key.circuit LinearMap.id (up ∘ τ)).run.2 → r = some o :=
    ⟨(o'.drawn (0, 0, rho)).map down, rfl, fun r e => by
      rw [run] at e
      obtain ⟨r', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
      exact e₁.trans (congrArg some (congrArg (Key.Out1.map down) e₂))⟩
  obtain ⟨γ₁, -, g₁⟩ := pick (fun _ => ∅) (by simp) _ _ _ [.dealt, .taken] 0 (runs_first τ).tidy
  generalize hK₁ : inner τ keySizes (Key.circuit down) = K₁ at g₁
  generalize hb : slots.baseAt A o.s1 = B
  have R₂ := runs_second 1 (by omega) τ 0 B
  obtain ⟨γ₂, -, g₂⟩ := pick (fun _ => ∅) (by simp) _ _ _ [.dealt, .taken] 0 R₂.tidy
  generalize hK₂ : inner τ (productSizes 1) (Key.products down slots 1 0 B) = K₂ at g₂
  let γ (m : ℕ) := if m = 7 then γ₁ else if m = 8 then γ₂ else fun _ => δ
  let ms (m : ℕ) := if m = 7 then msgs γ₁ (List.replicate 32 7) K₁ else msgs γ₂ (List.replicate 32 8) K₂
  have n7 : number (List.replicate 32 7) % 256 = 7 := by decide
  have n8 : number (List.replicate 32 8) % 256 = 8 := by decide
  have kid (a : Fin 2) : (mem a).run (oracles τ γ ms) = ofFn (0 : Dig) := rfl
  have dig (d b : Bytes) : (oracles τ γ ms).digest (label "keygen-common") [d, b] = enc (number d % 256 + 1) := by
    simp only [oracles, if_neg (show label "keygen-common" ≠ label "batch" by decide), if_neg (show label "keygen-common" ≠ label "common" by decide),
      if_true, List.getD_cons_zero]
  have coin (p) : (fun c : Fin 16 => (oracles τ γ ms).values (label "form-coin") p c) = δ := _root_.funext fun c => by
    simp only [oracles, if_neg (show label "form-coin" ≠ label "deal" by decide), if_neg (show label "form-coin" ≠ label "coin" by decide),
      if_neg (show label "form-coin" ≠ label "degree" by decide), if_true, γ, if_neg (show (0 : ℕ) ≠ 7 by decide), if_neg (show (0 : ℕ) ≠ 8 by decide), Fin.ofNat_val_eq_self]
  choose x₁ x₂ x₃ x₄ b₀ s₀ p₀ p₄ v₄ z₄ using fun a => opening (τ := τ) (γ := γ) (ms := ms) (a := a)
  obtain ⟨y₁, t₁, q₁, ⟨r, hr, d₁⟩, f₁, -⟩ := batch_run (τ := τ) (γ := γ) (ms := ms) (w := fun a => Party.first (oracles τ γ ms) (mem a) (x₄ a) a)
    (T := List.replicate 32 7) (bad := fun _ => ∅) (z := keySizes) (c := Key.circuit down)
    (fun a => ⟨rfl, kid a, rfl, rfl, congrArg Key.circuit (at_down _)⟩) (runs_first τ) rfl (by rw [n7, hK₁]; rfl) (by rw [n7, hK₁]; exact g₁)
  obtain rfl := uniq r hr
  rw [n7] at t₁ f₁
  have us (a s v hv) (x : Party duo) := unsealed_same (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x) s v hv
  have hs (a) (x : Party duo) (v k) := heard_sealed (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x) (v := v) (k := k)
  have fz (a) (x : Party duo) := forms_zero (τ := τ) (γ := γ) (ms := ms) (a := a) (x := x)
  generalize hO : oracles τ γ ms = O at *
  obtain ⟨u₁, e₁, t₁'⟩ := Trail.tail (k := nonces :: delivery :: say γ₁ false K₁) t₁ fun _ => hO ▸ rfl
  let u (a : Fin 2) : Party duo := Party.absorb O (mem a) { x₄ a with phase := .middle, one := y₁ } y₁.dg
  have du (a) : Party.drawn O (mem a) (u a) a = some o := by rw [Party.drawn]; erw [d₁ a]
  have nu (a) : Party.node O (mem a) (u a) a = tailC (mem a) a o (zeroForms _ _ _ _ _) 0 := by
    rw [Party.node, rest_some O (mem a) a (u a) (du a), show (u a).view = [] from v₄ a, fz a (u a) (z₄ a)]; rfl
  have w₁ := feed (z := u) t₁' (by simp) q₁ (fun a x => { x₄ a with one := x }) (fun a _ => by simp [p₄ a])
    (fun a x b r x' e c => helps_next (.inr (.inl (p₄ a))) (q := (r, _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_neg c]))
    fun a x b r e => helps_next (.inr (.inl (p₄ a))) (q := (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), _)) (by
      rw [Party.helps]; simp only [p₄ a, Party.relay]; erw [e]; simp only [Except.bind, if_pos q₁]
      exact (by rw [Party.speak]; simp only [nu, tailC] :
        Party.speak O (mem a) (u a) a = .ok (19 :: wire (((ofFn o.coins).map (·, 0)).map (·.1)), u a)))
  have w₀ := Walk.cons (fun a => (s₀ a).1) (safe_phase fun _ => nofun) <| .cons (fun a => (s₀ a).2.1) (safe_phase fun a => by simp [(p₀ a).1]) <|
    .cons (fun a => (s₀ a).2.2.1) (safe_phase fun a => by simp [(p₀ a).2.1]) <|
    .cons (fun a => by rw [(s₀ a).2.2.2, e₁]) (safe_phase fun a => by simp [(p₀ a).2.2]) w₁
  obtain ⟨pre, hpre⟩ : ∃ pre : Fin 2 → List Bytes, ∀ a, (mem a).after O flat 0 (pre a) = u a := ⟨_, w₀.ends⟩
  clear w₀ w₁
  have pu (a) : (u a).phase = .middle ∧ (u a).view = [] ∧ (u a).one = y₁ := ⟨rfl, v₄ a, rfl⟩
  have ru (a) : (u a).runKey = (x₄ a).runKey ∧ (u a).got = (x₄ a).got := ⟨rfl, rfl⟩
  clear_value u
  have split (a) : ∃ p c, pre a = p ++ [c] := by
    rcases List.eq_nil_or_concat' (pre a) with e | e
    · have := (pu a).1; rw [← hpre, e] at this; cases this
    · exact e
  choose p c ep using split
  have last (a) := first_middle (KeyJoin.turn (O := O) (w := mem a) (j := a) rfl flat ((mem a).after O flat 0 (p a)) (c a))
    (by rw [← after_snoc', ← ep, hpre]; exact (pu a).1) (by rw [← after_snoc', ← ep, hpre]; exact (pu a).2.1)
  simp only [← after_snoc', ← ep, hpre, (pu _).2.2] at last
  have dp (a) : ((mem a).after O flat 0 (p a)).dg = ofFn (0 : Dig) := ((chained (O := O) (K := flat) (raw := 0) (u := crew) (Ch := ∅) (l := pre)
    (notMem_empty a) _ (ep a ▸ List.prefix_append ..)).1 (.inr (last a).1)).trans (kid a)
  have gu (a) : (u a).dg = ofFn (enc 1) := by
    obtain ⟨n, h⟩ := (chained (O := O) (K := flat) (raw := 0) (u := crew) (Ch := ∅) (l := pre) (notMem_empty a) (pre a) List.prefix_rfl).2
      ((congrArg Party.phase (hpre a)).trans (pu a).1)
    rw [show crew.after O flat 0 a (pre a) = u a from hpre a, (pu a).2.1] at h
    generalize (u a).dg = g at h
    generalize hv : ([] : List (Input 1)) = V at h
    cases h with
    | start => rw [nextKey, dig]; erw [kid a]; rfl
    | coins | echoed | form | rho => simp at hv
  obtain ⟨b₁, b₃, y₂, y₃, y₄, y₅, st⟩ := between hρ hA us hs dig coin nu (fun a => (pu a).1) (fun a => (pu a).2.1) gu
  let n (a : Fin 2) := pre a ++ [b₁, sealMsg [], b₃, sealMsg (ofFn o.rho)]
  have a₂ (a) : crew.after O flat 0 a (pre a ++ [b₁]) = y₂ a := (after_snoc' (w := mem a) _).trans (hpre a ▸ (st a).1.1)
  have a₃ (a) : crew.after O flat 0 a (pre a ++ [b₁, sealMsg []]) = y₃ a := by
    rw [List.append_cons]; exact (after_snoc' (w := mem a) _).trans ((congrArg (next O a · _) (a₂ a)).trans (st a).1.2.1)
  have a₄ (a) : crew.after O flat 0 a (pre a ++ [b₁, sealMsg [], b₃]) = y₄ a := by
    rw [show [b₁, sealMsg [], b₃] = [b₁, sealMsg []] ++ [b₃] from rfl, ← List.append_assoc]
    exact (after_snoc' (w := mem a) _).trans ((congrArg (next O a · _) (a₃ a)).trans (st a).1.2.2.1)
  have a₅ (a) : crew.after O flat 0 a (n a) = y₅ a := by
    rw [show n a = pre a ++ [b₁, sealMsg [], b₃] ++ [sealMsg (ofFn o.rho)] by simp [n]]
    exact (after_snoc' (w := mem a) _).trans ((congrArg (next O a · _) (a₄ a)).trans (st a).1.2.2.2)
  have a₁ (a) : crew.after O flat 0 a (pre a ++ []) = u a := by rw [List.append_nil]; exact hpre a
  choose x₆ s₆ k₆ r₆ c₆ using fun a => fifth hA (hs a (y₅ a)) (st a).2.1.2.2.2 (st a).2.2.2.2.1.2.2 (st a).2.2.2.2.2.2.1
  have q₆ (a) : (x₆ a).one = y₁ ∧ (x₆ a).runKey = (x₄ a).runKey ∧ (x₆ a).got = (x₄ a).got := have k := (st a).2.2.2.1.2.2.2
    ⟨(k₆ a).1.trans (k.1.trans (pu a).2.2), (k₆ a).2.1.trans (k.2.1.trans (ru a).1), (k₆ a).2.2.trans (k.2.2.trans (ru a).2)⟩
  have d₆ (a) : Party.drawn O (mem a) (x₆ a) a = some o :=
    (drawn_eq (w := mem a) ((q₆ a).2.1.trans (ru a).1.symm) ((q₆ a).1.trans (pu a).2.2.symm)).trans (du a)
  obtain ⟨z₂, t₂, q₂, -⟩ := batch_run (τ := τ) (γ := γ) (ms := ms) (w := fun a => Party.second O (mem a) (x₆ a) a)
    (T := List.replicate 32 8) (bad := fun _ => ∅) (z := productSizes 1) (c := Key.products down slots 1 0 B) (fun a => ⟨rfl, kid a, hO ▸ rfl, rfl, by
      show Key.products _ _ _ _ _ = _
      rw [d₆, fz a _ fun p => (q₆ a).2.2 ▸ z₄ a p, r₆, (st a).2.2.2.2.2.2.2.2, hA, at_down, ← hb]; rfl⟩) R₂ rfl (by rw [n8, hK₂]; rfl)
    (by rw [n8, hK₂]; exact g₂)
  rw [n8, hO] at t₂
  obtain ⟨u₂, e₂, t₂'⟩ := Trail.tail (k := nonces :: delivery :: say γ₂ false K₂) t₂ fun _ => hO ▸ rfl
  let f (a : Fin 2) : Party duo := (Party.finish O (mem a) { x₆ a with phase := .products, two := z₂ } a).2
  have w₂ := feed (z := f) t₂' (by simp) q₂ (fun a x => { x₆ a with phase := .products, two := x }) (fun a _ => by simp)
    (fun a x b r x' e c => helps_next (by simp) (q := (r, _)) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_neg c]))
    fun a x b r e => helps_next (by simp) (q := Party.finish O (mem a) { x₆ a with phase := .products, two := z₂ } a) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_pos q₂])
  have w₃ (a) : next O a (f a) (List.replicate 64 0) = { f a with phase := .done } := helps_next (.inr (.inr (.inr (.inr rfl)))) (q := ([], _)) (by
    rw [Party.helps, show (f a).phase = .final from rfl]
    refine (if_neg (by simp)).trans (if_pos fun e _ => ?_)
    have : e.val < 2 := e.2
    rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega), ← hO, seal_zero])
  have tl : (ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)).length = 1536 := List.length_ofFn
  have n₅ (a) : ∃ k, Party.node O (mem a) (y₅ a) a = .sealed ((ofFn (Gyre.Circuit.matAct A o.s1 + o.s2)).map (·, 0)) k :=
    ⟨_, by rw [(st a).2.1.2.2.2, tailT, hA]; rfl⟩
  generalize ofFn (Gyre.Circuit.matAct A o.s1 + o.s2) = tv at tl n₅ s₆
  generalize nonces :: delivery :: say γ₂ false K₂ = k₂ at w₂
  let l (a : Fin 2) := n a ++ sealMsg tv :: (k₂ ++ [List.replicate 64 0])
  have a₆ (a) : crew.after O flat 0 a (n a ++ [sealMsg tv]) = { x₆ a with phase := .products, two := u₂ } :=
    (after_snoc' (w := mem a) _).trans ((congrArg (next O a · _) (a₅ a)).trans (by rw [s₆, e₂]))
  have a₇ (a) : crew.after O flat 0 a (l a) = { f a with phase := .done } := by
    rw [show l a = n a ++ [sealMsg tv] ++ k₂ ++ [List.replicate 64 0] by simp [l], ← w₃, ← w₂.ends a, ← a₆]
    exact (after_snoc' (w := mem a) _).trans (congrArg (next O a · _) (List.foldl_append ..))
  obtain ⟨g, a₇, fk⟩ : ∃ g : Fin 2 → Party duo, (∀ a, crew.after O flat 0 a (l a) = g a) ∧ ∀ a, (g a).one = y₁ ∧
      (g a).runKey = (x₄ a).runKey ∧ (g a).got = (x₄ a).got ∧ (g a).view = (x₆ a).view ∧ (g a).phase = .done :=
    ⟨_, a₇, fun a => ⟨(q₆ a).1, (q₆ a).2.1, (q₆ a).2.2, rfl, rfl⟩⟩
  have lt {a k} (q : k <+: p a) (h : Past1 ((mem a).after O flat 0 k)) : False := by
    have := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl q).one h).1
    simp [Past1, Past2, Past3, (last a).1] at this
  have mid {a m b} (hm : m ++ [b] <+: l a) (ph : (crew.after O flat 0 a m).phase = .middle) :
      crew.after O flat 0 a m = u a ∧ b = b₁ ∨ crew.after O flat 0 a m = y₂ a ∧ b = sealMsg [] ∨ crew.after O flat 0 a m = y₃ a ∧ b = b₃ ∨
        crew.after O flat 0 a m = y₄ a ∧ b = sealMsg (ofFn o.rho) ∨ crew.after O flat 0 a m = y₅ a ∧ b = sealMsg tv := by
    rcases snoc_prefix hm with hm | ⟨_ | ⟨_, U⟩, rfl, e⟩; rotate_left
    · exact .inr (.inr (.inr (.inr ⟨by rw [List.append_nil, a₅], (List.cons_prefix_cons.1 e).1⟩)))
    · obtain rfl := (List.cons_prefix_cons.1 e).1
      have := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl (m := n a ++ [sealMsg tv])
        (l := n a ++ sealMsg tv :: U) ⟨U, by simp⟩).key
        (.inl (congrArg Party.phase (a₆ a)))).1
      rcases this with h | h | h | h <;> cases ph.symm.trans h
    rcases snoc_prefix hm with e | ⟨U, rfl, e⟩
    · rw [ep] at e
      refine (lt (k := m) ?_ (.inl ph)).elim
      rcases List.prefix_concat_iff.1 e with e | e
      · rw [(List.append_inj' e rfl).1]
      · exact (List.prefix_append ..).trans e
    · rcases four e with ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨rfl, q⟩
      exacts [.inl ⟨a₁ a, q⟩, .inr (.inl ⟨a₂ a, q⟩), .inr (.inr (.inl ⟨a₃ a, q⟩)), .inr (.inr (.inr (.inl ⟨a₄ a, q⟩)))]
  let X : Fin 6 → List Bytes := ![[ofFn (0 : Dig), y₁.dg], [ofFn (enc 1), b₁], [ofFn (enc 2), []], [ofFn (enc 3), b₃],
    [ofFn (enc 4), (ofFn fun _ : Fin 2 => ofFn o.rho).flatMap three], [ofFn (enc 5), (ofFn fun _ : Fin 2 => tv).flatMap three]]
  have kinds {x} (h : Extends O flat 0 crew ∅ l x) : ∃ k, x = X k := by
    obtain ⟨a, -, m, b, hm, ph | ⟨ph, ps⟩, rfl⟩ := h
    · rw [Party.taken, if_neg (by simp [ph])]
      rcases mid hm ph with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e]
      · erw [nu, gu]; exact ⟨1, rfl⟩
      · erw [(st a).2.1.1, (st a).2.2.1.1]; exact ⟨2, rfl⟩
      · erw [(st a).2.1.2.1, (st a).2.2.1.2.1]; exact ⟨3, rfl⟩
      · erw [(st a).2.1.2.2.1, (st a).2.2.1.2.2.1]
        refine ⟨4, ?_⟩
        simp only [tailR, List.length_map]
        rw [read_seal _ (by simp)]
        rfl
      · obtain ⟨k, q⟩ := n₅ a
        erw [q, (st a).2.2.1.2.2.2]
        refine ⟨5, ?_⟩
        simp only [List.length_map]
        rw [read_seal _ (by omega)]
        rfl
    · have left := after_snoc' (w := mem a) m ▸ pass_leaves (K := flat) (w := mem a) rfl ph ps
      rw [show l a = pre a ++ _ from List.append_assoc ..] at hm
      rcases snoc_prefix hm with e | ⟨U, rfl, -⟩
      · rw [ep] at e
        rcases List.prefix_concat_iff.1 e with e | e
        · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
          obtain rfl := List.singleton_injective e'
          rw [Party.taken, if_pos ph]
          exact ⟨0, congrArg₂ (fun a b => [a, b]) (dp a) (congrArg Helper.dg (last a).2.1)⟩
        · exact (lt e left).elim
      · have := ((later (O := O) (K := flat) (raw := 0) (w := mem a) (j := a) rfl (List.prefix_append (pre a) U)).one
          (.inl ((congrArg Party.phase (hpre a)).trans (pu a).1))).1
        rcases this with h | h | h | h | h <;> cases ph.symm.trans h
  have dX (k : Fin 6) : O.digest (label "keygen-common") (X k) = enc (k + 1) := by
    fin_cases k <;> refine (dig ..).trans ?_
    · rfl
    all_goals rw [number_enc (by norm_num)]
  have ef : (fun a => Party.first O (mem a) (crew.after O flat 0 a (l a)) a) = fun a => Party.first O (mem a) (x₄ a) a :=
    _root_.funext fun a => first_eq (w := mem a) ((congrArg Party.runKey (a₇ a)).trans (fk a).2.1)
  refine ⟨O, flat, 0, crew, l, n, fun _ => ms 7, fun a m hm ph => fz a _ fun q => ?_, ⟨fun x x' h h' e => ?_, fun a _ => ?_, ?_⟩,
    fun a _ m b s hm => ?_, fun a e => ⟨List.prefix_append .., ?_⟩, fun a => ?_⟩
  · suffices (crew.after O flat 0 a m).got = (x₄ a).got from this ▸ z₄ a q
    obtain ⟨Z, e⟩ := hm
    cases Z with
    | nil => rw [show m = l a by simpa using e, a₇]; exact (fk a).2.2.1
    | cons b Z =>
      rcases mid (b := b) ⟨Z, by simpa using e⟩ ph with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      exacts [(ru a).2, (st a).2.2.2.1.1.2.2.trans (ru a).2, (st a).2.2.2.1.2.1.2.2.trans (ru a).2, (st a).2.2.2.1.2.2.1.2.2.trans (ru a).2,
        (st a).2.2.2.1.2.2.2.2.2.trans (ru a).2]
  · obtain ⟨k, rfl⟩ := kinds h
    obtain ⟨k', rfl⟩ := kinds h'
    have := congrArg (number <| ofFn ·) ((dX k).symm.trans (e.trans (dX k')))
    simp only [number_enc (show k.val + 1 < 2 ^ 32 by omega), number_enc (show k'.val + 1 < 2 ^ 32 by omega)] at this
    rw [show k = k' from Fin.ext (by omega)]
  · exact ((congrArg Party.one (a₇ a)).trans ((fk a).1.trans (t₁.all a))).trans
      (congrArg (Part.after O · _) (congrFun ef a).symm)
  · erw [ef]
    exact f₁.2.2
  · intro y wt _ e _
    have ws := wt.2
    rcases mid hm wt.1 with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp only [y] at ws ⊢ <;> rw [q] at ws ⊢
    · erw [nu] at ws; exact ws.elim
    · erw [(st a).2.1.1] at ws
      refine ⟨pre e ++ [b₁], ((List.prefix_append_right_inj _).2 ⟨_, rfl⟩).trans (List.prefix_append (n e) _), ?_⟩
      rw [a₂]
      exact ⟨⟨(st e).2.2.2.2.1.1, by erw [(st e).2.1.1]; exact ws⟩, (st a).2.2.1.1.trans (st e).2.2.1.1.symm,
        fun _ _ _ _ n => by cases (st e).2.1.1.symm.trans n⟩
    · erw [(st a).2.1.2.1] at ws; exact ws.elim
    · erw [(st a).2.1.2.2.1] at ws
      refine ⟨pre e ++ [b₁, sealMsg [], b₃], ((List.prefix_append_right_inj _).2 ⟨_, rfl⟩).trans (List.prefix_append (n e) _), ?_⟩
      rw [a₄]
      refine ⟨⟨(st e).2.2.2.2.1.2.1, by erw [(st e).2.1.2.2.1]; exact (ws.trans (st a).2.2.2.2.2.1).trans (st e).2.2.2.2.2.1.symm⟩,
        (st a).2.2.1.2.2.1.trans (st e).2.2.1.2.2.1.symm, fun v k L t n rd => ?_⟩
      obtain rfl := (Plan.sealed.inj ((st e).2.1.2.2.1.symm.trans n)).1
      rw [List.length_map, read_seal _ (by simp)] at rd
      cases rd
      rw [List.map_map]; exact (List.map_id _).symm
    · obtain ⟨_, qa⟩ := n₅ a
      obtain ⟨_, qe⟩ := n₅ e
      erw [qa] at ws
      refine ⟨n e, List.prefix_append .., ?_⟩
      rw [a₅]
      refine ⟨⟨(st e).2.2.2.2.1.2.2, by erw [qe]; exact (ws.trans (st a).2.2.2.2.2.2.1).trans (st e).2.2.2.2.2.2.1.symm⟩,
        (st a).2.2.1.2.2.2.trans (st e).2.2.1.2.2.2.symm, fun v k L t n rd => ?_⟩
      obtain rfl := (Plan.sealed.inj (qe.symm.trans n)).1
      rw [List.length_map, read_seal _ (by omega)] at rd
      cases rd
      rw [List.map_map]; exact (List.map_id _).symm
  · rw [a₅, a₅]
    refine ⟨⟨(st a).2.2.2.2.1.2.2, by erw [(st a).2.1.2.2.2]; exact (st a).2.2.2.2.2.2.1.symm⟩, (st a).2.2.1.2.2.2.trans (st e).2.2.1.2.2.2.symm,
      fun δ' h => ?_⟩
    rwa [(st a).2.2.2.2.2.2.2.1 δ' h]
  · rw [a₇]
    refine ⟨(fk a).2.2.2.2, fz a _ fun q => (fk a).2.2.1 ▸ z₄ a q, fun δ' h => ?_⟩
    rwa [(st a).2.2.2.2.2.2.2.1 δ' (c₆ a δ' ((fk a).2.2.2.1 ▸ h))]
end Refine.GyreHelpedBatch.Witness.Crew
