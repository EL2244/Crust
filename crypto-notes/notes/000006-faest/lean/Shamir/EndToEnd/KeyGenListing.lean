import Shamir.Spec.KeyGenListing
import Rep3.Circuit.KeyGen
/-! The listing for key generation at t-of-n is valid. -/
namespace Faest.Shamir.KeyGenProof
open Rep3 hiding keyGenProgram dealListing keyGenFrom keyGenListing KeyGenListingValid generate
open Rep3.KeyGenProof (revealTo cube)
attribute [local irreducible] K.bit K.coord Subfield.proj coinElement
variable {P : Program} {input : (i : Party) → BitVec (P.inputs i)} {coins : BitVec P.coins} {j st : Nat} {drawn : List Nat} {ended : Bool}
  {sched : Scheduler}

theorem aff_foldr {X ι : Type} {R : Quads X} {m} {f : X → ι → GF m} : ∀ {l : List ι}, (∀ i ∈ l, Aff R fun s => f s i) →
    Aff R fun s => l.foldr (fun i acc => f s i + acc) 0
  | [], _ => .const 0
  | _ :: _, h => .add (h _ (.head _)) (aff_foldr fun i hi => h i (.tail _ hi))

theorem aff_bitsK {X : Type} {R : Quads X} {m k} {v : X → Fin k → GF m} (h : ∀ i, Aff R fun s => v s i) :
    Aff R fun s => bitsK (Vector.ofFn (v s)).toList :=
  (Aff.flatMapOver (l := List.finRange k) fun i _ => (h i).val.toBits).congr fun s => by
    rw [show (Vector.ofFn (v s)).toList = (List.finRange k).map (v s) from List.ext_getElem (by simp) (by simp), bitsK, List.flatMap_map]

theorem shares_aff (G : Group) {R : Quads State} {a b c : Sec G.K} {r : Nat → Sec G.K} (ha : Aff R a) (hb : Aff R b) (hc : Aff R c)
    (hr : ∀ d : Fin (G.t - 1), ∀ c : Fin 3, Aff R (r (2 + (3 * d + c)))) :
    Aff R fun σ => allShares (G.shareOf #v[a σ, b σ, c σ] (Vector.ofFn fun d => Vector.ofFn fun c => r (2 + (3 * d + c)) σ)) 0 := by
  refine Aff.flatMapOver fun i _ => aff_bitsK fun e => .add ?_ (aff_foldr fun d _ => ((hr d e).muls (G.point i ^ (d.val + 1))).congr fun σ => by simp)
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) e with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem length_allShares {G : Group} (x y : G.Party → G.Triple) : (allShares x 0).length = (allShares y 0).length := by
  simp only [allShares, ite_true, List.length_flatMap, bitsK_length, Vector.length_toList]

theorem deal (G : Group) (hl : G.C.P.lam = 128) (hs : sched.Sound) (p : Point P G.C.P.lam input coins st drawn ended) {k v}
    (hk : Aff p.R k ∧ k p.s = v) (new : ∀ j ∈ drawn, j = 1 ∨ 2 + 3 * (G.t - 1) ≤ j) (room : 128 * (2 + 3 * (G.t - 1)) ≤ P.coins) :
    let c := element G.C coins
    p.Good (dealListing G sched st k) (· = ⟨[],
      allShares (G.shareOf #v[v, c 0, c 0 ^ 3 + c 0 * v] (Vector.ofFn fun d => Vector.ofFn fun e => c (2 + (3 * d + e))))⟩) := by
  intro c
  have : GF.IsField G.C.P.lam := hl ▸ inferInstance
  have fits (j) (h : j ≠ 1 ∧ j < 2 + 3 * (G.t - 1)) : j ∉ drawn ∧ G.C.P.lam * (j + 1) ≤ P.coins :=
    ⟨fun k => by have := new j k; omega, by rw [hl]; omega⟩
  refine p.draw (by decide) (by simpa only [List.forall_mem_singleton] using fits 0 (by omega)) fun p e₁ =>
    p.compute 1 hs (Nat.le_refl _) fun Γ last e₂ => ?_
  have hk := e₂.keep (e₁.keep hk)
  have hξ : _ ∧ _ = c 0 := e₂.keep (p.coinAt 0 (.head _))
  refine (Holds.mulField hl (by omega) hξ.1 (hξ.1.pow2.add hk.1)).imp fun θ hθ p e₃ =>
    p.draw List.nodup_range' (fun j h => ?_) fun p e₄ => ?_
  · have : 2 ≤ j ∧ j < 2 + 3 * (G.t - 1) := List.mem_range'_1.1 h
    exact ⟨by simpa [show j ≠ 0 by omega] using (fits j (by omega)).1, (fits j (by omega)).2⟩
  have hθ : Aff p.R θ ∧ θ p.s = c 0 ^ 3 + c 0 * v := e₄.keep (e₃.keep ⟨hθ.1.mono, by
    simp only [hθ.2, hξ.2, hk.2]; exact cube (c 0) v⟩)
  have hk := e₄.keep (e₃.keep ⟨hk.1.mono, hk.2⟩)
  have c₀ : _ ∧ _ = c 0 := p.coinAt 0 (List.mem_append_right _ (.head _))
  have hc (d : Fin (G.t - 1)) (e : Fin 3) : _ ∧ _ = c (2 + (3 * d + e)) :=
    p.coinAt (2 + (3 * d + e)) (List.mem_append_left _ (List.mem_range'_1.2 (by omega)))
  refine revealTo p ⟨shares_aff G (r := coinElement G.C.P.lam) hk.1 c₀.1 hθ.1 fun d e => (hc d e).1, rfl⟩
    (fun _ _ => length_allShares ..) fun q _ => q.done (congrArg (Output.mk []) (funext fun i => ?_))
  simp only [hθ.2, hk.2, c₀.2, fun d e => (hc d e).2, List.append_nil]
  by_cases e : i = 0
  · rw [ite_eq_left e, e]
  · rw [ite_eq_right e, allShares, ite_eq_right e]

theorem loop {s T sk n t f records plan} (hl : (faest s T sk).P.lam = 128) (hs : sched.Sound) (hd : (plan.map Stretch.depth).sum = 10) (m : Nat)
    (p : Point P (faest s T sk).P.lam input coins j drawn ended) (en : m = 0 → ended = true)
    (new : ∀ i ∈ drawn, 2 + 3 * (t - 1) ≤ i ∧ i < 2 + 3 * (t - 1) + j)
    (room : 128 * (2 + 3 * (t - 1) + j + m) ≤ P.coins) : p.Good (keyGenFrom s T sk n t f records sched plan j m)
      (· = generate ⟨faest s T sk, n, t, f, records⟩ (element _ coins) ((List.range' j m).map fun k => element _ coins (2 + 3 * (t - 1) + k))) := by
  induction m generalizing j drawn ended with
  | zero => cases en rfl; exact p.done rfl
  | succ m ih =>
    have new' : ∀ i ∈ [2 + 3 * (t - 1) + j] ++ drawn, 2 + 3 * (t - 1) ≤ i ∧ i < 2 + 3 * (t - 1) + (j + 1) :=
      List.forall_mem_cons.2 ⟨by omega, fun j h => by have := new j h; omega⟩
    rw [List.range'_succ, List.map_cons, generate, keyGenFrom]
    refine p.draw (by simp) (List.forall_mem_singleton.2 ⟨fun h => by have := new _ h; omega, by rw [hl]; omega⟩) fun p _ =>
      p.compute 1 hs (Nat.le_refl _) fun Γ last e => ?_
    have hk : _ ∧ _ = element (faest s T sk) coins (2 + 3 * (t - 1) + j) := e.keep (p.coinAt (2 + 3 * (t - 1) + j) (.head _))
    refine (Holds.mulBits (by omega) (hk.1.val.getLsbD 0) (hk.1.val.getLsbD 1) (.const false)).imp fun both hb p e => ?_
    simp only [hk.2, Bool.xor_false] at hb
    have hb := e.keep ⟨hb.1.mono, hb.2⟩
    rw [← hb.2]
    refine p.reveal (hb.1.cons (.const [])) rfl fun v _ q _ => ?_
    by_cases hv : v = [true]
    · rw [ite_eq_left hv]
      refine (ih q (fun _ => rfl) new' (by omega)).imp fun o ho e => ?_
      rw [ho, ite_eq_left (List.cons.inj (e.symm.trans hv)).1, hv]; rfl
    rw [ite_eq_right hv]
    refine q.draw (by decide) (List.forall_mem_singleton.2 ⟨fun h => by have := new' _ h; omega, by rw [hl]; omega⟩) fun q _ => ?_
    have hx : _ ∧ _ = element (faest s T sk) coins 1 := q.coinAt 1 (.head _)
    refine q.reveal (hx.1.val.setWidth _).toBits (by simp only [toBits_length]) fun x _ q _ =>
      q.compute (0 + (plan.map Stretch.rounds).sum) hs (Nat.le_refl _) fun Γ last e => ?_
    have hk : _ ∧ _ = element (faest s T sk) coins (2 + 3 * (t - 1) + j) := e.keep (q.coinAt (2 + 3 * (t - 1) + j) (.tail _ (.head _)))
    refine (Holds.owfCircuit hl hd (by omega) hk.1.val).imp fun y hy q e => ?_
    have hy := e.keep hy
    refine q.reveal hy.1.toBits (by simp only [toBits_length]) fun y' _ q _ =>
      (deal ⟨faest s T sk, n, t, f, records⟩ hl hs q (v := element _ coins (2 + 3 * (t - 1) + j))
        (q.coinAt (2 + 3 * (t - 1) + j) (.tail _ (.head _)))
        (List.forall_mem_cons.2 ⟨.inl rfl, fun j h => .inr (new' j h).1⟩) (by show 128 * (2 + 3 * (t - 1)) ≤ _; omega)).imp
        fun o ho ey ex ev => ?_
    have no : both p.s = false := by simpa [ev] using hv
    simp only [ho, ey, ev, no, hy.2, hk.2, ex, hx.2, ofBits_toBits, List.append_nil, Bool.false_eq_true, ite_false, List.singleton_append]

theorem _root_.Faest.Shamir.keyGenListingValid : KeyGenListingValid := fun s T sk _ t _ _ _ _ retries hl hs hd =>
  Point.start (faest s T sk).P.lam fun _ _ p =>
    (loop hl hs hd (retries + 1) p nofun nofun (Nat.le_of_eq (congrArg (· * (2 + 3 * (t - 1) + (retries + 1))) hl.symm))).imp fun _ h => by
      rw [h, ← List.range_eq_range']; rfl

end Faest.Shamir.KeyGenProof
