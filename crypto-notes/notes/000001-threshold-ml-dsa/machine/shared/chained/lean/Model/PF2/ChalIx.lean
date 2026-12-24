import Model.PF2.ChalIxC
/-! The law of terms and keys at a challenge. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws prodF key10 tab

theorem al_mass : (draws unifP 0 7680).mass = 1 := PF.draws_mass unifP_massL _ _
theorem swap_avg {α β γ δ : Type} {a : Dist α} {b : Dist β} {c : Dist γ} {d : Dist δ} (ma : a.mass = 1) (mb : b.mass = 1)
    (mc : c.mass = 1) (md : d.mass = 1) {x y : Rat} (S : α → β → γ → δ → Rat)
    (h1 : ∀ k w, x = a.E fun u => b.E fun v => S u v k w) (h2 : ∀ u v, y = c.E fun k => d.E fun w => S u v k w) : x = y := by
  refine ((PF.E_one mc _).symm.trans (E_congr _ fun κ => (PF.E_one md _).symm.trans (E_congr _ fun w => h1 κ w))).trans ?_
  refine Eq.trans ?_ ((E_congr _ fun al => (E_congr _ fun lt => (h2 al lt).symm).trans (PF.E_one mb _)).trans (PF.E_one ma _))
  refine (E_congr _ fun κ => E_comm _ _ _).trans ((E_comm _ _ _).trans (E_congr _ fun al => ?_))
  exact (E_congr _ fun κ => E_comm _ _ _).trans (E_comm _ _ _)
theorem at_map (g : ChalIxIn) (js : Option Nat) {H : List Id} (f : Id → List FP × List Y) {l : Id} (hl : l ∈ H) :
    Gt.at ⟨g, js, H.map fun i => (i, f i)⟩ l = f l := by
  unfold Gt.at
  induction H with
  | nil => cases hl
  | cons a H ih =>
    by_cases c : a = l
    · subst c; simp
    · have := ih ((List.mem_cons.1 hl).resolve_left fun e => c e.symm)
      simpa [List.find?_cons, c] using this

section
variable (H : List Id) (g : ChalIxIn) (p : Nat) (bs : List FP) (G : (Id → List FP) → (Id → Nat → List FP) → Rat)
  (vals : Id → List FP → List Y)
def places : List (Id × Nat) := H.flatMap fun i => (List.range 6).map (i, ·)
theorem mem_places (x : Id × Nat) : x ∈ places H ↔ x.1 ∈ H ∧ x.2 < 6 := by
  obtain ⟨i, j⟩ := x
  simp only [places, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨a, ha, b, hb, e1, e2⟩ => ⟨e1 ▸ ha, e2 ▸ hb⟩, fun h => ⟨i, h.1, j, h.2, rfl, rfl⟩⟩
noncomputable def lhs (al : Nat → FP) (lt : Ix → FP) : Rat :=
  G (fun i => if i ∉ H then [] else tab (60 * g.m) (tm H g p bs al lt i))
    fun i j => if i ∈ H ∧ j < 6 then tab 10 fun e => g.xv i (10 * j + e) + xiOf H p lt i (10 * j + e) else []
noncomputable def gt (κ : Id × Nat → List FP) : Gt :=
  ⟨g, firstChalIx bs, match firstChalIx bs with | some j => H.map fun i => (i, κ (i, j), vals i (κ (i, j))) | none => []⟩
noncomputable def rhs (κ : Id × Nat → List FP) (u : Id → Fin 7680 → FP) : Rat :=
  G (fun i => if i ∉ H then [] else tab (60 * g.m) fun e =>
    if i = H.headD 0 ∧ firstChalIx bs = some (e % 60 / 10) then
      (match H.find? fun l => g.pos l = e / 60 with
        | some l => ((gt H g bs vals κ).at l).1.getD (e % 10) 0 - g.xv l (e % 60) | none => 0) - MM.lsum H.tail fun l => ofFin (u l) 0 e
    else ofFin (u i) 0 e) fun i j => κ (i, j)
def etaOf (κ : Id × Nat → List FP) (i : Id) (e : Nat) : FP := (κ (i, e / 10)).getD (e % 10) 0
end

section
variable {i0 i1 : Id} {tl : List Id} {g : ChalIxIn} {p : Nat} {bs : List FP} (hn : (i0 :: tl).Nodup) (h1 : i1 ∈ tl) (ok : g.Ok (i0 :: tl))
  (hp : p < 32) (hl : bs.length ≤ 6) (hb : ∀ b ∈ bs, b = 0 ∨ b = 1) (G : (Id → List FP) → (Id → Nat → List FP) → Rat)
  (vals : Id → List FP → List Y)
include hn h1 ok hp hl hb
theorem shifted (al : Nat → FP) (lt : Ix → FP) (κ : Id × Nat → List FP) (w : Id → Fin 7680 → FP) :
    lhs (i0 :: tl) g p bs G (fun e => al e + mv (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ) e)
        (bump i0 i1 p (dl (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ)) (etaOf κ) lt) =
      rhs (i0 :: tl) g bs G vals (fun x => if x ∈ places (i0 :: tl) then
          tab 10 fun e => (κ x).getD e 0 + (g.xv x.1 (10 * x.2 + e) + xiOf (i0 :: tl) p lt x.1 (10 * x.2 + e)) else [])
        fun i e => w i e + tm (i0 :: tl) g p bs al lt i e := by
  have hm := ok.1
  unfold lhs rhs
  congr 1
  · funext i
    split
    · rfl
    · next hi =>
      have hi : i ∈ i0 :: tl := Classical.not_not.1 hi
      refine tab_ext fun e he => ?_
      have e4 : e < 7680 := by omega
      have of : ∀ l, ofFin (fun e : Fin 7680 => w l e + tm (i0 :: tl) g p bs al lt l e) 0 e =
          ofFin (w l) 0 e + tm (i0 :: tl) g p bs al lt l e := fun l => by simp only [ofFin, e4, dite_true]
      rw [tm_bump bs hn h1 ok hp _ _ al lt hi he]
      simp only [of, List.headD_cons, List.tail_cons, nu_zero bs hl hb (e % 60 / 10) (by omega)]
      split
      · next c =>
        congr 1
        unfold ownG
        cases hf : (i0 :: tl).find? fun l => g.pos l = e / 60 with
        | none => rfl
        | some l =>
          have hl' := List.mem_of_find?_eq_some hf
          have pl : (l, e % 60 / 10) ∈ places (i0 :: tl) := (mem_places _ _).2 ⟨hl', by show e % 60 / 10 < 6; omega⟩
          simp only [gt, c.2]
          rw [at_map g _ (fun i => (_, vals i _)) hl']
          simp only [pl, if_true]
          rw [getD_tab _ _ _ (show e % 10 < 10 by omega), show 10 * (e % 60 / 10) + e % 10 = e % 60 by omega]
          unfold etaOf
          rw [show e % 60 % 10 = e % 10 by omega]
          grind
      · rfl
  · funext i j
    simp only [mem_places]
    split
    · next c =>
      refine tab_ext fun e he => ?_
      rw [xi_bump hn h1 hp _ lt _ c.1 (show 10 * j + e < 60 by omega)]
      unfold etaOf
      rw [show (10 * j + e) / 10 = j by omega, show (10 * j + e) % 10 = e by omega]
      grind
    · rfl
omit hn h1 hp hl hb in
theorem lhs_congr (x y : Nat → FP) (h : ∀ e, e < 7680 → x e = y e) (lt : Ix → FP) :
    lhs (i0 :: tl) g p bs G x lt = lhs (i0 :: tl) g p bs G y lt := by
  have hm := ok.1
  unfold lhs
  congr 1; funext i; split
  · rfl
  · exact tab_ext fun e he => by unfold tm; rw [h e (by omega)]
attribute [local irreducible] lhs rhs places unifP tm xiOf mv dl etaOf Dist.E
theorem chalIx_core : ((draws unifP 0 7680).E fun al => (unifT (Ix → FP)).E fun lt => lhs (i0 :: tl) g p bs G (fun e => (al e : FP)) lt) =
    (prodF (fun _ => key10) (fun _ => []) (places (i0 :: tl))).E fun κ => (unifT (Id → Fin 7680 → FP)).E fun u =>
      rhs (i0 :: tl) g bs G vals κ u := by
  refine swap_avg al_mass PF.unifT_mass (prodF_mass (fun _ => []) (fun _ => key10_massG) (places (i0 :: tl))) PF.unifT_mass
    (fun (al : Nat → Nat) lt κ (w : Id → Fin 7680 → FP) =>
      lhs (i0 :: tl) g p bs G (fun e => (al e : FP) + mv (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ) e)
        (bump i0 i1 p (dl (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ)) (etaOf κ) lt)) (fun κ w => ?_) fun al lt => ?_
  · refine (draws_shift 7680 (mv (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ))
      (fun al => (unifT (Ix → FP)).E fun lt => lhs (i0 :: tl) g p bs G al lt)
      fun x y h => E_congr _ fun lt => lhs_congr ok G x y h lt).trans (E_congr _ fun al => ?_)
    exact (fun_shift (fun x : Ix => amt i0 i1 p (dl (i0 :: tl) g bs (fun i => ofFin (w i) 0) (etaOf κ)) (etaOf κ)
      x.2.2.1 x.2.2.2.1 x.2.2.2.2.val) _).symm
  · refine (prodF_shift (fun _ : Id × Nat => key10) (fun _ => []) (places (i0 :: tl))
      (fun x y => tab 10 fun e => y.getD e 0 + (g.xv x.1 (10 * x.2 + e) + xiOf (i0 :: tl) p lt x.1 (10 * x.2 + e)))
      (fun x _ => key10_shift fun e => g.xv x.1 (10 * x.2 + e) + xiOf (i0 :: tl) p lt x.1 (10 * x.2 + e)) _).trans (E_congr _ fun κ => ?_)
    refine (fun2_shift (fun (i : Id) (e : Fin 7680) => tm (i0 :: tl) g p bs (fun e => (al e : FP)) lt i e.val) _).symm.trans ?_
    refine E_congr _ fun w => Eq.trans ?_ (shifted hn h1 ok hp hl hb G vals (fun e => (al e : FP)) lt κ w).symm
    refine congrArg (fun k => rhs (i0 :: tl) g bs G vals k _) (funext fun x => ?_)
    by_cases c : x ∈ places (i0 :: tl)
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
end

theorem chalIx : StChalIx := by
  intro B g p bs G hn h2 ok hp hl hb vals
  obtain ⟨f, K, H, xk, d, lt0⟩ := B
  match H, hn, h2, ok with
  | i0 :: i1 :: tl, hn, _, ok =>
    have := chalIx_core (i1 := i1) hn (by simp) ok hp hl hb G vals
    simp only [idealTerms, E_map]
    unfold lhs rhs places at this
    exact this

end E2E.PF2
