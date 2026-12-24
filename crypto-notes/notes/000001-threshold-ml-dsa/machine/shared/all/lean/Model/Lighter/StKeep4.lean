import Model.Lighter.StKeep3
/-! Each call has the same law before and after the values are drawn. -/
namespace Lighter.StK
open Skel Sig E2E Classical Skel.Dist Skel.Prog Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
noncomputable def cph : Phase → Dist Ph
  | .fixed l => (each (trialOf k) l).bind fun r => (pl (K.gotOf sb A k) (backOf l (r.map (·.2)))).map fun b =>
      .fixed (r.map (·.1)) (K.resOf k l (r.map (·.2))) b
  | .tested l o => (pl (K.gotOf sb A k) (backOf l o)).map fun b => .tested (K.resOf k l o) b
  | .done => .pure .done
noncomputable def cmp (σ : PS Nonce Phase) : Dist (PS Got Ph) :=
  (pl (K.gotOf sb A k) σ.pool).bind fun p => (each (cph K sb A k) σ.phases).map fun ph => ⟨σ.low, σ.blocks, p, ph⟩
theorem E_cmp (σ : PS Nonce Phase) (G : PS Got Ph → Rat) : (cmp K sb A k σ).E G =
    (pl (K.gotOf sb A k) σ.pool).E fun p => (each (cph K sb A k) σ.phases).E fun ph => G ⟨σ.low, σ.blocks, p, ph⟩ := by
  simp only [cmp, E_bind, E_map]
theorem cph_mass : ∀ φ, (cph K sb A k φ).mass = 1
  | .fixed l => PF.mass_bind (each_mass (trialOf_mass k) l) fun _ => by rw [PF.mass_map]; exact pl_mass (got_mass K sb A k) _
  | .tested l o => by rw [cph, PF.mass_map]; exact pl_mass (got_mass K sb A k) _
  | .done => by simp [cph, mass]
theorem at_set {l : List Phase} {p : Nat} (hp : p < l.length) {φ : Phase} {r : List Ph} (hr : (each (cph K sb A k) (l.set p φ)).Supp r) (b : Ph) :
    (r.set p b)[p]? = some b := List.getElem?_set_self (by rw [(each_supp hr).1, List.length_set]; exact hp)
theorem set_same {l : List Phase} {p : Nat} {φ : Phase} (h : l[p]? = some φ) : l.set p φ = l := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [← e, List.set_getElem_self]
theorem keys_gen {α β : Type} {g : α → Dist β} {p : Pool α} {r : Pool β} (h : (pl g p).Supp r) : r.map (·.1) = p.map (·.1) := by
  induction p generalizing r with
  | nil => have e : r = [] := supp_pure h; rw [e]; rfl
  | cons e p ih =>
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨r', hr, rfl⟩ := supp_map h
    obtain ⟨_, _, rfl⟩ := supp_map hx
    simp only [List.map_cons]
    rw [ih hr]
theorem keys_of {p : Pool Nonce} {r : Pool Got} (h : (pl (K.gotOf sb A k) p).Supp r) : r.map (·.1) = p.map (·.1) := keys_gen h
theorem look_keys {α β : Type} (j : Nat × Nat) : ∀ (p : Pool α) (r : Pool β), r.map (·.1) = p.map (·.1) →
    (r.lookup j).isSome = (p.lookup j).isSome ∧ (r.filter (·.1 ≠ j)).map (·.1) = (p.filter (·.1 ≠ j)).map (·.1)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (i, a) :: p, (i', b) :: r, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := look_keys j p r h
    simp only [List.lookup_cons, List.filter_cons]
    refine ⟨by cases j == i' <;> simp [h1], ?_⟩
    split
    · simp only [List.map_cons, h2]
    · exact h2
theorem take_keys {α β : Type} : ∀ (js : List (Nat × Nat)) (p : Pool α) (r : Pool β), r.map (·.1) = p.map (·.1) →
    (takeAll js r).isSome = (takeAll js p).isSome
  | [], _, _, _ => rfl
  | j :: l, p, r, h => by
    obtain ⟨h1, h2⟩ := look_keys j p r h
    have h3 := take_keys l _ _ h2
    simp only [takeAll]
    cases e : p.lookup j <;> cases e' : r.lookup j <;> simp only [e, e', Option.isSome_none, Option.isSome_some, reduceCtorEq] at h1 <;>
      simp only [Option.bind_none, Option.bind_some, Option.isSome_map, Option.isSome_none, h3]
theorem take_none {js : List (Nat × Nat)} {p : Pool Nonce} {r : Pool Got} (e : takeAll js p = none) (h : (pl (K.gotOf sb A k) p).Supp r) :
    takeAll js r = none := by
  have := take_keys js p r (keys_of K sb A k h)
  rw [e] at this
  simpa using this
theorem take_some {js : List (Nat × Nat)} {p : Pool Nonce} {r : Pool Got} {x} (e : takeAll js p = some x) (h : (pl (K.gotOf sb A k) p).Supp r) :
    ∃ y, takeAll js r = some y := by
  have := take_keys js p r (keys_of K sb A k h)
  rw [e] at this
  exact Option.isSome_iff_exists.1 this
def Goal (σ : PS Nonce Phase) (q : CallS) (G : AnsS × PS Got Ph → Rat) : Prop :=
  (K.stepP sb A k true σ q).E (fun r => (cmp K sb A k r.2).E fun s' => G (r.1, s')) = (cmp K sb A k σ).E fun s' => (K.stepK sb A k none s' q).E G
attribute [local irreducible] ysLaw gotOf trialOf unifNat Row.blockLaw prodF Row.rounded pl each step
/-- The kind of a phase is kept. -/
def kind : Option Phase → Option Ph → Prop
  | some (.fixed _), some (.fixed ..) => True
  | some (.tested ..), some (.tested ..) => True
  | some .done, some .done => True
  | none, none => True
  | _, _ => False
theorem kind_of {l : List Phase} {r : List Ph} (h : (each (cph K sb A k) l).Supp r) (p : Nat) : kind l[p]? r[p]? := by
  obtain ⟨h1, h2⟩ := each_supp h
  cases e : l[p]? with
  | none => rw [List.getElem?_eq_none_iff.2 (h1 ▸ List.getElem?_eq_none_iff.1 e)]; trivial
  | some φ =>
    obtain ⟨b, e', hb⟩ := h2 p φ e
    rw [e']
    cases φ with
    | fixed l => obtain ⟨_, _, hb⟩ := supp_bind hb; obtain ⟨_, _, z⟩ := supp_map hb; rw [z]; trivial
    | tested l o => obtain ⟨_, _, z⟩ := supp_map hb; rw [z]; trivial
    | done => rw [supp_pure hb]; trivial
theorem g_test (σ p G) : Goal K sb A k σ (.test p) G := by
  simp only [Goal, stepP, stepK, inner, E_pure]
  split
  · rename_i l e
    simp only [E_map, E_cmp]
    rw [E_comm (each (trialOf k) l)]
    refine E_congr _ fun pool => ?_
    conv => rhs; rw [← set_same e]
    have hp : p < σ.phases.length := (List.getElem?_eq_some_iff.1 e).1
    rw [each_set _ (cph_mass K sb A k .done) (.fixed l) _ p hp]
    simp only [cph, E_bind, E_map]
    refine E_congr _ fun r => ?_
    rw [each_set _ (cph_mass K sb A k .done) (.tested l _) _ p hp]
    simp only [cph, E_map]
    refine E_congr _ fun b => E_congr_supp fun t ht => ?_
    simp only [at_set K sb A k hp ht, List.set_set]
  · rename_i hn
    simp only [E_pure, E_cmp]
    refine E_congr _ fun pool => E_congr_supp fun r hr => ?_
    have := kind_of K sb A k hr p
    split
    · rename_i e
      rw [e] at this
      cases e' : σ.phases[p]? with
      | none => rw [e'] at this; cases this
      | some φ => cases φ with
        | fixed l => exact absurd e' (hn l)
        | _ => rw [e'] at this; cases this
    · rfl
theorem g_rel (σ p G) : Goal K sb A k σ (.release p) G := by
  simp only [Goal, stepP, stepK, inner, E_pure]
  split
  · rename_i l o e
    simp only [E_pure, E_cmp, pl_append]
    rw [E_comm (pl (K.gotOf sb A k) (backOf l o))]
    refine E_congr _ fun pool => ?_
    conv => rhs; rw [← set_same e]
    have hp : p < σ.phases.length := (List.getElem?_eq_some_iff.1 e).1
    rw [each_set _ (cph_mass K sb A k .done) (.tested l o) _ p hp]
    simp only [cph, E_map]
    refine E_congr _ fun b => ?_
    rw [each_set _ (cph_mass K sb A k .done) .done _ p hp]
    simp only [cph, E_pure]
    refine E_congr_supp fun t ht => ?_
    simp only [at_set K sb A k hp ht, List.set_set]
  · rename_i hn
    simp only [E_pure, E_cmp]
    refine E_congr _ fun pool => E_congr_supp fun r hr => ?_
    have := kind_of K sb A k hr p
    split
    · rename_i e
      rw [e] at this
      cases e' : σ.phases[p]? with
      | none => rw [e'] at this; cases this
      | some φ => cases φ with
        | tested l o => exact absurd e' (hn l o)
        | _ => rw [e'] at this; cases this
    · rfl
end Lighter.StK
