import Model.Lighter.StKeep1
/-! One phase: trials at Test against values kept from Sample. -/
namespace Lighter.StK
open Skel Sig E2E Classical Skel.Dist Skel.Prog Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
abbrev Tl := List (Nat × Nat) × Option (Nat × Bool × Vq) × Pool Got
theorem trialOf_mass (e : Ent) : (trialOf k e).mass = 1 := Row.trial_mass _ _ _
attribute [local irreducible] ysLaw unifNat Row.trial
theorem E_got (n : Nonce) (H : Got → Rat) : (K.gotOf sb A k n).E H = ysLaw.E fun ys => match K.select sb ys with
    | none => H ⟨K.abar A n.y, ys, (0, 0), none⟩
    | some c => (trialOf k ((0, 0), n, c)).E fun r => H ⟨K.abar A n.y, ys, r.1, K.outOf k.s n.y c r.2⟩ := by
  unfold gotOf
  rw [E_bind]
  refine E_congr _ fun ys => ?_
  cases K.select sb ys with
  | none => exact E_pure _ _
  | some c => exact E_map _ _ _
theorem got_mass (n : Nonce) : (K.gotOf sb A k n).mass = 1 := by
  unfold mass
  rw [E_got]
  refine Eq.trans (E_congr (g := fun _ => 1) _ fun ys => ?_) (PF.E_one ysLaw_mass 1)
  cases K.select sb ys with
  | none => rfl
  | some c => exact PF.E_one (trialOf_mass k _) 1
theorem got_w {n : Nonce} {g : Got} (h : (K.gotOf sb A k n).Supp g) : g.w = K.abar A n.y := by
  unfold gotOf at h
  obtain ⟨ys, _, h⟩ := supp_bind h
  split at h
  · rw [supp_pure h]
  · obtain ⟨_, _, e⟩ := supp_map h; rw [e]
noncomputable def tail : Bool → Nat → List Ent → Dist Tl
  | _, _, [] => .pure ([], none, [])
  | true, j, e :: l => (trialOf k e).bind fun r => (tail r.2.isNone (j + 1) l).map fun t =>
      (r.1 :: t.1, if r.2.isSome then (K.outOf k.s e.2.1.y e.2.2 r.2).map (j, ·) else t.2.1, t.2.2)
  | false, j, e :: l => (trialOf k e).bind fun r => (K.gotOf sb A k e.2.1).bind fun g => (tail false (j + 1) l).map fun t =>
      (r.1 :: t.1, t.2.1, (e.1, g) :: t.2.2)
theorem tail_mass : ∀ (l : List Ent) (b : Bool) (j : Nat), (tail K sb A k b j l).mass = 1
  | [], b, j => by cases b <;> simp [tail, mass]
  | e :: l, true, j => PF.mass_bind (trialOf_mass k e) fun _ => by rw [PF.mass_map]; exact tail_mass l _ _
  | e :: l, false, j => PF.mass_bind (trialOf_mass k e) fun _ => PF.mass_bind (got_mass K sb A k _) fun _ => by
    rw [PF.mass_map]; exact tail_mass l _ _
theorem tail_false : ∀ (l : List Ent) (j : Nat) (F : Tl → Rat), (tail K sb A k false j l).E F = (each (trialOf k) l).E fun r =>
    (pl (K.gotOf sb A k) (l.map fun e => (e.1, e.2.1))).E fun b => F (r.map (·.1), none, b)
  | [], j, F => by simp only [tail, E_pure, E_nil, List.map_nil, pl_nil]
  | e :: l, j, F => by
    simp only [tail, E_bind, E_map, E_cons, List.map_cons, pl_cons]
    refine E_congr _ fun r => ?_
    rw [E_comm (each (trialOf k) l)]
    exact E_congr _ fun g => tail_false l (j + 1) fun t => F (r.1 :: t.1, t.2.1, (e.1, g) :: t.2.2)
theorem res_some (e : Ent) (l : List Ent) (s : Bool) (o : List (Option Bool)) :
    K.resOf k (e :: l) (some s :: o) = (K.outOf k.s e.2.1.y e.2.2 (some s)).map (0, ·) ∧
      backOf (e :: l) (some s :: o) = l.map fun e => (e.1, e.2.1) := by
  simp [resOf, backOf, List.findIdx_cons]
theorem res_none (e : Ent) (l : List Ent) (o : List (Option Bool)) :
    K.resOf k (e :: l) (none :: o) = (K.resOf k l o).map (fun x => (x.1 + 1, x.2)) ∧ backOf (e :: l) (none :: o) = backOf l o := by
  refine ⟨?_, by simp [backOf, List.findIdx_cons]⟩
  simp only [resOf, List.findIdx_cons, Option.isSome_none, Bool.false_eq_true, if_false, List.getElem?_cons_succ, List.getD_cons_succ]
  cases l[o.findIdx (·.isSome)]? with
  | none => rfl
  | some e' => simp only [Option.bind_some, Option.map_map]; rfl
theorem tail_true : ∀ (l : List Ent) (j : Nat) (F : Tl → Rat), (tail K sb A k true j l).E F = (each (trialOf k) l).E fun r =>
    (pl (K.gotOf sb A k) (backOf l (r.map (·.2)))).E fun b => F (r.map (·.1), (K.resOf k l (r.map (·.2))).map fun x => (j + x.1, x.2), b)
  | [], j, F => by simp [tail, E_nil, backOf, resOf, pl_nil]
  | e :: l, j, F => by
    simp only [tail, E_bind, E_map, E_cons, List.map_cons]
    refine E_congr _ fun r => ?_
    obtain ⟨v, o⟩ := r
    cases o with
    | some s =>
      simp only [Option.isNone_some, Option.isSome_some, if_true, (res_some K k e l s _).1, (res_some K k e l s _).2, Option.map_map]
      rw [tail_false]
      rfl
    | none =>
      simp only [Option.isNone_none, Option.isSome_none, Bool.false_eq_true, if_false, (res_none K k e l _).1, (res_none K k e l _).2, Option.map_map]
      rw [tail_true l (j + 1)]
      refine E_congr _ fun r => E_congr _ fun b => ?_
      have : (fun x : Nat × Bool × Vq => (j + 1 + x.1, x.2)) = ((fun x => (j + x.1, x.2)) ∘ fun x : Nat × Bool × Vq => (x.1 + 1, x.2)) := by
        funext x; simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1]
      rw [this]

abbrev Fn := List Y → Table Bytes Y → Option Tl → Rat
noncomputable def after (live : Bool) (j : Nat) (l : List Pos) (ns : List Nonce) (F : Fn) (r : List (Y × Option Two) × Table Bytes Y) : Rat :=
  match r.1.mapM (·.2) with
  | none => F (r.1.map (·.1)) r.2 none
  | some cs => (tail K sb A k live j ((l.map fun p => (p.1, p.2.1)).zip (ns.zip cs))).E fun t => F (r.1.map (·.1)) r.2 (some t)
theorem after_const (live j l ns) (F : List Y → Table Bytes Y → Rat) (r) :
    after K sb A k live j l ns (fun d τ _ => F d τ) r = F (r.1.map (·.1)) r.2 := by
  unfold after
  cases r.1.mapM (·.2) with
  | none => rfl
  | some cs => exact PF.E_one (tail_mass K sb A k _ _ _) _
theorem after_none (live j l ns) (F : Fn) (d : Y) (r : List (Y × Option Two) × Table Bytes Y) :
    after K sb A k live j l ns F ((d, none) :: r.1, r.2) = F (d :: r.1.map (·.1)) r.2 none := by
  simp [after, List.mapM_cons]
theorem after_live (j p l n ns) (F : Fn) (d : Y) (c : Two) (r : List (Y × Option Two) × Table Bytes Y) :
    after K sb A k true j (p :: l) (n :: ns) F ((d, some c) :: r.1, r.2) = (trialOf k ((0, 0), n, c)).E fun x =>
      after K sb A k x.2.isNone (j + 1) l ns (fun ds τ t => F (d :: ds) τ (t.map fun t =>
        (x.1 :: t.1, if x.2.isSome then (K.outOf k.s n.y c x.2).map (j, ·) else t.2.1, t.2.2))) r := by
  simp only [after, List.mapM_cons, List.map_cons]
  cases r.1.mapM (·.2) with
  | none => exact (PF.E_one (trialOf_mass k _) _).symm
  | some cs =>
    show (tail K sb A k true j (((p.1, p.2.1), n, c) :: _)).E _ = _
    simp only [tail, E_bind, E_map, Option.map_some]
    rfl
theorem after_dead (j p l n ns) (F : Fn) (d : Y) (c : Two) (r : List (Y × Option Two) × Table Bytes Y) :
    after K sb A k false j (p :: l) (n :: ns) F ((d, some c) :: r.1, r.2) = (unifNat 𝐩ₙ).E fun v => (unifNat 𝐩ₙ).E fun v' =>
      (K.gotOf sb A k n).E fun g => after K sb A k false (j + 1) l ns (fun ds τ t => F (d :: ds) τ (t.map fun t =>
        ((v, v') :: t.1, t.2.1, ((p.1, p.2.1), g) :: t.2.2))) r := by
  have u : (unifNat 𝐩ₙ).mass = 1 := unifNat_mass (by decide)
  simp only [after, List.mapM_cons, List.map_cons]
  cases r.1.mapM (·.2) with
  | none =>
    show F (d :: r.1.map (·.1)) r.2 none = _
    simp only [Option.map_none, PF.E_one (got_mass K sb A k n), PF.E_one u]
  | some cs =>
    show (tail K sb A k false j (((p.1, p.2.1), n, c) :: _)).E _ = _
    simp only [tail, E_bind, E_map, Option.map_some]
    exact Row.trial_fst _ _ _ fun v => (K.gotOf sb A k n).E fun g =>
      (tail K sb A k false (j + 1) ((l.map fun p => (p.1, p.2.1)).zip (ns.zip cs))).E fun t =>
        F (d :: r.1.map (·.1)) r.2 (some (v :: t.1, t.2.1, ((p.1, p.2.1), g) :: t.2.2))
end Lighter.StK
