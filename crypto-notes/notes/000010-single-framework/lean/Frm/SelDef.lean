import Frm.PreMain
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {K Pt Pk Pp In I V Ch HX HY : Type}

/-- Values are indexed by I. The places in first hold the hidden value. pt is the point of H for the public data, the hidden
value, the input and a counter; adm reads a challenge from an admissible answer; rev names the places that it selects. -/
structure Sel (Pk Pp In I V Ch HX HY : Type) where
  v0 : V
  gen : Dist (I → V)
  pub : (I → V) → Pk
  pre : (I → V) → Dist (Pp × (I → V))
  first : I → Bool
  pt : Pk → Pp → (I → V) → In → Nat → HX
  adm : HY → Option Ch
  rev : Ch → I → Bool
  bound : Nat
  leaf : Nat → (I → V) → (I → V) := fun _ k => k
variable (S : Sel Pk Pp In I V Ch HX HY)
/-- The places in s, and v0 elsewhere. -/
def Sel.proj (s : I → Bool) (x : I → V) : I → V := fun i => if s i then x i else S.v0
/-- The challenge of the least admissible counter from c on, in at most j tries. -/
def Sel.search (pk : Pk) (pp : Pp) (a : I → V) (m : In) : Nat → Nat → HP HX HY (Option Ch)
  | 0, _ => .ret none
  | j + 1, c => .ask (S.pt pk pp a m c) fun y => match S.adm y with
    | some ch => .ret (some ch)
    | none => Sel.search pk pp a m j (c + 1)
/-- Public data: the public key, or the set and the public part of a presignature. -/
abbrev SPb (Pt Pk Pp : Type) := Pk ⊕ (List Pt × Pp)
def mkS (W : List Pt) (p : Pp) : SPb Pt Pk Pp := .inr (W, p)

/-- The single signer: fin returns the hidden value, and the selected values if a counter is admissible. -/
def Sel.two (Pt : Type) : Two (I → V) (SPb Pt Pk Pp) Pp In ((I → V) × Option (I → V)) HX HY where
  gen := S.gen
  pub k := .inl (S.pub k)
  pre := S.pre
  leaf := S.leaf
  fin k pp x m := (hbind (S.search (S.pub k) pp (S.proj S.first x) m S.bound 0) fun o =>
    .ret (S.proj S.first x, o.map fun ch => S.proj (S.rev ch) x)).prog
/-- **The online program**: project to the hidden value, then to the selected values. -/
def Sel.prg (Pt : Type) : Prg Pt (SPb Pt Pk Pp) In Nat (I → V) (I → V) HX HY where
  once := true
  G g := [0, g + 1]
  W _ p := match p with | [_, .inr w] => some w.1 | _ => none
  next g p m vs := match p, vs with
    | [.inl _, .inr _], [] => .ret (some fun v => S.proj S.first (v (g + 1)))
    | [.inl pk, .inr w], [a] => hbind (S.search pk w.2 a m S.bound 0) fun o => .ret (o.map fun ch v => S.proj (S.rev ch) (v (g + 1)))
    | _, _ => .ret none
  o0 := fun _ => S.v0
def selSim (_ : Nat) (_ : List (SPb Pt Pk Pp)) (_ : In) (o : (I → V) × Option (I → V)) : Prog HX HY (List (I → V)) :=
  .ret (o.1 :: o.2.toList)

theorem all_bind {α β : Type} {q : β → Prop} (p : HP HX HY α) {f : α → HP HX HY β} (h : ∀ a, All q (f a)) : All q (hbind p f) := by
  induction p with
  | ret a => exact h a
  | ask x k ih => exact ih
theorem hbind_assoc {α β γ : Type} (p : HP HX HY α) (f : α → HP HX HY β) (g : β → HP HX HY γ) :
    hbind (hbind p f) g = hbind p fun a => hbind (f a) g := by
  induction p with
  | ret a => rfl
  | ask x k ih => exact congrArg (HP.ask x) (funext ih)
theorem sel_maps (g p m vs) : All (fun o => ∀ φ, o = some φ → ∃ s, φ = fun v => S.proj s (v (g + 1))) ((S.prg Pt).next g p m vs) := by
  simp only [Sel.prg]
  split
  · exact fun φ h => ⟨_, (Option.some.inj h).symm⟩
  · exact all_bind _ fun o φ h => by cases o with | none => cases h | some ch => exact ⟨_, (Option.some.inj h).symm⟩
  · exact fun φ h => by cases h
theorem sel_shape : Shape (S.prg Pt) 2 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    simp only [Sel.prg]
    split
    · simp at h
    · simp at h
    · rfl
  reads g p m vs := Std.all_imp (fun o h φ e v v' z => by
    obtain ⟨s, rfl⟩ := h φ e
    show S.proj s (v (g + 1)) = S.proj s (v' (g + 1))
    rw [z (g + 1) (by show g + 1 ∈ [0, g + 1]; simp)]) (sel_maps S g p m vs)
theorem sel_sim (uY : List HY) : FinSim (S.prg Pt) (S.two Pt) mkS 2 uY selSim 0 := fun k z g W m τ _ _ G _ => by
  have a : trace (S.prg Pt) g [.inl (S.pub k), mkS W z.1] m (two k z.2) 2 [] =
      hbind (S.search (S.pub k) z.1 (S.proj S.first z.2) m S.bound 0) fun o =>
        .ret (S.proj S.first z.2 :: (o.map fun ch => S.proj (S.rev ch) z.2).toList) := by
    show hbind (hbind _ _) _ = _
    rw [hbind_assoc]
    exact congrArg (hbind _) (funext fun o => by cases o <;> rfl)
  show ((trace (S.prg Pt) g [.inl (S.pub k), mkS W z.1] m (two k z.2) 2 []).prog.run (lazy uY) τ).E G ≤ _
  rw [a, Rat.add_zero, E_run_bind]
  simp only [Sel.two, Std.prog_hbind, E_run_bind]
  exact le_of_eq' (E_congr _ fun r => by simp only [HP.prog, selSim, E_ret])

/-- **Selection.** The ideal execution realizes the single signer with presignatures, with no error. -/
theorem sel_realizes (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal (S.prg Pt) P (fun _ => S.v0) uY (preSrc (S.two Pt) mkS n)) (simPre (S.prg Pt) P mkS n selSim)
      (preRes (S.two Pt) P uY) :=
  (pre_realizes P _ n hY Rat.le_refl (sel_shape S) (sel_sim S uY)).mono (le_of_eq' (Rat.mul_zero _))

attribute [instance] funMod
theorem sel_lin [Lean.Grind.CommRing K] [M : Mod K V] (h0 : S.v0 = 0) (g p m vs) :
    All (fun o => ∀ φ, o = some φ → Lin K [0, g + 1] φ) ((S.prg Pt).next g p m vs) :=
  Std.all_imp (fun o h φ e => by
    obtain ⟨s, rfl⟩ := h φ e
    refine ⟨fun a b r => funext fun i => ?_, fun a b z => by show S.proj s _ = S.proj s _; rw [z (g + 1) (by simp)]⟩
    show S.proj s (fun i => a (g + 1) i + Mod.smul r (b (g + 1) i)) i = S.proj s (a (g + 1)) i + Mod.smul r (S.proj s (b (g + 1)) i)
    unfold Sel.proj; split
    · rfl
    · have z : Mod.smul r (0 : V) = 0 := by
        have a1 := Mod.mul_smul r (0 : K) (0 : V)
        rw [Mod.zero_smul (K := K) (0 : V), show r * 0 = 0 by grind, Mod.zero_smul (K := K)] at a1; exact a1.symm
      rw [h0, z, Mod.zero_add (K := K)]) (sel_maps S g p m vs)

end Frm.Pre
