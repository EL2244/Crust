import Frm.StdKeyPre
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X Out HX HY α : Type} {δ : Rat} {uY : List HY}

/-- The keys k and k' have one public key, one law of presignatures and one algorithm. -/
def Same (F : Two X Pb Pp In Out HX HY) (k k' : X) : Prop :=
  F.pub k = F.pub k' ∧ (∀ j, F.pre (F.leaf j k) = F.pre (F.leaf j k')) ∧ F.fin k = F.fin k'
def frozen (F : Two X Pb Pp In Out HX HY) (k0 : X) : Two X Pb Pp In Out HX HY :=
  ⟨.pure k0, fun _ => F.pub k0, F.pre, fun _ => F.fin k0, fun j _ => F.leaf j k0⟩
theorem at_step (F : Two X Pb Pp In Out HX HY) {k k0 : X} (h : Same F k k0) (P : Pol Pt) (s : GSt Pt Pp In X HX HY) (q)
    (G : TA Pt Pb Pp In Out HY × GSt Pt Pp In X HX HY → Rat) :
    (sS (F.at k) P uY { s with k := k } q).E G = (sS (frozen F k0) P uY s q).E fun r => G (r.1, { r.2 with k := k }) := by
  rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
  · rw [s_hashL, s_hashL]
  · rw [s_approve, s_approve]
  · rw [s_key, s_key]; simp only [Two.at, frozen, h.1]
  · rw [s_hashR, s_hashR]
  · rw [s_appr, s_appr]
  · rw [s_pub, s_pub]; simp only [Two.at, frozen, h.1]
  · rw [s_give, s_give]
  · rw [s_pre, s_pre]; simp only [Two.at, frozen, h.2.1]
  · cases z : s.slot j with
    | none => rw [s_fin0 _ _ _ { s with k := k } _ _ _ z, s_fin0 _ _ _ _ _ _ _ z]
    | some z' => rw [s_fin _ _ _ { s with k := k } _ _ _ z, s_fin _ _ _ _ _ _ _ z]; simp only [Two.at, frozen, h.2.2]
theorem at_eqv (F : Two X Pb Pp In Out HX HY) {k k0 : X} (h : Same F k k0) (P : Pol Pt)
    (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) : Eqv (T.out (preRes (frozen F k0) P uY).sys) (T.out (preRes (F.at k) P uY).sys) :=
  (StateMap.out (S' := (preRes (frozen F k0) P uY).sys) (S := (preRes (F.at k) P uY).sys) (φ := fun s => { s with k := k })
    ⟨fun G => (E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)).symm), at_step F h P⟩ T).symm

/-- Approve m, draw slot 0, load its records for the party i, bind and open. -/
def openKey (i : Pt) (W : List Pt) (m : In) :
    Prog (SH Pt In HX ⊕ (EA Pt In Nat ⊕ (SA Pt ⊕ HX))) (SB Pb HY ⊕ (EC Pt Pb In X ⊕ (SC Pb Pp ⊕ HY))) (Option X) :=
  .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 W)))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ =>
  .ask (.inr (.inl (.bind 0 m))) fun _ => .ask (.inr (.inl (.opn 0 m))) fun a => match a with
    | .inr (.inl (.val o)) => .ret o
    | _ => .ret none
/-- **If every key in ks, all alike to k0, realizes the scheme with presignatures within δ, then 1 - 1/|ks| ≤ δ: opening slot 0 leaks the key.** -/
theorem leak_fails {F : Two X Pb Pp In Out HX HY} {ks : List X} (hn : ks.Nodup) (h0 : ks ≠ []) {k0 : X} (h : ∀ k ∈ ks, Same F k k0)
    (hm : (F.pre (F.leaf 0 k0)).mass = 1) {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W)
    (hc : ∀ j ∈ W, P.cor j = false ↔ j = i) (m : In) (o0 x0 : X) (mk) {σ}
    (r : ∀ k ∈ ks, Realizes δ (ideal (leakOnce W o0) P x0 uY (preSrc (F.at k) mk 1)) σ (preRes (F.at k) P uY)) :
    1 - 1 / (ks.length : Rat) ≤ δ := by
  refine guess_bound hn h0 ((σ.absorb (openKey i W m)).out (preRes (frozen F k0) P uY).sys) id fun k hk => ?_
  have := r k hk _ (openKey i W m) _ (test_ind fun o => decide (o = some k))
  rw [out_absorb, ← at_eqv F (h k hk)] at this
  refine Rat.le_trans (le_of_eq' ?_) this
  have s : P.Signed true [(i, m, none)] m := ⟨W, hW, fun j hj e => (hc j hj).1 e ▸ .inl List.mem_cons_self⟩
  have c := (hc i hi).2 rfl
  have z : (F.pre (F.leaf 0 k)).E (fun _ => 1) = 1 := (h k hk).2.1 0 ▸ hm
  have y : ∀ x : Pp × X, ∃ a b, x = (a, b) := fun x => ⟨_, _, rfl⟩
  simp [openKey, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, preSrc, leakOnce, inL, inR,
    HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, Dist.map, ESt.Ready, pubs, Two.at, s, c, hi, y, z]

end Frm.Pre
