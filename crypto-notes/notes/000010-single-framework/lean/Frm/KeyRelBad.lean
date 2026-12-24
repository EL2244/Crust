import Frm.KeyRelSeed
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt Tw : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (τ : Tw → X)

abbrev SeedQ (Pt In HX X Y : Type) := SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ ((BN Pt (Lab Nat In) X (Y × X) ⊕ SA Pt) ⊕ HX))
abbrev SeedA (Pt In HY X Y : Type) := SB (Pub Pt Y) HY ⊕ (Unit ⊕ ((BD Pt (Lab Nat In) X (Y × X) ⊕ Option Y) ⊕ HY))
def srcCall {α : Type} (q : SA Pt) (k : Option Y → Prog (SeedQ Pt In HX X Y) (SeedA Pt In HY X Y) α) :
    Prog (SeedQ Pt In HX X Y) (SeedA Pt In HY X Y) α :=
  .ask (.inr (.inr (.inl (.inr q)))) fun a => match a with | .inr (.inr (.inl (.inr o))) => k o | _ => Prog.fail
/-- Deliver the last request in the log, let its party go on, and keep the value. -/
def deliver {α : Type} (m : In) (k : Y × X → Prog (SeedQ Pt In HX X Y) (SeedA Pt In HY X Y) α) :
    Prog (SeedQ Pt In HX X Y) (SeedA Pt In HY X Y) α :=
  .ask (.inr (.inr (.inl (.inl .log)))) fun l => match l with
    | .inr (.inr (.inl (.inl (.log (v :: _))))) =>
      .ask (.inr (.inr (.inl (.inl (.allow v.1 v.2.1))))) fun _ => .ask (.inr (.inl (v.1, .next 0 m))) fun _ => k v.2.2
    | _ => Prog.fail
/-- The party i approves (w, m) and runs one session. The adversary adds c τ w' to the response. -/
def seedRun (i : Pt) (W : List Pt) (w w' : Tw) (m : In) :
    Prog (SeedQ Pt (Tw × In) HX X Y) (SeedA Pt (Tw × In) HY X Y) (Pt × (Tw × In) × Y × X) :=
  .ask (.inl (.approve (i, (w, m), none))) fun _ => srcCall .pub fun y => srcCall (.give i) fun _ =>
  srcCall (.new 0 W) fun r => srcCall (.new 1 W) fun _ => srcCall (.hand 0 i) fun _ => srcCall (.hand 1 i) fun _ =>
  .ask (.inr (.inl (i, .begin 0 (w, m)))) fun _ => deliver (w, m) fun _ => deliver (w, m) fun d => deliver (w, m) fun z =>
  .ask (.inr (.inr (.inr (S.enc (y.getD 0 + S.φ (τ w)) (r.getD 0 + S.φ d.2) m)))) fun h => match h with
    | .inr (.inr (.inr h)) => .ret (i, (w', m), r.getD 0 + S.φ d.2, z.2 + smul (S.chal h) (τ w'))
    | _ => Prog.fail
/-- **Both conditions of tweaked_engine are needed.** If two tweaks give the same input of H, because H omits the key or because the
derived keys are equal, the protocol with a seed is forged with probability 1, in a set with one honest member. -/
theorem tweaked_forged (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) {w w' : Tw} (hw : w' ≠ w) (m : In)
    (he : ∀ y r, S.enc (y + S.φ (τ w')) r m = S.enc (y + S.φ (τ w)) r m) (P : Pol Pt) (hP : ∀ W, P.ok W → ∃ j ∈ W, P.cor j = false)
    (Q : List Pt → Prop) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W) (one : ∀ j ∈ W, P.cor j = false → j = i)
    (ok : P.ok W) (hQ : Q W) :
    forge P true (S.vfD τ) (scheme (seeded (S.tweaked τ)) P uY ((box (Key.linBox K P.cor Q)).on (src (S.tweaked τ) even 2)))
      (seedRun S τ i W w w' m) = 1 := by
  have ns : ¬ P.Signed true [(i, (w, m), none)] (w', m) := by
    rintro ⟨V, o, h⟩
    obtain ⟨j, a, b⟩ := hP V o
    rcases h j a b with h | h <;> simp [hw] at h
  have a0 : Lin K [] fun _ : Nat → X => ((0, 0) : Y × X) := ⟨fun _ _ r => Prod.ext (zero_lin r) (zero_lin r), fun _ _ _ => rfl⟩
  have a1 : Lin K [0, 1, 2] fun v : Nat → X => ((0, v 2) : Y × X) := lin_seed 0
  have a2 : ∀ c : K, Lin K [0, 1, 2] fun v : Nat → X => ((0, v 1 + v 2 + smul c (v 0)) : Y × X) := lin_resp' 0
  have fin : ∀ (x k d : X) (c : K), S.φ (k + d + smul c x + smul c (τ w')) = S.φ k + S.φ d + smul c (S.φ x + S.φ (τ w')) :=
    fun x k d c => by rw [Mod.add_assoc (K := K), ← Mod.smul_add, S.lin, phi_add, phi_add]
  have al : ∀ c r v l a, (∀ j ∈ W, P.cor j = false → BSt.Asked (Pb := Pub Pt Y) (L := Lab Nat (Tw × In))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ j r) ↔ True :=
    fun _ _ v _ _ => iff_true_intro fun j a b => ⟨v, one j a b ▸ List.mem_cons_self⟩
  have as : ∀ c r v l a, BSt.Asked (Pb := Pub Pt Y) (L := Lab Nat (Tw × In))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ i r ↔ True := fun _ _ v _ _ => iff_true_intro ⟨v, List.mem_cons_self⟩
  unfold forge Pr
  rw [E_out]
  simp only [scheme, src, oracle, iid, E_map, E_bind, E_pure]
  refine (E_congr _ fun x => (E_congr _ fun k => (E_congr _ fun d => ?_).trans (mass_unif hu)).trans (mass_unif hu)).trans hg
  simp [game, seedRun, srcCall, deliver, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name, seeded, infos,
    box, call, read1, inL, inR, Cache.keep, ok, hW, Approved, advance, HP.prog, opn, Sigma.tweaked, shown, even,
    look, Key.linBox, hQ, a0, a1, a2, readAll, lazy, ns, Key.relVf, Sigma.vf, Key.shiftKey, viaHash, Cache.val, al, as, he, fin, ind]
  exact mass_unif hY
end Frm.Sig
