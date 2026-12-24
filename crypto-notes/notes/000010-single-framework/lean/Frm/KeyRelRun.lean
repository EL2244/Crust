import Frm.KeyRel
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
open Frm.Mod (smul)
variable {Pt In HX Tw Nm K G Gt : Type} [CommRing K] [Mod K G]

theorem lin_shift {X O : Type} [Mod K X] [Mod K O] {l : List Nat} {φ : (Nat → X) → O} (h : Lin K l φ) (t : Nat → X) :
    (linPart K fun v => φ fun g => v g + t g) = φ := funext fun v => by
  show sub K (φ fun g => v g + t g) (φ fun g => (fun _ => (0 : X)) g + t g) = φ v
  rw [Lin.add h, Lin.add h (fun _ => 0), Lin.zero h, Mod.zero_add (K := K), add_sub]

abbrev BlsQ (Pt In HX Tw Nm K G : Type) := SH Pt (Tw × In) HX ⊕ ((Pt × Act (Nm × List Pt) (Tw × In)) ⊕
  ((Empty ⊕ (BN Pt (Req Pt (Lab (Nm × List Pt) (Tw × In)) K G) K G ⊕ SA Pt)) ⊕ HX))
abbrev BlsA (Pt In Tw Nm K G : Type) := SB G G ⊕ (Unit ⊕
  ((Empty ⊕ (BD Pt (Req Pt (Lab (Nm × List Pt) (Tw × In)) K G) K G ⊕ (G ⊕ Bool))) ⊕ G))
/-- The party i approves (w, m) and begins. The adversary reads x H(m) in the log and adds τ w' H(m). -/
def blsRun (e : In → HX) (τ : Tw → K) (i : Pt) (a : Nm × List Pt) (w w' : Tw) (m : In) :
    Prog (BlsQ Pt In HX Tw Nm K G) (BlsA Pt In Tw Nm K G) (Pt × (Tw × In) × Option G) :=
  .ask (.inl (.approve (i, (w, m), none))) fun _ => .ask (.inr (.inr (.inl (.inr (.inr (.give i)))))) fun _ =>
  .ask (.inr (.inl (i, .begin a (w, m)))) fun _ => .ask (.inr (.inr (.inl (.inr (.inl .log))))) fun l =>
  .ask (.inr (.inr (.inr (e m)))) fun h => .ret (i, (w', m), match l, h with
    | .inr (.inr (.inl (.inr (.inl (.log [v]))))), .inr (.inr (.inr h)) => some (v.2.2 + smul (τ w') h)
    | _, _ => none)
/-- **The threshold protocol for BLS with H(m) and derived keys is forged with probability 1**, after one approval. -/
theorem bls_forged (gen : Dist K) (hg : gen.mass = 1) (g : G) (e : In → HX) (pair : G → G → Gt)
    (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g)) {uY : List G} (hY : uY ≠ []) (τ : Tw → K) {w w' : Tw} (hw : w' ≠ w) (m : In)
    (P : Pol Pt) (Q : List Pt → Prop) (mk : List Pt → G) {i : Pt} {a : Nm × List Pt} (hi : P.cor i = false) (hW : i ∈ a.2)
    (ok : P.ok a.2) (hQ : Q a.2) :
    forge P false (relVf (Ev.blsVf g (fun _ => e) pair) fun w y => y + smul (τ w) g)
      (scheme (derive K ((Ev.bls gen g fun _ => e).prg false 0) τ fun w y => y + smul (τ w) g) P uY
        ((affine K).on ((box (linBox K P.cor Q)).on (stdSrc gen (fun x => smul x g) (fun _ => .pure 0) mk 0))))
      (blsRun e τ i a w w' m) = 1 := by
  have ns : ¬ P.Signed false [(i, (w, m), none)] (w', m) := by
    rintro ⟨W, -, j, -, -, h | h⟩ <;> simp [hw] at h
  have ad : ∀ h : G, Lin K [0] fun v : Nat → K => smul (v 0) h := fun h =>
    ⟨fun a b r => Ev.smul_lin h _ _ r, fun a b r => by rw [r 0 (by simp)]⟩
  have lp : ∀ h : G, (linPart K fun v : Nat → K => smul (v 0 + τ w) h) = fun v => smul (v 0) h := fun h => lin_shift (ad h) fun _ => τ w
  have fin : ∀ (k : K) h, pair (smul k h + smul (τ w') h) g = pair h (smul k g + smul (τ w') g) := fun k h => by
    rw [← Mod.add_smul, hp, Mod.add_smul]
  have l : ∀ h : G, look [(e m, h)] (e m) = some h := fun h => if_pos rfl
  unfold forge Pr
  rw [E_out]
  simp only [scheme, stdSrc, oracle, E_map, E_bind, E_pure]
  refine (E_congr _ fun k => ?_).trans hg
  simp [game, blsRun, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name, derive, Ev.Lev.prg, infos,
    affine, box, call, read1, inL, inR, Cache.keep, ok, hW, Approved, advance, Ev.bls, onHead, hbind, HP.map, HP.prog, opn,
    E_lazy_none, look, low, linBox, hQ, at0, ad, lp, fin, ind, readAll, lazy, ns, relVf, Ev.blsVf, viaHash, Cache.val]
  exact mass_unif hY

section sigma
variable {X Y HY : Type} [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY)
abbrev SigQ (Pt In HX Tw X Y : Type) := SH Pt (Tw × In) HX ⊕ ((Pt × Act Nat (Tw × In)) ⊕
  ((Empty ⊕ (BN Pt (Req Pt (Lab Nat (Tw × In)) X (Y × X)) X (Y × X) ⊕ SA Pt)) ⊕ HX))
abbrev SigA (Pt In HY Tw X Y : Type) := SB (Sig.Pub Pt Y) HY ⊕ (Unit ⊕
  ((Empty ⊕ (BD Pt (Req Pt (Lab Nat (Tw × In)) X (Y × X)) X (Y × X) ⊕ (Sig.Pub Pt Y ⊕ Bool))) ⊕ HY))
/-- Deliver the last request in the log, and let its party go on. -/
def deliver {α : Type} (m : Tw × In) (k : Prog (SigQ Pt In HX Tw X Y) (SigA Pt In HY Tw X Y) α) :
    Prog (SigQ Pt In HX Tw X Y) (SigA Pt In HY Tw X Y) α :=
  .ask (.inr (.inr (.inl (.inr (.inl .log))))) fun l => match l with
    | .inr (.inr (.inl (.inr (.inl (.log (v :: _)))))) =>
      .ask (.inr (.inr (.inl (.inr (.inl (.allow v.1 v.2.1)))))) fun _ => .ask (.inr (.inl (v.1, .next 0 m))) fun _ => k
    | _ => Prog.fail
/-- The party i approves (w, m) and runs one session. The adversary reads R and k + c x in the log and adds c τ w'. -/
def sigRun (τ : Tw → X) (i : Pt) (W : List Pt) (w w' : Tw) (m : In) :
    Prog (SigQ Pt In HX Tw X Y) (SigA Pt In HY Tw X Y) (Pt × (Tw × In) × Y × X) :=
  .ask (.inl (.approve (i, (w, m), none))) fun _ => .ask (.inr (.inr (.inl (.inr (.inr (.give i)))))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inr (.new 0 W)))))) fun _ => .ask (.inr (.inr (.inl (.inr (.inr (.hand 0 i)))))) fun _ =>
  .ask (.inr (.inl (i, .begin 0 (w, m)))) fun _ => deliver (w, m) <| deliver (w, m) <|
  .ask (.inr (.inr (.inl (.inr (.inl .log))))) fun l => match l with
    | .inr (.inr (.inl (.inr (.inl (.log (z :: r :: _)))))) => .ask (.inr (.inr (.inr (S.enc 0 r.2.2.1 m)))) fun h => match h with
      | .inr (.inr (.inr h)) => .ret (i, (w', m), r.2.2.1, z.2.2.2 + smul (S.chal h) (τ w'))
      | _ => Prog.fail
    | _ => Prog.fail
/-- **The same for Fiat–Shamir signatures whose challenge omits the key**, in a set with one honest member. -/
theorem sigma_forged (hg : S.gen.mass = 1) (hu : S.uX ≠ []) (he : ∀ y y' r m, S.enc y r m = S.enc y' r m) {uY : List HY}
    (hY : uY ≠ []) (τ : Tw → X) {w w' : Tw} (hw : w' ≠ w) (m : In) (P : Pol Pt) (hP : ∀ W, P.ok W → ∃ j ∈ W, P.cor j = false)
    (Q : List Pt → Prop) (n : Nat) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W)
    (one : ∀ j ∈ W, P.cor j = false → j = i) (ok : P.ok W) (hQ : Q W) :
    forge P true (relVf S.vf fun w => shiftKey S (τ w))
      (scheme (derive K (Sig.late S) τ fun w => shiftKey S (τ w)) P uY ((affine K).on ((box (linBox K P.cor Q)).on
        (stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) Sig.mkSlot (n + 1)))))
      (sigRun S τ i W w w' m) = 1 := by
  have ns : ¬ P.Signed true [(i, (w, m), none)] (w', m) := by
    rintro ⟨V, o, h⟩
    obtain ⟨j, a, b⟩ := hP V o
    rcases h j a b with h | h <;> simp [hw] at h
  have e0 : ∀ y r, S.enc y r m = S.enc 0 r m := fun y r => he _ _ _ _
  have a0 : Lin K [] fun _ : Nat → X => ((0, 0) : Y × X) := ⟨fun _ _ r => Prod.ext (Sig.zero_lin r) (Sig.zero_lin r), fun _ _ _ => rfl⟩
  have a1 : Lin K [0, 1] fun v : Nat → X => ((S.φ (v 1), 0) : Y × X) := Sig.lin_com S 0
  have a2 : ∀ c : K, Lin K [0, 1] fun v : Nat → X => ((0, v 1 + smul c (v 0)) : Y × X) := Sig.lin_resp 0
  have p0 : (linPart K fun _ : Nat → X => ((0, 0) : Y × X)) = fun _ => (0, 0) := lin_shift a0 fun _ => 0
  have p1 : (linPart K fun v : Nat → X => ((S.φ (v 1 + 0), 0) : Y × X)) = fun v => (S.φ (v 1), 0) := lin_shift a1 fun _ => 0
  have p2 : ∀ c : K, (linPart K fun v : Nat → X => ((0, v 1 + 0 + smul c (v 0 + τ w)) : Y × X)) = fun v => (0, v 1 + smul c (v 0)) :=
    fun c => lin_shift (a2 c) (at0 (K := K) (τ w))
  have z : ∀ r : Y, (((r, 0) : Y × X) + (S.φ (0 + 0), 0)).1 = r := fun r => by
    show r + S.φ (0 + 0) = r
    rw [add_zero K, show S.φ 0 = 0 from congrArg Prod.fst (Lin.zero a1), add_zero K]
  have fin : ∀ (k x : X) (c : K), S.φ (x + smul c k + smul c (τ w')) = S.φ x + smul c (S.φ k + S.φ (τ w')) := fun k x c => by
    rw [Mod.add_assoc (K := K), ← Mod.smul_add, S.lin, Sig.phi_add]
  have al : ∀ c r v l a, (∀ j ∈ W, P.cor j = false → BSt.Asked (Pb := Sig.Pub Pt Y) (L := Req Pt (Lab Nat (Tw × In)) X (Y × X))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ j r) ↔ True :=
    fun _ _ v _ _ => iff_true_intro fun j a b => ⟨v, one j a b ▸ List.mem_cons_self⟩
  have as : ∀ c r v l a, BSt.Asked (Pb := Sig.Pub Pt Y) (L := Req Pt (Lab Nat (Tw × In)) X (Y × X))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ i r ↔ True := fun _ _ v _ _ => iff_true_intro ⟨v, List.mem_cons_self⟩
  unfold forge Pr
  rw [E_out]
  simp only [scheme, stdSrc, oracle, E_map, E_bind, E_pure]
  refine (E_congr _ fun k => ?_).trans hg
  simp [game, sigRun, deliver, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name, derive, Sig.late, infos,
    affine, box, call, read1, inL, inR, Cache.keep, ok, hW, Approved, advance, onHead, hbind, HP.map, HP.prog, opn, Sig.mkSlot,
    Sig.Sigma.alg, look, low, linBox, hQ, at0, a0, a1, a2, readAll, lazy, ns, relVf, Sig.Sigma.vf, shiftKey, viaHash, Cache.val,
    al, as, e0, p0, p1, p2, z, fin, ind]
  exact (E_congr _ fun _ => mass_unif hY).trans (mass_unif hu)
end sigma
end Frm.Key
