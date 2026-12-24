import Frm.SigStd
import Frm.MacFree
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y G In HX HY Pt : Type}

section
variable [CommRing K] [Mod K X] [Mod K Y] [Mod K G]
theorem lin_two (a : Nat) (e c : K) : Lin K [0, a + 1] fun v : Nat → X => ((0, smul e (v (a + 1)) + smul c (v 0)) : Y × X) :=
  ⟨fun u v r => Prod.ext (zero_lin r) (by
    show smul e (_ + _) + smul c (_ + _) = _ + _ + smul r (_ + _)
    rw [Mod.smul_add, Mod.smul_add, Mod.smul_add, Lss.add4 (K := K), ← Mod.mul_smul, ← Mod.mul_smul, ← Mod.mul_smul, ← Mod.mul_smul,
      show c * r = r * c by grind, show e * r = r * e by grind]),
   fun _ _ h => by rw [h (a + 1) (by simp), h 0 (by simp)]⟩
/-- The programs for BIP 340 and ECVRF open linear maps only, so layers for linear maps serve them. -/
theorem bip_vrf_linear (S : Sigma K X Y In HX HY) (ε : Y → K) (V : Vrf K G In HX HY) :
    Key.Maps (bip (Pt := Pt) S ε) (Lin K) ∧ Key.Maps (V.prg (Pt := Pt)) (Lin K) :=
  ⟨fun s p m vs => by
    unfold bip late; dsimp only; split
    · intro φ e; cases e; exact lin_com S s
    · intro y φ e; cases e; exact lin_two s _ _
    · exact fun _ e => (nomatch e),
   fun s p m vs => by
    unfold Vrf.prg; dsimp only; split
    · intro y φ e; cases e
      exact ⟨fun u v r => Prod.ext (Prod.ext (Ev.smul_lin _ _ _ _) (Prod.ext (Ev.smul_lin _ _ _ _) (Ev.smul_lin _ _ _ _))) (zero_lin r),
        fun _ _ h => by rw [h (s + 1) (by simp), h 0 (by simp)]⟩
    · intro y y' φ e; cases e; exact lin_resp s _
    · exact fun _ e => (nomatch e)⟩

/-- **The signer with an offset** answers (R, z) with φ z = R + c y for c = H(y, R + d, m) on accepted inputs, and not on others. -/
theorem offs_signs (S : Sigma K X Y In HX HY) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (P : Pol Pt) (x τ l g) (m : In) (d : Y) :
    ((Con.offs S P uY).adv (x, τ, l, g) (.sign m d)).Pr (fun o => decide (∃ R z h, o.1 = .sig R z ∧
      look o.2.2.1 (S.enc (S.φ x) (R + d) m) = some h ∧ S.φ z = R + smul (S.chal h) (S.φ x))) = if P.Signed true l m then 1 else 0 := by
  simp only [Con.offs, Pr]; split
  · rw [E_bind]
    refine (E_congr _ fun k => ?_).trans (mass_unif hX)
    rw [E_map]
    exact (E_congr_supp fun r hr => congrArg ind (_root_.decide_eq_true ⟨_, _, _, rfl, (Inv.lazy_keep uY hr).1, S.lin _ _ _⟩)).trans
      (Std.lazy_mass hY τ _)
  · rfl
end

section
variable [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) {α : Type}
abbrev NQ (Pt X Y In HX : Type) := SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ ((BN Pt (Lab Nat In) X (Y × X) ⊕ Std.SA Pt) ⊕ HX))
abbrev NA (Pt X Y In HY : Type) := SB (Pub Pt Y) HY ⊕ (Unit ⊕ ((BD Pt (Lab Nat In) X (Y × X) ⊕ (Pub Pt Y ⊕ Bool)) ⊕ HY))
/-- Party i runs slot 0 on m: begin, deliver the commitment, respond. -/
def session (W : List Pt) (i : Pt) (m : In) (k : Prog (NQ Pt X Y In HX) (NA Pt X Y In HY) α) : Prog (NQ Pt X Y In HX) (NA Pt X Y In HY) α :=
  .ask (.inr (.inl (i, .begin 0 m))) fun _ =>
  .ask (.inr (.inr (.inl (.inl (.allow i ⟨(0, m, 1), W, [0, 1], fun v => (S.φ (v 1), 0)⟩))))) fun _ => .ask (.inr (.inl (i, .next 0 m))) fun _ => k
/-- Party i approves m₀ and m₁ and runs both on slot 0. Solve for the key, and sign m₂ with the nonce 0. -/
def twiceNet (W : List Pt) (i : Pt) (m₀ m₁ m₂ : In) : Prog (NQ Pt X Y In HX) (NA Pt X Y In HY) (Pt × In × Y × X) :=
  .ask (.inl (.approve (i, m₀, none))) fun _ => .ask (.inl (.approve (i, m₁, none))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.give i))))) fun _ => .ask (.inr (.inr (.inl (.inr (.new 0 W))))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.hand 0 i))))) fun _ => session S W i m₀ <| session S W i m₁ <|
  .ask (.inr (.inr (.inl (.inr .pub)))) fun p => .ask (.inr (.inr (.inl (.inl .log)))) fun a => match p, a with
  | .inr (.inr (.inl (.inr (.inl (.key y))))), .inr (.inr (.inl (.inl (.log [z₁, _, z₀, r])))) =>
    .ask (.inr (.inr (.inr (S.enc y r.2.2.1 m₀)))) fun a₀ => .ask (.inr (.inr (.inr (S.enc y r.2.2.1 m₁)))) fun a₁ =>
    .ask (.inr (.inr (.inr (S.enc y 0 m₂)))) fun a => match a₀, a₁, a with
    | .inr (.inr (.inr h₀)), .inr (.inr (.inr h₁)), .inr (.inr (.inr h)) =>
      .ret (i, m₂, 0, smul (S.chal h) (smul (S.chal h₀ - S.chal h₁)⁻¹ (z₀.2.2.2 + smul (-1 : K) z₁.2.2.2)))
    | _, _, _ => Prog.fail
  | _, _ => Prog.fail
set_option maxHeartbeats 1000000 in
/-- **A slot must serve one input**, for the parties' protocol over openings, in an allowed set with one honest member. -/
theorem many_broken_net (P : Pol Pt) (once : Bool) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : ∀ G φ, Lin K G φ → B.adm G φ)
    {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : P.ok W) (hQ : B.Q W) (hiW : i ∈ W) (h1 : ∀ j ∈ W, P.cor j = false → j = i)
    (hP : ∀ V, P.ok V → ∃ l ∈ V, P.cor l = false) {m₀ m₁ m₂ : In}
    (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → m = m')
    (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (n : Nat) :
    (unif uY).E (fun h => (unif uY).Pr fun h' => decide (S.chal h ≠ S.chal h')) ≤ forge P once S.vf (scheme (lateMany S) P uY
      ((box B).on (Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) mkSlot (n + 1)))) (twiceNet S W i m₀ m₁ m₂) := by
  have s2 : ¬ P.Signed once [(i, m₁, none), (i, m₀, none)] m₂ := fun ⟨V, o, g⟩ => by
    cases once
    · obtain ⟨l, -, -, a⟩ := g; simp [Approved] at a; grind
    · obtain ⟨l, a, b⟩ := hP V o; have := g l a b; simp [Approved] at this; grind
  have ad : ∀ c : K, B.adm [0, 1] fun v => ((0 : Y), v 1 + smul c (v 0)) := fun c => hB _ _ (lin_resp 0 c)
  have ad' : B.adm [0, 1] fun v => (S.φ (v 1), (0 : X)) := hB _ _ (lin_com S 0)
  have h1' : ∀ (s : Frm.BSt Pt (Pub Pt Y) (Lab Nat In) X (Y × X)) r, (∀ j ∈ W, P.cor j = false → s.Asked j r) ↔ s.Asked i r :=
    fun s r => ⟨fun h => h i hiW hi, fun h j a b => h1 j a b ▸ h⟩
  have h2' : ∀ c l a r v, (⟨c, (i, r, v) :: l, a⟩ : Frm.BSt Pt (Pub Pt Y) (Lab Nat In) X (Y × X)).Asked i r ↔ True :=
    fun c l a r v => iff_true_intro ⟨v, List.mem_cons_self⟩
  have e01 : ∀ y r r', S.enc y r m₀ ≠ S.enc y r' m₁ := fun _ _ _ e => h01 (he _ _ _ _ _ e)
  have e10 : ∀ y r r', S.enc y r m₁ ≠ S.enc y r' m₀ := fun _ _ _ e => h01 (he _ _ _ _ _ e).symm
  have e02 : ∀ y r r', S.enc y r m₀ ≠ S.enc y r' m₂ := fun _ _ _ e => h02 (he _ _ _ _ _ e)
  have e12 : ∀ y r r', S.enc y r m₁ ≠ S.enc y r' m₂ := fun _ _ _ e => h12 (he _ _ _ _ _ e)
  simp (config := {maxSteps := 1000000}) [forge, game, twiceNet, session, note, via, Pr, Prog.out, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run,
    Prog.map, Prog.bind, Std.stdSrc, lateMany, late, inL, inR, HP.prog, read1, readAll, infos, opn, advance, Prg.name, put, Cache.keep,
    Cache.val, Sigma.alg, mkSlot, Approved, lazy, look, s2, hc, hi, hW, hQ, hiW, h1', h2', ad, ad', h01, h01.symm,
    e01, e10, e02, e12, viaHash, Sigma.vf, call]
  exact solved S hg hX hY
end
end Frm.Sig

namespace Comp
open Skel Skel.Prog Skel.Dist
/-- It answers b at the honest interface, and true at the adversary's interface from call number n + 1 on. -/
@[reducible] def gate (b : Bool) (n : Option Nat) : Res Unit Bool Unit Bool :=
  ⟨Nat, .pure 0, fun s _ => .pure (b, s), fun s _ => .pure (n.any (· ≤ s), s + 1)⟩
def calls : Nat → Prog (Unit ⊕ Unit) (Bool ⊕ Bool) Bool
  | 0 => .ask (.inr ()) fun a => .ret (a.elim id id)
  | n + 1 => .ask (.inr ()) fun _ => calls n
/-- **LeB counts the adversary's calls exactly, and honest calls are free.** -/
theorem leB_exact (n : Nat) {δ : Rat} (hδ : δ < 1) : LeB (fun _ => 1) n 0 (gate false (some n)) (gate false none) ∧
    ¬ LeB (fun _ => 1) (n + 1) δ (gate false (some n)) (gate false none) ∧ ¬ LeB (fun _ => 1) 0 δ (gate true none) (gate false none) := by
  have hon : ∀ b o s G, ((gate b o).sys.step s (.inl ())).E G = G (.inl b, s) := fun _ _ _ _ => (E_map _ _ _).trans (E_pure _ _)
  have adv : ∀ b o (s : Nat) G, ((gate b o).sys.step s (.inr ())).E G = G (.inr (o.any (· ≤ s)), s + 1) :=
    fun _ _ _ _ => (E_map _ _ _).trans (E_pure _ _)
  have out : ∀ {α : Type} b o (T : Prog (Unit ⊕ Unit) (Bool ⊕ Bool) α) g, (T.out (gate b o).sys).E g =
    (T.run (gate b o).sys.step (0 : Nat)).E fun r => g r.1 := fun _ _ _ _ => (E_out _ _ _).trans (E_pure _ _)
  refine ⟨fun α T b g _ => ?_, fun h => ?_, fun h => ?_⟩
  · have : ∀ (m s : Nat), s + m ≤ n → Budget (advCost Unit fun _ => 1) T m → (T.run (gate false (some n)).sys.step s).E (fun r => g r.1) =
        (T.run (gate false none).sys.step s).E fun r => g r.1 := by
      clear b
      induction T with
      | ret x => intros; rw [E_ret, E_ret]
      | coin d k ih => intro m s h b; rw [E_coin, E_coin]; exact E_congr_supp fun x hx => ih x m s h (b x hx)
      | ask q k ih =>
        intro m s h b
        rw [E_ask, E_ask]
        rcases q with _ | _
        · rw [hon, hon]; exact ih _ m s h (b.2 _)
        · have : 1 ≤ m := b.1
          rw [adv, adv, show (some n).any (· ≤ s) = false by simp; omega]; exact ih _ (m - 1) (s + 1) (by omega) (b.2 _)
    rw [out, out, this n 0 (by omega) b, Rat.add_zero]; exact Rat.le_refl
  · have b : ∀ j, Budget (advCost Unit fun _ => 1) (calls j) (j + 1) := fun j => by
      induction j with
      | zero => exact ⟨Nat.le_refl _, fun _ => trivial⟩
      | succ j ih => exact ⟨Nat.le_add_left _ _, fun _ => ih⟩
    have r : ∀ o j (s : Nat), ((calls j).run (gate false o).sys.step s).E (fun r => ind r.1) = ind (o.any (· ≤ s + j)) := fun o j => by
      induction j with
      | zero => intro s; rw [calls, E_ask, adv, E_ret]; rfl
      | succ j ih => intro s; rw [calls, E_ask, adv]; exact (ih _).trans (by rw [Nat.add_assoc, Nat.add_comm 1])
    have := h _ _ (b n) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
    rw [out, out, r, r] at this
    simp [ind] at this; grind
  · have := h _ (.ask (.inl ()) fun a => .ret (a.elim id id)) ⟨Nat.le_refl _, fun _ => trivial⟩ ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
    rw [out, out, E_ask, E_ask, hon, hon, E_ret, E_ret] at this
    simp [ind] at this; grind
end Comp
