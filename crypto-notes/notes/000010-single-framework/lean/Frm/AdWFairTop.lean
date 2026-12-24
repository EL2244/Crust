import Frm.AdWFair
import Frm.DlVsServe
import Frm.ArrTrace
import Frm.ArrScriptThen
import Frm.KeyPoolRun
namespace Frm.Mac.Vs
open Skel Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl
open Comp (Realizes)
open Frm.Arr (Rule sessions scriptThen prepare prepared)
open Frm.Ad.W.Fair (May netOn complete_on)
variable {Pt F Pb In Sl X O HX HY A C : Type} {lam N : Nat} [Field F] [Mod F X] {f : Nat} {pt inv : Pt → F}

section
variable [Mod F O]
/-- The network for sessions with no echo on verified sums: it relays tagged messages, adds them, and reads only the shares of
corrupt parties. -/
noncomputable def vsNet (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (lam f : Nat) (pt inv : Pt → F) (A C : Type) :=
  netOn Γ cor ((relay (K := F) (lam := lam) cor).comp
    (((auAdder (X := X) (Lab Sl In) O lam (sham f pt inv []) (coOf (sham f pt inv [])) cor A C).left _ _).right _ _))
/-- **Sessions with no echo complete on verified sums from the ordinary dealer**, on allowed sets of f + 1 or more parties, with any members corrupt,
within the cap n on deliveries. -/
theorem noEcho_ordinary {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} (hc : B.cor = P.cor)
    (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hQ : ∀ W, B.Q W → Big (f + 1) W) (hL : Linear F B) (U : Lists Pt F X O lam N)
    {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) {ρ : Rule Pt Pb In Sl O} {n : Nat} (hn : ρ.cap = some n)
    (hρ : ∀ q l, ρ.may q l → May Γ P B q l) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY Y) (vsNet Γ P.cor lam f pt inv A C) (Ad.W.scheme Γ P uY (ordinaryVs f pt inv B n U Z)) := by
  have := serves_ordinary (L := Lab Sl In) (inv := inv) hu hQ U Z hL n
  rw [← hn] at this
  have := complete_on (uY := uY) hc ⟨Z.Ok, Z.ok0, fun s x r i k => Z.okS s x r k i,
    fun s q i => let ⟨o, e, _⟩ := Z.read s q.1 q.2 i; ⟨o, e⟩⟩ hρ this
  rwa [show relay B.cor = relay P.cor by rw [hc], show auAdder _ _ _ _ _ B.cor A C = auAdder _ _ _ _ _ P.cor A C by rw [hc]] at this
end

open Frm.Sig
variable {Y : Type} [Mod F Y] (G : Sigma F X Y In HX HY) (P : Pol Pt) {m n : Nat} {uY : List HY} {Q : List Pt → Prop}
  (U : Lists Pt F X (Y × X) lam (m + 1))
/-- Deal the key and nonce g, let the honest members of W approve a, run two steps, and verify (R, z) under the public key. -/
noncomputable def signOnce (cor : Pt → Bool) (g : Nat) (W : List Pt) (a : In) :
    Prog (Arr.AQ Pt (Pub Pt Y) In Nat (Y × X) HX (Std.SA Pt)) (Arr.AB (Pub Pt Y) (Y × X) HY (Pub Pt Y ⊕ Bool)) Bool :=
  scriptThen (prepare mkSlot g W (honest cor W)) ((honest cor W).map (·, a, none)) (fun p => ⟨g, p, a, W, W, 2, fun _ => (0, 0)⟩)
    fun p vs => G.vf (p.headD (mkSlot W)) a (Key.sigOf (K := F) vs)
/-- **Two-round Schnorr on the ordinary dealer signs** with probability 1, on each allowed set of f + 1 or more parties with an
honest member, if the cap allows three deliveries to each honest member. -/
theorem schnorr_signs (hY : uY ≠ []) (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1)
    (hQ : ∀ W, Q W → Big (f + 1) W) {W : List Pt} (ok : P.ok W) (q : Q W) (h0 : honest P.cor W ≠ []) {g : Nat} (lt : g < m)
    (hn : (honest P.cor W).length * 3 ≤ n) (a : In) :
    (((vsNet (late G) P.cor lam f pt inv _ _).absorb (signOnce G P.cor g W a)).out (twoOrdinary G P m n uY f pt inv Q U).sys).E ind = 1 := by
  let B : BoxPar Pt X (Y × X) := capBox F P.cor Q (m + 1)
  let ρ : Rule Pt (Pub Pt Y) In Nat (Y × X) := ⟨May (late G) P B, fun _ _ => True, some n⟩
  let S := Std.stdSrc G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot m
  let rc : Std.SSt Pt X → Nat → Pub Pt Y × X := fun s j => match j with
    | 0 => (.key (G.φ s.k), s.k)
    | _ + 1 => (mkSlot W, ((s.slot g).map (·.2)).getD 0)
  have tw : ∀ k x, (fun j => (rc (prepared g W (honest P.cor W) k x) j).2) = Std.two k x := fun k x => funext fun j => by
    cases j <;> simp only [rc, prepared, Std.two, put_self, Option.map_some, Option.getD_some]
  have e := Arr.run_prepare (gen := G.gen) (pub := (G.alg (Pt := Pt)).pub) (D := fun _ => unif G.uX) (mk := mkSlot) (H := W) lt
    fun _ x => (mem_honest.1 x : _ ∧ P.cor _ = false).1
  have k : ∀ t : Bool → Rat, ((signOnce G P.cor g W a).out (sessions (late G) P.cor ρ 0 uY S).sys).E t = G.gen.E fun x =>
      (unif G.uX).E fun y => (((Std.trace (late G) g [.key (G.φ x), mkSlot W] a (Std.two x y) 2 []).prog.bind fun vs =>
        G.vf (Pt := Pt) (.key (G.φ x)) a (Key.sigOf (K := F) vs)).run (lazy uY) []).E fun r => t r.1 := fun t => by
    refine (Arr.sessions_then (fun s p m vs => Arr.all_std (Std.all_imp (fun o h φ e => (h φ e).reads)
      (Arr.std_all (Key.late_maps G s p m vs)))) _ _ _ _ rc (fun z hz => ?_) t).trans ((e _).trans ?_)
    · obtain ⟨x, -, hz⟩ := supp_bind (Comp.supp_eqv e hz)
      obtain ⟨y, -, rfl⟩ := supp_map hz
      refine ⟨fun i hi j hj => ?_, rfl, h0, ⟨rfl, rfl, (hQ W q).1, ok, q, fun i x c => .inl (List.mem_reverse.2
        (List.mem_map.2 ⟨i, mem_honest.2 ⟨x, c⟩, rfl⟩)), fun vs => Arr.all_std (Std.all_imp (fun o h φ e => ⟨h φ e, ?_⟩)
          (Arr.std_all (Key.late_maps G _ _ _ vs))), Nat.two_pos⟩, fun _ z => Option.some.inj z ▸ hn, Arr.all_of (fun _ => trivial) _⟩
      · simp only [late, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> simp [S, Std.stdSrc, prepared, rc, put_self, hi, Sigma.alg]
      · simp only [late, List.mem_cons, List.not_mem_nil, or_false]; omega
    · simp only [E_bind, E_map, tw]; rfl
  have one : ((signOnce G P.cor g W a).out (sessions (late G) P.cor ρ 0 uY S).sys).E ind = 1 :=
    (k ind).trans ((E_congr _ fun x => (E_congr _ fun y => Key.late_valid G hY g W a x y).trans (mass_unif hX)).trans hg)
  have h := noEcho_ordinary (B := B) (ρ := ρ) (uY := uY) (inv := inv) rfl hu hQ (fun _ _ h => h.1) U
    (stdBorn G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot m) rfl fun _ _ h => h
  have ti : Test ind := fun b => ⟨ind_nonneg b, ind_le_one b⟩
  refine (Arr.obtains h (Rat.le_antisymm (mass_le_one _) ?_) ind ti).trans one
  exact one ▸ E_mono _ ind_le_one

end Frm.Mac.Vs
