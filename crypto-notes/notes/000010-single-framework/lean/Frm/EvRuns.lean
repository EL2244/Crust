import Frm.RunLiveLss
import Frm.DlNear
import Frm.EvRsa
import Frm.EvLat
import Frm.EvKey
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std Frm.Live Lean.Grind
open Frm.Mod (smul)
variable {Pt Pb In Sl Nm X O HX HY A' C' γ : Type} {δ : Rat}

/-- Three independent integers, uniform below B. -/
def cube (B : Nat) : Dist (Int × Int × Int) := (ival 0 B).bind fun x => (ival 0 B).bind fun y => (ival 0 B).map fun z => (x, y, z)

section key
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {a : Sl} {m : In} {W V : List Pt}
  {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat}
theorem ready_key (hG : Γ.G a = [0]) (H : ∀ k, gen.Supp k → Opens Γ P B a m (fun _ => (pub k, k)) W V) :
    Ready Γ P B (stdSrc gen pub D mk n) (setup V W none) a m gen (fun k => .inl (pub k)) (fun k _ => (pub k, k)) W V := by
  refine ⟨fun k => { k := k, given := V.reverse ++ [] }, fun G => ?_, fun k u => ⟨H k u, (· = _), rfl, fun s e i hi j hj => ?_⟩⟩
  · refine (E_bind _ _ _).trans (Eq.trans ?_ (E_map _ gen G).symm)
    refine (E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (E_congr _ fun k => ?_)
    refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ((E_run_map _ _ _ _ _).trans ?_))
    exact E_each (st := (stdSrc gen pub D mk n).adv) SA.give (fun l => { k := k, given := l }) V (fun _ _ _ => ⟨_, fun _ => E_pure _ _⟩)
      (fun s => G (.inl (pub k), s)) V (fun _ => id) []
  · subst e; rw [hG] at hj
    cases List.mem_singleton.1 hj
    refine ⟨mass_pure _, fun r x => ?_⟩
    cases supp_pure x
    exact ⟨by simp [hi], rfl⟩
/-- Completeness on the standard source, for a slot with the key only. -/
theorem complete_key {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ρ} (c : Complete δ B (stdSrc gen pub D mk n) R ρ)
    (hG : Γ.G a = [0]) (H : ∀ k, gen.Supp k → Opens Γ P B a m (fun _ => (pub k, k)) W V) {d : Nat}
    (hd : ∀ p vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (K : _ → _ → Prog HX HY γ) :
    Close δ (gen.bind fun k => (((trace Γ a [pub k] m (fun _ => k) d []).prog.bind fun l =>
        K (.inl (pub k)) (delivered Γ V d l)).run (lazy uY) []).map (·.1))
      ((((ρ.left HX HY).right _ _).absorb (honestRun (setup V W none) Γ.once V none a m d K)).out (scheme Γ P uY R).sys) := by
  refine (complete c (ready_key hG H) hd (.inl rfl) K).congr (fun G => ?_) (Eqv.refl _)
  simp only [law, hG]; rfl
end key

variable (P : Pol Pt) {Q : List Pt → Prop} {W : List Pt} (ok : P.ok W) (q : Q W) (nd : W.Nodup) (hon : ∃ i ∈ W, P.cor i = false)
include ok q nd hon
theorem lin_opens {K : Type} [CommRing K] [Mod K X] [Mod K O] {Γ : Prg Pt Pb In Sl X O HX HY} {a m rec x0}
    (hW : Γ.W a ((Γ.G a).map fun g => (rec g).1) = some W) (h0 : Γ.o0 = 0)
    (h : ∀ p vs, All (fun o => ∀ φ, o = some φ → Lin K (Γ.G a) φ) (Γ.next a p m vs)) :
    Opens Γ P (linBox K P.cor Q x0) a m rec W (W.filter fun i => !P.cor i) := by
  refine ⟨rfl, fun _ _ h => h.reads, hW, ok, q, fun i => by simp, nd.filter _, ?_,
    fun _ => ⟨fun _ _ r => ?_, fun _ _ _ => rfl⟩, h _⟩
  · obtain ⟨i, a, b⟩ := hon
    exact List.ne_nil_of_mem (a := i) (by simp [a, b])
  · rw [h0]; exact ((Mod.zero_add (K := K) _).trans (Lss.smul_zero (K := K) r)).symm

/-- Test the value that was delivered to the first party in the one round. -/
def first (vf : Pb → O → Prog HX HY Bool) : Pb ⊕ Bool → List (List (Option O)) → Prog HX HY Bool
  | .inl pk, [some v :: _] => vf pk v
  | _, _ => .ret false

/-- **BLS completes in one round**: for each allowed set W with an honest member, on each complete layer for linear maps, the
delivered value is a valid signature, except with the error of the layer. -/
theorem bls_complete {K G₁ G₂ Gt : Type} [CommRing K] [Mod K G₁] [Mod K G₂] [Mod K Gt] (E : Pairing K G₁ G₂ Gt) {gen : Dist K}
    (hg : gen.mass = 1) (g₂ : G₂) (enc : G₂ → In → HX) {uY : List G₁} (hY : uY ≠ []) (nm : Nm) (m : In) (D mk)
    {R : Res (BH Pt (Lab (Nm × List Pt) In) K G₁) (BB G₂ G₁) A' C'} {ρ}
    (c : Complete δ (linBox K P.cor Q 0) (stdSrc gen (Ev.bls (G₁ := G₁) gen g₂ enc).pub D mk 0) R ρ) :
    let V := W.filter fun i => !P.cor i
    1 ≤ pr (scheme ((Ev.bls gen g₂ enc).prg false 0) P uY R) (((ρ.left HX G₁).right _ _).absorb
      (honestRun (setup V W none) false V none (nm, W) m 1 (first fun pk σ => blsVf₂ E g₂ enc pk m (some σ)))) + δ := by
  intro V
  have op := fun k => lin_opens P ok q nd hon (K := K) (Γ := (Ev.bls (G₁ := G₁) gen g₂ enc).prg false 0) (a := (nm, W)) (m := m)
    (rec := fun _ => (smul k g₂, k)) (x0 := 0) rfl rfl fun p => Lev.lin _ (bls_linear gen g₂ enc) false 0 _ p m
  refine leL ?_ (complete_key (Γ := (Ev.bls gen g₂ enc).prg false 0) c rfl (fun k _ => op k)
    (((Ev.bls gen g₂ enc).shape false 0).depth _ · m) _ _ test_id)
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (op 0).ne
  simp only [e, E_bind, E_map, trace, Lev.prg, Ev.bls, hbind, HP.prog, List.nil_append, Option.map, Prog.bind, E_ask,
    E_lazy_none (show look ([] : Table HX G₁) _ = none from rfl), delivered, Live.rows, Bool.false_eq_true, if_false, List.head?,
    List.map_cons, first, blsVf₂, E_lazy_some (show look [(_, _)] _ = some _ from if_pos rfl), E_ret, E.move, decide_true,
    ind, if_true, E_const, mass_unif hY, hg, Rat.one_mul]

/-- The probability that a value of H is not a unit modulo the modulus of a key drawn from gen. -/
def nonUnit (gen : Dist (Int × Int × Int)) (uY : List Nat) : Rat :=
  gen.E fun k => (unif uY).Pr fun h => decide (Nat.gcd h k.2.1.toNat ≠ 1)
/-- **RSA-FDH completes in one round** unless H(m) is not a unit: the delivered unit modulo N is a valid signature. -/
theorem rsa_complete {gen} (hk : ∀ k, gen.Supp k → RsaKey k) (hg : gen.mass = 1) (enc : Nat × Nat → In → HX) {uY : List Nat}
    (hY : uY ≠ []) (nm : Nm) (m : In) (D mk)
    {R : Res (BH Pt (Lab (Nm × List Pt) In) (Int × Int × Int) Units) (BB (Nat × Nat) Units) A' C'} {ρ}
    (c : Complete δ (linBox Int P.cor Q (0, 0, 0)) (stdSrc gen (fdh gen enc).pub D mk 0) R ρ) :
    let V := W.filter fun i => !P.cor i
    1 ≤ pr (scheme ((rsa gen enc).prg false 0) P uY R) (((ρ.left HX Nat).right _ _).absorb
      (honestRun (setup V W none) false V none (nm, W) m 1 (first fun pk σ => rsaVf enc pk m (σ pk.1).1.val))) + δ +
      nonUnit gen uY := by
  intro V
  have op := fun k => lin_opens P ok q nd hon (K := Int) (Γ := (rsa gen enc).prg false 0) (a := (nm, W)) (m := m)
    (rec := fun _ => ((fdh gen enc).pub k, k)) (x0 := (0, 0, 0)) rfl rfl fun p => rsa_lin gen enc false _ p m
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (complete_key (Γ := (rsa gen enc).prg false 0) c rfl (fun k _ => op k)
    (((rsa gen enc).shape false 0).depth _ · m) _ _ test_id))
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (op (0, 0, 0)).ne
  rw [E_bind, nonUnit, ← E_add]
  refine leL hg.symm (E_mono_supp fun k s => ?_)
  obtain ⟨d, N, x, j, t, rfl, p, kl, ed⟩ := hk k s
  simp only [e, E_map, trace, Fev.prg, rsa, fdh, hbind, HP.prog, Prog.bind, E_ask, Int.toNat_natCast,
    E_lazy_none (show look ([] : Table HX Nat) _ = none from rfl), Pr]
  rw [← E_add]
  refine leL (mass_unif hY).symm (E_mono _ fun h => ?_)
  by_cases g : Nat.gcd h N = 1
  · have g' : Nat.gcd (h ^ d % N) (N - 1 + 1) = 1 := by
      rw [Nat.sub_add_cancel p, ← Nat.gcd_rec, Nat.gcd_comm]; exact Nat.Coprime.pow_left d g
    have v : (unitAt N (h ^ d % N) N).1.val = h ^ d % N := by
      unfold unitAt; rw [dif_pos ⟨rfl, g'⟩]; exact (Zn.of_val p _).trans (Nat.mod_mod _ _)
    have he : 0 < x := Nat.pos_of_ne_zero fun z => by rw [z] at ed; omega
    simp only [if_pos g, Option.map, HP.prog, Prog.bind, List.nil_append, delivered, Live.rows, Bool.false_eq_true, if_false, List.head?,
      List.map_cons, first, rsaVf, E_ask, E_lazy_some (show look [(_, _)] _ = some _ from if_pos rfl), E_ret, unit_pow p g d, v,
      decide_eq_true ((rsa_unique p kl ed he g).2 rfl), ind_true]
    have := ind_nonneg (decide (Nat.gcd h N ≠ 1))
    grind
  · rw [decide_eq_true (show Nat.gcd h N ≠ 1 from g), ind_true]
    refine leL (Rat.zero_add 1).symm (Rat.add_le_add_right.2 (E_nonneg _ fun _ => ind_nonneg _))

/-- **Paillier decryption completes in one round**: on an encryption of m under the key k, the delivered unit modulo n² is 1 + m n. -/
theorem pai_complete {k} (hk : PaiKey k) {uY : List HY} (nm : Nm) {m r : Nat} (hm : m < k.2.1.toNat) (hr : Nat.gcd r k.2.1.toNat = 1) (D mk)
    {R : Res (BH Pt (Lab (Nm × List Pt) Nat) (Int × Int × Int × Int) Units) (BB Nat Units) A' C'} {ρ}
    (c : Complete δ (linBox Int P.cor Q (0, 0, 0, 0)) (stdSrc (.pure k) (·.2.1.toNat) D mk 0) R ρ) :
    let V := W.filter fun i => !P.cor i
    1 ≤ pr (scheme ((paillier (HX := HX) (.pure k)).prg false 0) P uY R) (((ρ.left HX HY).right _ _).absorb
      (honestRun (setup V W none) false V none (nm, W) (paiEnc k.2.1.toNat m r) 1
        (first fun n v => .ret (decide (v = unitAt (n * n) (1 + m * n)))))) + δ := by
  intro V
  let L := paillier (HX := HX) (HY := HY) (.pure k)
  have op := fun k' => lin_opens P ok q nd hon (K := Int) (Γ := L.prg false 0) (a := (nm, W)) (m := paiEnc k.2.1.toNat m r)
    (rec := fun _ => (L.pub k', k')) (x0 := (0, 0, 0, 0)) rfl rfl fun p => pai_lin _ false _ p _
  refine leL ?_ (complete_key (Γ := L.prg false 0) c rfl (fun k _ => op k) ((L.shape false 0).depth _ · _) _ _ test_id)
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (op k).ne
  have a := pai_correct (gen := .pure k) (HX := HX) (HY := HY) hk hm hr
  have b := pai_back (gen := .pure k) (HX := HX) (HY := HY) (fun _ s => supp_pure s ▸ hk) k ⟨1, List.mem_singleton.2 rfl, by decide⟩
    (paiEnc k.2.1.toNat m r)
  by_cases g : Nat.gcd (paiEnc k.2.1.toNat m r) k.2.1.toNat = 1
  · simp only [Fev.alg, paillier, if_pos g, HP.prog, Prog.map, Prog.bind, Option.map, Prog.ret.injEq, Option.some.injEq] at a
    have b := b _ (if_pos g)
    simp only [paillier, a] at b
    simp only [L, e, E_bind, E_pure, E_map, trace, Fev.prg, paillier, hbind, if_pos g, Option.map, HP.prog, Prog.bind, List.nil_append,
      delivered, Live.rows, Bool.false_eq_true, if_false, List.head?, List.map_cons, first, E_ret, b, decide_true, ind, if_true]
  · simp only [Fev.alg, paillier, if_neg g, HP.prog, Prog.map, Prog.bind, Option.map, Prog.ret.injEq] at a
    cases a

section lat
variable {S Ct M Pr : Type} (K : Type) [CommRing K] [Mod K O] [Mod K S] (L : Lat S O Ct M Pr Pb HX HY)
/-- Decode the ciphertext plus the value that was delivered to the first party after the echo, and compare with μ. -/
noncomputable def Lat.gives (c : O) (μ : M) (_ : Pb ⊕ Bool) : List (List (Option O)) → Prog HX HY Bool
  | [_, some v :: _] => .ret (decide (L.dec (c + v) = μ))
  | _ => .ret false
/-- **Lattice decryption completes in two rounds**: for B > 0, on a good ciphertext that the guard accepts, on each complete layer
for linear maps, the delivered value decodes to the exact output, except with the error of the layer. -/
theorem Lat.complete (hL : L.Linear K) (hB : 0 < L.B) {r : Nat} (h1 : -r ≤ L.lo) (h2 : L.lo + L.B ≤ r + 1) (h : L.Decodes K (L.b + r))
    {who} {mk : List Pt → Pb} (hw : who (mk W) = some W) (uY : List HY) {n g : Nat} (lt : g < n) {k c}
    {R : Res (BH Pt (Lab Nat (Ct × O × Pr)) (S × O) O) (BB Pb O) A' C'} {ρ} : let N := L.gev K
    let V := W.filter fun i => !P.cor i
    N.guard (N.pub k) c = .ret true → N.good k c → Complete δ (linBox K P.cor Q 0) ((N.at k).src mk n) R ρ →
    1 ≤ pr (scheme (N.prg who 0) P uY R) (((ρ.left HX HY).right _ _).absorb
      (honestRun (setup V W (some g)) true V none g c 1 (L.gives K c.2.1 (N.val c k)))) + δ := by
  intro N V hg gd cp
  have op := fun k x => lin_opens P ok q nd hon (K := K) (Γ := N.prg who 0) (a := g) (m := c)
    (rec := recs (N.pub k, k) (mk W, x)) (x0 := 0) hw rfl fun p => L.lin K who hL g p c
  refine leL ?_ (std_complete (Γ := N.prg who 0) cp rfl lt (fun k x _ _ => op k x) ((N.shape who 0).depth g · c) (.inl rfl) _ _ test_id)
  obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil (op k k).ne
  simp only [e, Gev.at, E_bind, E_pure]
  refine ((E_congr_supp fun x s => ?_).trans ((Unif.map_mass _ _).trans (spread_mass L.lo hB L.bs))).symm
  simp only [E_map, trace, Gev.prg, hg, hbind, if_true, HP.prog, Prog.bind, List.nil_append, delivered, Live.rows, List.head?, List.tail,
    List.map_cons, Lat.gives, E_ret, two]
  exact (congrArg ind (decide_eq_true (L.decodes K h1 h2 h gd s))).trans ind_true
end lat

omit ok q nd hon
theorem cube_mass {B : Nat} (h : 0 < B) : (cube B).mass = 1 :=
  mass_bind_supp (ival_mass 0 h) fun _ _ => mass_bind_supp (ival_mass 0 h) fun _ _ => (Unif.map_mass _ _).trans (ival_mass 0 h)
/-- **RSA-FDH with the dealer on three parties signs**: for B > 0, one round gives a valid signature unless H(m) is not a unit. -/
theorem rsa_dealer_runs {gen} (hk : ∀ k, gen.Supp k → RsaKey k) (hg : gen.mass = 1) {B : Nat} (hB : 0 < B) (enc : Nat × Nat → In → HX)
    {uY : List Nat} (hY : uY ≠ []) (nm : Nm) (m : In) (mk) :
    let Bx : BoxPar (Fin 3) (Int × Int × Int) Units := linBox Int pol3.cor pol3.ok (0, 0, 0)
    let V := [0, 1, 2].filter fun i => !pol3.cor i
    1 ≤ pr (scheme ((rsa gen enc).prg false 0) pol3 uY (Lss.engine rep3 Bx
        (Dl.dealer rep3 pol3.cor (Lss.coins Int (cube B) 2) gen (fdh gen enc).pub (fun _ => .pure (0, 0, 0)) mk 0)))
      ((((lssRelay rep3 pol3.cor _ _ _ _ _).left HX Nat).right _ _).absorb
        (honestRun (setup V [0, 1, 2] none) false V none (nm, [0, 1, 2]) m 1 (first fun pk σ => rsaVf enc pk m (σ pk.1).1.val))) +
      nonUnit gen uY :=
  Run.leR (congrArg (· + _) (Rat.add_zero _)) (rsa_complete pol3 (Q := pol3.ok) rfl rfl (by decide) ⟨0, by decide, rfl⟩ hk hg enc hY nm m _ mk
    (dealer_complete (S := rep3) (B := linBox Int pol3.cor pol3.ok (0, 0, 0)) rfl rep3_ok.2 (fun _ _ h => h) (fun _ => rfl)
      (Lss.coins_mass (cube_mass hB) 2) _ _ _ _ 0))

end Frm.Ev
