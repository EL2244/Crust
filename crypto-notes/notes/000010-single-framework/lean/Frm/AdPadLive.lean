import Frm.AdPadSum
import Frm.AdPlainMain
import Frm.AdPlainLive
import Frm.AdWallMain
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)
open Frm.Ad.Mv (cancel)
set_option linter.unusedSectionVars false

section
variable {K Pt Pb L N X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat} {B : BoxPar Pt X O}
  {S : Src Pt Pb X A C} {val : S.σ → Nat → X}

variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)] {P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)}
/-- **Completeness.** The true messages of all members add up to the true value and to a MAC that passes the test of each receiver. -/
theorem sums_pass (hL : Below K B m) (hP : Opens K P) (α : Pt → K) (s : MS L O S m) (ω : N) (p : Pads Pt (Option Pt → O)) (l : Rq L B)
    (j : Pt) :
    let y := tot l.1.W fun i => P.ψ l i (P.sh ω i + P.base i (vals S val m s)) + net (P.W l) p i
    y none = l.1.fn (val s.s) ∧ y (some j) = smul (α j) (y none) + l.1.fn (ext K (beta S val m (α j) s j)) := by
  intro y
  have e : y = P.φ l (vals S val m s) := by
    have := Sum.complete P (ω, fun _ => p) (vals S val m s) l
    rw [← this]; simp only [y, ← (hP l).1]; rfl
  rw [e, (hP l).2]
  have a : l.1.fn (ext K (vals S val m s · none)) = l.1.fn (val s.s) := fn_cut (hL _ _ l.2.2) _
  exact ⟨a, by dsimp only; rw [a]; exact ((congrArg _ (fn_ext (hL _ _ l.2.2) _ _ _)).trans (cancel _ _ _)).symm⟩
end

section
open Frm.Ad.Eng (keyed c1 c1_0 keep0 E_read keyed_fixed)
variable {K Pt L N X O : Type} [CommRing K] [Mod K X] [Mod K O] {m d : Nat} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X}
variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)] (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O))
abbrev TQ (L : Type) (B : BoxPar Pt X O) := (BH Pt L X O ⊕ Pt) ⊕ ((EA Pt (Rq L B) ⊕ MA Pt L X O Empty) ⊕ Unit)
abbrev TA (m : Nat) (K L : Type) (B : BoxPar Pt X O) :=
  (BB O O ⊕ Unit) ⊕ ((EC Pt (Rq L B) (Vals m Pt X) (Option Pt → O) ⊕ MC m K Pt L X O Empty) ⊕ List Pt)
/-- The message of i plus the message that j would send, from the share and the pads of j. -/
def both2 (l : Rq L B) (j : Pt) : TA m K L B → TA m K L B → TA m K L B → Option Pt → O
  | .inr (.inl (.inl (.msg (some u)))), .inr (.inl (.inl (.share (some s)))), .inr (.inl (.inl (.pad (some p)))) =>
      u + (P.ψ l j s + (p.1 - p.2))
  | _, _, _ => 0
/-- i asks, j is corrupted, and the adversary delivers the sums to i, with e added to the value and a e to the MAC. The output tells
whether i gets the public value plus e. -/
noncomputable def script (l : Rq L B) (i j : Pt) (a : K) (e : O) : Prog (TQ L B) (TA m K L B) Bool :=
  .ask (.inl (.inl (.info i 0))) fun y => .ask (.inl (.inl (.opn i l.1))) fun _ => .ask (.inl (.inr j)) fun _ =>
    .ask (.inr (.inl (.inl (.msg i l)))) fun u => .ask (.inr (.inl (.inl (.share j)))) fun s => .ask (.inr (.inl (.inl (.pad j i l)))) fun p =>
      .ask (.inr (.inl (.inr (.dlv i l.1 (both2 P l j u s p none + e) (both2 P l j u s p (some i) + smul a e))))) fun _ =>
        .ask (.inl (.inl (.get i l.1))) fun v =>
          .ret (decide (∃ z, y = .inl (.inl (.pub (some z))) ∧ v = .inl (.inl (.val (some (z + e))))))
/-- A request of two parties for φ of record 0. -/
structure Two (l : Rq L B) (φ : X → O) (i j : Pt) : Prop where
  ne : i ≠ j
  W : l.1.W = [i, j]
  G : l.1.G = [0]
  fn : l.1.fn = fun v => φ (v 0)
variable {P} {l : Rq L B} {i j : Pt} {fit : List Pt → Prop}
@[reducible] noncomputable def hostK (L : Type) (B : BoxPar Pt X O) (m d : Nat) (φ : X → O) (μ : Dist X) (DK : Dist (Pt → K)) (DM) :=
  host (L := L) B m d (keyed_fixed (φ := φ) (μ := μ)) DK DM []
section
variable {D : Dist N} {ps : List (Pads Pt (Option Pt → O))} {DK : Dist (Pt → K)} {DM : Dist (Fin m → Pt → X)}
theorem k_hon (c ω t α s q G) : (stR P fit D ps (hostK L B m d φ μ DK DM) (c, ((ω, t), (α, s))) (.inl (.inl q))).E G =
    (hon B (keyed Pt φ μ) m c s q).E fun r => G (.inl (.inl r.1), (c, ((ω, t), (α, r.2)))) := by
  rw [stR_hon, E_map, E_map, E_map]
  show ((hon B (keyed Pt φ μ) m c s q).map fun r => (r.1, (α, r.2))).E _ = _
  rw [E_map]
theorem k_adv (c ω t α s q G) : (stR P fit D ps (hostK L B m d φ μ DK DM) (c, ((ω, t), (α, s))) (.inr (.inl (.inr q)))).E G =
    (adv B (keyed Pt φ μ) (fun x _ => x) m d [] α c s q).E fun r => G (.inr (.inl (.inr r.1)), (c, ((ω, t), (α, r.2)))) := by
  rw [stR_src, E_map, E_map, E_map]
  show ((adv B (keyed Pt φ μ) (fun x _ => x) m d [] α c s q).map fun r => (r.1, (α, r.2))).E _ = _
  rw [E_map]
theorem k_own (c ω t s e G) : (stR P fit D ps (hostK L B m d φ μ DK DM) (c, ((ω, t), s)) (.inr (.inl (.inl e)))).E G =
    (draw ps t (lab (hostK L B m d φ μ DK DM) (c, s) e)).E fun p => G (.inr (.inl (.inl (aR P (hostK L B m d φ μ DK DM) ω (c, s) p.1 e))), (c, ((ω, p.2), s))) := by
  rw [stR_own, E_map, E_map, E_map]
theorem k_info (M : Fin m → Pt → X) (x : X) (G) : (hon (L := L) B (keyed Pt φ μ) m [] { M := M, s := x } (.info i 0)).E G =
    G (.pub (some (φ x)), { M := M, b := ⟨c1 φ x, [], []⟩, s := x }) := by
  simp only [hon, wrap, box, E_map, E_run_map]
  exact (E_read _ _ _ _).trans (by simp only [keep0, c1_0, Option.map_some])
theorem k_opn (h : Two l φ i j) (M : Fin m → Pt → X) (x : X) (G) :
    (hon B (keyed Pt φ μ) m [] { M := M, b := ⟨c1 φ x, [], []⟩, s := x } (.opn i l.1)).E G =
      G (.bit true, { M := M, b := ⟨c1 φ x, [(i, l.1, l.1.fn ((c1 φ x).val B.x0))], []⟩, s := x }) := by
  simp only [hon, wrap, box, E_map]
  rw [if_pos ⟨Eng.m0 i, by simp [h.W], l.2.1, l.2.2⟩, E_run_map, h.G]
  exact Eng.E_all _ _ _
end
theorem real_run (hL : Below K B m) (hP : Opens K P) (h : Two l φ i j) (fj : fit [j]) (hd : 0 < d) {D : Dist N} {ps} {DK : Dist (Pt → K)} {DM}
    (mD : D.mass = 1) (hp : ps ≠ []) (mK : DK.mass = 1) (mM : DM.mass = 1) (mμ : μ.mass = 1) {a : K} {e : O}
    (he : ∀ α, DK.Supp α → smul (α i) e = smul a e) :
    Ev.pr (engine P fit D ps (hostK L B m d φ μ DK DM)) (script P l i j a e) = 1 := by
  show ((((μ.bind fun x => DK.bind fun α => DM.map fun M => ((α, { M := M, s := x }) : (hostK L B m d φ μ DK DM).σ)).bind fun s => D.map fun ω =>
    (((ω, []), s) : (N × Table (Rq L B) (Pads Pt (Option Pt → O))) × (hostK L B m d φ μ DK DM).σ)).map fun s => (([] : List Pt), s)).bind
      ((script P l i j a e).run (stR P fit D ps (hostK L B m d φ μ DK DM))) |>.map Prod.fst).E (fun b => ind (id b)) = _
  simp only [E_map, E_bind, script, Prog.run, E_pure]
  refine (E_congr (g := fun _ => 1) _ fun x => (E_congr_supp (g := fun _ => 1) fun α hα => (E_congr (g := fun _ => 1) _ fun M =>
    (E_congr (g := fun _ => 1) _ fun ω => ?_).trans mD).trans mM).trans mK).trans mμ
  rw [k_hon, k_info]; dsimp only
  rw [k_hon, k_opn h]; dsimp only
  rw [stR_fall, if_pos fj, E_map, E_pure]; dsimp only
  generalize hs : (⟨M, 0, [], ⟨c1 φ x, [(i, l.1, _)], []⟩, x⟩ : MS L O (keyed Pt φ μ) m) = s
  have nm : Mac.Vs.names s.b = [(i, l.1)] := by rw [← hs]; rfl
  have lg : (i, l) ∈ (hostK L B m d φ μ DK DM).log (α, s) := mem_adm.2 (by rw [nm]; exact List.mem_cons_self)
  have l1 : lab (hostK L B m d φ μ DK DM) ([j], (α, s)) (.msg i l) = some l := if_pos lg
  have l3 : lab (hostK L B m d φ μ DK DM) ([j], (α, s)) (.pad j i l) = some l := if_pos List.mem_cons_self
  rw [k_own, l1, draw, @E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl]
  refine (E_congr (g := fun _ => 1) _ fun p => ?_).trans (mass_unif hp)
  rw [k_own]
  refine (E_pure _ _).trans ?_
  dsimp only
  rw [k_own, l3, draw, @E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ p (by simp [look])]; dsimp only
  have k := sums_pass (val := fun x _ => x) hL hP α s ω p l i
  have b : both2 (K := K) P l j (.inr (.inl (.inl (aR P (hostK L B m d φ μ DK DM) ω ([j], (α, s)) p (.msg i l)))))
      (.inr (.inl (.inl (aR P (hostK L B m d φ μ DK DM) ω ([j], (α, s)) (fun _ _ => 0) (.share j))))) (.inr (.inl (.inl (aR P (hostK L B m d φ μ DK DM) ω ([j], (α, s)) p (.pad j i l))))) =
      tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k := by
    simp only [aR, answer, lg, if_true, List.mem_singleton, both2, (hP l).1, h.W, tot, net, List.foldr]
    show _ = P.ψ l i (P.sh ω i + P.base i ((hostK L B m d φ μ DK DM).val (α, s))) + _ + (P.ψ l j (P.sh ω j + P.base j ((hostK L B m d φ μ DK DM).val (α, s))) + _ + 0)
    grind
  rw [k_adv, b]
  generalize (tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k) = y at k
  have c : Can B d s.n [j] (Mac.Vs.names s.b) i l.1 := by
    refine ⟨by simp [h.ne], by simp [nm], ⟨fun k hk n => ?_, i, by simp [h.W], by simp [h.ne]⟩, by rw [← hs]; exact hd, l.2.2⟩
    simp only [h.W, List.mem_cons, List.not_mem_nil, or_false] at hk n
    simp [nm, hk.resolve_right n]
  simp only [adv]
  rw [if_pos c, if_pos ⟨by rw [k.2, Mod.smul_add, he α hα, Eng.swap K], fun n => nomatch n⟩, E_pure, k_hon]
  simp only [hon, E_pure, List.find?_cons, and_self, decide_true, Option.map_some, k.1, h.fn, ← hs]
  exact congrArg ind (decide_eq_true ⟨_, rfl, rfl⟩)

theorem vA_keeps {α : Type} (T : Mv.VP Pt L X O Empty Empty α) (s : VS (keyed Pt φ μ) L O) {r}
    (h : (T.run (Mv.vA fit B (keyed Pt φ μ)) s).Supp r) : r.2.2.1.c = s.2.1.c := by
  induction T generalizing s with
  | ret y => cases supp_pure h; rfl
  | coin e k ih => obtain ⟨b, _, hb⟩ := supp_bind h; exact ih b _ hb
  | ask q k ih =>
    obtain ⟨y, hy, hb⟩ := supp_bind h
    rw [ih _ _ hb]
    obtain ⟨c, b, x⟩ := s
    rcases q with (q | e) | _
    · refine Eng.supp_of_mono (P := fun y : _ × VS (keyed Pt φ μ) L O => y.2.2.1.c = b.c) (fun G G' k => ?_) hy
      rw [Mv.vA_net, Mv.vA_net]
      cases q <;> simp only [vn, vbox]
      · rw [E_ret, E_ret]; exact k _ rfl
      · split <;> (rw [E_ret, E_ret]; exact k _ rfl)
      · rw [E_ret, E_ret]; exact k _ rfl
    · exact e.elim
    · cases supp_pure hy; rfl
theorem ideal_run (h : Two l φ i j) (a : K) {e : O} (he : e ≠ 0) (σ) :
    Ev.pr (Simu.on σ (vboxA fit B (keyed Pt φ μ))) (script P l i j a e) ≤ 0 := by
  let st := Mv.eS σ.step (Mv.vH (L := L) fit B (keyed Pt φ μ)) (Mv.vA fit B (keyed Pt φ μ))
  have es : (Simu.on σ (vboxA fit B (keyed Pt φ μ))).sys.step = st := funext fun s => funext fun q => by cases q <;> rfl
  have av : ∀ s q G, (∀ r : _ × σ.τ × VS (keyed Pt φ μ) L O, r.2.2.2.1.c = s.2.2.1.c → G r ≤ 0) → (st s (.inr q)).E G ≤ 0 :=
    fun s q G k => by
      simp only [st, Mv.eS, E_map, wrap]
      exact E_le_const _ Rat.le_refl fun r hr => k _ (vA_keeps (r := r) _ _ hr)
  have hn : ∀ t c b x q G, (st (t, (c, (b, x))) (.inl (.inl q))).E G =
      ((bh B c b q).run (keyed Pt φ μ).hon x).E fun r => G (.inl (.inl r.1.1), (t, (c, (r.1.2, r.2)))) := fun t c b x q G => by
    simp only [st, Mv.eS, E_map]; exact Mv.vH_box fit B (keyed Pt φ μ) c b x q _
  unfold Ev.pr Pr
  rw [Comp.E_out, es]
  show ((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt O L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).E fun s => ((script P l i j a e).run st s).E fun r => ind (id r.1)) ≤ 0
  simp only [E_map, E_bind, script, Prog.run, E_pure]
  refine E_le_const _ Rat.le_refl fun x _ => le_of_eq_of_le ((hn _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_read _ _ _ _))) ?_
  simp only [keep0, c1_0, Option.map_some]
  have last : ∀ s : σ.τ × VS (keyed Pt φ μ) L O, s.2.2.1.c = c1 φ x → (st s (.inl (.inl (.get i l.1)))).E (fun v => ind (id (decide
      (∃ z, (.inl (.inl (.pub (some (φ x)))) : TA m K L B) = .inl (.inl (.pub (some z))) ∧ v.1 = .inl (.inl (.val (some (z + e)))))))) ≤ 0 :=
    fun ⟨t, c, b, y⟩ hc => by
      rw [hn]; simp only [bh, box, E_ret]
      rw [_root_.decide_eq_false]; exact Rat.le_refl
      rintro ⟨z, e1, e2⟩
      cases e1
      split at e2
      · simp only [Sum.inl.injEq, BB.val.injEq, Option.some.injEq, h.fn, Cache.val, show b.c = c1 φ x from hc, c1_0, Option.map_some,
          Option.getD_some] at e2
        exact he (Lss.add_cancel (K := K) (((Mod.add_comm (K := K) _ _).trans e2.symm).trans (Mod.zero_add (K := K) _).symm))
      · cases e2
  have rest : ∀ s : σ.τ × VS (keyed Pt φ μ) L O, s.2.2.1.c = c1 φ x → ∀ G, (∀ r : _ × σ.τ × VS (keyed Pt φ μ) L O,
      r.2.2.2.1.c = c1 φ x → G r ≤ 0) → (st s (.inl (.inr j))).E G ≤ 0 := fun s hc G k => by
    show (((if fit (j :: s.2.1) then Dist.pure ((.inr () : BB O O ⊕ Unit), (j :: s.2.1, s.2.2)) else .zero).map
      fun r => (r.1, (s.1, r.2))).map fun r => ((.inl r.1 : TA m K L B), r.2)).E G ≤ 0
    simp only [E_map]; split
    · rw [E_pure]; exact k _ hc
    · rw [E_zero_dist]; exact Rat.le_refl
  rw [hn]; simp only [bh, box]
  rw [if_pos ⟨Eng.m0 i, by simp [h.W], l.2.1, l.2.2⟩, E_run_map, h.G]
  refine le_of_eq_of_le (Eng.E_all _ _ _) (rest _ rfl _ fun r1 h1 => av _ _ _ fun r2 h2 => av _ _ _ fun r3 h3 => av _ _ _ fun r4 h4 =>
    av _ _ _ fun r5 h5 => last _ ?_)
  rw [h5, h4, h3, h2, h1]
end

open Arith Unif
variable {K Pt L X O : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K}
theorem keys_one : (keys K Pt).mass = 1 := keys_mass (unifT_mass K (h := ⟨0⟩)) _ _
variable {φ : X → O} {μ : Dist X} {l : Rq L B} {i j : Pt} {f d : Nat}
theorem shares_script (h : Degree K pt B m g) (t : Two l φ i j) (hf : 0 < f) (hd : 0 < d) (mμ : μ.mass = 1) {DK : Dist (Pt → K)}
    (mK : DK.mass = 1) {a : K} {e : O} (he : ∀ α, DK.Supp α → smul (α i) e = smul a e) :
    letI := ofMod K X; letI := ofMod K O
    Ev.pr (shares L h (Eng.keyed_fixed (φ := φ) (μ := μ)) f d DK) (script (shamir L (Option Pt) h) l i j a e) = 1 :=
  letI := ofMod K X; letI := ofMod K O
  real_run (fit := (·.length ≤ f)) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩) t hf hd (unifT_mass _ (h := ⟨0⟩))
    (List.ne_nil_of_mem (mem_univ fun _ _ => 0)) mK (unifT_mass _ (h := ⟨fun _ _ => 0⟩)) mμ he
/-- **The keys must be hidden.** With keys α that the adversary knows, an honest party accepts a false value, and every simulator has
error 1. For α = 0 the test does not read the value. -/
theorem key_needed (h : Degree K pt B m g) (t : Two l φ i j) (hf : 0 < f) (hd : 0 < d) (mμ : μ.mass = 1) (α : Pt → K) {e : O} (he : e ≠ 0)
    {δ : Rat} (σ) (hσ : Realizes δ (shares L h (Eng.keyed_fixed (φ := φ) (μ := μ)) f d (.pure α)) σ
      (vboxA (·.length ≤ f) B (Eng.keyed Pt φ μ))) : 1 ≤ δ := by
  letI := ofMod K X; letI := ofMod K O
  have a := shares_script h t hf hd mμ (mass_pure α) (a := α i) (e := e) fun _ x => by rw [supp_pure x]
  have b := ideal_run (P := shamir L (Option Pt) h) (μ := μ) (fit := (·.length ≤ f)) t (α i) he σ
  have c := hσ _ (script (shamir L (Option Pt) h) l i j (α i) e) _ Ev.test_id
  unfold Ev.pr Pr at a b
  grind
/-- The premise is met at degree 1 by each linear map, for any two parties. -/
theorem two_wide {K Pt L X O : Type} [Field K] [Mod K X] [Mod K O] {φ : X → O} {i j : Pt} (m : Nat) (lab : L)
    (hφ : ∀ a b (r : K), φ (a + smul r b) = φ a + smul r (φ b)) (ne : i ≠ j) :
    ∃ l : Rq L (wideBox K (m + 1) 1 : BoxPar Pt X O), Two l φ i j :=
  ⟨⟨⟨lab, [i, j], [0], fun v => φ (v 0)⟩, ⟨by simpa using ne, Nat.lt_succ_self _⟩,
    ⟨fun _ _ r => hφ _ _ r, fun _ _ h => congrArg φ (h 0 List.mem_cons_self)⟩, by simp⟩, ne, rfl, rfl, rfl⟩

end Frm.Ad.Pad
