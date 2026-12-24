import Frm.AdPadLive
import Frm.AdMut
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)
open Frm.Ad.Mv (vA vH vA_net vH_box eS)
open Frm.Ad.Eng (keyed c1 c1_0 keep0 E_read keyed_fixed)
set_option linter.unusedSectionVars false
section
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) {S : Src Pt Pb X A C} {val : S.σ → Nat → X} (m d : Nat)
/-- As adv, but for the tags: the receiver does not test that the other members have asked. -/
noncomputable def advU (α : Pt → K) (c : List Pt) (s : MS L O S m) : MA Pt L X O A → Dist (MC m K Pt L X O C × MS L O S m)
  | .dlv j r y t => if j ∉ c ∧ (j, r) ∈ Mac.Vs.names s.b ∧ s.n < d ∧ B.adm r.G r.fn then
      (if t = smul (α j) y + r.fn (ext K (beta S val m (α j) s j)) then
        .pure (.bit true, { s with n := s.n + 1, acc := (j, r, y) :: s.acc }) else .pure (.bit false, { s with n := s.n + 1 }))
      else .pure (.bit false, s)
  | q => adv B S val m d [] α c s q
@[reducible] noncomputable def untagged (hS : Fixed S val) (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X)) :
    Host Pt (Rq L B) (Vals m Pt X) (BH Pt L X O) (BB Pb O) (MA Pt L X O A) (MC m K Pt L X O C) :=
  { host B m d hS DK DM [] with
    adv := fun c s q => (advU (val := val) B m d s.1 c s.2 q).map fun r => (r.1, (s.1, r.2))
    keepA := fun c s q r h => by
      obtain ⟨y, hy, rfl⟩ := supp_map h
      have k : ∀ q, (adv B S val m d [] s.1 c s.2 q).Supp y → vals S val m y.2 = vals S val m s.2 ∧ adm B (Mac.Vs.names s.2.b) ⊆ adm B (Mac.Vs.names y.2.b) :=
        fun q hy => let a := adv_supp hS hy; ⟨vals_eq a.1 a.2.2.1, by rw [a.2.2.2]; exact fun _ h => h⟩
      cases q with
      | dlv j r y t => simp only [advU] at hy; (repeat' split at hy) <;> cases supp_pure hy <;> exact ⟨rfl, fun _ h => h⟩
      | key j => exact k _ hy
      | got j => exact k _ hy
      | src a => exact k _ hy }
end

section
variable {K Pt L N X O : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X}
variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)] {P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)}
def msgOf : TA m K L B → Option Pt → O | .inr (.inl (.inl (.msg (some u)))) => u | _ => 0
/-- i and j ask on l, and i alone asks on l'. The sums for l are delivered to i for l'. The output tells whether i gets a value. -/
noncomputable def replay (l l' : Rq L B) (i j : Pt) : Prog (TQ L B) (TA m K L B) Bool :=
  .ask (.inl (.inl (.info i 0))) fun _ => .ask (.inl (.inl (.opn i l.1))) fun _ => .ask (.inl (.inl (.opn j l.1))) fun _ =>
    .ask (.inl (.inl (.opn i l'.1))) fun _ => .ask (.inr (.inl (.inl (.msg i l)))) fun u => .ask (.inr (.inl (.inl (.msg j l)))) fun w =>
      .ask (.inr (.inl (.inr (.dlv i l'.1 ((msgOf u + msgOf w) none) ((msgOf u + msgOf w) (some i)))))) fun _ =>
        .ask (.inl (.inl (.get i l'.1))) fun v => .ret (decide (∃ y, v = .inl (.inl (.val (some y)))))
variable {l l' : Rq L B} {i j : Pt} {fit : List Pt → Prop}
theorem opn_c1 {l : Rq L B} (h : Two l φ i j) {k} (hk : k ∈ l.1.W) (lg al) (x : X) (G) :
    ((bh B [] ⟨c1 φ x, lg, al⟩ (.opn k l.1)).run (keyed Pt φ μ).hon x).E G =
      G ((.bit true, ⟨c1 φ x, (k, l.1, l.1.fn ((c1 φ x).val B.x0)) :: lg, al⟩), x) := by
  simp only [bh, box]
  rw [if_pos ⟨Eng.m0 k, hk, l.2.1, l.2.2⟩, E_run_map, h.G]
  exact Eng.E_all _ _ _
theorem replay_real (hL : Below K B m) (hP : Opens K P) (h : Two l φ i j) (h' : Two l' φ i j) {d : Nat} (hd : 0 < d) {D : Dist N} {ps} {DK : Dist (Pt → K)} {DM}
    (mD : D.mass = 1) (hp : ps ≠ []) (mK : DK.mass = 1) (mM : DM.mass = 1) (mμ : μ.mass = 1) :
    Ev.pr (engine P fit D ps (untagged B m d (keyed_fixed (φ := φ) (μ := μ)) DK DM)) (replay (K := K) l l' i j) = 1 := by
  let Z := untagged (L := L) B m d (keyed_fixed (Pt := Pt) (φ := φ) (μ := μ)) DK DM
  have hn : ∀ co α s q G, (stR P fit D ps Z ([], (co, (α, s))) (.inl (.inl q))).E G =
      (hon B (keyed Pt φ μ) m [] s q).E fun r => G (.inl (.inl r.1), ([], (co, (α, r.2)))) := fun ⟨ω, t⟩ α s q G => by
    rw [stR_hon, E_map, E_map, E_map]
    show ((hon B (keyed Pt φ μ) m [] s q).map fun r => (r.1, (α, r.2))).E _ = _
    rw [E_map]
  have op : ∀ {l : Rq L B}, Two l φ i j → ∀ k ∈ l.1.W, ∀ M lg x G, (hon B (keyed Pt φ μ) m [] { M := M, b := ⟨c1 φ x, lg, []⟩, s := x } (.opn k l.1)).E G =
      G (.bit true, { M := M, b := ⟨c1 φ x, (k, l.1, l.1.fn ((c1 φ x).val B.x0)) :: lg, []⟩, s := x }) := fun h k hk M lg x G => by
    simp only [hon, wrap, E_map]; exact opn_c1 (μ := μ) h hk _ _ _ _
  show ((((μ.bind fun x => DK.bind fun α => DM.map fun M => ((α, { M := M, s := x }) : Z.σ)).bind fun s => D.map fun ω =>
    (((ω, []), s) : (N × Table (Rq L B) (Pads Pt (Option Pt → O))) × Z.σ)).map fun s => (([] : List Pt), s)).bind
      ((replay (K := K) l l' i j).run (stR P fit D ps Z)) |>.map Prod.fst).E (fun b => ind (id b)) = _
  simp only [E_map, E_bind, replay, Prog.run, E_pure]
  refine (E_congr (g := fun _ => 1) _ fun x => (E_congr (g := fun _ => 1) _ fun α => (E_congr (g := fun _ => 1) _ fun M =>
    (E_congr (g := fun _ => 1) _ fun ω => ?_).trans mD).trans mM).trans mK).trans mμ
  rw [hn, k_info]; dsimp only
  rw [hn, op h i (by simp [h.W])]; dsimp only
  rw [hn, op h j (by simp [h.W])]; dsimp only
  rw [hn, op h' i (by simp [h'.W])]; dsimp only
  generalize hs : (⟨M, 0, [], ⟨c1 φ x, [(i, l'.1, _), (j, l.1, _), (i, l.1, _)], []⟩, x⟩ : MS L O (keyed Pt φ μ) m) = s
  have nm : Mac.Vs.names s.b = [(i, l'.1), (j, l.1), (i, l.1)] := by rw [← hs]; rfl
  have li : (i, l) ∈ Z.log (α, s) := mem_adm.2 (by simp [nm])
  have lj : (j, l) ∈ Z.log (α, s) := mem_adm.2 (by simp [nm])
  rw [stR_own, E_map, E_map, E_map, show lab Z ([], (α, s)) (.msg i l) = some l from if_pos li, draw,
    @E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl]
  refine (E_congr (g := fun _ => 1) _ fun p => ?_).trans (mass_unif hp)
  rw [stR_own, E_map, E_map, E_map, show lab Z ([], (α, s)) (.msg j l) = some l from if_pos lj, draw,
    @E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ p (by simp [look])]
  have k := sums_pass (val := fun x _ => x) hL hP α s ω p l i
  have b : msgOf (K := K) (.inr (.inl (.inl (aR P Z ω ([], (α, s)) p (.msg i l))))) + msgOf (K := K) (.inr (.inl (.inl (aR P Z ω ([], (α, s)) p (.msg j l))))) =
      tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k := by
    simp only [aR, answer, li, lj, if_true, msgOf, h.W, tot, List.foldr]
    show _ = P.ψ l i (P.sh ω i + P.base i (Z.val (α, s))) + _ + (P.ψ l j (P.sh ω j + P.base j (Z.val (α, s))) + _ + 0)
    grind
  dsimp only
  rw [stR_src, E_map, E_map, E_map, b]
  generalize (tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k) = y at k
  show ((advU (val := fun x _ => x) B m d α [] s (.dlv i l'.1 (y none) (y (some i)))).map fun r => (r.1, (α, r.2))).E _ = _
  rw [E_map, advU, if_pos ⟨List.not_mem_nil, by simp [nm], by rw [← hs]; exact hd, l'.2.2⟩, if_pos (by rw [k.2, h.fn, h'.fn]), E_pure, hn]
  simp only [hon, E_pure, List.find?_cons, and_self, decide_true, Option.map_some]
  exact congrArg ind (decide_eq_true ⟨_, rfl⟩)
theorem replay_ideal (h : Two l φ i j) (h' : Two l' φ i j) (ne : l.1 ≠ l'.1) (σ) :
    Ev.pr (Simu.on σ (vboxA fit B (keyed Pt φ μ))) (replay (K := K) (m := m) l l' i j) ≤ 0 := by
  let st := eS σ.step (vH (L := L) fit B (keyed Pt φ μ)) (vA fit B (keyed Pt φ μ))
  let I := fun s : VS (keyed Pt φ μ) L O => s.1 = [] ∧ (∀ v, (j, l'.1, v) ∉ s.2.1.log) ∧ (i, l'.1) ∉ s.2.1.allowed
  have es : (Simu.on σ (vboxA fit B (keyed Pt φ μ))).sys.step = st := funext fun s => funext fun q => by cases q <;> rfl
  have kp : ∀ s q, I s → True → ∀ r, (vA fit B (keyed Pt φ μ) s q).Supp r → I r.2 := fun ⟨c, b, x⟩ q a _ r hr => by
    rcases q with (q | e) | _
    · refine Eng.supp_of_mono (P := fun y : _ × VS (keyed Pt φ μ) L O => I y.2) (fun G G' k => ?_) hr
      rw [vA_net, vA_net]
      cases q <;> simp only [vn, vbox]
      · rw [E_ret, E_ret]; exact k _ a
      · split
        · next z =>
          rw [E_ret, E_ret]
          refine k _ ⟨a.1, a.2.1, fun x => (List.mem_cons.1 x).elim (fun e => ?_) a.2.2⟩
          cases e
          obtain ⟨v, hv⟩ := z.2.1 j (by simp [h'.W]) (by have := a.1; dsimp only at this; subst this; exact Eng.m0 j)
          exact a.2.1 v hv
        · rw [E_ret, E_ret]; exact k _ a
      · rw [E_ret, E_ret]; exact k _ a
    · exact e.elim
    · cases supp_pure hr; exact a
  have av : ∀ s q G, I s.2 → (∀ r : _ × σ.τ × VS (keyed Pt φ μ) L O, I r.2.2 → G r ≤ 0) → (st s (.inr q)).E G ≤ 0 := fun s q G a k => by
    simp only [st, eS, E_map, wrap]
    exact E_le_const _ Rat.le_refl fun r hr => k _ (Mut.run_keeps _ I kp (Mut.Only.all _) _ a r hr)
  have hn : ∀ t c b x q G, (st (t, (c, (b, x))) (.inl (.inl q))).E G =
      ((bh B c b q).run (keyed Pt φ μ).hon x).E fun r => G (.inl (.inl r.1.1), (t, (c, (r.1.2, r.2)))) := fun t c b x q G => by
    simp only [st, eS, E_map]; exact vH_box fit B (keyed Pt φ μ) c b x q _
  unfold Ev.pr Pr
  rw [Comp.E_out, es]
  show ((((μ.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt O L X O), s)).map fun s => (([] : List Pt), s)).map
    fun s => (σ.t0, s)).E fun s => ((replay (K := K) l l' i j).run st s).E fun r => ind (id r.1)) ≤ 0
  simp only [E_map, E_bind, replay, Prog.run, E_pure]
  refine E_le_const _ Rat.le_refl fun x _ => le_of_eq_of_le ((hn _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_read _ _ _ _))) ?_
  simp only [keep0, c1_0, Option.map_some]
  rw [hn, opn_c1 h (by simp [h.W]), hn, opn_c1 h (by simp [h.W]), hn, opn_c1 h' (by simp [h'.W])]
  refine av _ _ _ ⟨rfl, fun v x => ?_, List.not_mem_nil⟩ fun r1 h1 => av _ _ _ h1 fun r2 h2 => av _ _ _ h2 fun ⟨_, t, c, b, y⟩ h3 => ?_
  · simp [h.ne.symm, ne.symm] at x
  · rw [hn]; simp only [bh, box, E_ret, if_neg h3.2.2]
    rw [_root_.decide_eq_false fun ⟨_, e⟩ => nomatch e]; exact Rat.le_refl
end

open Arith Unif
variable {K Pt L X O : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g f d : Nat} {B : BoxPar Pt X O} {pt : Pt → K}
  {φ : X → O} {μ : Dist X}
/-- **The tags are needed.** Without them the sums of an earlier request with the same map pass for a request that another honest member did
not make, and every simulator has error 1. -/
theorem tags_needed (h : Degree K pt B m g) {l l' : Rq L B} {i j : Pt} (t : Two l φ i j) (t' : Two l' φ i j) (ne : l.1 ≠ l'.1)
    (hd : 0 < d) (mμ : μ.mass = 1) {δ : Rat} (σ) :
    letI := ofMod K X; letI := ofMod K O
    Realizes δ (engine (shamir L (Option Pt) h) (·.length ≤ f) (unifT _) (univ _)
      (untagged B m d (keyed_fixed (φ := φ) (μ := μ)) (keys K Pt) (unifT _))) σ (vboxA (·.length ≤ f) B (keyed Pt φ μ)) → 1 ≤ δ := fun hσ => by
  letI := ofMod K X; letI := ofMod K O
  have a := replay_real (P := shamir L (Option Pt) h) (fit := (·.length ≤ f)) (D := unifT _) (ps := univ _) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩) t t' hd
    (unifT_mass _ (h := ⟨0⟩)) (List.ne_nil_of_mem (mem_univ fun _ _ => 0)) keys_one (unifT_mass _ (h := ⟨fun _ _ => 0⟩)) mμ
  have b := replay_ideal (μ := μ) (fit := (·.length ≤ f)) t t' ne σ
  have c := hσ _ (replay l l' i j) _ Ev.test_id
  unfold Ev.pr Pr at a b
  grind
/-- With the tags the same replay succeeds with probability at most d / |K|. -/
theorem replay_tagged (h : Degree K pt B m g) {l l' : Rq L B} {i j : Pt} (t : Two l φ i j) (t' : Two l' φ i j) (ne : l.1 ≠ l'.1)
    (hf : f ≤ g) :
    letI := ofMod K X; letI := ofMod K O
    Ev.pr (shares L h (keyed_fixed (φ := φ) (μ := μ)) f d) (replay l l' i j) ≤ d * (card K : Rat)⁻¹ := by
  letI := ofMod K X; letI := ofMod K O
  have b := replay_ideal (μ := μ) (fit := (·.length ≤ f)) t t' ne (sharesSim L Empty Empty h d)
  have c := shares_vbox (L := L) h (keyed_fixed (φ := φ) (μ := μ)) hf d _ (replay l l' i j) _ Ev.test_id
  unfold Ev.pr Pr at b ⊢
  grind
end Frm.Ad.Pad
