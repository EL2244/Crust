import Frm.AdPadFree
import Frm.AdRunSig
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Sum (Par net tot ofMod)

open Frm.Ad.Eng (keyed c1 c1_0 keep0 E_read keyed_fixed)
set_option linter.unusedSectionVars false
section
variable {K Pt L N X O : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X}
variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)] (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O))
/-- One delivery to i for each guess a of its key: e is added to the value and a e to the MAC. -/
def tries (l : Rq L B) (i : Pt) (y : Option Pt → O) (e : O) (k : Prog (TQ L B) (TA m K L B) Bool) :
    List K → Prog (TQ L B) (TA m K L B) Bool
  | [] => k
  | a :: u => .ask (.inr (.inl (.inr (.dlv i l.1 (y none + e) (y (some i) + smul a e))))) fun _ => tries l i y e k u
/-- As script, with one delivery for each guess in u. -/
noncomputable def hunt (l : Rq L B) (i j : Pt) (u : List K) (e : O) : Prog (TQ L B) (TA m K L B) Bool :=
  .ask (.inl (.inl (.info i 0))) fun y => .ask (.inl (.inl (.opn i l.1))) fun _ => .ask (.inl (.inr j)) fun _ =>
    .ask (.inr (.inl (.inl (.msg i l)))) fun v => .ask (.inr (.inl (.inl (.share j)))) fun s => .ask (.inr (.inl (.inl (.pad j i l)))) fun p =>
      tries l i (both2 P l j v s p) e (.ask (.inl (.inl (.get i l.1))) fun v =>
          .ret (decide (∃ z, y = .inl (.inl (.pub (some z))) ∧ v = .inl (.inl (.val (some (z + e))))))) u
variable {P} {l : Rq L B} {i j : Pt} {fit : List Pt → Prop}
theorem hunt_budget (u : List K) (e : O) : Budget (advCost _ deliveries) (hunt P l i j u e) u.length := by
  refine ⟨Nat.zero_le _, fun y => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
    ⟨Nat.zero_le _, fun _ => ?_⟩⟩⟩⟩⟩⟩
  show Budget _ _ u.length
  induction u with
  | nil => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | cons a u ih => exact ⟨Nat.succ_pos _, fun _ => ih⟩
theorem hunt_real (hL : Below K B m) (hP : Opens K P) (h : Two l φ i j) (fj : fit [j]) {D : Dist N} {ps} {DK : Dist (Pt → K)} {DM}
    (mD : D.mass = 1) (hp : ps ≠ []) (mM : DM.mass = 1) (mμ : μ.mass = 1) (u : List K) (e : O) :
    DK.E (fun α => ind (decide (α i ∈ u))) ≤
      Ev.pr (engine P fit D ps (free B m (keyed_fixed (φ := φ) (μ := μ)) DK DM)) (hunt P l i j u e) := by
  let Z := free (L := L) B m (keyed_fixed (Pt := Pt) (φ := φ) (μ := μ)) DK DM
  have hn : ∀ c co α s q G, (stR P fit D ps Z (c, (co, (α, s))) (.inl (.inl q))).E G =
      (hon B (keyed Pt φ μ) m c s q).E fun r => G (.inl (.inl r.1), (c, (co, (α, r.2)))) := fun c ⟨ω, t⟩ α s q G => by
    rw [stR_hon, E_map, E_map, E_map]
    show ((hon B (keyed Pt φ μ) m c s q).map fun r => (r.1, (α, r.2))).E _ = _
    rw [E_map]
  have ad : ∀ c co α s q G, (stR P fit D ps Z (c, (co, (α, s))) (.inr (.inl (.inr q)))).E G =
      (adv B (keyed Pt φ μ) (fun x _ => x) m 1 [] α c s q).E fun r =>
        G (.inr (.inl (.inr r.1)), (c, (co, (α, { r.2 with n := 0 })))) := fun c ⟨ω, t⟩ α s q G => by
    rw [stR_src, E_map, E_map, E_map]
    show ((adv B (keyed Pt φ μ) (fun x _ => x) m 1 [] α c s q).map fun r => (r.1, (α, ({ r.2 with n := 0 } : MS L O _ m)))).E _ = _
    rw [E_map]
  have ow : ∀ c ω t s e G, (stR P fit D ps Z (c, ((ω, t), s)) (.inr (.inl (.inl e)))).E G =
      (draw ps t (lab Z (c, s) e)).E fun p => G (.inr (.inl (.inl (aR P Z ω (c, s) p.1 e))), (c, ((ω, p.2), s))) := fun c ω t s e G => by
    rw [stR_own, E_map, E_map, E_map]
  show _ ≤ ((((μ.bind fun x => DK.bind fun α => DM.map fun M => ((α, { M := M, s := x }) : Z.σ)).bind fun s => D.map fun ω =>
    (((ω, []), s) : (N × Table (Rq L B) (Pads Pt (Option Pt → O))) × Z.σ)).map fun s => (([] : List Pt), s)).bind
      ((hunt P l i j u e).run (stR P fit D ps Z)) |>.map Prod.fst).E (fun b => ind (id b))
  simp only [E_map, E_bind]
  refine Rat.le_trans (le_of_eq' ((Rat.one_mul _).symm.trans (by rw [← mμ, ← E_const]))) (E_mono _ fun x => E_mono _ fun α => ?_)
  by_cases hu : α i ∈ u
  case neg =>
    rw [_root_.decide_eq_false hu]
    exact E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  rw [_root_.decide_eq_true hu]
  refine le_of_eq' (Eq.symm ((E_congr (g := fun _ => 1) _ fun M => (E_congr (g := fun _ => 1) _ fun ω => ?_).trans mD).trans mM))
  simp only [hunt, E_ask]
  rw [hn, k_info]; dsimp only
  rw [hn, k_opn h]; dsimp only
  rw [stR_fall, if_pos fj, E_map, E_pure]; dsimp only
  generalize hs : (⟨M, 0, [], ⟨c1 φ x, [(i, l.1, _)], []⟩, x⟩ : MS L O (keyed Pt φ μ) m) = s
  have nm : Mac.Vs.names s.b = [(i, l.1)] := by rw [← hs]; rfl
  have lg : (i, l) ∈ Z.log (α, s) := mem_adm.2 (by rw [nm]; exact List.mem_cons_self)
  have l1 : lab Z ([j], (α, s)) (.msg i l) = some l := if_pos lg
  have l3 : lab Z ([j], (α, s)) (.pad j i l) = some l := if_pos List.mem_cons_self
  rw [ow, l1, draw, @E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl]
  refine (E_congr (g := fun _ => 1) _ fun p => ?_).trans (mass_unif hp)
  rw [ow]
  refine (E_pure _ _).trans ?_
  dsimp only
  rw [ow, l3, draw, @E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ p (by simp [look])]; dsimp only
  have k := sums_pass (val := fun x _ => x) hL hP α s ω p l i
  have b : both2 (K := K) P l j (.inr (.inl (.inl (aR P Z ω ([j], (α, s)) p (.msg i l)))))
      (.inr (.inl (.inl (aR P Z ω ([j], (α, s)) (fun _ _ => 0) (.share j))))) (.inr (.inl (.inl (aR P Z ω ([j], (α, s)) p (.pad j i l))))) =
      tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k := by
    simp only [aR, answer, lg, if_true, List.mem_singleton, both2, (hP l).1, h.W, tot, net, List.foldr]
    show _ = P.ψ l i (P.sh ω i + P.base i (Z.val (α, s))) + _ + (P.ψ l j (P.sh ω j + P.base j (Z.val (α, s))) + _ + 0)
    grind
  rw [b]
  generalize (tot l.1.W fun k => P.ψ l k (P.sh ω k + P.base k (vals _ (fun x _ => x) m s)) + net (P.W l) p k) = y at k
  have c : Can B 1 0 [j] (Mac.Vs.names s.b) i l.1 := by
    refine ⟨by simp [h.ne], by simp [nm], ⟨fun k hk n => ?_, i, by simp [h.W], by simp [h.ne]⟩, Nat.one_pos, l.2.2⟩
    simp only [h.W, List.mem_cons, List.not_mem_nil, or_false] at hk n
    simp [nm, hk.resolve_right n]
  have y0 : y none = φ x := by rw [k.1, h.fn, ← hs]
  rw [show s = { s with n := 0, acc := [] } by rw [← hs]]
  generalize hacc : ([] : Mv.Acc Pt L X O) = acc
  have inv : α i ∈ u ∨ ∃ t, acc = (i, l.1, y none + e) :: t := .inl hu
  clear hu hacc
  induction u generalizing acc with
  | nil =>
    obtain ⟨t, rfl⟩ := inv.resolve_left List.not_mem_nil
    simp only [tries, E_ask]; rw [hn]
    simp only [hon, E_pure, E_ret, List.find?_cons, and_self, decide_true, Option.map_some, y0]
    exact congrArg ind (_root_.decide_eq_true ⟨_, rfl, rfl⟩)
  | cons a u ih =>
    simp only [tries, E_ask]; rw [ad]; simp only [adv]
    rw [if_pos c]
    split
    · rw [E_pure]; exact ih _ (.inr ⟨_, rfl⟩)
    · next n =>
      rw [E_pure]
      refine ih _ (inv.imp_left fun x => (List.mem_cons.1 x).resolve_left fun ea => n ⟨?_, fun n => nomatch n⟩)
      show _ = _ + l.1.fn (ext K (beta (keyed Pt φ μ) (fun x _ => x) m (α i) s i))
      rw [k.2, Mod.smul_add, ea, Eng.swap K]
theorem hunt_ideal (h : Two l φ i j) (u : List K) {e : O} (he : e ≠ 0) (σ) :
    Ev.pr (Simu.on σ (vboxA fit B (keyed Pt φ μ))) (hunt P l i j u e) ≤ 0 := by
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
    fun s => (σ.t0, s)).E fun s => ((hunt P l i j u e).run st s).E fun r => ind (id r.1)) ≤ 0
  simp only [E_map, hunt, E_ask]
  refine E_le_const _ Rat.le_refl fun x _ => le_of_eq_of_le ((hn _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_read _ _ _ _))) ?_
  simp only [keep0, c1_0, Option.map_some]
  have last : ∀ y (s : σ.τ × VS (keyed Pt φ μ) L O), s.2.2.1.c = c1 φ x → ((tries l i y e (.ask (.inl (.inl (.get i l.1))) fun v => .ret (decide
      (∃ z, (.inl (.inl (.pub (some (φ x)))) : TA m K L B) = .inl (.inl (.pub (some z))) ∧ v = .inl (.inl (.val (some (z + e))))))) u).run st s).E
      (fun r => ind (id r.1)) ≤ 0 := fun y => by
    induction u with
    | cons a u ih => intro s hc; simp only [tries, E_ask]; exact av _ _ _ fun r hr => ih _ (hr.trans hc)
    | nil =>
      intro ⟨t, c, b, y⟩ hc
      simp only [tries, E_ask, E_ret]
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
    last _ _ ?_)
  rw [h4, h3, h2, h1]
end

section
open Arith Unif
variable {K Pt L X O : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g f : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} {φ : X → O} {μ : Dist X} {l : Rq L B} {i j : Pt} {e : O} {δ : Rat}
theorem unif_mem {u : List K} (hu : u.Nodup) : (unifT K).E (fun a => ind (decide (a ∈ u))) = u.length * (card K : Rat)⁻¹ := by
  induction u with
  | nil => simp [E_zero]
  | cons b u ih =>
    have n := List.nodup_cons.1 hu
    have pt1 : (unifT K).E (fun a => ind (decide (a = b))) = (card K : Rat)⁻¹ := by
      have := Comp.Mac.unif_point b
      rw [Rat.div_def, Rat.one_mul] at this
      exact (E_congr _ fun a => by congr).trans this
    have : (unifT K).E (fun a => ind (decide (a ∈ b :: u))) = (unifT K).E fun a => ind (decide (a = b)) + ind (decide (a ∈ u)) :=
      E_congr _ fun a => by
        by_cases x : a = b
        · subst x; simp [n.1, Rat.add_zero]
        · simp [x, Rat.zero_add]
    rw [this, E_add, ih n.2, pt1, List.length_cons]
    push_cast; grind
theorem keys_mem (i : Pt) {u : List K} (hu : u.Nodup) : (keys K Pt).E (fun α => ind (decide (α i ∈ u))) = u.length * (card K : Rat)⁻¹ := by
  rw [keys, Mv.keys_fresh (unifT_mass K (h := ⟨0⟩)) 0 _ i (mem_univ i)]
  simp only [put_self, unif_mem hu, E_const]
  rw [show (Mv.keys (unifT K) 0 (univ Pt)).mass = 1 from keys_one, Rat.one_mul]
theorem hunt_uncapped (h : Degree K pt B m g) (t : Two l φ i j) (hf : 0 < f) (mμ : μ.mass = 1) {u : List K} (hu : u.Nodup) :
    letI := ofMod K X; letI := ofMod K O
    u.length * (card K : Rat)⁻¹ ≤ Ev.pr (uncapped L h (keyed_fixed (φ := φ) (μ := μ)) f) (hunt (shamir L (Option Pt) h) l i j u e) :=
  letI := ofMod K X; letI := ofMod K O
  keys_mem i hu ▸ hunt_real (fit := (·.length ≤ f)) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩) t hf (unifT_mass _ (h := ⟨0⟩))
    (List.ne_nil_of_mem (mem_univ fun _ _ => 0)) (unifT_mass _ (h := ⟨fun _ _ => 0⟩)) mμ u e
/-- **The error d / |K| is attained.** With d tests, d distinct guesses of the key of a receiver make it accept a false value with
probability d / |K|, and every simulator errs by that much. -/
theorem guess_error (h : Degree K pt B m g) (t : Two l φ i j) (hf : 0 < f) (mμ : μ.mass = 1) (he : e ≠ 0) {d : Nat} (hd : d ≤ card K) (σ)
    (hσ : Realizes δ (shares L h (keyed_fixed (φ := φ) (μ := μ)) f d) σ (vboxA (·.length ≤ f) B (keyed Pt φ μ))) :
    d * (card K : Rat)⁻¹ ≤ δ := by
  letI := ofMod K X; letI := ofMod K O
  have hu : ((univ K).take d).Nodup := nodup_univ.sublist (List.take_sublist _ _)
  have len : ((univ K).take d).length = d := List.length_take_of_le hd
  have a := hunt_uncapped (e := e) h t hf mμ hu
  have b := hunt_ideal (P := shamir L (Option Pt) h) (μ := μ) (fit := (·.length ≤ f)) t ((univ K).take d) he σ
  have c := hσ _ (hunt (shamir L (Option Pt) h) l i j ((univ K).take d) e) _ Ev.test_id
  have k := uncapped_le (L := L) h (keyed_fixed (φ := φ) (μ := μ)) f d _ (hunt (shamir L (Option Pt) h) l i j ((univ K).take d) e)
    ((hunt_budget _ e).mono (Nat.le_of_eq len)) _ Ev.test_id
  rw [len] at a
  unfold Ev.pr Pr at a b
  grind
/-- **The budget is needed.** With no cap on tests, one delivery for each element of K makes a receiver accept a false value, and every
simulator errs by 1. -/
theorem budget_needed (h : Degree K pt B m g) (t : Two l φ i j) (hf : 0 < f) (mμ : μ.mass = 1) (he : e ≠ 0) (σ)
    (hσ : Realizes δ (uncapped L h (keyed_fixed (φ := φ) (μ := μ)) f) σ (vboxA (·.length ≤ f) B (keyed Pt φ μ))) : 1 ≤ δ := by
  letI := ofMod K X; letI := ofMod K O
  have a := hunt_uncapped (e := e) h t hf mμ (nodup_univ (α := K))
  have b := hunt_ideal (P := shamir L (Option Pt) h) (μ := μ) (fit := (·.length ≤ f)) t (univ K) he σ
  have c := hσ _ (hunt (shamir L (Option Pt) h) l i j (univ K) e) _ Ev.test_id
  have n : ((univ K).length : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (List.length_pos_of_mem (mem_univ (0 : K)))
  rw [card, Rat.mul_inv_cancel _ n] at a
  unfold Ev.pr Pr at a b
  grind
end

open Frm.Sig
variable {K Pt N X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] {m : Nat} {S : Sigma K X Y In HX HY} {B : BoxPar Pt X (Y × X)}
  [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → Y × X)]
/-- **The budget counts deliveries**: the session of schnorr_session, with its one delivery, is within budget 1 and not within budget 0. -/
theorem session_budget (P : Par Pt (Rq (Lab Nat In) B) N (Vals m Pt X) (Option Pt → Y × X)) {i j : Pt} (a : In) (h : Pair S B i j) :
    let c := advCost (SH Pt In HX ⊕ Pt) (Sum.elim (fun _ : (Pt × Act Nat In) ⊕ Pt => 0)
      (Sum.elim (deliveries : LQ In B → Nat) fun _ : HX => 0))
    Budget c (session (m := m) P a h) 1 ∧ ¬ Budget c (session (m := m) P a h) 0 := by
  intro c
  have z := Nat.zero_le
  have ow : ∀ e, Budget c (own (m := m) (K := K) (HX := HX) (HY := HY) e) 0 := fun e => ⟨Nat.le_refl _, fun b => by
    dsimp only; split; trivial; exact budget_fail _ _⟩
  constructor
  · have s : Budget c (start (m := m) (K := K) (HX := HX) (HY := HY) (B := B) a i j) 0 :=
      ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun _ =>
        ⟨z _, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have r1 : Budget c (round1 (m := m) a h) (0 + (0 + 1)) := (ow _).bind fun _ => (ow _).bind fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩
    have r2 : ∀ y R, Budget c (round2 P a h y R) 0 := fun y R => ⟨z _, fun b => by
      dsimp only; split
      · exact (ow _).bind (m := 0) fun _ => (ow _).bind (m := 0) fun _ => budget_map (ow _) _
      · exact budget_fail _ _⟩
    refine s.bind (m := 1) fun _ => r1.bind (m := 0) fun R => ⟨z _, fun _ => ⟨z _, fun _ => ⟨z _, fun b => ?_⟩⟩⟩
    dsimp only; split
    · exact (r2 _ _).bind (m := 0) fun _ => budget_hashA _ _
    · trivial
  · intro b
    let x : (SB (Pub Pt Y) HY ⊕ Unit) ⊕ SA' m K In HY B := .inr (.inr (.inl (.inl (.inl (.msg none)))))
    exact Nat.not_succ_le_zero 0 (((((((((((b.2 x).2 x).2 x).2 x).2 x).2 x).2 x).2 x).2 x).2 x).2 x).1
end Frm.Ad.Pad
