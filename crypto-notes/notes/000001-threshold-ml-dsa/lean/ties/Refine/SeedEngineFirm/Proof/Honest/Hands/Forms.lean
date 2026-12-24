import Refine.SeedEngineFirm.Proof.Honest.Hands.Words
import Refine.SeedEngineFirm.Proof.Honest.Rows.Parts
import Refine.SeedEngine.Proof.Later.Base
/-! # Formed points fit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Rows (drawnAt Gives)
variable {ι R : Type} [CommRing R] {t : keys.Terms} {A : ℕ} {setup : Bytes} {seed : ℕ → Bytes} {k : ℕ → keys.Keys} {P : Plan}

/-! ## Drawn points -/
theorem curve_sets (O : OneSetup t setup seed A k) (x : ℕ → R) (a : R) (rid : Bytes) (G : Region) (piece : Bytes → R) :
    curve x t.f.val A fun l => overSets (k l) rid G fun U κ => phi x a U l * piece κ := by
  refine ⟨_, Fit.spread_degree (x := x) (a := a) fun U => if InFamily G.family U then piece (kappa (seed U) G.stream setup U rid) else 0, fun l => ?_⟩
  rw [← Fit.held_point O l.2 fun U s => if InFamily G.family U then piece (kappa s G.stream setup U rid) else 0]
  simp only [overSets, Finset.sum_filter, (O.2 l l.2).2.2.2.1, mul_ite, mul_zero]
theorem inF_phi (a : Fq) (U j : ℕ) : inF (phi pointQ a U j) = phi (fun j => inF (pointQ j)) (inF a) U j := by
  show toF _ = phi (fun j => toF _) (toF _) U j
  simp only [phi, map_prod, map_mul, map_sub, Fit.map_inverse]
theorem drawn_lie (F : FirmOk P) (O : OneSetup P.terms setup seed A k) (aes names) {w} (hw : w < P.nodes.val.length) (r a c : ℕ) :
    Lie P.terms (node P w).ring c A fun l => drawnAt aes (k l) names P w r a := by
  have ring := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
  have e1 (l : In A) := (O.2 l l.2).2.1
  have e2 (l : In A) := (O.2 l l.2).2.2.1
  have le (n) (e : (node P w).ring = .Z n ∧ n.val ≤ firmBits P ∨ (node P w).ring = .L n ∧ n.val = firmBits P) : n.val ≤ heldBits P w := by
    have := F.rings.1
    have : n.val ≤ held P n.val := by unfold held; split <;> omega
    rcases e with ⟨e, _⟩ | ⟨e, -⟩ <;> simp only [heldBits, e, le_refl]
    split <;> omega
  unfold drawnAt Batch.total
  generalize heldBits P w = h at le
  rcases ring with (e | e | e | e) | (e | e) | ⟨n, h1, e⟩
  on_goal 7 => have le := le n e; rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [e] <;> refine on_each (each_down F.terms h1 le ?_) c
  all_goals
    try (simp only [e]; refine on_each ?_ c)
    simp only [e1, e2, Vec.ks, Vec.qs, Vec.fs, Vec.ss, Vec.ts, Vec.ls_two, phis, inF_phi, Later.inP_phi]
    exact Each.map_const _ fun i _ => curve_sets O ..

/-! ## Sums of bits -/
theorem linear_each {M : (ι → K) → Prop} (L : Lin M) (c : ∀ a, M fun _ => a) (n : Node) {x : ι → ℕ → Vec} (u : ℕ → Vec)
    (hb : ∀ a ∈ operands n.op, (∀ b, n.op ≠ .Low b) → ∃ y, Each M y ∧ ∀ l, x l a = .k (y l))
    (hl : ∀ a, n.op = .Low a → Each M fun l => (x l a.val).lows) : Each M fun l => (linear n (x l) u).ks := by
  have all (y : List K) : Each M fun _ => y := by simpa using Each.map_const (S := M) (f := fun _ a => a) y fun a _ => c a
  have sum {a b : ι → List K} (ha : Each M a) (hb : Each M b) := ha.zipWith hb (T := M) (f := (· + ·)) fun _ _ => L.add
  unfold linear
  generalize n.op = op at *
  cases op with
  | Xor a b =>
    obtain ⟨y, h1, e1⟩ := hb a.val (by simp [operands]) nofun
    obtain ⟨z, h2, e2⟩ := hb b.val (by simp [operands]) nofun
    simpa only [e1, e2, Vec.add, Vec.ks] using sum h1 h2
  | Not a =>
    obtain ⟨y, h1, e1⟩ := hb a.val (by simp [operands]) nofun
    simpa only [e1, Vec.add, Vec.ks] using sum h1 (all _)
  | And a p =>
    obtain ⟨y, h1, e1⟩ := hb a.val (by simp [operands]) nofun
    simp only [e1]
    cases u p.val <;> first | exact .nil | exact h1.zipWith (Each.const _) (by rintro _ _ ha ⟨b, -, rfl⟩; exact L.right ha b)
  | Flip a p =>
    obtain ⟨y, h1, e1⟩ := hb a.val (by simp [operands]) nofun
    simp only [e1]
    cases u p.val <;> first | exact .nil | exact sum h1 (all _)
  | Sum l one =>
    obtain ⟨y, h, e⟩ := (Each.const l.val).foldl (T := fun v : ι → Vec => ∃ y, Each M y ∧ ∀ l, v l = .k (y l)) (f := fun i v a => v.add (x i a.val)) (by
      rintro v _ ⟨y, h1, e1⟩ ⟨a, ha, rfl⟩
      obtain ⟨z, h2, e2⟩ := hb a.val (List.mem_map_of_mem ha) nofun
      exact ⟨_, sum h1 h2, fun l => by simp only [e1, e2]; rfl⟩) ⟨_, all _, fun _ => rfl⟩
    exact (funext fun l => congrArg Vec.ks (e l) : _ = y) ▸ h
  | Concat l =>
    refine Each.flatMap_const _ fun a ha => ?_
    obtain ⟨y, h1, e1⟩ := hb a.1.val (List.mem_map_of_mem (f := (·.1.val)) ha) nofun
    simpa only [e1, Vec.ks] using (h1.drop _).take _
  | Low a => exact hl a rfl
  | Pick l p =>
    refine Each.map_const _ fun i _ => (Each.flatMap_const _ fun a ha => ?_).getD L.zero i
    obtain ⟨y, h1, e1⟩ := hb a.val (List.mem_map_of_mem ha) nofun
    simpa only [e1, Vec.ks] using h1
  | _ => exact all _
theorem operand_bit {w} (N : NodeOk P w) (lo : Local (node P w).op) : (node P w).ring = .Bit ∧
    (∀ a ∈ operands (node P w).op, (∀ b, (node P w).op ≠ .Low b) → (node P a).ring = .Bit) ∧
    ∀ a, (node P w).op = .Low a → ∃ n, (node P a.val).ring = .Z n := by
  have N := N.2.2.2.2
  generalize (node P w).op = op at *
  cases op with
  | Xor a b => exact ⟨N.1, by simpa [operands] using ⟨N.2.1.1.2.1, N.2.2.1.2.1⟩, nofun⟩
  | Not a => exact ⟨N.1, by simpa [operands] using N.2.1.2.1, nofun⟩
  | And a p | Flip a p => exact ⟨N.1, by simpa [operands] using N.2.1.1.2.1, nofun⟩
  | Sum l _ => exact ⟨N.1, by simpa [operands] using fun a ha => (N.2.2 a ha).1.2.1, nofun⟩
  | Concat l => exact ⟨N.1, fun a ha _ => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact (N.2.2 b hb).1.2.1, nofun⟩
  | Pick l p => exact ⟨N.1, by simpa [operands] using fun a ha => (N.2.2.2.2.2.2.1 a ha).2.1, nofun⟩
  | Low a => exact ⟨N.1, fun _ _ c => absurd rfl (c a), by rintro _ ⟨⟩; exact N.2.2.1⟩
  | Zero => exact ⟨N, nofun, nofun⟩
  | OfSet _ => exact ⟨N.1, nofun, nofun⟩
  | _ => exact lo.elim
/-- The low bits of points modulo 2^n fit. -/
theorem lows_each (h : Valid t) {n : ℕ} (h1 : 1 ≤ n) {v : In A → Vec} (hv : ∀ l, ∃ b y, v l = .two b y ∧ n ≤ b)
    (e : Each (curve (pointZ (degreeOf t) n) t.f.val A) fun l => (v l).ls n) : Each (curve (pointE (degreeOf t)) t.f.val A) fun l => (v l).lows := by
  convert e.map (f := fun _ => redL h1) (S := curve (pointE (degreeOf t)) t.f.val A) fun a c => ?_ using 2 with l
  · obtain ⟨b, y, e, le⟩ := hv l
    simp only [e, Vec.lows, Vec.ls, List.map_map, Function.comp_def, ← down_eq le, red_down, funext (readAt_gen (h1.trans le))]
  · convert curve_map (redL h1) c using 2 with j
    rw [pointZ, digits_map, (zetaL_spec (degree_of h).1 h1).2, pointE, inE]

theorem lie_congr {ring c} {y y' : ℕ → Vec} (h : Lie t ring c A y) (e : ∀ l ∈ members A, y' l = y l) : Lie t ring c A y' := by
  cases ring <;> exact fun i hi => let ⟨u, a, b⟩ := h i hi; ⟨u, a, fun l hl => by simpa only [e l hl] using b l hl⟩
theorem forms_fit : FormsFit := fun W aes P setup seed A k g ids wanted F run O H hw ok => by
  have hP := SeedEngineFirm.Proof.firmMirrored_holds P F
  have on : OnlineOk P := by simpa [run] using F.mode
  have no (w) (lt : w < P.nodes.val.length) := (on.wires _ (node_eq lt ▸ List.getElem_mem lt)).2.1
  have pl (l) (hl : l ∈ members A) := (H.plans l hl).1
  have gives (l) (hl : l ∈ members A) := Rows.form_gives (pl l hl ▸ hP) (pl l hl ▸ no) (pl l hl ▸ hw) (ok l hl)
  have typed (l) (hl : l ∈ members A) := Rows.form_typed (aes := aes) (names := ids) (keys := some (k l)) W (pl l hl ▸ hP) (H.plans l hl).2.2
    (by rintro _ ⟨⟩; exact ⟨(O.2 l hl).1, pl l hl ▸ (O.2 l hl).2.1⟩) (pl l hl ▸ hw)
  have same (l) (hl : l ∈ members A) (i) (hi : i ∈ members A) (w) (n : Needs (g l) wanted w) : Needs (g i) wanted w := by
    induction n with
    | wanted c t => exact .wanted c fun q => t (((H.same l hl i hi).2 _).2 q)
    | read n c t ih =>
      refine .read ih ?_ fun q => t (((H.same l hl i hi).2 _).2 q)
      simpa only [Glass.reads, Glass.bent, pl l hl, pl i hi, (H.plans l hl).2.1, (H.plans i hi).2.1] using c
  have there (l) (hl : l ∈ members A) := fun M hM => Rows.gives_there (M := M) (pl l hl ▸ hP) (pl l hl ▸ no) (pl l hl ▸ hw) hM (gives l hl).1 (gives l hl).2.1
    (fun _ => rfl) (gives l hl).2.2.2.1 (gives l hl).2.2.2.2
  generalize hz : (fun l => ((g l).form aes (some (k l)) (ids.val.map (bytes ·.val)) wanted).2) = z
  have ez (l) : ((g l).form aes (some (k l)) (ids.val.map (bytes ·.val)) wanted).2 = z l := congrFun hz l
  simp only [ez] at gives typed there
  refine ⟨fun l hl => ⟨(gives l hl).1.trans (pl l hl), (gives l hl).2.1.trans (H.plans l hl).2.1, typed l hl⟩, fun l hl i hi =>
    ⟨by rw [(gives l hl).2.2.1, (gives i hi).2.2.1, (H.same l hl i hi).1], fun w => ?_⟩, fun w lt => ?_⟩
  · by_cases n : Needs (g l) wanted w
    · exact iff_of_true (there l hl _ (typed l hl).choose_spec w n) (there i hi _ (typed i hi).choose_spec w (same l hl i hi w n))
    · rw [(gives l hl).2.2.2.1 w n, (gives i hi).2.2.2.1 w fun c => n (same i hi l hl w c)]; exact (H.same l hl i hi).2 w
  rcases (members A).eq_empty_or_nonempty with e | ⟨a, ha⟩
  · exact lie_congr (H.fit w lt) (by simp [e])
  induction w using Nat.strong_induction_on with | h w ih =>
  by_cases n : Needs (g a) wanted w
  swap
  · exact lie_congr (H.fit w lt) fun l hl => (gives l hl).2.2.2.1 w fun c => n (same l hl a ha w c)
  have G (l) (hl : l ∈ members A) := (gives l hl).2.2.2.2 w (same a ha l hl w n)
  simp only [Gives, Glass.bent] at G
  have G (l) (hl : l ∈ members A) := by simpa only [pl l hl, (H.plans l hl).2.1, Bool.false_eq_true, if_false] using G l hl
  cases e : keptAs P w with
  | some c =>
    obtain ⟨-, -, hc, -⟩ := Mirror.kept_place (p := c.1) (a := c.2) hP.framed e
    refine lie_congr (hc.2.1 ▸ hc.2.2 ▸ ih _ (hP.kept w c e).1 hc.1) fun l hl => ?_
    simpa [e] using G l hl
  | none =>
    by_cases d : SeedEngineFirm.IsDrawn P w
    · obtain ⟨r, i, d⟩ := d
      refine lie_congr (drawn_lie F O aes (ids.val.map (bytes ·.val)) lt r.val i.val _) fun l hl => ?_
      rcases G l hl with ⟨c, hc, -⟩ | ⟨-, ⟨-, q⟩ | ⟨q, -⟩⟩
      · simp [e] at hc
      · exact q.trans (Rows.allDrawn_eq d)
      · rw [(Mirror.bent_drawn ..).2 d] at q; exact q.elim
    have G (l) (hl : l ∈ members A) := ((G l hl).resolve_left (by simp [e])).2.resolve_left fun c => d c.1
    have lo : Local (node P w).op := by
      have := (G a ha).1
      by_contra c
      cases q : (node P w).op <;> simp only [q, Local, not_true] at c <;> rw [(Mirror.bent_op (by trivial) w).2 q] at this <;> exact this
    obtain ⟨r, b1, b2⟩ := operand_bit (hP.framed.nodes w lt) lo
    have op := Mirror.bent_operands (b := false) lt
    have bef := Terms.before (hP.framed.nodes w lt)
    have vec (l : In A) {u} (hu : u ∈ operands (node P w).op) : ∃ d, IsVec (deg P) (deg P) (node P u).ring (node P u).count.val d ((z l).mem.points u) ∧
        ((z l).mem.points u).There := by
      obtain ⟨M, hM⟩ := typed l l.2
      have e := (gives l l.2).1.trans (pl l l.2)
      exact ⟨_, e ▸ Mirror.point_of hM (e ▸ (bef u hu).trans lt), (G l l.2).2.1.1 u (op ▸ hu)⟩
    rw [r]
    refine lie_congr (y := fun l => linear (node (bent P false) w) (z l).mem.points (z a).mem.publics) (on_each ?_ _) fun l hl => by
      rw [(G l hl).2.2, (gives l hl).2.2.1, (gives a ha).2.2.1, (H.same l hl a ha).1]
    refine linear_each (lin_curve ..) (lin_const ..).2 _ _ (fun u hu c => ?_) fun u c => ?_
    · have hu := op ▸ hu
      have ru := b1 u hu fun b q => c b ((Mirror.bent_low ..).2 q)
      have has (l : In A) : ((z l).mem.points u).Has .Bit (node P u).count.val := let ⟨_, v, t⟩ := vec l hu; ((ru ▸ v).has t (.inr nofun)).2
      exact ⟨_, each_on (ru ▸ ih u (bef u hu) ((bef u hu).trans lt) :) fun l hl => (has ⟨l, hl⟩).2, fun l => (has l).1⟩
    · have c := (Mirror.bent_low ..).1 c
      have hu : u.val ∈ operands (node P w).op := by simp [c, operands]
      obtain ⟨n, rn⟩ := b2 u c
      have vec (l : In A) := vec l hu
      rw [rn] at vec
      have two (l : In A) := (vec l).choose_spec.1.z (vec l).choose_spec.2
      obtain ⟨_, _, -, -, ⟨h1, -⟩, -⟩ := two ⟨a, ha⟩
      refine lows_each F.terms h1 (fun l => let ⟨_, _, _, e, b, _⟩ := two l; ⟨_, _, e, b.2.1⟩)
        (each_on (rn ▸ ih _ (bef _ hu) ((bef _ hu).trans lt) :) fun l hl => ?_)
      obtain ⟨_, _, -, e, -⟩ := two ⟨l, hl⟩
      simp [e, Vec.ls, pointsZ]

end Refine.SeedEngineFirm.Honest.Hold
