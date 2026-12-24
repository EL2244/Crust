import Aggregate.Flat.Proof.Hashed.Live
import Aggregate.Flat.Proof.Hashed.PlayDefs
import Aggregate.Half.Witness.Live
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.Open Aggregate.Reader Compressed

/-! # Survival run by run for the one-group opening of category 3 -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner.Open.Live Aggregate.Hashed
open scoped ENNReal

section Tools
variable [F : Frame] {A T : Type} {p : Plan} {R : A → Prop}

theorem sq_send {M : Type} {k : M → Iop F.Row A} {rw : ℕ → ℕ → List Word} {ks : List ℚ} (m : M)
    (h : SurvQ p R (k m) rw ks) : SurvQ p R (.send M k) rw ks := ⟨m, h⟩

/-- A part with no trees, then the rest. -/
theorem sq_after {R' : T → Prop} {k : T → Iop F.Row A} {rw : ℕ → ℕ → List Word} {ks' : List ℚ}
    (hk : ∀ t, R' t → SurvQ p R (k t) rw ks') : ∀ {q : Prot T} {ks : List ℚ}, SurvBy R' ks q →
    SurvQ p R (Iop.after q k) rw (ks ++ ks')
  | .done none, _, h => h.elim
  | .done (some t), ks, h => by obtain ⟨rfl, ht⟩ := h; exact hk t ht
  | .send _ c, ks, h => by obtain ⟨m, hm⟩ := h; exact ⟨m, sq_after hk hm⟩
  | .chal _ μ c, [], h => h.elim
  | .chal _ μ c, x :: ks, h => le_trans h (MeasureTheory.measure_mono fun c hc => sq_after hk hc)
end Tools

section Rounds
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]

theorem chance_fair' {k : ℕ} {T : ℕ → E} (hT : Sized (k + 1) T) :
    1 - 3 / (Fintype.card E : ℚ) ≤ Compressed.chance {y : E | y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT k y T ≠ 0)} := by
  have := chance_fair (k := k) hT
  rwa [show {d : E × E | d.1 ≠ 0 ∧ d.1 ≠ 1 ∧ (T ≠ 0 → foldT k d.1 T ≠ 0)} =
    {d : E × E | d.1 ∈ {y : E | y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT k y T ≠ 0)}} from rfl, chance_fst] at this

/-- An honest prover passes `m` rounds of `bind`, each with chance at least `δ`. It ends with the true claim on the folded
table, with challenges that are neither 0 nor 1, and with a table that is not zero if the first was not. -/
theorem bind_sv {δ : ℚ} (hQ : δ ≤ 1 - 3 / (Fintype.card E : ℚ)) (low : ℕ) {s : Set ℕ} {w : (ℕ → E) → E}
    (hw : AffOn s w) : ∀ (m : ℕ) (pt : ℕ → E) (T : ℕ → E), Sized (low + m) T →
    SurvBy (fun o : E × (ℕ → E) => o.1 = Open.val low (fun r => w (Open.mix low r o.2)) (foldAll low m o.2 T) ∧
      (∀ b, low + m ≤ b → o.2 b = pt b) ∧ (∀ b, low ≤ b → b < low + m → o.2 b ≠ 0 ∧ o.2 b ≠ 1) ∧
      (T ≠ 0 → foldAll low m o.2 T ≠ 0)) (List.replicate m δ)
      (Flat3.bind low m (Open.val (low + m) (fun r => w (Open.mix (low + m) r pt)) T) pt)
  | 0, pt, T, hT => by
    refine ⟨rfl, ?_, fun _ _ => rfl, fun b h1 h2 => by omega, fun h => ?_⟩
    · show Open.val low (fun r => w (Open.mix (low + 0) r pt)) T = Open.val low (fun r => w (Open.mix low r pt)) (foldAll low 0 pt T)
      rw [foldAll_zero (low := low) pt hT]; rfl
    · rwa [foldAll_zero (low := low) pt hT]
  | m + 1, pt, T, hT => by
    obtain ⟨q, hq, hev, hsum⟩ := val_round hw (low + m) pt T
    refine sv_send (q.coeff 0, q.coeff 2) (sv_draw_bad {y | ¬ (y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + m) y T ≠ 0))}
      ?_ fun y hy => ?_)
    · have e : Compressed.chance {y : E | ¬ (y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + m) y T ≠ 0))} =
          1 - Compressed.chance {y : E | y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT (low + m) y T ≠ 0)} := Complete.chance_compl _
      rw [e]
      linarith [chance_fair' (k := low + m) hT]
    · simp only [Set.mem_setOf_eq, not_not] at hy
      obtain ⟨h0, h1, hz⟩ := hy
      have hc : q.coeff 0 + y * (Open.val (low + (m + 1)) (fun r => w (Open.mix (low + (m + 1)) r pt)) T +
          q.coeff 2 + y * q.coeff 2) = Open.val (low + m)
            (fun r => w (Open.mix (low + m) r (Function.update pt (low + m) y))) (foldT (low + m) y T) := by
        rw [← hev y, ← plain_honest hq y, hsum]
        rfl
      show SurvBy _ _ (Flat3.bind low m (q.coeff 0 + y * (_ + q.coeff 2 + y * q.coeff 2)) (Function.update pt (low + m) y))
      rw [hc]
      refine sv_mono (fun o ⟨e1, e2, e3, e4⟩ => ?_) (List.forall₂_same.2 fun _ _ => le_rfl)
        (bind_sv hQ low hw m _ _ (sized_foldT _ _ _))
      have hy : o.2 (low + m) = y := by rw [e2 _ le_rfl, Function.update_self]
      have hf : foldAll low m o.2 (foldT (low + m) y T) = foldAll low (m + 1) o.2 T := by
        rw [← hy, foldAll_succ]
      rw [hf] at e1 e4
      refine ⟨e1, fun b hb' => ?_, fun b h2 h3 => ?_, fun h => e4 (hz h)⟩
      · rw [e2 b (by omega), Function.update_of_ne (by omega)]
      · by_cases hb' : b = low + m
        · rw [hb', hy]; exact ⟨h0, h1⟩
        · exact e3 b h2 (by omega)
end Rounds

/-! ## The boundaries -/

section Boundaries
open Aggregate.Iop.Fields (K E4)

/-- The chance of a run with no nonce. -/
abbrev δQ : ℚ := 1 - 1 / 2 ^ 64
theorem δQ_le : δQ ≤ 1 - 3 / (Fintype.card E4 : ℚ) := by
  rw [show Fintype.card E4 = 2 ^ 256 by rw [← Nat.card_eq_fintype_card, card_E4]]; norm_num

/-- The rows of a level, as words: element `j` of row `x` of the table `nw` in four words. -/
def levelRows (fold : ℕ) (nw : ℕ → ℕ → E4) (x : ℕ) : List Word :=
  List.ofFn fun t : Fin (4 * 2 ^ fold) => Reader.e4.symm (nw x (t / 4)) ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩

theorem levelRows_length (fold : ℕ) (nw : ℕ → ℕ → E4) (x : ℕ) : (levelRows fold nw x).length = 4 * 2 ^ fold :=
  List.length_ofFn

theorem row_levelRows {i : ℕ} (fold : ℕ) (nw : ℕ → ℕ → E4) (x : ℕ) {j : ℕ} (hj : j < 2 ^ fold) :
    whole.row (i + 1) (levelRows fold nw x) j = nw x j := by
  show Reader.e4 (fun k => (levelRows fold nw x).getD (4 * j + k) 0) = nw x j
  rw [← Reader.e4.apply_symm_apply (nw x j)]
  congr 1
  funext k
  have hk := k.2
  rw [levelRows, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  simp only [show (4 * j + k.val) / 4 = j by omega]
  exact congrArg _ (Fin.ext (show (4 * j + k.val) % 4 = k.val by omega))

variable {cm : ℕ → K}

theorem boundaries_sq (hcm : Cantor cm) {κ : ℚ} (P : Plan) : ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ)
    (A : Word' E4) (rw : ℕ → ℕ → List Word) (T : ℕ → E4),
    BoundariesOk (Fintype.card E4) κ pows lvs A.code → (∀ g ∈ pows, g ≠ 0) →
    (∀ c ∈ codes A.code lvs, 0 < c.queries) →
    (∀ j (hj : j < lvs.length), P.width (i + 1 + j) = 4 * 2 ^ lvs[j].fold) →
    AffOn (Set.Iio A.code.n) A.w → Sized A.code.n T → T ≠ 0 → A.h = Open.val A.code.n A.w T →
    (∀ x < A.code.N, A.fold (whole.row i (rw i x)) = Iop.enc A.code.n T (Open.pts E4 cm x)) →
    SurvQ (F := whole) P (fun _ => True) (boundaries cm i pows lvs A) rw ((boundaryGrinds pows lvs A.code.n).map oddsQ)
  | [g], [], i, A, rw, T, hok, hg, hq, _, hw, hT, h0, hc, hy => by
    have eT : pt0 (fun j : Fin (2 ^ A.code.n) => T j) = T := funext fun u => by
      unfold pt0; split
      · rfl
      · exact (hT u (by omega)).symm
    have e : (boundaryGrinds [g] [] A.code.n).map oddsQ = [Iop.pass g] ++ (List.replicate A.code.n δQ ++ []) := by
      simp [boundaryGrinds, oddsQ, hg g (by simp)]
    rw [e]
    refine sq_send (fun j => T j) ?_
    refine sq_after (R' := fun _ => True) (fun d _ => ?_) (sv_ground (by have := hok.1; omega) fun d => sv_ret trivial)
    refine ⟨hq _ (by simp [codes]), ?_⟩
    show SurvQ _ _ (Iop.after (Flat3.bind 0 A.code.n (A.h + rowsClaim A.code.queries A.fold
      (fun q => whole.row i (rw i (d.1 q))) d.2) 0) _) rw _
    rw [rows_true (w := fun x => whole.row i (rw i x)) hcm A hok.2.2.2 hc hy d]
    have haff := hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)
    rw [← val_mix haff 0]
    have hb := bind_sv δQ_le 0 haff A.code.n 0 T (by rwa [zero_add])
    simp only [zero_add] at hb
    refine sq_after (fun o ho => ?_) hb
    obtain ⟨e1, -, e3, e4⟩ := ho
    rw [eT]
    refine sq_after (R' := fun _ => True) (ks := []) (ks' := []) (fun u _ => by
      show [] = [] ∧ ∃ a ∈ some u, True
      exact ⟨rfl, u, rfl, trivial⟩) (sv_check ⟨fun b h => (e3 b (Nat.zero_le _)
      (by omega)).1, ?_, ?_⟩ (sv_ret trivial))
    · rw [← ext_foldAll]
      exact ext_zero_ne (sized_foldAll _ _ _ _) (e4 h0) _
    · exact ((congrArg _ (ext_foldAll _ _ _).symm).trans (val_zero (fun r => A.w r +
        rowsTerm cm A.code.n A.code.queries (fun q => d.1 q) d.2 r) _ _).symm).trans e1.symm
  | g :: gs, lv :: rest, i, A, rw, T, hok, hg, hq, hW, hw, hT, h0, hc, hy => by
    rw [BoundariesOk] at hok
    obtain ⟨hg56, -, hf, hd, -, -, -, -, hnext⟩ := hok
    have hs : A.code.n - lv.fold + lv.fold = A.code.n := Nat.sub_add_cancel hf
    let nw (x j : ℕ) : E4 := Iop.enc (A.code.n - lv.fold) (fun k => T (k + 2 ^ (A.code.n - lv.fold) * j)) (Open.pts E4 cm x)
    have e : (boundaryGrinds (g :: gs) (lv :: rest) A.code.n).map oddsQ = [δQ] ++ ([Iop.pass g] ++
        (List.replicate lv.fold δQ ++ ([] ++ (boundaryGrinds gs rest (A.code.n - lv.fold)).map oddsQ))) := by
      simp [boundaryGrinds, oddsQ, hg g (by simp)]
    rw [e]
    have hW0 : P.width (i + 1) = 4 * 2 ^ lv.fold := hW 0 (by simp)
    refine ⟨levelRows lv.fold nw, fun x => by rw [levelRows_length, hW0], fun _ => ?_⟩
    refine sq_after (R' := fun _ => True) (fun zd _ => ?_) (sv_draw (x := δQ) (by norm_num) fun _ => sv_ret trivial)
    refine sq_send (Open.val A.code.n (oodTerm A.code.n zd 1) T) ?_
    refine sq_after (R' := fun _ => True) (fun d _ => ?_) (sv_ground (by omega) fun d => sv_ret trivial)
    refine ⟨hq _ (by simp [codes]), ?_⟩
    show SurvQ _ _ (Iop.after (Flat3.bind (A.code.n - lv.fold) lv.fold (A.h + d.2 * Open.val A.code.n (oodTerm A.code.n zd 1) T +
      rowsClaim A.code.queries A.fold (fun q => whole.row i (Function.update rw (i + 1) (levelRows lv.fold nw) i (d.1 q))) d.2)
      0) _) _ _
    have haff := (hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)).add (aff_oodTerm _ zd d.2)
    rw [Function.update_of_ne (Nat.succ_ne_self i).symm, add_right_comm, rows_true (w := fun x => whole.row i (rw i x)) hcm A hd hc hy d,
      ← val_ood, ← Open.val_add, ← val_mix haff 0]
    have hb := bind_sv δQ_le (A.code.n - lv.fold) haff lv.fold 0 T (by rwa [hs])
    simp only [hs] at hb
    refine sq_after (fun o ho => ?_) hb
    obtain ⟨e1, -, e3, e4⟩ := ho
    refine sq_after (R' := fun _ => True) (ks := []) (fun _ _ => ?_) (sv_check (fun b h1 h2 => (e3 b h1 (by omega)).1) (sv_ret trivial))
    have hW' : ∀ j (hj : j < rest.length), P.width (i + 1 + 1 + j) = 4 * 2 ^ rest[j].fold := fun j hj => by
      have := hW (j + 1) (by simp; omega)
      rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega] at this
      simpa using this
    refine boundaries_sq hcm P gs rest (i + 1) _ _ (foldAll (A.code.n - lv.fold) lv.fold o.2 T) hnext
      (fun g h => hg g (List.mem_cons_of_mem _ h)) (fun c h => hq c (by simp [codes]; exact Or.inr h)) hW' (aff_mix haff _ o.2) (sized_foldAll _ _ _ _) (e4 h0) e1 fun x _ => ?_
    rw [Function.update_self]
    show Open.ext lv.fold (fun j => whole.row (i + 1) (levelRows lv.fold nw x) j) (drop (A.code.n - lv.fold) o.2) =
      Iop.enc (A.code.n - lv.fold) (foldAll (A.code.n - lv.fold) lv.fold o.2 T) (Open.pts E4 cm x)
    rw [enc_foldAll]
    exact sum_congr rfl fun j hj => congrArg _ (row_levelRows (i := i) _ nw x (mem_range.1 hj))
  | [], [], _, _, _, _, hok, _, _, _, _, _, _, _, _ | [], _ :: _, _, _, _, _, hok, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, hok, _, _, _, _, _, _, _, _ => hok.elim

theorem openingOf_sq (hcm : Cantor cm) (β : Module.Basis (Fin 64) (ZMod 2) K) {κ : ℚ} (P : Plan) {g : Inner.Group}
    {q mp : ℕ} {ids : Finset ℕ} {lvs : List Open.Level} {pows : List ℕ}
    (hok : OpeningOk (Fintype.card E4) κ g q mp ids lvs pows) (hpos : ∀ b ∈ pows, b ≠ 0)
    (hq : ∀ c ∈ codes ⟨g.logMsg, g.rate, q, g.agree, mp⟩ lvs, 0 < c.queries)
    (hW : ∀ j (hj : j < lvs.length), P.width (0 + 1 + j) = 4 * 2 ^ lvs[j].fold) {a f : Tab K} {c : PointClaim E4}
    {rw : ℕ → ℕ → List Word} (ha : On g ids a) (h0 : a ≠ 0) (hf : Commits cm g ids a f)
    (hw : ∀ r, ∀ t ∈ ids, whole.row 0 (rw 0 r) t = algebraMap K E4 (f r t)) (hc : c.Holds β g a) :
    SurvQ (F := whole) P (fun _ => True) (openingOf cm β g q mp ids lvs pows c) rw
      ((0 :: List.replicate g.kappa 0 ++ boundaryGrinds pows lvs g.logMsg).map oddsQ) := by
  obtain ⟨hids, -, -, -, -, hb⟩ := hok
  have e : (0 :: List.replicate g.kappa 0 ++ boundaryGrinds pows lvs g.logMsg).map oddsQ =
      [δQ] ++ (List.replicate g.kappa δQ ++ (boundaryGrinds pows lvs g.logMsg).map oddsQ) := by
    simp [oddsQ]
  rw [e]
  refine sq_send (slices β g.logMsg g.kappa c.prow c.pcol a) ?_
  refine sq_after (R' := fun _ => True) (fun ch _ => ?_) (sv_check ((point_holds _ _ c a).1 hc)
    (sv_draw (x := δQ) (by norm_num) fun _ => sv_ret trivial))
  show SurvQ _ _ (Iop.after (Flat3.bind g.logMsg g.kappa (ringClaim β ch (slices β g.logMsg g.kappa c.prow c.pcol a)) 0) _)
    _ _
  have haff := aff_ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg c.prow fun b => c.pcol (b - g.logMsg))
  rw [ringClaim_slices, ← val_mix haff 0]
  have hbd := bind_sv δQ_le g.logMsg haff g.kappa 0 (Open.flat E4 g.logMsg g.kappa a) (fun u hu => by simp [Open.flat, not_lt.2 hu])
  refine sq_after (fun o ho => ?_) hbd
  obtain ⟨e1, -, -, e4⟩ := ho
  exact boundaries_sq hcm P pows lvs 0 _ rw _ hb hpos hq hW (aff_mix haff _ o.2) (sized_foldAll _ _ _ _)
    (e4 (flat_ne_zero hids ha h0)) e1 fun r hr =>
      (sum_congr rfl fun col hcol => by rw [hw r col hcol]).trans (row_flat hids ha hf o.2 hr)

end Boundaries

/-! ## The opening of a system -/

/-- **The opening survives run by run.** If the committed word holds a table that is not zero and the claim on it is
true, some prover that commits rows of the plan's widths passes each run of the opening with chance at least `oddsQ`
of its grinding value. -/
def OpenRuns : Prop := ∀ x ∈ systems, ∀ s, s + x.2.spare ≤ 2 ^ x.2.n → ∀ (a f : Tab Fields.K) (c : PointClaim E4)
  (rw : ℕ → ℕ → List Word) (r₀ : ℕ), On x.2.group (range (x.2.cols s)) a → a ≠ 0 →
  Commits Fields.cm x.2.group (range (x.2.cols s)) a f →
  (∀ r, ∀ t ∈ range (x.2.cols s), whole.row 0 (rw 0 r) t = algebraMap _ _ (f r t)) → c.Holds Fields.β x.2.group a →
  SurvQ (F := whole) (plan x.2 s r₀) (fun _ => True) (opening x.2 s c) rw ((openGrinds x.2).map oddsQ)

theorem openRuns : OpenRuns := fun x hx _ hs _ _ _ rw r₀ ha h0 hf hw hc =>
  openingOf_sq cantor_ok Fields.β _ (opening_ok hx hs)
    (fun g hg => ((by decide : ∀ x ∈ systems, ∀ g ∈ x.2.pow, g ≠ 0) x hx g hg))
    ((by decide : ∀ x ∈ systems, ∀ c ∈ codes x.2.code x.2.levels, 0 < c.queries) x hx)
    (fun j hj => by simp [plan, List.getElem?_eq_getElem hj]) ha h0 hf hw hc

end Aggregate.Flat3

namespace Aggregate.Half
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Hashed
open Aggregate.Flat3 (Sys sq_send sq_after bind_sv δQ δQ_le boundaries_sq codes)
open Aggregate.Iop.Fields (K E4)

/-- **The half form's opening survives run by run,** with two true claims on a committed table that is not zero. -/
def OpenRuns : Prop := ∀ x ∈ systems, ∀ s, s + x.2.spare ≤ 2 ^ x.2.n → ∀ (a f : Tab K) (rw : ℕ → ℕ → List Word) (r₀ : ℕ),
  On (group x.2) (listed x.2 s) a → a ≠ 0 → Commits Fields.cm (group x.2) (listed x.2 s) a (fun r c => f r (stored c)) →
  (∀ r t, Flat3.whole.row 0 (rw 0 r) t = algebraMap K E4 (f r t)) → ∀ c : (Fin 2 → Claim E4) × E4,
  (∀ t, claimVal Fields.β (group x.2) (c.1 t) a = (c.1 t).val) →
  Flat3.SurvQ (F := Flat3.whole) (plan x.2 s r₀) (fun _ => True) (opening x.2 s c) rw ((openGrinds x.2).map oddsQ)

theorem openRuns : OpenRuns := fun x hx s hs a f rw r₀ ha h0 hf hw c hc => by
  have hb := (lines x hx).2.2.2.1
  have hids := listed_sub hx hs
  rw [← card_E4, Nat.card_eq_fintype_card] at hb
  let g := group x.2
  have hal := aff_alignW g (pad c.1) c.2
  have e : (openGrinds x.2).map oddsQ = List.replicate (6 + g.kappa + g.logMsg) δQ ++ ([δQ] ++
      (List.replicate g.kappa δQ ++ (Flat3.boundaryGrinds x.2.pow x.2.levels g.logMsg).map oddsQ)) := by
    have h0q : oddsQ 0 = δQ := if_pos rfl
    rw [openGrinds, List.map_append, List.map_replicate, h0q, List.replicate_add, List.replicate_add]
    simp only [List.append_assoc, List.nil_append, List.replicate_one, List.singleton_append, List.cons_append, g]
  rw [e]
  show Flat3.SurvQ _ _ (Iop.after _ _) _ _
  rw [show (c.1 0).val + c.2 * (c.1 1).val = Open.val (0 + (6 + g.kappa + g.logMsg))
      (fun r => alignW g (pad c.1) c.2 (Open.mix (0 + (6 + g.kappa + g.logMsg)) r 0))
      (fun v => if v < 2 ^ (6 + g.kappa + g.logMsg) then bitsTab E4 Fields.β g.kappa a v else 0) by
    rw [zero_add, val_mix hal, Open.Live.val_congr _ (T' := bitsTab E4 Fields.β g.kappa a) fun v hv => if_pos hv, val_align,
      ← hc 0, ← hc 1]
    exact (pad_val _ _ _ _).symm]
  have hb1 := bind_sv δQ_le 0 hal (6 + g.kappa + g.logMsg) 0
    (fun v => if v < 2 ^ (6 + g.kappa + g.logMsg) then bitsTab E4 Fields.β g.kappa a v else 0) (fun v hv => if_neg (by rw [zero_add] at hv; exact not_lt.2 hv))
  refine sq_after (fun o ho => ?_) hb1
  obtain ⟨e1, -, -, -⟩ := ho
  refine sq_send (slices Fields.β g.logMsg g.kappa (drop (6 + g.kappa) o.2) (drop 6 o.2) a) ?_
  refine sq_after (R' := fun _ => True) (fun ch _ => ?_) (sv_check ?_ (sv_draw (x := δQ) (by norm_num)
    fun _ => sv_ret trivial))
  · show Flat3.SurvQ _ _ (Iop.after (Flat3.bind g.logMsg g.kappa (Open.ringClaim Fields.β ch
      (slices Fields.β g.logMsg g.kappa (drop (6 + g.kappa) o.2) (drop 6 o.2) a)) 0) _) _ _
    have haff := aff_ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg (drop (6 + g.kappa) o.2)
      fun b => drop 6 o.2 (b - g.logMsg))
    rw [ringClaim_slices, ← val_mix haff 0]
    have hb2 := bind_sv δQ_le g.logMsg haff g.kappa 0 (Open.flat E4 g.logMsg g.kappa a) (fun u hu => if_neg (not_lt.2 hu))
    refine sq_after (fun o' ho' => ?_) hb2
    obtain ⟨e1', -, -, e4'⟩ := ho'
    exact boundaries_sq cantor_ok (plan x.2 s r₀) _ _ 0 _ rw _ hb
      (fun g hg => ((by decide : ∀ x ∈ systems, ∀ g ∈ x.2.pow, g ≠ 0) x hx g hg))
      ((by decide : ∀ x ∈ systems, ∀ c ∈ Flat3.codes (code x.2) x.2.levels, 0 < c.queries) x hx)
      (fun j hj => by simp [plan, List.getElem?_eq_getElem hj]) (aff_mix haff _ o'.2) (Open.Live.sized_foldAll _ _ _ _)
      (e4' (Open.Live.flat_ne_zero hids ha h0)) e1' fun r hr =>
        (sum_congr rfl fun col _ => by rw [hw]).trans (Flat3.row_flat hids ha hf o'.2 hr)
  · rw [e1, Open.val_zero, Open.Live.ext_foldAll, ← ext_bitsTab]
    exact congrArg₂ (· * ·) (by simp [alignW, pad, Fin.sum_univ_succ, Open.ext, g])
      (sum_congr rfl fun v hv => by simp only [if_pos (mem_range.1 hv)])

end Aggregate.Half
