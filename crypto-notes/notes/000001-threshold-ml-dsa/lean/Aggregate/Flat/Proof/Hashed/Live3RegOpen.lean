import Aggregate.Flat.Proof.Hashed.Live3Reg
import Aggregate.Registered.Proof.Play
open Aggregate.Flat3 Aggregate.Iop Aggregate.Iop.Fields

/-! # Survival run by run for the opening of the registered form -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered.Live3
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner.Open.Live Aggregate.Hashed
open Aggregate.Flat3 (Frame Plan SurvQ Word' sq_send sq_after bind_sv δQ boundaries boundaryGrinds codes BoundariesOk rowsClaim rowsTerm rows_true aff_rowsTerm')
open Aggregate.Iop.Fields (K)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (c : Coins E) [Fact (c.hw ≤ 8)]

/-- The frame in which a row is read as elements. -/
abbrev elems : Frame := { frame c with Row := ℕ → E, row := fun i r => c.row i fun j => r.getD j 0 }

variable {c}
theorem sq_through {A : Type} {p : Flat3.Plan} {R : A → Prop} : ∀ {q : Iop (ℕ → E) A} {rw ks},
    SurvQ (F := elems c) p R q rw ks → SurvQ (F := frame c) p R (through c.row q) rw ks
  | .done _, _, _, h => h
  | .send _ _, _, _, ⟨m, h⟩ => ⟨m, sq_through h⟩
  | .commit _ _ _, _, _, ⟨r, hr, h⟩ => ⟨r, hr, fun m => sq_through (h m)⟩
  | .chal _ _ _, _, [], h => h
  | .chal _ _ _, _, _ :: _, h => le_trans h (MeasureTheory.measure_mono fun _ hc => sq_through hc)
  | .read _ _ _ _, _, _, h => ⟨h.1, sq_through h.2⟩

variable (c) in
/-- The first `m` elements of row `x` of the table `nw`, as words. -/
def rowsOf (m : ℕ) (nw : ℕ → ℕ → E) (x : ℕ) : List Word :=
  List.ofFn fun t : Fin (c.d * m) => point (c.limbs.symm (nw x (t / c.d))) (t % c.d)
theorem rowsOf_length (m : ℕ) (nw : ℕ → ℕ → E) (x : ℕ) : (rowsOf c m nw x).length = c.d * m := List.length_ofFn
theorem row_rowsOf (hd : 0 < c.d) {i : ℕ} (hi : 3 ≤ i) (m : ℕ) (nw : ℕ → ℕ → E) (x : ℕ) {j : ℕ} (hj : j < m) :
    (elems c).row i (rowsOf c m nw x) j = nw x j := by
  show c.row i _ j = _
  rw [Coins.row, if_neg (by omega), ← c.limbs.apply_symm_apply (nw x j)]
  refine congrArg _ (funext fun k => ?_)
  have : c.d * j + k < c.d * m := (Nat.add_lt_add_left k.2 _).trans_le (Nat.mul_le_mul_left c.d hj)
  rw [rowsOf, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt k.2, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2, add_zero, point, dif_pos k.2]

variable {cm : ℕ → K}

theorem boundaries_sq (hcm : Cantor cm) (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d) {κ : ℚ} (P : Flat3.Plan) : ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ)
    (A : Word' E) (rw : ℕ → ℕ → List Word) (T : ℕ → E),
    Flat3.BoundariesOk (Fintype.card E) κ pows lvs A.code → (∀ g ∈ pows, g ≠ 0) →
    (∀ d ∈ codes A.code lvs, 0 < d.queries) → 2 ≤ i →
    (∀ j (hj : j < lvs.length), P.width (i + 1 + j) = c.d * 2 ^ lvs[j].fold) →
    AffOn (Set.Iio A.code.n) A.w → Sized A.code.n T → T ≠ 0 → A.h = Open.val A.code.n A.w T →
    (∀ x < A.code.N, A.fold ((elems c).row i (rw i x)) = Iop.enc A.code.n T (Open.pts E cm x)) →
    SurvQ (F := elems c) P (fun _ => True) (Flat3.boundaries cm i pows lvs A) rw ((boundaryGrinds pows lvs A.code.n).map oddsQ)
  | [g], [], i, A, rw, T, hok, hg, hq, _, _, hw, hT, h0, hc, hy => by
    have eT : pt0 (fun j : Fin (2 ^ A.code.n) => T j) = T := funext fun u => by
      unfold pt0; split
      · rfl
      · exact (hT u (by omega)).symm
    have e : (boundaryGrinds [g] [] A.code.n).map oddsQ = [Iop.pass g] ++ (List.replicate A.code.n δQ ++ []) := by
      simp [boundaryGrinds, oddsQ, hg g (by simp)]
    rw [e]
    refine sq_send (F := elems c) (fun j => T j) ?_
    refine sq_after (F := elems c) (R' := fun _ => True) (fun d _ => ?_) (sv_ground (by have := hok.1; omega) fun d => sv_ret trivial)
    refine ⟨hq _ (by simp [codes]), ?_⟩
    show SurvQ (F := elems c) _ _ (Iop.after (Flat3.bind 0 A.code.n (A.h + Flat3.rowsClaim A.code.queries A.fold
      (fun q => (elems c).row i (rw i (d.1 q))) d.2) 0) _) rw _
    rw [rows_true (w := fun x => (elems c).row i (rw i x)) hcm A hok.2.2.2 hc hy d]
    have haff := hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)
    rw [← val_mix haff 0]
    have hb := bind_sv hQ 0 haff A.code.n 0 T (by rwa [zero_add])
    simp only [zero_add] at hb
    refine sq_after (F := elems c) (fun o ho => ?_) hb
    obtain ⟨e1, -, e3, e4⟩ := ho
    rw [eT]
    refine sq_after (F := elems c) (R' := fun _ => True) (ks := []) (ks' := []) (fun u _ => by
      show [] = [] ∧ ∃ a ∈ some u, True
      exact ⟨rfl, u, rfl, trivial⟩) (sv_check ⟨fun b h => (e3 b (Nat.zero_le _)
      (by omega)).1, ?_, ?_⟩ (sv_ret trivial))
    · rw [← ext_foldAll]
      exact ext_zero_ne (sized_foldAll _ _ _ _) (e4 h0) _
    · exact ((congrArg _ (ext_foldAll _ _ _).symm).trans (val_zero (fun r => A.w r +
        Flat3.rowsTerm cm A.code.n A.code.queries (fun q => d.1 q) d.2 r) _ _).symm).trans e1.symm
  | g :: gs, lv :: rest, i, A, rw, T, hok, hg, hq, hi, hW, hw, hT, h0, hc, hy => by
    rw [Flat3.BoundariesOk] at hok
    obtain ⟨hg56, -, hf, hd', -, -, -, -, hnext⟩ := hok
    have hs : A.code.n - lv.fold + lv.fold = A.code.n := Nat.sub_add_cancel hf
    let nw (x j : ℕ) : E := Iop.enc (A.code.n - lv.fold) (fun k => T (k + 2 ^ (A.code.n - lv.fold) * j)) (Open.pts E cm x)
    have e : (boundaryGrinds (g :: gs) (lv :: rest) A.code.n).map oddsQ = [δQ] ++ ([Iop.pass g] ++
        (List.replicate lv.fold δQ ++ ([] ++ (boundaryGrinds gs rest (A.code.n - lv.fold)).map oddsQ))) := by
      simp [boundaryGrinds, oddsQ, hg g (by simp)]
    rw [e]
    have hW0 : P.width (i + 1) = c.d * 2 ^ lv.fold := hW 0 (by simp)
    refine ⟨rowsOf c (2 ^ lv.fold) nw, fun x => by rw [rowsOf_length, hW0], fun _ => ?_⟩
    refine sq_after (F := elems c) (R' := fun _ => True) (fun zd _ => ?_) (sv_draw (x := δQ) (by norm_num) fun _ => sv_ret trivial)
    refine sq_send (F := elems c) (Open.val A.code.n (oodTerm A.code.n zd 1) T) ?_
    refine sq_after (F := elems c) (R' := fun _ => True) (fun d _ => ?_) (sv_ground (by omega) fun d => sv_ret trivial)
    refine ⟨hq _ (by simp [codes]), ?_⟩
    show SurvQ (F := elems c) _ _ (Iop.after (Flat3.bind (A.code.n - lv.fold) lv.fold (A.h + d.2 * Open.val A.code.n (oodTerm A.code.n zd 1) T +
      Flat3.rowsClaim A.code.queries A.fold (fun q => (elems c).row i (Function.update rw (i + 1) (rowsOf c (2 ^ lv.fold) nw) i (d.1 q))) d.2)
      0) _) _ _
    have haff := (hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)).add (aff_oodTerm _ zd d.2)
    rw [Function.update_of_ne (Nat.succ_ne_self i).symm, add_right_comm, rows_true (w := fun x => (elems c).row i (rw i x)) hcm A hd' hc hy d,
      ← val_ood, ← Open.val_add, ← val_mix haff 0]
    have hb := bind_sv hQ (A.code.n - lv.fold) haff lv.fold 0 T (by rwa [hs])
    simp only [hs] at hb
    refine sq_after (F := elems c) (fun o ho => ?_) hb
    obtain ⟨e1, -, e3, e4⟩ := ho
    refine sq_after (F := elems c) (R' := fun _ => True) (ks := []) (fun _ _ => ?_) (sv_check (fun b h1 h2 => (e3 b h1 (by omega)).1) (sv_ret trivial))
    have hW' : ∀ j (hj : j < rest.length), P.width (i + 1 + 1 + j) = c.d * 2 ^ rest[j].fold := fun j hj => by
      have := hW (j + 1) (by simp; omega)
      rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega] at this
      simpa using this
    refine boundaries_sq hcm hQ hd P gs rest (i + 1) _ _ (foldAll (A.code.n - lv.fold) lv.fold o.2 T) hnext
      (fun g h => hg g (List.mem_cons_of_mem _ h)) (fun c h => hq c (by simp [codes]; exact Or.inr h)) (by omega) hW' (aff_mix haff _ o.2) (sized_foldAll _ _ _ _) (e4 h0) e1 fun x _ => ?_
    rw [Function.update_self]
    show Open.ext lv.fold (fun j => (elems c).row (i + 1) (rowsOf c (2 ^ lv.fold) nw x) j) (drop (A.code.n - lv.fold) o.2) =
      Iop.enc (A.code.n - lv.fold) (foldAll (A.code.n - lv.fold) lv.fold o.2 T) (Open.pts E cm x)
    rw [enc_foldAll]
    exact sum_congr rfl fun j hj => congrArg _ (row_rowsOf hd (by omega) _ nw x (mem_range.1 hj))
  | [], [], _, _, _, _, hok, _, _, _, _, _, _, _, _, _ | [], _ :: _, _, _, _, _, hok, _, _, _, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, hok, _, _, _, _, _, _, _, _, _ => hok.elim

theorem joined_sq (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d) (hz : c.limbs 0 = 0) (P : Flat3.Plan) {κ : ℚ}
    {t₀ t₁ : Table} {lv rest g gs} (ok : OpeningOk (Fintype.card E) κ t₀ t₁ (lv :: rest) (g :: gs)) {A G : Word' E}
    (eA : A.code = t₀.code) (eG : G.code = t₁.code) {rw : ℕ → ℕ → List Word} {T T' : ℕ → E}
    (hA : True' A (fun x => (elems c).row 1 (rw 1 x)) T) (hG : True' G (fun x => (elems c).row 2 (rw 2 x)) T') (h0 : T ≠ 0)
    (zj : E) (hp : ∀ a ∈ g :: gs, a ≠ 0) (q₀ : 0 < t₀.code.queries) (q₁ : 0 < t₁.code.queries)
    (hq : ∀ d ∈ codes (lv.code (t₀.code.n + 1)) rest, 0 < d.queries) {m : ℕ} (w3 : P.width 3 = c.d * m)
    (hm : 2 ^ t₀.code.n + 2 ^ t₁.code.n ≤ 2 ^ (t₀.code.n + 1 - lv.fold) * m)
    (hW : ∀ j (hj : j < rest.length), P.width (3 + 1 + j) = c.d * 2 ^ rest[j].fold) :
    SurvQ (F := elems c) P (fun _ => True) (joined Fields.cm 1 2 3 (g :: gs) (lv :: rest) A G zj) rw
      ((boundaryGrinds (g :: gs) (lv :: rest) (t₀.code.n + 1)).map oddsQ) := by
  obtain ⟨⟨-, -, c₀, c₁, hn⟩, -, hg, hf1, hf, -, -, -, -, hnext⟩ := ok
  rw [← eA] at c₀ hn hf hnext q₀ hq hm ⊢
  rw [← eG] at c₁ hn q₁ hm
  set n := A.code.n
  let U (u : ℕ) : E := if u < 2 ^ n then T u else T' (u - 2 ^ n)
  have top (u) (hu : 2 ^ n + 2 ^ G.code.n ≤ u) : U u = 0 := by
    have : 0 < 2 ^ G.code.n := by positivity
    exact (if_neg (by omega)).trans (hG.2.1 _ (by omega))
  have hU : Sized (n + 1) U := fun u hu => by
    have := Nat.pow_le_pow_right two_pos hn
    rw [pow_succ] at hu
    exact top u (by omega)
  have low : ∀ u < 2 ^ n, U u = T u := fun u hu => if_pos hu
  have high : (fun u => U (u + 2 ^ n)) = T' := funext fun u => by simp [U]
  have U0 : U ≠ 0 := fun e => h0 (funext fun u => by
    by_cases hu : u < 2 ^ n
    · exact (low u hu).symm.trans (congrFun e u)
    · exact hA.2.1 u (not_lt.1 hu))
  have hs : n + 1 - lv.fold + lv.fold = n + 1 := Nat.sub_add_cancel hf
  let nw (x j : ℕ) := Iop.enc (n + 1 - lv.fold) (fun k => U (k + 2 ^ (n + 1 - lv.fold) * j)) (Open.pts E Fields.cm x)
  have back (x j : ℕ) : (elems c).row 3 (rowsOf c m nw x) j = nw x j := by
    rcases lt_or_ge j m with hj | hj
    · exact row_rowsOf hd le_rfl m nw x hj
    · have := Nat.mul_le_mul_left c.d hj
      have := Nat.mul_le_mul_left (2 ^ (n + 1 - lv.fold)) hj
      refine Eq.trans ?_ (sum_eq_zero fun k _ => by beta_reduce; rw [top _ (by omega), zero_mul]).symm
      show c.row 3 _ j = 0
      rw [Coins.row, if_neg (by omega), ← hz]
      exact congrArg _ (funext fun k => List.getD_eq_default _ _ (by rw [rowsOf_length]; omega))
  rw [show (boundaryGrinds (g :: gs) (lv :: rest) (n + 1)).map oddsQ = [δQ] ++ ([Iop.pass g] ++
      (List.replicate lv.fold δQ ++ ([] ++ (boundaryGrinds gs rest (n + 1 - lv.fold)).map oddsQ))) by
    simp [boundaryGrinds, oddsQ, hp g (by simp)]]
  refine ⟨rowsOf c m nw, fun x => by rw [rowsOf_length, w3], fun _ => ?_⟩
  refine sq_after (F := elems c) (R' := fun _ => True) (fun zd _ => ?_)
    (sv_draw (x := δQ) (by norm_num) fun _ => sv_ret trivial)
  refine sq_send (F := elems c) (Open.val (n + 1) (oodTerm (n + 1) zd 1) U) ?_
  refine sq_after (F := elems c) (R' := fun _ => True) (fun d _ => ?_) (sv_ground (by omega) fun d => sv_ret trivial)
  refine ⟨q₀, q₁, ?_⟩
  have haff := aff_joined (cm := Fields.cm) hn hA.1 hG.1 zj zd d
  have gap := gap_joined hn hA.1 hG.1 zj zd d cantor_ok c₀.2.2.2.2.2.1 c₁.2.2.2.2.2.1 (fun x => (elems c).row 1 (rw 1 x))
    (fun x => (elems c).row 2 (rw 2 x)) (Open.val (n + 1) (oodTerm (n + 1) zd 1) U) U
  rw [high, Live.val_congr _ low, ← hA.2.2.1, ← hG.2.2.1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
    sum_eq_zero fun i _ => by
      rw [hA.2.2.2 _ (d.1.1 i).2, show Iop.enc n U _ = Iop.enc n T _ from sum_congr rfl fun u hu => by
        rw [low u (mem_range.1 hu)], CharTwo.add_self_eq_zero, mul_zero],
    sum_eq_zero fun i _ => by rw [hG.2.2.2 _ (d.1.2 i).2, CharTwo.add_self_eq_zero, mul_zero]] at gap
  simp only [mul_zero, add_zero] at gap
  rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
  show SurvQ (F := elems c) _ _ (Iop.after (Flat3.bind _ _ _ 0) _) _ _
  rw [← CharTwo.add_eq_zero.1 gap, ← val_mix haff 0]
  have hb := bind_sv hQ (n + 1 - lv.fold) haff lv.fold 0 U (by rwa [hs])
  simp only [hs] at hb
  refine sq_after (F := elems c) (fun o ho => ?_) hb
  obtain ⟨e1, -, e3, e4⟩ := ho
  refine sq_after (F := elems c) (R' := fun _ => True) (ks := []) (fun _ _ => ?_) (sv_check
    ⟨fun e => (e3 n (by omega) (by omega)).2 (CharTwo.add_eq_zero.1 e).symm, fun b h1 h2 => (e3 b h1 (by omega)).1⟩
    (sv_ret trivial))
  refine boundaries_sq cantor_ok hQ hd P gs rest 3 _ _ (foldAll _ lv.fold o.2 U) hnext
    (fun a h => hp a (List.mem_cons_of_mem _ h)) hq (by norm_num) hW (aff_mix haff _ o.2) (sized_foldAll _ _ _ _) (e4 U0) e1
    fun x _ => ?_
  rw [Function.update_self, funext (back x)]
  exact (enc_foldAll _ _ _ _ _).symm

/-- **The opening of the registered form survives run by run.** -/
theorem open_sq (h : c.Ok) (hQ : δQ ≤ 1 - 3 / (Fintype.card E : ℚ)) (hd : 0 < c.d) (hz : c.limbs 0 = 0) {y : Sys}
    (hy : y ∈ c.classes) (hp : ∀ g ∈ y.pow, g ≠ 0) (hq : ∀ d ∈ y.treeCodes, 0 < d.queries)
    (hm : ∀ lv ∈ y.levels.head?, y.width 1 0 3 * 2 ^ (y.first.n + 1 - lv.fold) = 2 ^ y.first.n + 2 ^ y.second.n)
    {s : ℕ} (hs : s ≤ 2 ^ y.n) (P : Flat3.Plan) (hW : ∀ i, 3 ≤ i → P.width i = y.width c.d s i) {a b : Tab K}
    {o : PointClaim E} {p : ℕ → E} {v : E} {k r : OnEntries E} {rw : ℕ → ℕ → List Word}
    (ha : On y.t₁.group (range (y.cols s)) a) (h0 : a ≠ 0) (hb : On y.t₂.group (range (2 ^ y.t₂.kappa)) b)
    (hf₁ : Commits Fields.cm y.t₁.group (range (y.cols s)) a fun x j => Fields.word ((rw 1 x).getD j 0))
    (hf₂ : Commits Fields.cm y.t₂.group (range (2 ^ y.t₂.kappa)) b fun x j => Fields.word ((rw 2 x).getD j 0))
    (ho : o.Holds β y.t₁.group a) (c₀ : y.Sampled₂ p v (y.entry b)) (c₁ : k.Holds (y.n + 6) (y.entry b))
    (c₂ : r.Holds (y.n + 6) (y.entry b)) :
    SurvQ (F := frame c) P (fun _ => True) (through c.row (y.opening s o p v k r)) rw (y.openGrinds.map oddsQ) := by
  refine sq_through ?_
  obtain ⟨lv, rest, g, gs, e, e', ok⟩ := Coins.shape h hy
  obtain ⟨-, -, hl, h2, -⟩ := h.2 y hy
  set m := 6 + y.t₂.kappa + y.t₂.code.n with hm'
  have k₁ := ok.1.1
  have k₂ := ok.1.2.1
  have lead : List.replicate y.lead δQ = (δQ :: List.replicate (y.t₁.kappa - 1 + 1) δQ) ++ (List.replicate m δQ ++
      (δQ :: List.replicate (y.t₂.kappa - 1 + 1) δQ)) := by
    rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add, ← List.replicate_add]
    congr 1
    have : y.t₂.kappa = y.n + 9 - y.second.n := rfl
    have : y.t₂.code.n = y.second.n := rfl
    unfold Sys.lead
    omega
  rw [Sys.opening, Sys.openGrinds, List.map_append, List.map_replicate, show oddsQ 0 = δQ from if_pos rfl, lead, e, e',
    openingOf]
  generalize hcs : (![_, _, _] : Fin 3 → Inner.Claim E) = cs
  have all : ∀ t, claimVal β y.t₂.group (padNine cs t) b = (padNine cs t).val := fun t => by
    unfold padNine
    split
    · subst hcs
      obtain ⟨t, -⟩ := t
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by dsimp only at *; omega
      · refine (y.claim_iff h2 b _ _ _ _).2 (Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_) c₀)
        rw [← word_bits, mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
      exacts [(y.claim_iff h2 b _ _ _ _).2 c₁, (y.claim_iff h2 b _ _ _ _).2 c₂]
    · simp [claimVal]
  refine sq_after (F := elems c) (R' := fun x => (x.1.code = y.t₁.code ∧ ∃ T,
      True' x.1 (fun x => (elems c).row 1 (rw 1 x)) T ∧ (a ≠ 0 → T ≠ 0)) ∧ x.2.1.code = y.t₂.code ∧
      ∃ T, True' x.2.1 (fun x => (elems c).row 2 (rw 2 x)) T ∧ (b ≠ 0 → T ≠ 0))
    (fun x hx => ?_) ?_
  · obtain ⟨⟨eA, T, hA, hT⟩, eG, T', hG, -⟩ := hx
    rw [Sys.treeCodes, e] at hq
    have w3 := hm lv (by rw [e]; rfl)
    refine joined_sq hQ hd hz P ok eA eG hA hG (hT h0) _ (e' ▸ hp) (hq _ (by simp [Sys.t₁])) (hq _ (by simp [Sys.t₂]))
      (fun d hd => hq d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))) (m := y.width 1 0 3) ?_
      (by rw [mul_comm]; exact w3.ge) fun j hj => ?_
    · rw [hW 3 le_rfl]; simp [Sys.width, e]
    · rw [hW _ (by omega)]
      simp [Sys.width, e, show 3 + 1 + j - 3 = j + 1 by omega, List.getElem?_eq_getElem hj, show 3 + 1 + j ≠ 3 by omega,
        show 3 + 1 + j ≠ 1 by omega, show 3 + 1 + j ≠ 2 by omega]
  unfold both
  refine sv_send (slices β y.t₁.code.n y.t₁.kappa o.prow o.pcol a) (sv_check ((point_holds _ y.t₁.group o a).1 ho)
    (sv_bind (fun A hA => ?_) (switched_sv (word := fun x => (elems c).row 1 (rw 1 x)) hQ (by norm_num) _ k₁
      (range_subset_range.2 (y.cols_le hl hs)) ha hf₁ (fun _ _ => rfl) _ _)))
  have hw := aff_alignW y.t₂.group (padNine cs) A.2
  have start : ∑ t : Fin 3, A.2 ^ t.val * (cs t).val = Open.val (0 + m)
      (fun r => alignW y.t₂.group (padNine cs) A.2 (Open.mix (0 + m) r 0))
      (fun v => if v < 2 ^ m then bitsTab E β y.t₂.kappa b v else 0) := by
    rw [zero_add, ← val_nine]
    refine Eq.trans ?_ (val_mix hw 0 _).symm
    refine Eq.trans ?_ (Live.val_congr _ (T' := bitsTab E β y.t₂.kappa b) fun v hv => if_pos hv).symm
    exact (sum_congr rfl fun t _ => by rw [all]).trans (val_align _ y.t₂.group _ A.2 b).symm
  show SurvBy _ _ (Prot.bind (Flat3.bind 0 m (∑ t : Fin 3, A.2 ^ t.val * (cs t).val) 0) _)
  rw [start]
  refine sv_bind (fun x hx => ?_) (bind_sv hQ 0 hw m 0 _ fun v hv => if_neg (by rw [zero_add] at hv; omega))
  refine sv_send (slices β y.t₂.code.n y.t₂.kappa (drop (6 + y.t₂.kappa) x.2) (drop 6 x.2) b) (sv_check ?_
    (sv_map (fun G hG => ⟨hA, hG⟩) (switched_sv (word := fun x => (elems c).row 2 (rw 2 x)) hQ (by norm_num) _ k₂
      Subset.rfl hb hf₂ (fun _ _ => rfl) _ _)))
  rw [hx.1, val_zero, ext_foldAll, align_nine]
  refine congrArg _ (Eq.trans ?_ (ext_bitsTab _ y.t₂.group b x.2))
  exact sum_congr rfl fun v hv => congrArg _ (if_pos (mem_range.1 hv))

end Aggregate.Registered.Live3
