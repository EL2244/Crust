import Aggregate.Flat3.Proof.OpenShape
import Aggregate.Inner.Proof.Opening.Live
open Aggregate.Iop.Fields Aggregate.Iop.Inner

/-! # The opening at category 3: an honest prover passes -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live

/-- A control, since an opening that refuses all proofs is sound. If the word commits a table that is not zero and the
claim on it is true, some prover passes each round with a chance above 2^-23. -/
def OpenLive : Prop := ∀ x ∈ systems, ∀ s, s + x.2.spare ≤ 2 ^ x.2.n → ∀ (a f : Tab Fields.K) (c : PointClaim E4)
  (ws : ℕ → ℕ → ℕ → E4), On x.2.group (range (x.2.cols s)) a → a ≠ 0 →
  Commits Fields.cm x.2.group (range (x.2.cols s)) a f → (∀ r t, ws 0 r t = algebraMap _ _ (f r t)) →
  c.Holds Fields.β x.2.group a → ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 23 : ℚ)) (fun _ => True) ((opening x.2 s c).tree ws)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]
  {S : Type} {R : S → Prop} {δ : ℚ}
attribute [local irreducible] Compressed.chance

omit [CharP E 2] in
theorem rounds_of_bind (hδ : 0 ≤ δ) (low : ℕ) {k : E × (ℕ → E) → Prot S} : ∀ (m : ℕ) (h : E) (pt : ℕ → E) (x : E),
    Doomed (ENNReal.ofReal δ) R ((bind low m h pt).bind k) →
    Doomed (ENNReal.ofReal δ) R (Open.rounds low m h pt x fun h pt _ => k (h, pt))
  | 0, _, _, _, hd => hd
  | m + 1, h, pt, _, hd => fun c => by
    have hc : Pr (PMF.uniformOfFintype E) _ ≤ _ := hd c
    rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hδ), Rat.cast_le] at hc
    exact doomed_draw_of _ ((chance_fst _).trans_le hc) fun d hn => rounds_of_bind hδ low m _ _ _ (not_not.1 hn)

theorem rows_true {cm : ℕ → K} (hcm : Cantor cm) (A : Word' E) (hd : A.code.n + A.code.rate ≤ 32) {w : ℕ → ℕ → E}
    {T : ℕ → E} (hc : A.h = Open.val A.code.n A.w T)
    (hw : ∀ x < A.code.N, A.fold (w x) = enc A.code.n T (Open.pts E cm x))
    (d : (Fin A.code.queries → Fin (2 ^ (A.code.n + A.code.rate))) × E) :
    A.h + rowsClaim A.code.queries A.fold (fun q => w (d.1 q)) d.2 =
      Open.val A.code.n (fun r => A.w r + rowsTerm cm A.code.n A.code.queries (fun q => d.1 q) d.2 r) T := by
  have := gap_form hcm A.code _ hd A.w A.fold w A.h T d.1 d.2
  rw [← hc, CharTwo.add_self_eq_zero, zero_add, sum_eq_zero fun i _ => by
    rw [hw _ (d.1 i).2, CharTwo.add_self_eq_zero, mul_zero]] at this
  exact (CharTwo.add_eq_zero.1 this).symm

theorem boundaries_live {cm : ℕ → K} (hcm : Cantor cm) {κ : ℚ} (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) :
    ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ) (A : Word' E) (ws : ℕ → ℕ → ℕ → E) (T : ℕ → E),
      BoundariesOk (Fintype.card E) κ pows lvs A.code → (∀ g ∈ pows, δ < 1 / 2 ^ g) → AffOn (Set.Iio A.code.n) A.w →
      Sized A.code.n T → T ≠ 0 → A.h = Open.val A.code.n A.w T →
      (∀ x < A.code.N, A.fold (ws i x) = enc A.code.n T (Open.pts E cm x)) →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) ((boundaries cm i pows lvs A).tree ws)
  | [g], [], i, A, ws, T, hok, hp, hw, hT, h0, hc, hy => by
    have eT : pt0 (fun j : Fin (2 ^ A.code.n) => T j) = T := funext fun u => by
      unfold pt0; split
      · rfl
      · exact (hT u (by omega)).symm
    refine Complete.nd_send (fun j => T j) ?_
    show ¬ Doomed _ _ ((Iop.after (ground g _ ret) _).tree ws)
    rw [Local.tree_after, ground_bind]
    refine Complete.nd_ground (by have := hok.1; omega) Set.univ hδ (by
      rw [Complete.chance_univ, mul_one, pass_le hok.1]; exact hp g (by simp)) fun d _ => ?_
    show ¬ Doomed _ _ ((Iop.after (bind 0 _ _ 0) _).tree ws)
    rw [Local.tree_after, eT, rows_true hcm A hok.2.2.2 hc hy d]
    have haff := hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)
    refine mt (rounds_of_bind hδ 0 _ _ 0 0) ?_
    rw [← val_mix haff 0]
    have := rounds_live (R := fun _ : Unit => True) hδ hQ 0 haff (fun h' pt _ => (Iop.after (check ((∀ b < A.code.n,
      pt b ≠ 0) ∧ Open.ext A.code.n T pt ≠ 0 ∧ (A.w pt + rowsTerm cm A.code.n A.code.queries (fun q => d.1 q) d.2 pt) *
        Open.ext A.code.n T pt = h') (ret ())) fun u => .done (some u)).tree ws) A.code.n 0 0 T (by rwa [zero_add])
      fun pt' _ _ hb hz => by
        rw [Local.tree_after, check_bind]
        refine Complete.nd_check ⟨fun b h => (hb b (Nat.zero_le _) (by omega)).1, ?_, ?_⟩ Complete.nd_ret_true
        · rw [← ext_foldAll]
          exact ext_zero_ne (sized_foldAll _ _ _ _) (hz h0) _
        · exact (congrArg _ (ext_foldAll _ _ _).symm).trans (val_zero (fun r => A.w r +
            rowsTerm cm A.code.n A.code.queries (fun q => d.1 q) d.2 r) _ _).symm
    rwa [zero_add] at this
  | g :: gs, lv :: rest, i, A, ws, T, hok, hp, hw, hT, h0, hc, hy => by
    rw [BoundariesOk] at hok
    obtain ⟨hg, -, hf, hd, -, -, -, -, hnext⟩ := hok
    have hs : A.code.n - lv.fold + lv.fold = A.code.n := Nat.sub_add_cancel hf
    let nw (x j : ℕ) := enc (A.code.n - lv.fold) (fun k => T (k + 2 ^ (A.code.n - lv.fold) * j)) (Open.pts E cm x)
    refine Complete.nd_send (nw, ()) (draw_live hδ hQ _ fun zd => ?_)
    refine Complete.nd_send (Open.val A.code.n (oodTerm A.code.n zd 1) T) ?_
    show ¬ Doomed _ _ ((Iop.after (ground g _ ret) _).tree (Function.update ws (i + 1) nw))
    rw [Local.tree_after, ground_bind]
    refine Complete.nd_ground (by omega) Set.univ hδ (by
      rw [Complete.chance_univ, mul_one, pass_le hg]; exact hp g (by simp)) fun d _ => ?_
    show ¬ Doomed _ _ ((Iop.after (bind _ _ _ 0) _).tree _)
    have haff := (hw.add (aff_rowsTerm' cm A.code.n A.code.queries (fun q => d.1 q) d.2)).add (aff_oodTerm _ zd d.2)
    rw [Local.tree_after, Function.update_of_ne (Nat.succ_ne_self i).symm, add_right_comm, rows_true hcm A hd hc hy d,
      ← val_ood, ← Open.val_add, ← val_mix haff 0]
    refine mt (rounds_of_bind hδ _ _ _ 0 0) ?_
    have := rounds_live (R := fun _ : Unit => True) hδ hQ (A.code.n - lv.fold) haff
    refine (by simpa only [hs] using this _ lv.fold 0 0 T : _ → _ → _) hT fun pt' _ _ hb hz => ?_
    rw [Local.tree_after, check_bind]
    refine Complete.nd_check (fun b h1 h2 => (hb b h1 h2).1) ?_
    exact boundaries_live hcm hδ hQ gs rest (i + 1) _ _ (foldAll _ lv.fold pt' T) hnext
      (fun g h => hp g (List.mem_cons_of_mem _ h)) (aff_mix haff _ pt') (sized_foldAll _ _ _ _) (hz h0) rfl
      fun x _ => by rw [Function.update_self]; exact (enc_foldAll _ _ _ _ _).symm
  | [], [], _, _, _, _, hok, _, _, _, _, _, _ | [], _ :: _, _, _, _, _, hok, _, _, _, _, _, _
  | _ :: _ :: _, [], _, _, _, _, hok, _, _, _, _, _, _ => hok.elim

omit [Fintype E] in
theorem row_flat {cm : ℕ → K} {g : Inner.Group} {ids : Finset ℕ} (hids : ids ⊆ range (2 ^ g.kappa)) {a f : Tab K}
    (ha : On g ids a) (hf : Commits cm g ids a f) (pt : ℕ → E) {x : ℕ} (hx : x < 2 ^ (g.logMsg + g.rate)) :
    ∑ col ∈ ids, eqv g.kappa (drop g.logMsg pt) col * algebraMap K E (f x col) =
      enc g.logMsg (foldAll g.logMsg g.kappa pt (flat E g.logMsg g.kappa a)) (Open.pts E cm x) := by
  rw [enc_foldAll, ← ext_wordE hids, Open.ext, Open.ext]
  refine sum_congr rfl fun col hcol => congrArg _ ?_
  have e : enc g.logMsg (fun k => flat E g.logMsg g.kappa a (k + 2 ^ g.logMsg * col)) (Open.pts E cm x) =
      algebraMap K E (enc g.logMsg (a col) (cm x)) := by
    rw [← enc_map (algebraMap K E), enc, enc]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    have hlt : 2 ^ g.logMsg * col + u < 2 ^ (g.logMsg + g.kappa) := by
      calc 2 ^ g.logMsg * col + u < 2 ^ g.logMsg * (col + 1) := by rw [mul_add_one]; omega
        _ ≤ 2 ^ g.logMsg * 2 ^ g.kappa := Nat.mul_le_mul_left _ (mem_range.1 hcol)
        _ = _ := (pow_add _ _ _).symm
    rw [add_comm u]
    simp only [flat, if_pos hlt, split_div hu', split_mod hu', Open.pts]
  rw [e, wordE]
  split_ifs with hm
  · rw [hf x hx col hm]
  · rw [show enc g.logMsg (a col) (cm x) = 0 from sum_eq_zero fun u _ => by rw [ha col u (Or.inl hm), zero_mul], map_zero]

theorem openingOf_live {cm : ℕ → K} (hcm : Cantor cm) (β : Module.Basis (Fin 64) (ZMod 2) K) {κ : ℚ} (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) {g : Inner.Group} {q mp ids lvs pows}
    (hok : OpeningOk (Fintype.card E) κ g q mp ids lvs pows) (hp : ∀ b ∈ pows, δ < 1 / 2 ^ b) {a f : Tab K}
    {c : PointClaim E} {ws : ℕ → ℕ → ℕ → E} (ha : On g ids a) (h0 : a ≠ 0) (hf : Commits cm g ids a f)
    (hw : ∀ r t, ws 0 r t = algebraMap K E (f r t)) (hc : c.Holds β g a) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) ((openingOf cm β g q mp ids lvs pows c).tree ws) := by
  obtain ⟨hids, -, -, -, -, hb⟩ := hok
  refine Complete.nd_send (slices β g.logMsg g.kappa c.prow c.pcol a) ?_
  show ¬ Doomed _ _ ((Iop.after (check _ (draw _ ret)) _).tree ws)
  rw [Local.tree_after, check_bind]
  refine Complete.nd_check ((point_holds _ _ c a).1 hc) (draw_live hδ hQ _ fun ch => ?_)
  show ¬ Doomed _ _ ((Iop.after (bind _ _ _ 0) _).tree ws)
  have haff := aff_ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg c.prow fun b => c.pcol (b - g.logMsg))
  rw [Local.tree_after, ringClaim_slices, ← val_mix haff 0]
  refine mt (rounds_of_bind hδ _ _ _ 0 0) (rounds_live hδ hQ _ haff _ _ 0 0 _ (fun u hu => by simp [flat, not_lt.2 hu])
    fun pt' _ _ _ hz => boundaries_live hcm hδ hQ _ _ 0 _ ws _ hb hp (aff_mix haff _ pt') (sized_foldAll _ _ _ _)
      (hz (flat_ne_zero hids ha h0)) rfl fun r hr => ?_)
  exact (sum_congr rfl fun col _ => by rw [hw]).trans (row_flat hids ha hf pt' hr)

theorem openLive : OpenLive := fun x hx _ hs _ _ _ _ ha h0 hf hw hc =>
  openingOf_live cantor_ok Fields.β (by positivity) (by rw [← Nat.card_eq_fintype_card, card_E4]; norm_num)
    (opening_ok hx hs) (fun g hg => one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num)
      ((by decide : ∀ x ∈ systems, ∀ g ∈ x.2.pow, g < 23) x hx g hg))) ha h0 hf hw hc

/-- A control on the lines: with one bit less of grinding at any one boundary, a system misses 2^-203. -/
theorem lines_tight : ∀ x ∈ systems, ∀ l ∈ List.range x.2.pow.length,
    ¬ BoundariesOk (2 ^ 256) (1 / 2 ^ 203) (x.2.pow.modify l (· - 1)) x.2.levels x.2.code := by
  decide +kernel

end Aggregate.Flat3
