import LowerBounds.Trapdoor.Hedged.Proof.Known
import LowerBounds.Trapdoor.Proof.Parts
/-! # The premises carry over

The extraction and forging games are games of the statement, beside the hedged signer and beside the signer on uniform
nonces. With `SwapClaim` the premises read for the first give those for the second. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {N D K Rnd α β γ : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
  (ν : Nonced Γ N D) (F : K → Rnd × D → N) {u : ℕ}

theorem ext_ex' {p p' : PMF α} (h : ∀ G, ex p G = ex p' G) : p = p' := by
  ext a; rw [apply_eq_ex, apply_eq_ex, h]
/-- Two independent draws at each place. -/
theorem ex_each_pair : ∀ (n : ℕ) (p : Fin n → PMF α) (q : Fin n → PMF β) (g : Fin n → α → β → γ) (G : (Fin n → γ) → ℝ≥0∞),
    ex (each n fun i => (p i).bind fun a => (q i).map (g i a)) G =
      ex (each n p) fun v => ex (each n q) fun w => G fun i => g i (v i) (w i)
  | 0, p, q, g, G => by
    have e : ∀ {δ : Type} (r : Fin 0 → PMF δ), (each 0 r : PMF _) = PMF.pure Fin.elim0 := fun _ => rfl
    rw [e, e, e, ex_pure, ex_pure, ex_pure]
    congr 1; funext i; exact i.elim0
  | n + 1, p, q, g, G => by
    have L : ex (each (n + 1) fun i => (p i).bind fun a => (q i).map (g i a)) G =
        ex (p 0) fun a => ex (q 0) fun b => ex (each n fun i => (p i.succ).bind fun a => (q i.succ).map (g i.succ a))
          fun v => G (Fin.cons (g 0 a b) v : Fin (n + 1) → γ) := by
      rw [each_succ, ex_bind, ex_bind]
      refine congrArg (ex (p 0)) (funext fun a => ?_)
      rw [ex_map]
      refine congrArg (ex (q 0)) (funext fun b => ?_)
      rw [ex_bind]; exact congrArg (ex _) (funext fun v => ex_pure _ _)
    have R : (ex (each (n + 1) p) fun v => ex (each (n + 1) q) fun w => G fun i => g i (v i) (w i)) =
        ex (p 0) fun a => ex (each n fun i => p i.succ) fun v' => ex (q 0) fun b => ex (each n fun i => q i.succ) fun w' =>
          G fun i => g i ((Fin.cons a v' : Fin (n + 1) → α) i) ((Fin.cons b w' : Fin (n + 1) → β) i) := by
      rw [each_succ, ex_bind]
      refine congrArg (ex (p 0)) (funext fun a => ?_)
      rw [ex_bind]
      refine congrArg (ex _) (funext fun v' => ?_)
      rw [ex_pure, each_succ, ex_bind]
      refine congrArg (ex (q 0)) (funext fun b => ?_)
      rw [ex_bind]; exact congrArg (ex _) (funext fun w' => ex_pure _ _)
    rw [L, R]
    refine congrArg (ex (p 0)) (funext fun a => ?_)
    refine (congrArg (ex (q 0)) (funext fun b => ex_each_pair n (fun i => p i.succ) (fun i => q i.succ)
      (fun i => g i.succ) fun v => G (Fin.cons (g 0 a b) v : Fin (n + 1) → γ))).trans ?_
    rw [ex_comm (q 0)]
    refine congrArg (ex _) (funext fun v' => ?_)
    refine congrArg (ex (q 0)) (funext fun b => congrArg (ex _) (funext fun w' => congrArg G (funext fun i => ?_)))
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The hedged keys with their seeds. -/
def pair (k : Fin u → Γ.PK × Γ.SK) (κ : Fin u → K) : Fin u → (hedged ν F).PK × (hedged ν F).SK := fun i => ((k i).1, (k i).2, κ i)
/-- The hedged keys without their seeds. -/
def drop (k : Fin u → (hedged ν F).PK × (hedged ν F).SK) : Fin u → Γ.PK × Γ.SK := fun i => ((k i).1, (k i).2.1)
omit [Fintype N] [Nonempty N] in
theorem distr_keygen : distr (hedged ν F).keygen = (distr Γ.keygen).bind fun k => (unif K).map fun κ => (k.1, k.2, κ) := by
  show distr (Γ.keygen.bind fun k => (sample (unif K)).bind fun κ => .ret (k.1, k.2, κ)) = _
  rw [distr_bind]
  refine congrArg _ (funext fun k => ?_)
  rw [distr_bind, distr_sample]
  exact congrArg _ (funext fun κ => distr_ret _)
omit [Fintype N] [Nonempty N] in
theorem ex_keys_pair (G : (Fin u → (hedged ν F).PK × (hedged ν F).SK) → ℝ≥0∞) : ex (keys (hedged ν F) u) G =
    ex (keys Γ u) fun k => ex (each u fun _ => unif K) fun κ => G (pair ν F k κ) := by
  unfold keys
  rw [distr_keygen]
  exact ex_each_pair u (fun _ => distr Γ.keygen) (fun _ => unif K)
    (fun _ k κ => ((k.1, k.2, κ) : (hedged ν F).PK × (hedged ν F).SK)) G
omit [Fintype N] [Nonempty N] in
theorem drop_pair (k : Fin u → Γ.PK × Γ.SK) (κ : Fin u → K) : drop ν F (pair ν F k κ) = k := by funext i; rfl
theorem keys_drop : (keys (hedged ν F) u).map (drop ν F) = keys Γ u := ext_ex' fun G => by
  rw [ex_map, ex_keys_pair]; simp only [drop_pair, ex_const]
theorem bind_drop (L : (Fin u → Γ.PK × Γ.SK) → PMF β) :
    ((keys (hedged ν F) u).bind fun k' => L (drop ν F k')) = (keys Γ u).bind L := by
  rw [← keys_drop ν F, PMF.bind_map]; rfl

omit [Fintype N] [Nonempty N] in
/-- A run that asks the signer nothing does not depend on its key. -/
theorem runs_silent (sk : Γ.SK) (sk' : (hedged ν F).SK) (p : Asks Γ α) (hp : p.Calls Sum.isRight 0) (l : Log Γ) :
    runs (Γ := hedged ν F) sk' p l = runs sk p l := by
  induction p generalizing l with
  | ret a => exact (runs_ret (Γ := hedged ν F) _ a l).trans (runs_ret sk a l).symm
  | draw q k ih =>
    exact (runs_draw (Γ := hedged ν F) _ q k l).trans ((congrArg q.bind (funext fun b => ih b (hp b) l)).trans
      (runs_draw sk q k l).symm)
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · exact absurd hp.1 (by simp)

/-! ## The forging game -/
theorem judge_forgery (B : Γ.Forger (Bytes × Γ.Sig)) (z : Γ.PK × Γ.SK) (r : (Bytes × Γ.Sig) × Log Γ) :
    (forgery B).judge z r True = winF z.1 r := by
  show distr ((Γ.verify z.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ (r.1.1, some r.1.2) ∉ r.2)) True = _
  rw [distr_and]; unfold winF valid; split_ifs <;> rfl
theorem forgery_uniform (B : Γ.Forger (Bytes × Γ.Sig)) : (forgery B).uniform = Γ.suf Env.closed B := by
  rw [suf_eq, Game.uniform, bind_apply_ex]
  congr 1; refine congrArg (ex _) (funext fun z => ?_)
  rw [bind_apply_ex]; exact congrArg (ex _) (funext fun r => judge_forgery B z r)
omit [Fintype N] [Nonempty N] in
theorem forgery_hidden (B : Γ.Forger (Bytes × Γ.Sig)) :
    (forgery B).hidden ν F = (hedged ν F).suf Env.closed B := by
  rw [suf_eq (Γ := hedged ν F), Game.hidden]
  congr 1
  have l : ((unif K).bind fun κ => (forgery B).first.bind fun z => (distr (((forgery B).play z).serve
      ((hedged ν F).oracle ((forgery B).key z, κ)) [])).bind ((forgery B).judge z)) True =
      ex (unif K) fun κ => ex (distr Γ.keygen) fun z => ex (runs (Γ := hedged ν F) (z.2, κ) (B z.1) []) (winF z.1) := by
    rw [bind_apply_ex]
    refine congrArg (ex _) (funext fun κ => ?_)
    rw [bind_apply_ex]; refine congrArg (ex _) (funext fun z => ?_)
    rw [bind_apply_ex]; exact congrArg (ex _) (funext fun r => judge_forgery B z r)
  rw [l, ex_comm, sufE, distr_keygen, ex_bind]
  exact congrArg (ex _) (funext fun z => (ex_map (unif K) (fun κ => (z.1, z.2, κ)) fun k =>
    ex (runs (Γ := hedged ν F) k.2 (B k.1) []) (winF k.1)).symm)

/-! ## The extraction game -/
section Extraction
variable {S : Merge Γ u} {ν F} {j : Fin u} (E : Extractor (lift S ν F) j) (B : S.Attacker)
theorem accept_blind : (lift S ν F).accept (blind B) = S.accept B := by
  show (((S.oracle.start.bind fun s => (((keys (hedged ν F) u).bind fun k' => lawWith S.oracle.answer
      ((S.setup (pub (drop ν F k'))).bind fun pp => (B (drop ν F k', pp)).bind (S.verify pp (pub (drop ν F k')))) s)).map
        Prod.fst)) True).toReal = (((S.oracle.start.bind fun s => (((keys Γ u).bind fun k => lawWith S.oracle.answer
      ((S.setup (pub k)).bind fun pp => (B (k, pp)).bind (S.verify pp (pub k))) s)).map Prod.fst)) True).toReal
  congr 3; funext s; congr 1
  exact bind_drop ν F fun k => lawWith S.oracle.answer ((S.setup (pub k)).bind fun pp => (B (k, pp)).bind (S.verify pp (pub k))) s
omit [Fintype N] [Nonempty N] in
theorem play_update (k : Fin u → Γ.PK × Γ.SK) (σ : Fin u → K) (s : K) :
    (extraction E B).play (k, update σ j s) = (extraction E B).play (k, σ) := by
  simp only [extraction]
  congr 2
  funext i h
  rw [update_of_ne h]
omit [Fintype N] [Nonempty N] in
theorem judge_extraction (z : (extraction E B).Z) (r : Γ.Sig × Log Γ) :
    (extraction E B).judge z r True = Extractor.winE (S := S) (j := j) z.1 r := by
  show distr ((Γ.verify (z.1 j).1 (S.msg j) r.1).bind fun v => .ret (v ∧ S.msg j ∉ r.2.map Prod.fst)) True = _
  rw [distr_and]; unfold Extractor.winE valid; split_ifs <;> rfl
omit [Fintype N] [Nonempty N] in
theorem runs_play_hedged (sk : (hedged ν F).SK) (z : (extraction E B).Z) :
    runs (Γ := hedged ν F) sk ((extraction E B).play z) [] = (runs (Γ := hedged ν F) sk (E.start (fun i => (z.1 i).1)
      fun i _ => ((z.1 i).2, z.2 i)) []).bind fun r => runs (Γ := hedged ν F) sk (E.rest (B (z.1, r.1.1)) r.1.2) r.2 :=
  runs_bind _ _ _ _
omit [Fintype N] [Nonempty N] in
theorem runs_play_plain (sk : Γ.SK) (z : (extraction E B).Z) :
    runs sk ((extraction E B).play z) [] = (runs sk (E.start (fun i => (z.1 i).1)
      fun i _ => ((z.1 i).2, z.2 i)) []).bind fun r => runs sk (E.rest (B (z.1, r.1.1)) r.1.2) r.2 :=
  runs_bind _ _ _ _
theorem lift_extract : E.extract (blind B) = (extraction E B).hidden ν F := by
  rw [Extractor.extract_eq, Game.hidden]
  congr 1
  have A : E.extractE (blind B) = ex (keys Γ u) fun k => ex (each u fun _ => unif K) fun σ =>
      ex (runs (Γ := hedged ν F) ((k j).2, σ j) ((extraction E B).play (k, σ)) []) (Extractor.winE (S := S) (j := j) k) := by
    rw [Extractor.extractE, ex_keys_pair]
    refine congrArg (ex _) (funext fun k => congrArg (ex _) (funext fun σ => ?_))
    exact ((congrArg (ex · _) (runs_play_hedged E B ((k j).2, σ j) (k, σ))).trans (ex_bind _ _ _)).symm
  have B' : E.extractE (blind B) = ex (unif K) fun s => ex (keys Γ u) fun k => ex (each u fun _ => unif K) fun σ =>
      ex (runs (Γ := hedged ν F) ((k j).2, s) ((extraction E B).play (k, σ)) []) (Extractor.winE (S := S) (j := j) k) := by
    rw [A]
    refine ((congrArg (ex _) (funext fun k => ?_)).trans (ex_comm _ _ _))
    refine (ex_each_again u (fun _ => unif K) (fun _ => unif K) j (fun _ _ => rfl) (fun σ =>
      ex (runs (Γ := hedged ν F) ((k j).2, σ j) ((extraction E B).play (k, σ)) []) (@Extractor.winE Γ u S j k))).trans ?_
    refine (congrArg (ex _) (funext fun σ => congrArg (ex _) (funext fun s => ?_))).trans (ex_comm _ _ _)
    simp only [update_self]
    exact congrArg (fun p => ex (runs (Γ := hedged ν F) ((k j).2, s) p []) (@Extractor.winE Γ u S j k))
      (play_update E B k σ s)
  have r : ((unif K).bind fun κ => (extraction E B).first.bind fun z => (distr (((extraction E B).play z).serve
      ((hedged ν F).oracle ((extraction E B).key z, κ)) [])).bind ((extraction E B).judge z)) True =
      ex (unif K) fun s => ex (keys Γ u) fun k => ex (each u fun _ => unif K) fun σ =>
        ex (runs (Γ := hedged ν F) ((k j).2, s) ((extraction E B).play (k, σ)) []) (Extractor.winE (S := S) (j := j) k) := by
    rw [bind_apply_ex]
    refine congrArg (ex _) (funext fun s => ?_)
    rw [bind_apply_ex]
    simp only [extraction, ex_bind, ex_map]
    refine congrArg (ex _) (funext fun k => congrArg (ex _) (funext fun σ => ?_))
    rw [bind_apply_ex]; exact congrArg (ex _) (funext fun r => judge_extraction E B (k, σ) r)
  rw [B', r]
omit [Fintype N] [Nonempty N] in
theorem plain_extract : (plain E).extract B = (extraction E B).uniform := by
  rw [Extractor.extract_eq, Game.uniform]
  congr 1
  have l : (plain E).extractE B = ex (keys Γ u) fun k => ex (each u fun _ => unif K) fun σ =>
      ex (runs (k j).2 ((extraction E B).play (k, σ)) []) (Extractor.winE (S := S) (j := j) k) := by
    rw [Extractor.extractE]
    refine congrArg (ex _) (funext fun k => ?_)
    have e : (plain E).first k = (each u fun _ => unif K).bind fun σ =>
        runs (k j).2 (E.start (fun i => (k i).1) fun i _ => ((k i).2, σ i)) [] := runs_draw _ _ _ _
    refine (congrArg (ex · _) e).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun σ => ?_)))
    exact ((congrArg (ex · _) (runs_play_plain E B (k j).2 (k, σ))).trans (ex_bind _ _ _)).symm
  rw [l, bind_apply_ex]
  simp only [extraction, ex_bind, ex_map]
  refine congrArg (ex _) (funext fun k => congrArg (ex _) (funext fun σ => ?_))
  rw [bind_apply_ex]; exact congrArg (ex _) (funext fun r => (judge_extraction E B (k, σ) r).symm)
theorem plain_view (h : ∀ pks sks, (E.start pks sks).Calls Sum.isRight 0) :
    (plain E).view = E.view.map fun w => (drop ν F w.1, w.2) := ext_ex' fun G => by
  rw [Extractor.ex_view, ex_map, Extractor.ex_view, ex_keys_pair]
  refine congrArg (ex _) (funext fun k => ?_)
  have e : (plain E).first k = (each u fun _ => unif K).bind fun σ =>
      runs (k j).2 (E.start (fun i => (k i).1) fun i _ => ((k i).2, σ i)) [] := runs_draw _ _ _ _
  refine (congrArg (ex · _) e).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun σ => ?_)))
  exact congrArg (ex · _) (runs_silent ν F (k j).2 ((k j).2, σ j) _ (h _ _) []).symm
end Extraction

theorem transfer_claim : TransferClaim := by
  intro Γ N D K Rnd _ _ _ _ _ _ u S ν F C E q δ δ' φ a hν hC hE hc hx hs ha hf
  exact
    { closed := hC
      efficient := hE
      complete := hc
      extracts := fun j B hB => by
        have s := abs_le.1 (swap_claim (extraction (E j) B) ν F q hν (ha j B hB).1)
        have a' := abs_le.1 (ha j B hB).2
        have x := hx j B hB
        rw [accept_blind, lift_extract] at x
        rw [plain_extract]
        linarith
      strong := fun B hB => by
        have s := abs_le.1 (swap_claim (forgery B) ν F q hν fun k => (hf B hB).1 k.1)
        have a' := abs_le.1 (hf B hB).2
        have x := hs B hB
        rw [forgery_uniform, forgery_hidden] at s
        linarith }
theorem hides_claim : HidesClaim := by
  intro Γ N D K Rnd _ _ _ _ _ _ u S ν F E ε h hH j j'
  rw [plain_view (E j) (h j), plain_view (E j') (h j')]
  exact (statDist_map _ _ _).trans (hH j j')

end LowerBounds.Trapdoor.Hedged
