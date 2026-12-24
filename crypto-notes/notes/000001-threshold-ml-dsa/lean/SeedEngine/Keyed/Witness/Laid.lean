import SeedEngine.Keyed.Main
import SeedEngine.Keyed.Witness.Honest
import SeedEngine.Witness.PagesAtSize
import SeedEngine.Witness.ProgramFilled
/-! # Keys, pages and own lists: an honest batch passes, and the premises can be met -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof
open SeedEngine.Proof.Honest SeedEngine.Proof.Game.Layer
open scoped ENNReal

section General
variable {G : Setting} [G.Chosen] {K : G.Keying} {X : G.Profile}

/-- The honest batch of a plan behind a coordinator that cuts each string by the rule `strip`. It names the keys or streams `k`, and it
makes no call of its own for digests and pages. -/
def cutRun (X : G.Profile) (p : G.Plan) (strip : G.Fill) (k : K.Named) (Y : G.Paging) :
    K.Reader Y (G.Dg × G.Replies × (G.H → Option G.Result)) :=
  ((Prod.fst <$> (p.run X).serve (desk X strip) ⟨0, fun _ _ => none⟩).via (onKeys k)).via
    fun c => call (R := Two (KCall.Ans K) Y.Ans) (.inl c)

theorem filled_named {α : Type} (fill : G.Fill) (t : G.Program → G.Table) (A : Prog G.Call (Call.Ans G) α) {s : G.Real}
    (hs : s.known.isSome) : (A.via (naming t)).serve (filling X fill) s = A.serve (filling X fill) s := by
  have keep (c : G.Call) (s : G.Real) (h : s.known.isSome) : Common.Leaves (fun r => r.2.known.isSome) (engine X c s) :=
    Ends.mono (stepped_engine c s) fun _ ⟨_, e⟩ => e.known h
  have e := serve_abs_inv (I := fun s : G.Real => s.known.isSome) id (h := filling X fill)
    (h' := fun c s => (naming t c).serve (filling X fill) s) (fun c s h => ?_) (fun c s h => ?_) A hs
  · rw [serve_via]; exact e.symm.trans (id_map _)
  · refine (id_map _).trans ?_
    cases c with
    | fix k =>
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
      simp only [naming, serve_call, filling, engine, id, hu, Option.getD_some]
    | _ => exact (serve_call _ _ _).symm
  · cases c with
    | reply i n e y => rw [filling_reply]; exact keep (.reply i n (s.completed fill i n e) y) s h
    | _ => exact keep _ s h

/-- **An honest batch passes with keys, pages and own lists that are not sent back.** Take any keyed function, any named keys and a plan
whose known streams are those of the function under these keys. Let all programs read alike, let no replies of honest code be refused,
and let each party get the whole string back. Then all honest targets get a result, but for the chance of a node and the price of pages. -/
theorem laid_passes (ok : G.Ok) (hX : X.Shaped) (N : G.Matching) (p : G.Plan) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hP : ∀ Q, K.read Q = K.read p.prog) (F : K.Fn) (k : K.Named)
    (hk : p.known = Answers.table fun u => K.read p.prog u (k.at F (.inl u))) (fill strip : G.Fill) (lead : p.lead ∈ p.prog.preparers)
    (back : p.Restores fill strip) (Y : G.Paging) (δ : ℝ) (near : Y.Near δ) :
    mean (laid X {G.plus} F fill ∅ (cutRun X p strip k Y)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance + .ofReal (G.pageCost ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0 δ) := by
  simp only [laid, notMem_empty, if_false, PMF.bind_const, mean_bind]
  refine mean_le _ fun k' _ => ?_
  let g : K.Streams := fun l => F (k' (K.keyOf l)) l
  let g₀ : K.Streams := fun l => match l with
    | .inl u => k.at F (.inl u)
    | .inr y => g (.inr y)
  let C := Prod.fst <$> (p.run X).serve (desk X strip) ⟨0, fun _ _ => none⟩
  let D := C.via (naming fun _ => p.known)
  have e₀ : (cutRun X p strip k Y).via (dressPaged {G.plus} F g₀) = D.via fun c => call (R := Two (Call.Ans G) Y.Ans) (.inl c) := by
    simp only [cutRun, D, via_via, via_call, dressPaged]
    congr 1
    funext c
    cases c with
    | fix _ =>
      simp only [onKeys, via_call, dress, naming]
      congr 3
      refine funext fun Q => Eq.trans (congrArg Answers.table (funext fun u => ?_)) hk.symm
      rw [hP Q]
      exact congrArg _ (ite_self _)
    | _ => rfl
  rw [laid_tables (P := p.prog) hX (fun _ _ _ => hP _) F (mem_singleton_self _) (g := g) (g₀ := g₀) (fun l a b => by
    rcases l with u | y
    exacts [absurd b (a u rfl), rfl]), e₀]
  generalize (Answers.table fun u => K.read p.prog u (g (.inl u))) = h
  have all : (D.via fun c => call (R := Two (Call.Ans G) Y.Ans) (.inl c)).Calls (fun _ => true) p.calls := by
    refine calls_via_one (o := fun _ => true) (fun c => .call_one _) (calls_via_one (o := fun _ => true) (fun c => ?_) ?_)
    · cases c <;> exact .call_one _
    · refine .map ((Prog.Calls.serve (o := fun _ => true) (k := 1) (fun c d => ?_) (run_calls good.shape) _).mono (one_mul _).le)
      cases c <;> exact .map (.call_one _)
  have step := (SeedEngine.pagedStep G _ (.pure (.first h)) _ ((SeedEngine.sparingCode G X fun _ => N).2.2 fill).1 Y δ near _ _
    ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0 ⟨all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
      all.of_le fun _ _ => rfl, by simpa using Few.of_calls (fun _ _ _ => rfl) all ∅,
      Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ _)⟩).1
  have plain (τ : Y.Draws) : Paging.layered τ (D.via fun c => call (R := Two (Call.Ans G) Y.Ans) (.inl c)) = D := by
    simp only [Paging.layered, serve_via, serve_call, Paging.layer, serve_still, via_self, Functor.map_map, id_map']
  simp only [plain, PMF.bind_const] at step
  refine ((Coupled.of_statDist step).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  have e₁ : D.serve (filling X fill) (.first h) = C.serve (filling X fill) (.first h) := by
    obtain ⟨f, hf⟩ : ∃ f, C = .ask (.fix fun _ => p.known) f := ⟨_, rfl⟩
    simp only [D, hf]
    exact filled_named fill _ (f ()) (s := { Real.first h with known := some fun _ => p.known }) rfl
  have e₂ : (direct (.pure (.first h)) (filling X fill)).law D =
      (lawWith (realStripped X fill strip).answer (p.run X) (⟨0, fun _ _ => none⟩, Real.first h, fun _ => none)).map Prod.fst := by
    rw [direct, PMF.pure_bind]
    refine (Env.law_serve ..).symm.trans ?_
    rw [e₁]
    refine (Env.law_serve ..).trans ((Env.law_serve ..).trans (ext_mean fun φ => ?_))
    rw [Env.mean_law, mean_map]
    exact (mean_map ..).trans ((mean_map ..).trans (mean_pure ..))
  rw [one_mul, e₂, filled_same ok good.shape fits lead back h, mean_map]
  refine le_trans ?_ (passes G ok X N p good fits h)
  refine mean_ind_mono _ fun r _ a b => a fun j hj => ?_
  obtain ⟨-, -, g, y, -, out⟩ := b.resolve_right (no _ _)
  rw [out j hj]
  rfl
end General

/-! ## Programs with a link at the sizes in use -/
section Linked
open SeedEngine.Witness SeedEngine.Witness.Sizes SeedEngine.Witness.Lanes
variable (Z : SeedEngine.Witness.Sizes)

/-- The rule that sets the own lists of `j` in round `r` from `z`. -/
def setOwn (z : (G Z).Msg → (G Z).Msg) : (G Z).Fill := fun P j r sent e =>
  if h : e < Fintype.card (G Z).Msg then
    (Fintype.equivFin (G Z).Msg fun x =>
      if P.when x = r ∧ P.owner x = some j then z sent x else (Fintype.equivFin (G Z).Msg).symm ⟨e, h⟩ x).val
  else e

/-- A plan for the program with `m` ties in use. -/
def tiedPlan (m : ℕ) (known : (G Z).Table) : (G Z).Plan where
  prog := program Z m
  known := known
  lasting _ c := c.elim
  priv _ := ()
  salt _ := 0
  name ν := (ν, m)
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ d := ∑ j, d j
  write _ d := Fintype.equivFin _ d
  lead := 0

theorem tiedPlan_fits (m known w) : (tiedPlan Z m known).Fits (profile (parse Z) w) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ c := c.elim
  shared _ c := c.elim
  read r d _ _ _ := (dif_pos (Fintype.equivFin _ d).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply d))

theorem tiedPlan_passes (m known t a) : ¬ (tiedPlan Z m known).Refused t a := by
  rintro (⟨r, -, -, -, no⟩ | ⟨fl, -, no⟩)
  · exact no trivial
  obtain ⟨d, -, hd⟩ := follows_iff.1 fl
  refine no (funext fun ⟨⟨⟩, i⟩ => (gap_eq Z m _ _ i).trans ?_)
  have st : (tiedPlan Z m known).prog.inView a i = (count Z i (Program.held (G := G Z) 0 ((tiedPlan Z m known).hand t).t) : ZMod q) -
      (program Z m).masked i none ((tiedPlan Z m known).hand t) := (hd i (by decide : 1 ≤ 5)).other nofun nofun
  rw [miss, st, cover_eq, add_sub_cancel, sub_self, mul_zero]
  rfl

theorem restores (m known) : (tiedPlan Z m known).Restores (setOwn Z id) (setOwn Z fun _ => 0) := fun j r d sent _ _ _ own => by
  show setOwn Z id _ j r sent (setOwn Z (fun _ => 0) _ j r sent (Fintype.equivFin (G Z).Msg d).val) = (Fintype.equivFin (G Z).Msg d).val
  unfold setOwn
  rw [dif_pos (Fintype.equivFin (G Z).Msg d).2, dif_pos (Fintype.equivFin (G Z).Msg _).2]
  congr 2
  funext y
  simp only [Fin.eta, Equiv.symm_apply_apply, id]
  split_ifs with c
  exacts [(own y c.1 c.2).symm, rfl]

theorem node_small (m : ℕ) : (program Z m).nodeChance ≤ .ofReal (1 / 2 ^ 243) := by
  have each (c : (G Z).Rg) : (((program Z m).blocks c).length : ℝ≥0∞) * (15 / residues ((G Z).ring c).Λ) =
      .ofReal (6 * (15 * (1 / residues ((G Z).ring c).Λ))) := by
    rw [mul_one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast (SeedEngine.Proof.Game.residues_mem _).1)]
    rw [show ((program Z m).blocks c).length = 6 from rfl]
    simp
  rw [Program.nodeChance, sum_congr rfl fun c _ => each c, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((Pair.three (Z := Z) _ (b := 6 * (15 * (1 / 2 ^ 252))) fun c => ?_).trans (by norm_num))
  have : 1 / (residues ((G Z).ring c).Λ : ℝ) ≤ 1 / 2 ^ 252 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Z.setting_sizes (names Z.N)).2.2.2.2.2 c)
  gcongr

theorem calls_small (m known) : (tiedPlan Z m known).calls ≤ 2 ^ 26 := by
  have c : (program Z m).last ≤ 12 := by
    have : (program Z m).height ≤ 6 := Finset.sup_le fun c _ => le_rfl
    have : (program Z m).depth = 5 := rfl
    rw [Program.last_eq_closing rfl]
    unfold Program.closing
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 255 := (Fintype.card_fin _).trans_le Z.few
  have a : Fintype.card ((s : (G Z).S) × (G Z).Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  change 2 + Fintype.card ((s : (G Z).S) × (G Z).Las s) + Fintype.card (Fin Z.N) * (4 + Fintype.card (Fin 4)) +
    ((program Z m).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 10)) ≤ _
  rw [show parts 10 = 55 from rfl, a, Fintype.card_fin 4]
  calc _ ≤ 2 + 0 + 255 * (4 + 4) + (12 + 1) * ((255 + 1) * (2 + 255 * 55)) := by gcongr
    _ ≤ _ := by norm_num

/-- **A batch with a link passes in this world.** The program reads its weights at positions of its own. Streams are strings of bits under
any keyed function, 47 pages of 92 bytes expand the first coin, the coordinator sets all own lists to zero, and each party writes them
back. The batch fails with chance at most `2⁻¹²⁹`. -/
theorem linked_passes (pos : Fin 2 ⊕ ((G Z).Sums × Fin 4) ⊕ (G Z).Sums ≃ Fin 47) (m : ℕ) (F : (bitKeying (G Z)).Fn)
    (k : (bitKeying (G Z)).Named) :
    let X := profile (n := names Z.N) (parse Z) Z.N
    let Y := Pages.spare Z (names Z.N) pos Pages.strings
    let p := tiedPlan Z m (Answers.table fun u => (bitKeying _).read (program Z m) u (k.at F (.inl u)))
    p.prog.Linked ∧ mean (laid X {(G Z).plus} F (setOwn Z id) ∅ (cutRun X p (setOwn Z fun _ => 0) k Y))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ .ofReal (1 / 2 ^ 129) := by
  intro X Y p
  have near : Y.Near (1 / 2 ^ 260) := (Pages.spare_near Z (names Z.N) pos Pages.strings).trans (by
    rw [Fintype.card_fin]
    set_option exponentiation.threshold 800 in norm_num)
  refine ⟨singleton_nonempty _, (laid_passes (lanes_ok Z).1 (fun x y h => ?_) _ p (good Z m _) (tiedPlan_fits ..)
    (tiedPlan_passes Z m _) (fun _ => rfl) F k rfl _ _ (mem_univ _) (restores Z m _) Y _ near).trans ?_⟩
  · cases h
    exact shape Z _ _
  have c : p.calls ≤ 2 ^ 26 := calls_small ..
  have b := Pages.cost_at_size (G Z) (Z.setting_sizes _).2.2.2.1 ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩ 0
    (by dsimp only; omega) (δ := 1 / 2 ^ 260) (by positivity) le_rfl
  refine (add_le_add (node_small Z m) (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 130) (by linarith))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem perStep_le : (G Z).perStep ≤ 2 ^ 24 := by
  have few := Z.few
  refine (sum_le_card_nsmul _ _ 256 fun a _ => ?_).trans ?_
  · rcases a with _ | _ | _ <;> simp only [perKey, Fintype.card_fin] <;> omega
  · have e : #{B ∈ (G Z).family | Disjoint B (G Z).corrupt} = 0 := rfl
    have c : (Fintype.card (G Z).H - #(G Z).corrupt).choose 2 ≤ Nat.choose 255 2 :=
      Nat.choose_le_choose _ ((Nat.sub_le ..).trans ((Fintype.card_fin _).trans_le few))
    rw [termCount, card_singleton, e, smul_eq_mul]
    rw [Nat.choose_two_right 255] at c
    omega

/-- **The premises of `LaidAtSize` can be met** by these programs, streams and pages, for each keyed function, each rule that completes
strings and at most `2¹²⁸` calls that may read. -/
theorem laid_close (pos : Fin 2 ⊕ ((G Z).Sums × Fin 4) ⊕ (G Z).Sums ≃ Fin 47) :
    let X := profile (n := names Z.N) (parse Z) Z.N
    let Y := Pages.spare Z (names Z.N) pos Pages.strings
    (G Z).Ok ∧ (G Z).Sized 256 ∧ (G Z).Rings 256 X.used ∧ (bitKeying (G Z)).Reads X (1 / 2 ^ 300) 1 ∧ Y.Near (1 / 2 ^ 260) ∧
    ∃ M, X.Ok M ∧ ∀ (F : (bitKeying (G Z)).Fn) (fill : (G Z).Fill) (A : (bitKeying (G Z)).Reader Y Prop) (N : Counts) (p : ℕ),
      N.Laid p A → Counts.Capped { N with hashes := N.hashes + p } X → A.Calls (Y.mark (KCall.mark Call.reads)) (2 ^ 128) →
      |(laid X {(G Z).plus} F fill ∅ A True).toReal - (idealLaid X {(G Z).plus} F fill M A True).toReal| <
        1 / 2 ^ 120 + 1 / 2 ^ 127 + |termsLaid X {(G Z).plus} F fill ∅ A| := by
  intro X Y
  obtain ⟨ok, sized, rings, M, hM, -⟩ := close_of_rings (X := X) (Z.few.trans (by norm_num)) (lanes_ok Z).2.1
  have near : Y.Near (1 / 2 ^ 260) := (Pages.spare_near Z (names Z.N) pos Pages.strings).trans (by
    rw [Fintype.card_fin]
    set_option exponentiation.threshold 800 in norm_num)
  refine ⟨ok, sized, rings, (bits_meet _ X).1, near, M, hM, fun F fill A N p hN cap hm => laidAtSize _ ok X M hM 256 (.inl sized) rings _ _ (bits_meet _ X).1 F _
    (mem_singleton_self _) ∅ (empty_subset _) fill Y near A N _ p hN cap hm ?_⟩
  have a : ((G Z).perStep : ℝ) ≤ 2 ^ 24 := by exact_mod_cast perStep_le Z
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := 2 ^ 24 * 2 ^ 128 * (1 / 2 ^ 300)) (by gcongr) ?_
  set_option exponentiation.threshold 600 in norm_num
end Linked

end SeedEngine.Keyed.Witness
