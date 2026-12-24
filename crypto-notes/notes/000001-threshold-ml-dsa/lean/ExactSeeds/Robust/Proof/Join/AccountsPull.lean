import ExactSeeds.Robust.Proof.Join.AccountsPullForms
/-! Statements read through books, and the promises on hands and points. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting Veiling Lies veil only holding)
open RobustTools.Proof (Veil.shares Veil.lies)
open Robust.Proof.Acc (point_pick veil_pick point_known veil_known)
open Shares (Rg)
open Engine (cells)
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {a : Rho × Mat} {s : Pair} {μ : G.Streams} {st : J.State} {z : J.Tables}
  {books : List J.Book} {S : G.accounts.Statement} {j l : G.H} {g sm : G.Dg} {w : G.accounts.Masks} {ω : G.accounts.veils.Table}
  {y : J.Summary} {Q : Type} {R : Q → Type}

theorem fine (J : Setup Γ G) (fits : G.Fits) : J.accounts.Fine :=
  ⟨fun c => ⟨Submodule.subset_span Setup.Reads.one, fits.engine.nodes c, fits.engine.pairs c⟩,
    RobustTools.Proof.allHide G.H Γ.f G.corrupt ((card_le_card fits.corrupt).trans G.plus.2.le)
      (by rw [Fintype.card_fin, fits.profile.holders]; omega),
    fun c => ⟨(G.slots c).slot 0, fun _ => rfl⟩⟩
/-- A hand, read through the books. -/
def through (books : List J.Book) (h : J.accounts.Hand) : G.accounts.Hand := fun c => (unfold books (h c).1, (h c).2)

theorem of_reads {c F} (h : J.Reads c F) : F ∈ J.forms c := Submodule.subset_span h
theorem described_mem (B : J.Book) (c w t) : (fun h => G.emb c (B.described h c w t)) ∈ J.forms c := by
  have zero : (fun _ : J.Hold => G.emb c 0) ∈ J.forms c := by simp only [map_zero]; exact (J.forms c).zero_mem
  unfold Book.described
  rcases B.out with _ | o
  · exact zero
  rcases J.X.parse B.x with _ | q
  · exact zero
  rcases J.address c w with _ | x
  · exact zero
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases q.prog.out (ring c) (x, J.slot t) with _ | u
  · exact zero
  simp only [Option.bind_some, Option.pure_def, Option.getD_some, map_add]
  refine (J.forms c).add_mem (of_reads (.small _)) ?_
  have := (J.forms c).smul_mem (G.emb c (J.into c (u.wire.const (q.prog.replies (B.said.map (⟨·, 0, 0, 0⟩)))))) (of_reads .one)
  convert this using 1
  exact funext fun _ => (mul_one _).symm
/-- A form on stores, read through the books, is a form on what descriptions give. -/
theorem forms_pull (c) (F) (hF : F ∈ G.accounts.forms c) : F ∘ unfold books ∈ J.forms c := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    cases h with
    | one => exact of_reads .one
    | wire w t =>
      show (fun h => G.emb c ((unfold books h).wire c w t)) ∈ _
      simp only [unfold]
      rcases e : Shares.Wire.batch c w with _ | b
      · exact of_reads (.key w t e)
      · dsimp only
        rcases books[b]? with _ | B
        · simp only [Option.elim, map_zero]; exact (J.forms c).zero_mem
        · exact described_mem B c w t
    | mask => exact of_reads (.small _)
    | level => exact of_reads (.whole _)
    | opened => exact of_reads (.whole _)
    | blind => exact of_reads (.whole _)
    | word r g e => cases e <;> first | exact of_reads (.small _) | exact of_reads (.whole _)
    | tally => exact of_reads (.whole _)
  | zero => exact (J.forms c).zero_mem
  | add _ _ _ _ h h' => exact (J.forms c).add_mem h h'
  | smul k _ _ h => exact (J.forms c).smul_mem k h

theorem depth_pull : Checks.depth (pulled books S) = Checks.depth S := rfl
theorem valid_pull (v : Checks.Valid S) : Checks.Valid (pulled books S) :=
  Other.valid (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S v
theorem straight_pull (v : Checks.Straight S) : Checks.Straight (pulled books S) :=
  Other.straight (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S forms_pull v
theorem part_pull (t h) : Checks.part (pulled books S) t h = Checks.part S t (through books h) :=
  Other.part (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S t h
theorem sound_pull (h e) : Checks.Sound (pulled books S) h e ↔ Checks.Sound S (through books h) e :=
  Other.sound (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S h e
theorem delta_pull (t c h) : Checks.delta (pulled books S) t c h = Checks.delta S t c (unfold books h.1, h.2) :=
  Other.delta (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S t c h
theorem prove_pull (hash h) : Checks.prove (Q := Q) (R := R) (pulled books S) hash h g = Checks.prove S hash (through books h) g :=
  Other.prove (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S hash h g
theorem drawn_pull (t) : Accounting.drawn (G := J.accounts) (pulled books S) t = Accounting.drawn S t :=
  congrArg (PMF.map · _) (funext fun _ => funext fun c => funext fun m =>
    if_congr (Other.used (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S c _ m) rfl rfl)
theorem talk_pull (hash n t) : Checks.talk (Q := Q) (R := R) (pulled books S) hash (fun t => sample (Accounting.drawn (pulled books S) t)) n g t =
    Checks.talk S hash (fun t => sample (Accounting.drawn S t)) n g t := by
  simp only [drawn_pull]
  exact Other.talk (C := G.accounts.toChecks) (η := fun _ => J.Hold) (F := J.forms) (fun _ h => unfold books h) S hash _ n g t
/-- Books read no mask of an account and no veil. -/
theorem unfold_tab (key) (w' ω') : unfold books (hold key (z.1, z.2, mixed (tab μ w ω) st) l) =
    unfold books (hold key (z.1, z.2, mixed (tab μ w' ω') st) l) := by
  unfold mixed
  cases st.known <;> rfl
theorem hold_veil (key) : hold key (z.1, z.2, mixed (tab μ w ω) st) l = hold key (z.1, z.2, mixed (tab μ w 0) st) l := by
  unfold mixed
  cases st.known <;> rfl
theorem store_tab : st.store a s (reads (tab μ w ω)) l = st.store a s (reads μ) l := by
  unfold Setup.State.store reads
  cases st.known <;> rfl

theorem lies_small {c : Rg} {v : G.H → G.P c} (h : Lies (G.pts c) Set.univ Γ.f v) : Lies (G.ptsK c) Set.univ Γ.f fun l => G.emb c (v l) :=
  let ⟨_, k⟩ := Lies.shares h ((G.slots c).a 0); Lies.of_shares (Robust.Proof.Sh.emb k)
theorem hold_lies {c F} (q : F ∈ J.forms c) (x : J.Seeds) : Lies (G.ptsK c) Set.univ Γ.f fun l => F (hold (st.key a s l) x l) := by
  induction q using Submodule.span_induction with
  | mem F h =>
    cases h with
    | one => exact Lies.const _ _ _ 1
    | key w t e =>
      simp only [hold, Setup.State.key, if_pos e]
      exact Lies.of_shares (Robust.Proof.Sh.emb (Robust.Proof.shares_wires _ _ c w t))
    | small d => exact lies_small (RobustTools.lies_point (G.pts c) d.1 _ fun U => d.2 U (x.at U))
    | whole d => exact RobustTools.lies_point (G.ptsK c) d.1 _ fun U => d.2 U (x.at U)
  | zero => exact Lies.const _ _ _ 0
  | add F F' _ _ h h' => exact Lies.add h h'
  | smul k F _ h => exact Lies.const_mul k h
theorem hands_fit (fits : G.Fits) (c : Rg) : RobustTools.Fit (G.ptsK c) (J.forms c) Set.univ Γ.f (hands a s μ st z j g S · c) := by
  have _ := fits
  refine ⟨fun F q => hold_lies q _, fun i => ?_⟩
  have cell (x) : Lies (G.ptsK c) Set.univ Γ.f fun l => cells (mixed (tab μ 0 0) st) l c x := Robust.Proof.lies_cells _ c x
  cases i <;> simp only [hands, Engine.masks]
  · split
    exacts [cell _, Lies.const _ _ _ 0]
  · split
    exacts [cell _, Lies.const _ _ _ 0]
  · exact cell _
theorem hands_small {c i} (p : i < (S c).small) : (hands a s μ st z j g S l c).2 (.input i) ∈ (G.emb c).range := by
  simp only [hands, Engine.masks, if_pos p]
  split
  exacts [⟨_, rfl⟩, zero_mem _]
section Known
variable {k : G.Streams × (G.H → G.Wires)} (e : st.known = some k) {c : Rg}
include e
theorem mixed_eq : mixed μ st = μ.mix k.1 := by rw [mixed, e]; rfl
theorem cells_small (i) : cells (mixed (tab μ w ω) st) l c (j, g, .inl i) = cells (mixed (tab μ 0 0) st) l c (j, g, .inl i) +
    G.emb c ((G.pts c).point ((G.slots c).a 0) (only (holding Γ.f G.corrupt) ((w j g c).1 i)) l) := by
  rw [mixed_eq e, mixed_eq e]
  exact (congrArg (G.emb c) (point_pick (G.pts c) _ G.corrupt ((w j g c).1 i) ((k.1.acct j g c).1 i))).trans (map_add _ _ _)
theorem cells_whole (i) : cells (mixed (tab μ w ω) st) l c (j, g, .inr i) = cells (mixed (tab μ 0 0) st) l c (j, g, .inr i) +
    (G.ptsK c).point ((G.slotsK c).a 0) (only (holding Γ.f G.corrupt) ((w j g c).2 i)) l := by
  rw [mixed_eq e, mixed_eq e]
  exact point_pick (G.ptsK c) _ G.corrupt ((w j g c).2 i) ((k.1.acct j g c).2 i)
end Known
theorem masked_hands (k : st.known ≠ none) : Accounting.masked (G := J.accounts) w j g (pulled books S) l (hands a s μ st z j g S l) =
    fun c => (holds a s μ st z 0 l, Engine.masks j g S c (cells (mixed (tab μ w ω) st) l c)) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 k
  funext c
  refine Prod.ext rfl (funext fun x => ?_)
  cases x with
  | input i =>
    simp only [Accounting.masked, hands, Engine.masks, show (pulled books S c).small = (S c).small from rfl]
    split_ifs
    exacts [(cells_small e _).symm, (cells_whole e _).symm, add_zero _]
  | level n i =>
    simp only [Accounting.masked, hands, Engine.masks]
    split_ifs
    exacts [(cells_whole e _).symm, add_zero _]
  | last => exact (cells_whole e _).symm
theorem cells_veil {c} : cells (mixed (tab μ w ω) st) l c = cells (mixed (tab μ w 0) st) l c := by
  funext ⟨i, d, x⟩
  unfold mixed
  rcases x with x | x <;> cases st.known <;> rfl
theorem answer_marks (k : st.known ≠ none) : Veiling.answer (G := J.accounts.veils) ω y.j sm l (marks a s μ st z y sm w l) = fun c =>
    y.Δ c (hold (st.key a s l) (z.1, z.2, mixed (tab μ w ω) st) l, cells (mixed (tab μ w ω) st) l c) +
      veil (G.ptsK c) ((G.slotsK c).a 0) y.j ((mixed (tab μ w ω) st).veil y.j sm c) l := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 k
  funext c
  rw [hold_veil, cells_veil]
  refine (add_assoc _ _ _).trans (congrArg (_ + ·) ?_)
  simp only [veiled, mixed_eq e]
  exact (veil_pick (G.ptsK c) _ G.corrupt (ω y.j sm c) (k.1.veil y.j sm c) y.j).symm
theorem marks_lies (fits : G.Fits) (ad : y.Admitted) (c : Rg) : Lies (G.ptsK c) Set.univ Γ.f (marks a s μ st z y sm w · c) :=
  have _ := fits
  (RobustTools.Proof.affineLies _ _ _ _ (G.ptsK c) _ _ _ (y.Δ c) (fun l => (holds a s μ st z w l, cells (mixed (tab μ w 0) st) l c)) (ad c)
    ⟨fun _ q => hold_lies q _, Robust.Proof.lies_cells _ c⟩).add (Veil.lies _)
theorem veiled_shares (c : Rg) : (G.ptsK c).Shares ((G.ptsK c).x j) Set.univ Γ.f (veiled μ st j sm · c) 0 := Veil.shares _

/-- On a set that does not hold all corrupt holders, honest parties read the known streams. -/
theorem at_known (fit : J.Fits a.2) (fits : G.Fits) {x : J.extra.Held} {n : J.Tables} (e' : x.known = some n) (t k : G.Streams)
    {U : SeedEngine.Sets G.H Γ.f} (hU : ¬ G.corrupt ⊆ U.1) :
    Seeds.at (J := J) (x.table, x.marks, t.mix k) U = Seeds.at (J := J) (n.1, n.2, k) U := by
  obtain ⟨-, hc, hp, hs⟩ := fit.sets
  have np : U ≠ G.plus := fun q => hU (q ▸ fits.corrupt)
  have np' : J.sets U ≠ J.E.plus := fun q => np (J.sets.injective (q.trans hp))
  have nc : ¬ J.E.corrupt ⊆ (J.sets U).1 := by rw [hc, hs, map_subset_map]; exact hU
  simp only [Seeds.at, Extra.Held.table, Extra.Held.marks, e', Option.map_some, Option.getD_some, SeedEngine.Setting.Table.mix,
    Extra.Marks.mix, SeedEngine.Setting.pick, Engine.Streams.mix, if_neg np, if_neg np', if_neg nc, if_neg hU]
/-- The values on corrupt holders read known streams and named points only. -/
theorem marks_corrupt (fit : J.Fits a.2) (fits : G.Fits) {k : G.Streams × (G.H → G.Wires)} (e : st.known = some k) {x : J.extra.Held} {n : J.Tables}
    (e' : x.known = some n) (q : l ∈ G.corrupt) : marks a s μ st (x.table, x.marks) y sm w l = fun c =>
      y.Δ c (hold (fun c x => if Shares.Wire.batch c x = none then k.2 l c x else 0) (n.1, n.2, k.1) l, cells k.1 l c) +
        veil (G.ptsK c) ((G.slotsK c).a 0) y.j (k.1.veil y.j sm c) l := by
  funext c
  have key : st.key a s l = fun c x => if Shares.Wire.batch c x = none then k.2 l c x else 0 := by
    funext c x
    simp only [Setup.State.key, e, Option.elim]
    split
    · exact funext fun t => SeedEngine.Points.fill_mem ((G.slots c).slot t) _ _ (fits.corrupt q)
    · rfl
  have same {U : SeedEngine.Sets G.H Γ.f} (hU : l ∉ U.1) := at_known fit fits e' (tab μ w 0) k.1 fun h : G.corrupt ⊆ U.1 => hU (h q)
  have h₁ : holds a s μ st (x.table, x.marks) w l = hold (fun c x => if Shares.Wire.batch c x = none then k.2 l c x else 0) (n.1, n.2, k.1) l := by
    simp only [holds, hold, key, mixed_eq e, Hold.mk.injEq, true_and]
    exact ⟨funext fun c => funext fun d => (G.pts c).point_congr _ fun U hU => by rw [same hU],
      funext fun c => funext fun d => (G.ptsK c).point_congr _ fun U hU => by rw [same hU]⟩
  have h₂ : cells (mixed (tab μ w 0) st) l c = cells k.1 l c := by
    rw [mixed_eq e]
    funext ⟨i, d, v⟩
    rcases v with v | v
    · exact congrArg (G.emb c) (point_known (G.pts c) _ G.corrupt ((w i d c).1 v) ((k.1.acct i d c).1 v) q)
    · exact point_known (G.ptsK c) _ G.corrupt ((w i d c).2 v) ((k.1.acct i d c).2 v) q
  have h₃ : veiled μ st y.j sm l c = veil (G.ptsK c) ((G.slotsK c).a 0) y.j (k.1.veil y.j sm c) l := by
    simp only [veiled, mixed_eq e]
    exact veil_known (G.ptsK c) _ G.corrupt 0 (k.1.veil y.j sm c) y.j q
  rw [marks, h₁, h₂, h₃]
end ExactSeeds.Robust.Join.Proof.Acc
