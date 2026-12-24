import Adaptive.Tables.Main
import Adaptive.Tables.Witness.Cells
import Common.Tools.Law
/-! # Witnesses and a control for the named form over cells -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Adaptive.Tables.Witness.Named
open Classical Common Quantum Quantum.Puncture Box
open scoped ENNReal

/-- It guesses the secret 0 and ignores the ciphertext. -/
def guess' : (toy true).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun _ => agree true 0⟩
theorem fit : guess'.Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 := ⟨one, fun _ => agree_caps _ _⟩
theorem flat (s : (toy true).State) : ¬ s.Tangled := fun h => h.elim (fun ⟨_, _, n, _⟩ => n rfl) fun h => h fun _ _ _ => rfl
theorem law {α : Type} (p : Prog Empty None α) : Env.closed.law p = (lawWith Env.closed.answer p ()).map Prod.fst := PMF.pure_bind _ _
def g (cl : Bool) (k : Fin 1024) : ℝ≥0∞ := if cl ∧ 0 = k then 1 else 0
abbrev Pt := (toy true).State → (Fin (toy true).ν → (toy true).Place) → (toy true).X → (Fin (toy true).ν → (toy true).E ⊕ Fin 1024) × (toy true).X
theorem wval (pt : Pt) (cl : Bool) (s : (toy true).State) (hs : () ∉ s.seen) (w i) :
    Term.val .closed (fun _ => unif (Fin 16)) ⟨(Weak.wreport (plain pt None) cl hiddenCall (exposes ()) w (guess'.tree i) s).shadow guess'.start,
      Textbook.ind (wins ())⟩ = g cl (s.key ()) := by
  have h1 : ¬ hiddenCall s (Call.hash (G := Empty) (fun _ => Place.sent ()) ()) := by simp [hiddenCall, State.Holds]
  have h2 : hiddenCall s (Call.hash (G := Empty) (fun _ => Place.str 0) ()) ↔ 0 = s.key () := by
    simp [hiddenCall, flat, State.Holds, hs]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  have wn : Textbook.ind (wins (G := Empty) (M := toy true) ()) none = 0 := by simp [Textbook.ind, wins]
  rw [Term.val, law, g]
  by_cases h : 0 = s.key ()
  · have st := h2.2 h
    have ws : Textbook.ind (wins (G := Empty) (M := toy true) ()) (some ({Call.hash (fun _ => Place.str 0) ()}, s)) = 1 := by
      simp only [Textbook.ind]; rw [if_pos]; exact .inr ⟨_, rfl, hs, 0, congrArg _ h, trivial⟩
    cases cl <;> simp [guess', agree, Weak.wreport, h1, st, exposes, Tree.shadow, aside, Prog.serve, Law.map_eq, Prog.bind, lawWith, PMF.map_bind,
      avg_bind, PMF.pure_map, avg_pure, wn, ws, pure, host, State.Allows, after, keeps, sample, ← h]
  · have st := mt h2.1 h
    rw [if_neg fun x => h x.2]
    simp only [guess', agree, Weak.wreport, h1, st, exposes, reduceCtorEq, or_self, if_false, host, State.Allows]
    simp only [Place.sent.injEq, reduceCtorEq, or_false, or_self, implies_true, if_true, after, h1, st, if_false, Tree.shadow]
    generalize pt s (fun _ => Place.sent ()) () = a
    generalize pt s (fun _ => Place.str 0) () = b
    by_cases e : b = a
    · subst e
      simp [aside, Prog.serve, keeps, sample, Law.map_eq, Prog.bind, lawWith, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure, wn, pure]
    · simp [aside, Prog.serve, keeps, sample, Law.map_eq, Prog.bind, lawWith, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure, wn, pure]
      intro i; split <;> simp [Prog.bind, lawWith, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure, wn]
theorem coins [i : Fintype (toy true).Coins] (F : Fin 1024 → ℝ≥0∞) : ∑' z, unif (toy true).Coins z * F (z.2 ()) = ∑' u, unif (Fin 1024) u * F u := by
  have := congrArg (avg · F) (Reprogram.unif_equiv (⟨fun z => z.2 (), fun k => (fun _ => (), fun _ => k), fun _ => rfl, fun _ => rfl⟩ : (toy true).Coins ≃ Fin 1024) PMF.pure)
  simpa only [avg_bind, avg_pure, Equiv.coe_fn_mk] using this
theorem gpoint : Box.chance State.point .closed guess' id = 1 / 1024 + 1023 / 1024 / 16 := by
  refine (Witness.chance_eq _ _ (fun k => ((fun _ => k : Fin 1 → Fin 1024), ())) (fun _ => (fun _ => 0, ())) fun z => ?_).trans ?_
  · simp [guess', agree, Attacker.shadow, Tree.shadow, Prog.serve, Box.game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const]
    rw [tsum_fintype, Fin.sum_univ_succ]
    simp [unif, Fin.succ_ne_zero]
    rw [ENNReal.toReal_add (by simp) (by finiteness)]; simp; norm_num
theorem gentry : Box.chance State.entry .closed guess' id = 1 / 16 := by
  refine (Witness.chance_eq _ _ (fun _ => ((fun _ => .inl () : Fin 1 → Unit ⊕ Fin 1024), ())) (fun _ => (fun _ => .inr 0, ()))
    fun z => ?_).trans ?_
  · simp [guess', agree, Attacker.shadow, Tree.shadow, Prog.serve, Box.game, host, State.Allows, Prog.bind, bind]
    rw [entry_str _ _ _ (.inr 0) fun j => by
      dsimp only [State.symbol]; unfold pickOne; rw [dif_neg fun ⟨_, h⟩ => h.1]; rfl]
    exact ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const, reduceCtorEq, if_false, Reset.psum_const]; norm_num

/-- Reads over cells always holds with the number of cells. -/
theorem reads_free {K G α : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} (C : M.Cells) (pt) (E : Env G RG)
    (A : M.Player RG α) (q h w) : C.Reads pt E A q h w (Fintype.card C.Γ) := by
  have u (γ b N r) : C.reads pt E A γ b N w r ≤ 1 := Env.pr_le_one _ _
  have l (γ b N r) : 0 ≤ C.reads pt E A γ b N w r := ENNReal.toReal_nonneg
  have a (γ b N) : |C.reads pt E A γ b N w true - C.reads pt E A γ b N w false| ≤ 1 :=
    abs_le.2 ⟨by linarith [u γ b N false, l γ b N true], by linarith [u γ b N true, l γ b N false]⟩
  constructor <;> exact (Finset.sum_le_sum fun γ _ => a γ _ _).trans (by simp)

abbrev single : (toy true).Cells := { Γ := Unit, cell := fun _ => (), home := fun _ => (), dest_cell := fun _ => rfl }
theorem whole_single (s : (toy true).State) : single.whole s = s := by
  cases s; simp [Cells.whole]; ext x; simp; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
theorem cv (pt : Pt) (cl : Bool) (s : (toy true).State) (hs : () ∉ s.seen) (w) : cval single .closed guess' pt () cl w s = g cl (s.key ()) := by
  have e1 : (fun s => pt (single.whole s)) = pt := funext fun s => by rw [whole_single]
  have e2 : (single.covered : _ → (toy true).Call Empty → Prop) = hiddenCall := by funext s c; rw [Cells.covered, whole_single]
  have e3 : (single.exposes () : _ → (toy true).Call Empty → Prop) = exposes () := by
    funext s c; exact propext ⟨fun h => h.imp (fun ⟨_, _, u⟩ => u) id, fun h => h.imp (fun u => ⟨(), rfl, u⟩) id⟩
  have e4 : (single.wins (G := Empty) ()) = wins () := by
    funext r; rcases r with _ | ⟨X, s⟩
    · rfl
    · simp only [Cells.wins, wins, whole_single, Cells.Clashes]
      exact propext ⟨fun h => h.imp (fun ⟨_, _, u⟩ => u) fun ⟨c, a, _, _, u⟩ => ⟨c, a, u⟩, fun h => h.imp (fun u => ⟨(), trivial, u⟩) fun ⟨c, a, u⟩ => ⟨c, a, (), trivial, u⟩⟩
  rw [cval, e1, e2, e3, e4]; exact wval pt cl s hs w _
theorem czero (pt : Pt) (hpt : Regular pt) (cl w) (h0 : 0 ≤ w) (h1 : w ≤ 1) : single.advantage pt .closed guess' () cl w = 0 := by
  have p (b) : 0 ≤ single.accepts pt .closed guess' () cl w b := ENNReal.toReal_nonneg
  rw [Cells.advantage, sub_eq_zero, ← ENNReal.ofReal_eq_ofReal_iff (p _) (p _),
    caccepts_eq single fit still hpt h0 h1, caccepts_eq single fit still hpt h0 h1]
  have nc (s : (toy true).State) : ¬ single.Clashes () s := fun ⟨_, _, _, n, _⟩ => n rfl
  have ds (s : (toy true).State) : Distinct s.pub := fun _ _ _ => rfl
  have v (z : (toy true).Coins) (k) := cv pt cl (withKeys single (start z) () k) (fun h => h) w
  have e2 (z : (toy true).Coins) (k) : (withKeys single (start z) () k).key () = k ⟨(), rfl⟩ := by simp [withKeys, Cells.patch]
  have e3 (z : (toy true).Coins) : (start z).key () = z.2 () := rfl
  simp only [nc, ds, if_true, if_false, v, e2, e3, Bool.false_eq_true, Reset.psum_const]
  rw [coins (i := _) (g cl)]
  refine Eq.symm ((@funs_at (Fin 1024) _ _ (single.In ()) (_) ⟨(), rfl⟩ _).trans ?_)
  refine Eq.trans (tsum_congr fun u => congrArg _ ?_) (Reset.psum_const _ _)
  exact tsum_congr fun v => congrArg _ (congrArg _ (by simp))
/-- The last clause of CNBoth without the premise Few. -/
def NoFew : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (b : ℕ) (s : ℝ) (J : ℕ) (B B' : ℝ) P, 0 < s →
  C.Walks symbols E A s J B → C.Walks State.entry E A s J B → C.AtCalls State.entry E A B →
  (Passes s J fun y => C.Reads symbols E A q h (Real.tanh y) B' ∧ C.Reads State.entry E A q h (Real.tanh y) B') →
  C.Reads State.entry E A q h 1 B' →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := b * M.ν / Fintype.card K; let κ := n * (n - 1) / Fintype.card K
  let r := rate q d h μ (2 * (b + B') + κ); (8 * d * q + h) * μ < 1 →
  let x := reach s J d (B + κ) (q * r); let ε := B + κ + h * r + n * M.fails + M.twins
  |Box.chance State.point E A P - Box.chance (fun s => (C.whole s).entry) E A P| ≤ 2 * x + ε
theorem few_needed : ¬ NoFew := fun H => by
  have w0 (pt : Pt) (hpt : Regular pt) (cl w) (h0 : 0 ≤ w) (h1 : w ≤ 1) : ∑ γ, single.advantage pt .closed guess' γ cl w ≤ 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]; exact (czero pt hpt cl w h0 h1).le
  have z : Real.tanh (((0:ℕ):ℝ) * 1) = 0 := by simp
  have a : single.Walks symbols .closed guess' 1 0 0 := ⟨by simp, by beta_reduce; rw [z]; exact w0 _ regular_symbols _ _ le_rfl zero_le_one⟩
  have b : single.Walks State.entry .closed guess' 1 0 0 := ⟨by simp, by beta_reduce; rw [z]; exact w0 _ regular_entry _ _ le_rfl zero_le_one⟩
  have w := H _ _ _ _ (toy true) .closed guess' _ 0 0 1 fit still single 0 1 0 0 (Fintype.card Unit) id one_pos a b
    (w0 _ regular_entry _ _ zero_le_one le_rfl)
    ⟨fun _ _ => ⟨reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩, reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩ (reads_free _ _ _ _ _ _ _) (by simp)
  have t : (toy true).twins = 0 := by
    have : (fun z : (toy true).Coins => ¬ Distinct ((toy true).deal (fun b => ((toy true).gen (z.1 b)).1) z).pub) = fun _ => False := by
      funext z; exact propext ⟨fun h => h fun _ _ _ => rfl, False.elim⟩
    rw [twins, this]; simp [Textbook.pr]
  simp only [whole_single] at w
  rw [gpoint, show Box.chance (fun s => s.entry) .closed guess' id = 1 / 16 from gentry, shown.2.1, t] at w
  simp [reach, rate] at w
  norm_num at w
theorem forced_at (B : ℝ) (a : single.Walks symbols .closed (reader true) 1 0 B) (b : single.Walks State.entry .closed (reader true) 1 0 B)
    (c : single.AtCalls State.entry .closed (reader true) B) : 93 / 100 ≤ B := by
  obtain ⟨-, ⟨fit, f0, p1, p2, -⟩, -⟩ := Adaptive.Tables.witnesses
  have few : (toy true).Few 1 := fun _ _ _ _ => (Set.ncard_le_one (Set.toFinite _)).2 fun _ _ _ _ => rfl
  have w := (cellsNamed.2.2 _ _ _ _ (toy true) .closed (reader true) _ 0 0 1 fit.1 fit.2 single 1 1 0 B (Fintype.card Unit) id one_pos few a b c
    ⟨fun _ _ => ⟨reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩, reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩ (reads_free _ _ _ _ _ _ _)
    (by simp; norm_num)).2.2
  have t : (toy true).twins = 0 := by
    have : (fun z : (toy true).Coins => ¬ Distinct ((toy true).deal (fun b => ((toy true).gen (z.1 b)).1) z).pub) = fun _ => False := by
      funext z; exact propext ⟨fun h => h fun _ _ _ => rfl, False.elim⟩
    rw [twins, this]; simp [Textbook.pr]
  simp only [whole_single] at w
  rw [p1, show Box.chance (fun s => s.entry) .closed (reader true) id = 1 / 16 from p2, f0, t] at w
  simp [reach, rate] at w
  rw [abs_of_nonneg (by norm_num)] at w
  norm_num at w
  linarith

theorem met_at (P : Prop → Prop) : |Box.chance State.point .closed (exposer (K := Fin 1024)) P -
    Box.chance (fun s => ((joint (Fin 1024)).whole s).entry) .closed exposer P| ≤ 1 / 70 + (pair (Fin 1024)).twins := by
  obtain ⟨fit, pr, -⟩ : Joint (Fin 1024) := joint'
  have f0 : (pair (Fin 1024)).fails = 0 := (weakWitnesses.1 0).2.1
  have few : (pair (Fin 1024)).Few 2 := fun _ _ _ _ => by simp
  have w := (cellsNamed.2.2 _ _ _ _ (pair (Fin 1024)) .closed exposer _ 0 0 1 fit still (joint _) 2 1 0 0 (Fintype.card Unit) P one_pos few
    ((pr _ (by simp)).1 _ _ one_pos) ((pr _ (by simp)).1 _ _ one_pos) (pr _ (by simp)).2
    ⟨fun _ _ => ⟨reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩, reads_free _ _ _ _ _ _ _, reads_free _ _ _ _ _ _ _⟩ (reads_free _ _ _ _ _ _ _)
    (by simp; norm_num)).2.2
  rw [f0] at w
  refine w.trans ?_
  simp [reach, rate]
  norm_num

/-- On a cell of two the gap is small. The proof meets all premises of CNBoth at b = 2 and B = 0. -/
def Met : Prop := ∀ P, |Box.chance State.point .closed (exposer (K := Fin 1024)) P -
  Box.chance (fun s => ((joint (Fin 1024)).whole s).entry) .closed exposer P| ≤ 1 / 70 + (pair (Fin 1024)).twins
/-- A ciphertext that shows its key forces B near 1. -/
def ShownKey : Prop := ∀ B, single.Walks symbols .closed (reader true) 1 0 B → single.Walks State.entry .closed (reader true) 1 0 B →
  single.AtCalls State.entry .closed (reader true) B → 93 / 100 ≤ B
theorem witnesses : Met ∧ ShownKey ∧ ¬ NoFew := ⟨met_at, forced_at, few_needed⟩
end Adaptive.Tables.Witness.Named
