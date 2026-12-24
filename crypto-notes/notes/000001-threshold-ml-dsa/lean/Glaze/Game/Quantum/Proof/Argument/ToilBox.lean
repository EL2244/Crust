import Glaze.Game.Quantum.Proof.Argument.ToilTables
/-! # The argument over a box that draws the tries of honest work anew -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Toil
open Common hiding Vec box map_bind
open Common.Hop Function Classical Tables
open _root_.Quantum.Extract (Call)
open Finset hiding image
open scoped ENNReal
open Game.Argument (Able)
variable {Γ : Setting} {α β σ : Type}

/-- The points of a work that starts at `n`. -/
def points (N : ℕ) (t : Start Γ) (q : Quotients) (v : Values) (n : ℕ) : List (Try Γ) := List.ofFn fun i : Fin N => (t, q, v, n + i)
def Within (w x : Try Γ) : Prop := (w.1, w.2.1, w.2.2.1) = (x.1, x.2.1, x.2.2.1) ∧ w.2.2.2 ≤ x.2.2.2 ∧ x.2.2.2 < w.2.2.2 + 2 ^ 20
theorem length_points (N) (t : Start Γ) (q v n) : (points N t q v n).length = N := List.length_ofFn
theorem get_points (N) (t : Start Γ) (q v n i) : (points N t q v n).get i = (t, q, v, n + i) := List.get_ofFn ..
theorem nodup_points (N) (t : Start Γ) (q v n) : (points N t q v n).Nodup := List.nodup_ofFn.2 fun i j e => Fin.ext (by simpa using e)
theorem mem_points {N} {t : Start Γ} {q v n x} (h : x ∈ points N t q v n) : ∃ i < N, x = (t, q, v, n + i) :=
  let ⟨i, e⟩ := List.mem_ofFn.1 h; ⟨i, i.2, e.symm⟩
attribute [irreducible] points
theorem within_points {t : Start Γ} {q v n x} (h : x ∈ points (2 ^ 20) t q v n) : Within (t, q, v, n) x := by
  obtain ⟨i, l, rfl⟩ := mem_points h
  exact ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left l _⟩
theorem write_off {X Y : Type} {l : List X} {x : X} (h : x ∉ l) (W : X → Option Y) (y) : Redraw.write W l y x = W x := by
  induction l generalizing W with
  | nil => rfl
  | cons a l ih => rw [Redraw.write, ih (fun c => h (List.mem_cons_of_mem _ c)), update_of_ne fun c => h (by simp [c])]
theorem write_get {X Y : Type} {l : List X} (h : l.Nodup) (W : X → Option Y) (y i) : Redraw.write W l y (l.get i) = some (y i) := by
  induction l generalizing W with
  | nil => exact i.elim0
  | cons a l ih =>
    rw [Redraw.write]
    obtain ⟨u, h⟩ := List.nodup_cons.1 h
    cases i using Fin.cases with
    | zero => exact (write_off u ..).trans (update_self ..)
    | succ i => exact ih h ..

/-! ## The layer -/
abbrev Pick := More × Fin (2 ^ 63)
/-- The call of `set` draws the last values and the start, and names the points of the work. -/
def naming (y : Early Γ) : PMF (List (Try Γ) × Pick) := (Common.unif Pick).map fun d => (points (2 ^ 20) y.2.1 y.2.2.1 (y.2.2.2.2, d.1) d.2, d)
abbrev Asks (Γ : Setting) := Redraw.Call (Try Γ) Pick ⊕ Both Γ
abbrev Asks.Ans : Asks Γ → Type := Two (Redraw.Call.Reply Got) Both.Ans
abbrev Over (Γ : Setting) := Prog (Asks Γ) Asks.Ans
def down : (c : Call (Cell Γ) (Tag Γ) (Apart Γ)) → Over Γ (c.Reply Dig Apart.Ans)
  | .hash c => call (R := Asks.Ans) (.inr (.inr c))
  | .extract _ => pure none
  | .other (.inl (.finish t q v n)) => Subtype.val <$> call (R := Asks.Ans) (.inl (.ask (t, q, v, n)))
  | .other z => call (R := Asks.Ans) (.inr (.inl z))
def opened (g : Bench Γ) (m : Faked) (b : Name Γ) (s : Shown) : Over Γ (Option Opening × Bench Γ) :=
  (m.block b.2.2).elim (pure (none, g)) fun z => do
    let r ← (g.pen false (early m b s z.2)).via down
    let d ← call (R := Asks.Ans) (.inl (.set (naming r.1)))
    (r.2.pen false (rest m b s z r.1 (d.elim (0, 0) (·.2)))).via down
abbrev Values' (Γ : Setting) := B32 × Party Γ.ρ → ℕ → Leaf
def toiling (n : Noted Γ) : (x : Use Γ) → Bench Γ × Values' Γ → Over Γ (x.Ans × Bench Γ × Values' Γ)
  | .prove id i c r, s => (s.1.faked (id, i)).elim (pure (none, s)) fun m => if Able m.B (s.2 (id, i) c.n) c r then
      (fun y => (y.1, y.2, s.2)) <$> opened s.1 m (id, i, c.n / Γ.ρ.K) c.shown else pure (none, s)
  | x, s => (runFake true false n x s).via down
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
abbrev midHost := serving C cap (fun z (s : Bench Γ × Values' Γ) => (·, s) <$> (s.1.read z).via down) toiling
def mid := layer Both.law (({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)) : Noted Γ × Bench Γ × Values' Γ) (midHost C cap) fun a : Prop => decide a

/-! ## Its calls -/
def isAsk : Redraw.Call (Try Γ) Pick → Bool | .ask _ => true | .set _ => false
open Prog in
theorem calls_down {p : Deep Γ α} {n} (h : p.Calls deepTry n) : (p.via down).Calls (onBelow isAsk) n := by
  rw [← one_mul n]
  refine Calls.via (fun c => ?_) h
  rcases c with c | _ | z | z
  · exact Calls.call_zero rfl _
  · trivial
  · cases z <;> first | exact Calls.call_zero rfl _ | exact Calls.map (Calls.call_one _)
  · exact Calls.call_zero rfl _
open Prog in
theorem calls_toiling (n : Noted Γ) (x s) : (toiling n x s).Calls (onBelow isAsk) (2 ^ 21) := by
  cases x with
  | commit id i B e =>
    refine (calls_down (Calls.map (Calls.sample_bind fun _ => Calls.map ?_))).mono (Nat.zero_le _)
    rw [made_eq]; exact Calls.map (calls_reads _ (calls_making ..))
  | accept r B => trivial
  | prove id i c r =>
    rw [toiling]
    cases s.1.faked (id, i)
    · trivial
    refine Calls.ite (Calls.map ?_) trivial
    unfold opened
    cases Faked.block ..
    · trivial
    exact zero_bind (calls_down (calls_pen _ (calls_early _ _ _ _))) fun _ => zero_bind (Calls.call_zero rfl 0) fun _ =>
      (calls_down (calls_pen _ (calls_rest ..))).mono (by norm_num)
  | verify r c o => exact (calls_down (Calls.map (calls_reads _ (calls_check ..)))).mono (by norm_num)
theorem read_out (g : Bench Γ) {t q v n} (h : ∀ w ∈ g.toil t.1, ¬ Within w (t, q, v, n)) :
    g.read (.finish t q v n) = apart (.inl (.finish t q v n)) := by
  rw [Bench.read, Option.filter_eq_none_iff.2 fun w hw => by simpa [Within] using h w hw]; rfl
theorem read_in (g : Bench Γ) {t q v n w} (e : g.toil t.1 = some w) (h : Within w (t, q, v, n)) :
    g.read (.finish t q v n) = apart (.inr (t.1, n - w.2.2.2)) := by
  rw [Bench.read, e, Option.filter_some, if_pos (by simpa [Within] using h)]; rfl
theorem weigh_read (g : Bench Γ) (z : Ora₃ Γ) (k : ℕ) : Weigh isAsk k ((g.read z).via down) (max k 1) := by
  by_cases h : isTry z
  · cases z <;> try cases h
    rw [Bench.read]; cases Option.filter _ _
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    · exact ⟨le_max_right .., fun _ => trivial⟩
  · rcases once_read g h with ⟨r, e⟩ | ⟨c, m, u, e⟩ <;> rw [e]
    · trivial
    · rcases c with c | _ | z | _
      · exact ⟨le_max_right .., fun _ => trivial⟩
      · exact u.elim
      · cases z <;> first | exact ⟨le_max_right .., fun _ => trivial⟩ | exact (u rfl).elim
      · exact u.elim
theorem mid_bounds {m : ℕ} {v : Gains} {D : Plays Γ} (b : v.Bounds Sum.isLeft fun _ : Unit => D) (u : Law.Calls (!·.isLeft) D m) :
    (v.under (max · 1) (2 ^ 21 * m)).Bounds isAsk ((mid C cap).run fun _ => D) := by
  refine (passes _ _ _ _ _ _ _ _ (mid C cap) Sum.isLeft isAsk (max · 1) ?_).1 ⟨({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0))⟩ _ v _ (fun _ => ?_) b
  · rintro (z | x) s hx
    · exact ⟨_, Functor.map_map .., weigh_read s.2.1 z⟩
    · cases hx
  · refine mine_of_left (L := mid C cap) (fun _ => True) (fun _ k => 2 ^ 21 * k) ?_ (fun _ _ _ => trivial) u trivial
    rintro (z | x) s k hx -
    · exact (hx rfl).elim
    · refine Law.spends_of_calls (?_ : Law.Calls _ _ (2 ^ 21)) (by omega) fun _ _ l => And.intro trivial (by omega)
      show Law.Calls _ (if _ then _ else _) _
      exact calls_ite (calls_toiling ..).map.law trivial

/-! ## Its steps at a fixed table -/
variable (m : ℕ) (new : Bool) (G : (z : All Γ) → z.Ans)
abbrev Held (Γ : Setting) := ℕ × (Try Γ → Option Got)
abbrev lower' := Tables.below G (Rule.redrawHost (X := Try Γ) (S := Pick) (Y := Got) m (1 / 2 ^ 7000) new)
abbrev table (W : Try Γ → Option Got) := Tables.answers (seen G W)
theorem law_down (p : Deep Γ α) (t : Held Γ) : lawWith (lower' m new G) (p.via down) t = (fixed (table G t.2) p).map (·, t) := by
  have one (c) : lawWith (lower' m new G) (down c) t = .pure (table G t.2 c, t) := by
    rcases c with c | _ | z | z
    · exact PMF.pure_bind ..
    · rfl
    · cases z
      case finish a q v n =>
        simp only [down, lawWith_map, lawWith_call, Tables.below, Rule.redrawHost, Tables.answers, seen, Hop.fixed_map]
        cases t.2 (a, q, v, n) <;> simp [fixed, call, pure, PMF.pure_map]
      all_goals exact PMF.pure_bind ..
    · exact PMF.pure_bind ..
  induction p using Prog.induction_do with
  | hp a => exact (PMF.pure_map (·, t) a).symm
  | hs β l k ih => simp only [Common.via_bind, via_sample, lawWith_sample_seq, ih, Hop.fixed_bind, KeyOnly.fixed_sample, PMF.map_bind]
  | hc c k ih => simp only [Common.via_bind, Common.via_call, lawWith_seq, one, PMF.pure_bind, ih, Hop.fixed_bind, KeyOnly.fixed_call]
theorem card_fun {F : Type} [Fintype F] (h : 2 ^ 11 ≤ Fintype.card F) : 2 ^ 7000 ≤ (Fintype.card (Fin 6 → Fin 4 → Fin 27 → F) : ℝ≥0∞) := by
  have : 2 ^ 7000 ≤ Fintype.card (Fin 6 → Fin 4 → Fin 27 → F) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left h _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by norm_num)
  exact_mod_cast this
theorem card_more : 2 ^ 7000 ≤ (Fintype.card More : ℝ≥0∞) := card_fun (by rw [ZMod.card]; norm_num [prime])
theorem room (y : Early Γ) {c : ℕ} (l : c < m) : Rule.Room m (1 / 2 ^ 7000) c (naming y) := ⟨l, fun x => by
  rw [← mean_ind_true, naming, mean_map, mean_map, mean_unif_prod]
  refine (mean_mono _ fun a _ => mean_le _ fun n _ => ind_mono (p' := a = x.2.2.1.2) fun h => ?_).trans ?_
  · exact congrArg (·.2.2.2) (within_points h).1
  · rw [mean_ind_eq, unif_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div]
    exact ENNReal.inv_le_inv.2 card_more⟩
theorem mean_opened (g : Bench Γ) (f : Faked) (b : Name Γ) (s : Shown) (t : Held Γ) (l : t.1 < m) (φ) :
    mean (lawWith (lower' m new G) (opened g f b s) t) φ = (f.block b.2.2).elim (φ ((none, g), t)) fun z =>
      mean (fixed (table G t.2) (g.pen false (early f b s z.2))) fun r => mean (Common.unif Pick) fun d =>
        mean (Common.unif (Fin (points (2 ^ 20) r.1.2.1 r.1.2.2.1 (r.1.2.2.2.2, d.1) d.2).length → Got)) fun y =>
          let W := if new then Redraw.write t.2 _ y else t.2
          mean (fixed (table G W) (r.2.pen false (rest f b s z r.1 d))) fun o => φ (o, t.1 + 1, W) := by
  unfold opened
  cases f.block b.2.2
  · exact mean_pure ..
  simp only [Option.elim_some, mean_lawWith_seq, law_down, mean_map, lawWith_call, Tables.below, Rule.redrawHost, if_pos (room m _ l), fixed,
    mean_bind, mean_pure]
  simp only [naming, mean_map]
/-- A use, under any host below. -/
theorem mean_use {Q τ : Type} {R : Q → Type} (H : (y : Q) → τ → PMF (R y × τ)) (read) (run : Noted Γ → (x : Use Γ) → σ → Prog Q R (x.Ans × σ))
    (x : Use Γ) (s : Noted Γ × σ) (t : τ) (F) : mean (Common.under H (serving C cap read run) (.inr x) (s, t)) F = if s.1.Allows C cap x then
      mean (lawWith H (run s.1 x s.2) t) fun r => F (r.1.1, (s.1.after x, r.1.2), r.2) else F (x.refuse, s, t) := by
  simp only [Common.under, serving, mean_map]
  split_ifs
  · rw [mean_lawWith_map]
  · exact mean_pure ..
theorem has_mid (D : Plays Γ) : Has All.law ((Redraw.game Got new m (1 / 2 ^ 7000)).chance ((mid C cap).run fun _ => D)) fun G =>
    val (Common.under (lower' m new G) (midHost C cap)) (fun a _ => indB (decide a)) D
      (({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)), 0, fun _ => none) := by
  have e : Redraw.game (X := Try Γ) (S := Pick) Got new m (1 / 2 ^ 7000) =
      box (fun _ => Common.unif Got) (0, fun _ => none) (Rule.redrawHost m (1 / 2 ^ 7000) new) fun _ => True := by
    refine congrArg (fun h => box _ _ h _) ?_
    funext x s; rcases x with x | p
    · rfl
    · exact if_congr Iff.rfl rfl rfl
  rw [e]
  exact has_layer ..

end Glaze.Game.Quantum.Argument.Toil
