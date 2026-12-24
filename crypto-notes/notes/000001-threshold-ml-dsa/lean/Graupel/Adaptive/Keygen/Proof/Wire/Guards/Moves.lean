import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Frame
import Graupel.Adaptive.Keygen.Proof.Step
/-! # From the game over three parts to the game over the tables: code on the oracles, moves of signing, streams and G -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest handed)
open Graupel.Keygen.Links (Tools Seat Lines Coins Peer Hosting Exact)
open Graupel.Release (Entry)
open Graupel.Adaptive.Keygen.One (Grows takes_mono)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}

/-! ## Code on the oracles -/
theorem Quiet.bot {x x' : Lower Λ} {y y' : Tables Λ} (q : Quiet (fun _ => False) x x' y y') : x' = (x'.1, x.2) ∧ y' = (y'.1, y.2) := by
  obtain ⟨⟨⟨-, -⟩, c, u, v⟩, l, r⟩ := q
  have cells (z) := (c z).resolve_right fun d => d.1
  refine ⟨Prod.ext rfl (Prod.ext (Prod.ext l v) (Prod.ext (funext fun z => (cells z).1) u)), Prod.ext rfl (funext fun z => ?_)⟩
  rcases z with z | z
  exacts [r z, (cells z).2]
/-- Code that calls the oracles alone runs alike in both games and changes no table but that of the oracles. -/
theorem code_quiet {α : Type} (p : Keygen.Code α) {x : Lower Λ} {y : Tables Λ} (o : y.1 = x.1) :
    Exact (fun r r' => r.1 = r'.1 ∧ Quiet (fun _ => False) x r.2 y r'.2)
      (lawWith (pieces T N h e P a b) (onPieces p) x) (lawWith tables (onOver Λ p) y) := by
  induction p generalizing x y with
  | ret u => exact .pure ⟨rfl, .refl o⟩
  | draw l k ih => exact .same fun u _ => ih u o
  | ask z k ih =>
    refine (ask_same (S := fun _ => False) z o).bind fun r _ r' _ u => ?_
    rw [u.1]
    exact (ih r'.1 u.2.1.gains.answers.1).imp fun _ _ _ _ v => ⟨v.1, u.2.1.trans v.2⟩

/-! ## The relation when the answers grow -/
theorem Core.grow {k : Desk Λ} {B g n} {x : Lower Λ} {y : Tables Λ} (c : Core T N h F e P a b k B g n x y) {o : Answers}
    (gr : Grows x.1 o) : Core T N h F e P a b k B g n (o, x.2) (o, y.2) :=
  ⟨rfl, c.hashes, c.size, c.order.gain gr, c.tags, c.prints, c.cells⟩
/-- The relation reads the states of signing through the secrets alone. -/
theorem Cells.regard {k : Desk Λ} {B pend} {g g' : Config (scheme F T N)} {t U t'} (c : Cells T N h F e P a b k B pend g t U t')
    (s : ∀ i, secretsOf T N F g' i = secretsOf T N F g i) : Cells T N h F e P a b k B pend g' t U t' :=
  { c with coins := fun i m => by simpa only [s] using c.coins i m, secrets := fun i m r => by simpa only [s] using c.secrets i m r }

/-! ## Unfolding the two hosts -/
theorem left_eq (whole : Bool) (z : Call Λ T N F ⊕ Names) (s : Laid Λ T N F) (x : Lower Λ) : left T N h loads F e P a b whole z (s, x) =
    (lawWith (pieces T N h e P a b) (laid Λ T N h loads F whole z s) x).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem right_eq (whole : Bool) (z : Call Λ T N F ⊕ Names) (s : Mid Λ T N F) (y : Tables Λ) : right T N h loads F e P whole z (s, y) =
    (lawWith tables (middle Λ T N h loads F whole e P z s) y).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- The parts of Tie, unfolded. -/
theorem tie_iff {n : ℕ} {B : Option (Finset Party)} {named : Bool} {s : Party → Seat Λ} {w : Store Λ} {g : Config (scheme F T N)}
    {l : List Entry} {x : Lower Λ} {k : Desk Λ} {g' l'} {y : Tables Λ} :
    Tie T N h F e P a b n ((B, named, s, w, g, l), x) ((k, g', l'), y) ↔ named = k.named ∧ s = k.seats ∧ w = k.vault.store ∧ g = g' ∧
      l = l' ∧ k.fallen = fallen T N F g' ∧ Core T N h F e P a b k B g' n x y := by
  simp only [Tie, Prod.mk.injEq, and_assoc]

/-! ## Moves of signing, streams and G -/
theorem signing_secrets (x : Move (scheme F T N)) (u : Config (scheme F T N) × List Entry) (nc : ∀ i, x ≠ .corrupt i) :
    Leaves (fun r => fallen T N F r.2.1 = fallen T N F u.1 ∧ ∀ i, secretsOf T N F r.2.1 i = secretsOf T N F u.1 i)
      (signing T N F x u) := by
  obtain ⟨g, l⟩ := u
  rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rw [One.signing_oracle]; exact fun _ => ⟨rfl, fun _ => rfl⟩
  · rw [Plays.signing_step]
    refine Common.Hop.leaves_bind (One.leaves_onQuery (Plays.step_secrets i r x g.log (g.state i) ())) fun o s => ⟨Plays.fallen_put .., fun j => ?_⟩
    by_cases m : j = i
    · subst m; rcases o with _ | y
      · rfl
      · exact (congrArg (fun p : State E × List (State E) => p.1.secrets) (Keygen.Whole.Bridge.put_self ..)).trans (s _ rfl)
    · exact congrArg (fun p : State E × List (State E) => p.1.secrets) (Keygen.Whole.Bridge.put_other _ _ _ _ _ m)
  · exact (nc i rfl).elim
  · exact x.elim
theorem error_zero (n : ℕ) : ((0 : ℕ) : ℝ≥0∞) * ((n + 0 : ℕ) / 2 ^ 512) + ((0 : ℕ) : ℝ≥0∞) / 2 ^ 256 = 0 := by simp
theorem open_ne {s : Party → Seat Λ} {x : Move (scheme F T N)} (op : Open Λ T N F s x) : ∀ i, x ≠ .corrupt i := by
  rintro i rfl; exact op
/-- A program on the oracles with an effect on the state of signing that keeps the relation. -/
theorem code_tie {α : Type} (p : Keygen.Code (α × Config (scheme F T N) × List Entry)) {n B named s w g l X k Y}
    (tie : Tie T N h F e P a b n ((B, named, s, w, g, l), X) ((k, g, l), Y))
    (keep : Leaves (fun r => fallen T N F r.2.1 = fallen T N F g ∧ ∀ i, secretsOf T N F r.2.1 i = secretsOf T N F g i) p) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie T N h F e P a b (n + 0) r.2 r'.2) 1 0
      ((lawWith (pieces T N h e P a b) ((fun r => (r.1, B, named, s, w, r.2)) <$> onPieces p) X).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith tables ((fun r => (r.1, k, r.2)) <$> onOver Λ p) Y).map fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨e₁, e₂, e₃, -, -, fl, c⟩ := tie_iff.1 tie
  rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((code_quiet p c.answers).imp fun r m r' _ u => ?_)
  obtain ⟨e₁', q⟩ := u
  obtain ⟨ex, ey⟩ := q.bot
  have lv := lawWith_leaves (Plays.leaves_via _ keep) X r m
  refine ⟨congrArg Prod.fst e₁', tie_iff.2 ⟨e₁, e₂, e₃, congrArg (·.2.1) e₁', congrArg (·.2.2) e₁', ?_, ?_⟩⟩
  · rw [fl, ← congrArg (·.2.1) e₁', lv.1]
  · rw [ex, ey, ← congrArg (·.2.1) e₁', q.gains.answers.1]
    have := c.grow (o := r.2.1) q.gains.answers.2
    exact { this with cells := this.cells.regard lv.2, answers := rfl }
theorem keeps_move (whole : Bool) (x : Move (scheme F T N)) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.move x)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq]
  show Coupled _ 1 0 ((lawWith _ (ite _ _ _) X).map _) ((lawWith _ (ite _ _ _) Y).map _)
  split_ifs with op
  · exact code_tie (signing T N F x (g, l)) tie (signing_secrets x (g, l) (open_ne op))
  · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
theorem keeps_stream (whole : Bool) (z : Stream) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.stream z)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq]
  exact code_tie ((·, g, l) <$> (call (Sum.inr z) : Keygen.Code _)) tie fun _ => ⟨rfl, fun _ => rfl⟩

/-! ## G -/
theorem Cells.congr {k : Desk Λ} {B pend g t U} {t₁ t₂ : Notes Λ} (c : Cells T N h F e P a b k B pend g t U t₁)
    (s : ∀ z, t₂ (.inr z) = t₁ (.inr z)) : Cells T N h F e P a b k B pend g t U t₂ :=
  { c with same := fun z n => (c.same z n).trans (s z).symm, blind := fun z m n => (s z).trans (c.blind z m n)
           keys := fun B' m z ky => by simpa only [s] using c.keys B' m z ky }
theorem Gains.bot {x x' : Lower Λ} {y y' : Tables Λ} (g : Gains (fun _ => False) x x' y y') :
    x'.2.2.1 = x.2.2.1 ∧ ∀ z, y'.2 (.inr z) = y.2 (.inr z) :=
  ⟨funext fun z => ((g.cells z).resolve_right fun c => c.1).1, fun z => ((g.cells z).resolve_right fun c => c.1).2⟩
theorem laid_hash (whole : Bool) (x : Spot) (s : Laid Λ T N F) : laid Λ T N h loads F whole (.inl (.hash x)) s =
    (·, s) <$> call (Sum.inr (Sum.inl (Keygen.Links.Vows.Call.G x))) := rfl
theorem middle_hash (whole : Bool) (x : Spot) (s : Mid Λ T N F) : middle Λ T N h loads F whole e P (.inl (.hash x)) s =
    (·, s) <$> call (Sum.inr (Note.read (Λ := Λ) (.inl x))) := rfl
theorem keeps_hash (whole : Bool) (x : Spot) : Keeps (Λ := Λ) T N h loads F e P a b whole 1 0 (.inl (.hash x)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨e₁, e₂, e₃, rfl, rfl, fl, c⟩ := tie_iff.1 tie
  rw [left_eq, right_eq, laid_hash, middle_hash, lawWith_map, lawWith_map, lawWith_call, lawWith_call, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((hash_same (S := fun _ => False) x c.answers c.hashes c.prints c.size).mono (fun r r' u => ?_) (by simp) (by simp))
  obtain ⟨q, gn, hs, grow, -, size, pr⟩ := u
  obtain ⟨ex, ey⟩ := gn.bot
  refine ⟨q, tie_iff.2 ⟨e₁, e₂, e₃, rfl, rfl, fl, gn.answers.1, hs, size, c.order.gain gn.answers.2, ex ▸ c.tags, pr, ?_⟩⟩
  rw [ex, gn.used]
  exact c.cells.congr ey

/-! ## The shares of the engine -/
/-- The state after the parties of S, which wait, take the rows H, where the mark of the naming becomes m. -/
def entered (k : Desk Λ) (m : Bool) (S : Party → Prop) (H : Party → Keygen.Whole.Held) : Desk Λ :=
  { k with named := m, seats := fun j => if S j then { k.seats j with held := H j, round := 22 } else k.seats j }
section
variable {k : Desk Λ} {mk : Bool} {S : Party → Prop} {H : Party → Keygen.Whole.Held}
theorem entered_field {β : Type} (f : Seat Λ → β) (c : ∀ s : Seat Λ, ∀ x, f { s with held := x, round := 22 } = f s) (j) :
    f ((entered k mk S H).seats j) = f (k.seats j) := by
  simp only [entered]; split_ifs; exacts [c _ _, rfl]
theorem entered_round (j) : ((entered k mk S H).seats j).round = if S j then 22 else (k.seats j).round := by
  simp only [entered]; split_ifs <;> rfl
theorem Desk.unsaid' {B o} (r : Orderly N h k B o) {j} (w : (k.seats j).round = 21) (ι) : k.said j ι = none := by
  rcases m : k.said j ι with _ | ⟨d, v⟩
  · rfl
  · have := (r.sent j ι d v m).range; omega
/-- The relation after parties that wait take their rows. -/
theorem Core.enter {B g n x y} (c : Core T N h F e P a b k B g n x y) (w : ∀ j, S j → (k.seats j).round = 21) :
    Core T N h F e P a b (Guard.entered k mk S H) B g n x y := by
  have none {j} (s : S j) (ι) : k.said j ι = none := Desk.unsaid' c.order (w j s) ι
  have off {j} (s : ¬ S j) : (Guard.entered k mk S H).seats j = k.seats j := by simp only [Guard.entered, if_neg s]
  have hist (j) := entered_field (k := k) (mk := mk) (S := S) (H := H) (·.hist) (fun _ _ => rfl) j
  have dealt (j) := entered_field (k := k) (mk := mk) (S := S) (H := H) (·.dealt) (fun _ _ => rfl) j
  have vows (j) := entered_field (k := k) (mk := mk) (S := S) (H := H) (·.vows) (fun _ _ => rfl) j
  have vow (j) := entered_field (k := k) (mk := mk) (S := S) (H := H) (·.vow) (fun _ _ => rfl) j
  have opening (j) := entered_field (k := k) (mk := mk) (S := S) (H := H) (·.opening) (fun _ _ => rfl) j
  have upto {m j} (u : Upto (Guard.entered k mk S H) m j) : Upto k m j := by
    have := entered_round (k := k) (mk := mk) (S := S) (H := H) j
    unfold Upto at u ⊢; rw [this] at u; split_ifs at u with s
    · rw [w j s]; omega
    · exact u
  have r32 (j) : ((Guard.entered k mk S H).seats j).round = 32 ↔ (k.seats j).round = 32 := by
    rw [entered_round]; split_ifs with s
    · rw [w j s]; omega
    · rfl
  have names_eq : Guard.names (Guard.entered k mk S H) = Guard.names k := rfl
  have keyed : Keyed N (Guard.entered k mk S H) B = Keyed N k B := by funext z; simp only [Keyed, hist]; rfl
  have apart : Apart N h (Guard.entered k mk S H) B = Apart N h k B := by funext z; unfold Apart; rw [keyed]; rfl
  have cell : dealCell T N h (Guard.entered k mk S H) = dealCell T N h k := by funext j; simp only [dealCell, dealt h, names_eq]
  have o := c.order
  refine ⟨c.answers, c.hashes, c.size, ⟨o.safe, fun j => (entered_field (·.me) (fun _ _ => rfl) j).trans (o.me j), fun j => ?_,
    fun j u => ?_, o.out, fun j ι d v m => ?_, fun j u => ?_, o.dealt, o.base, o.within, o.early, fun q j => ?_, o.pact⟩,
    fun m' i j u d hi hj z => ?_, ⟨c.prints.apart, fun q => ?_, fun u => c.prints.unvowed (upto u), fun q => ?_, fun B' q => ?_⟩, ?_⟩
  · rw [entered_round]; split_ifs; exacts [.inr ⟨by norm_num, by norm_num⟩, o.range j]
  · rw [entered_field (·.view) (fun _ _ => rfl)]; exact o.blank j (upto u)
  · have s : ¬ S j := fun s => nomatch (none s ι).symm.trans m
    have u := o.sent j ι d v m
    exact ⟨by rw [off s]; exact u.range, by rw [hist]; exact u.name, u.view, u.back, fun l => by rw [dealt]; exact u.dealt l,
      fun l => by rw [vows]; exact u.vows l⟩
  · rw [entered_round] at u
    split_ifs at u with s
    · omega
    · rw [off s]; exact o.now j u
  · rw [entered_round]; split_ifs; exacts [by norm_num, o.idle q j]
  · rcases c.tags m' i j u d hi hj z with ⟨q, made⟩ | past
    · refine .inl ⟨q, ?_⟩
      cases u <;> simp only [Made, vow, opening] at made ⊢ <;> exact made
    · by_cases s : S i
      · rw [w i s] at past; omega
      · exact .inr (by rw [off s]; exact past)
  · rw [vows, hist]; exact c.prints.bound q
  · rw [entered_round] at q
    split_ifs at q with s
    · omega
    · rw [off s]; exact c.prints.vowed q
  · obtain ⟨d, v, r, a₁, a₂, a₃, a₄, a₅⟩ := c.prints.stored B' q
    exact ⟨d, v, r, a₁, a₂, a₃, a₄.trans (opening h).symm, fun j l => by rw [vows]; exact a₅ j l⟩
  · have cc := c.cells
    refine ⟨apart ▸ cc.same, apart ▸ cc.blind, fun u => cc.masks (upto u), fun u => cc.errors (upto u), fun i m => ?_, fun j m => ?_,
      keyed ▸ cc.keys, keyed ▸ cc.blank, cc.fresh, fun i m u => cc.secrets i m ((r32 i).1 u)⟩
    · refine ⟨fun u => (cc.coins i m).1 (mt (r32 i).2 u), fun d z => (cc.coins i m).2 d z |>.trans (if_congr ?_ rfl rfl)⟩
      rw [r32, hist]
    · refine ⟨(cc.deals j m).1, fun z u => (cc.deals j m).2 z u |>.trans ?_⟩
      rw [cell]; rfl
end
theorem entered_all {k : Desk Λ} {H : Party → Keygen.Whole.Held} :
    entered k true (fun _ => True) H = { k with named := true, seats := fun i => { k.seats i with held := H i, round := 22 } } := by
  simp only [Guard.entered, if_true]
theorem entered_one {k : Desk Λ} {x : Keygen.Whole.Held} :
    entered k true (· = h) (fun _ => x) = { k with named := true, seats := update k.seats h { k.seats h with held := x, round := 22 } } := by
  simp only [Guard.entered]; congr 1; funext j; rw [update_apply]; split_ifs <;> subst_vars <;> rfl
theorem keeps_name (whole : Bool) (σ : Names) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inr σ) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie waits
  obtain ⟨rfl, rfl, rfl, rfl, rfl, fl, c⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq, laid.eq_1, middle.eq_1]
  split_ifs with nm wh
  · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
  · simp only [Bool.not_eq_true] at nm
    rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind, PMF.map_bind]
    refine Exact.same fun d _ => ?_
    rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind, PMF.map_bind]
    refine Exact.same fun u _ => ?_
    rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨rfl, tie_iff.2 ⟨rfl, by rw [fl], rfl, rfl, rfl, fl, ?_⟩⟩
    exact entered_all ▸ c.enter fun j _ => waits nm j (.inl wh)
  · simp only [Bool.not_eq_true] at nm
    rw [lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind, PMF.map_bind]
    refine Exact.same fun d _ => ?_
    rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨rfl, tie_iff.2 ⟨rfl, rfl, rfl, rfl, rfl, fl, ?_⟩⟩
    exact entered_one ▸ c.enter fun j q => waits nm j (.inr q)

/-! ## A seat -/
theorem keeps_seat (whole : Bool) (j : Party) (x : Keygen.Whole.Held) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.seat j x)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨rfl, rfl, rfl, rfl, rfl, fl, c⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq, laid.eq_9, middle.eq_8, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
  refine Coupled.pure ⟨rfl, tie_iff.2 ⟨rfl, by rw [fl], rfl, rfl, rfl, fl, ?_⟩⟩
  show Core T N h F e P a b { k with seats := seated N h whole k.fallen k.seats j x } B g n X Y
  unfold seated
  split_ifs with q
  · have e : entered k k.named (· = j) (fun _ => x) = { k with seats := update k.seats j { k.seats j with held := x, round := 22 } } := by
      simp only [Guard.entered]; congr 1; funext i; rw [update_apply]; split_ifs <;> subst_vars <;> rfl
    exact e ▸ c.enter fun i r => r ▸ q.2.2.2
  · exact c
end Graupel.Adaptive.Keygen.Wire.Guard
