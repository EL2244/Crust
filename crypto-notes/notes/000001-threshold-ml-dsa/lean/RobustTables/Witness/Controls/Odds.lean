import RobustTables.Witness.Controls.Audit
import RobustTables.Witness.Rows.Wins
import Common.Tools.OracleTable
import Common.Hops.Proof.ExpandA.Exact

/-! # Controls: the forgery game under dropped rules, and lower bounds on a win beside random oracles -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Valid)
open MoulinCores.Witness (Extends fixed_of_lazy)
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each)
open Common.ExpandA.Swap (lazy_aside)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}

/-- `Firm.game`, with the moves under the rules `r`. Key, oracles and the win are those of the game. -/
def gameBy (r : Rules X) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (A : KeyShown → X.Player (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (y, s) ← closed ν (runBy r C C' Q key (A w) ({}, {}, {}))
  forged key s.2.1.desk.book y
/-- **With all rules kept, this is the game.** -/
theorem gameBy_all (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (A : KeyShown → X.Player (Bytes × Sig)) :
    gameBy {} C C' Q ν A = Firm.game C C' Q ν A := by simp only [gameBy, Firm.game, runBy_all]

/-! ## Tools -/
section Tools
variable {Z Z' σ : Type} {Y : Z → Type} {Y' : Z' → Type} {T : Z → Prop} {T' : Z' → Prop}
theorem only_serve {c : Prog Z Y α} {h : (x : Z) → σ → Prog Z' Y' (Y x × σ)} (hc : Only T c) (hh : ∀ x, T x → ∀ s, Only T' (h x s)) (s : σ) :
    Only T' (c.serve h s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hc b hb) s
  | ask x k ih => exact only_bind (hh x hc.1 s) fun r => ih r.1 (hc.2 _) r.2
theorem only_via {c : Prog Z Y α} {h : (x : Z) → Prog Z' Y' (Y x)} (hc : Only T c) (hh : ∀ x, T x → Only T' (h x)) : Only T' (c.via h) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hc b hb)
  | ask x k ih => exact only_bind (hh x hc.1) fun r => ih r (hc.2 _)
theorem only_lift {S : Z ⊕ Z' → Prop} {c : Prog Z Y α} (hc : Only (fun z => S (.inl z)) c) : Only S (lift (V := Y') c) :=
  only_via hc fun _ h => only_call h
theorem only_sample (l : PMF α) : Only T (sample l : Prog Z Y α) := fun _ _ => trivial
theorem only_ite {c : Prop} [Decidable c] {a b : Prog Z Y α} (ha : Only T a) (hb : Only T b) : Only T (if c then a else b) := by split_ifs <;> assumption
variable (ν : (z : Z) → PMF (Y z))
theorem lazy_seq (c : Prog Z Y α) (f : α → Prog Z Y Prop) (U : Tab Y) :
    lazy ν (c >>= f) U True = mean (lawWith (ro ν) c U) fun y => lazy ν (f y.1) y.2 True := by
  simp only [lazy_eq_lawWith, ← mean_ind_true, mean_map]; exact mean_lawWith_seq ..
theorem ro_keeps {c : Prog Z Y α} (hc : Only T c) (U : Tab Y) : ∀ y ∈ (lawWith (ro ν) c U).support, ∀ z, ¬ T z → y.2 z = U z := by
  induction c generalizing U with
  | ret a => intro y hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact fun _ _ => rfl
  | draw l k ih => intro y hy; obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih b (hc b hb) U y hy
  | ask x k ih =>
    intro y hy z hz
    obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [ih b.1 (hc.2 _) b.2 y hy z hz, (mem_ro ν hb).1, update_of_ne fun e => hz (by subst e; exact hc.1)]
theorem ro_fixed {c : Prog Z Y α} {U : Tab Y} {y} (hy : y ∈ (lawWith (ro ν) c U).support) : ∃ g, y.1 ∈ (fixed g c).support :=
  (fixed_of_lazy ν (T := U) (by rw [lazy_eq_lawWith]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩)).imp fun _ h => h.2
theorem lazy_sure {c : Prog Z Y Prop} {U : Tab Y} (h : ∀ g, Extends g U → ∀ a ∈ (fixed g c).support, a) : lazy ν c U True = 1 := by
  rw [PMF.apply_eq_one_iff]
  exact Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => let ⟨g, e, ha⟩ := fixed_of_lazy ν ha; eq_true (h g e a ha)⟩
end Tools

/-! ## The chance of a win from a state on -/
abbrev Point (X : Firm p) := ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead
abbrev Point.Val : Point X → Type := Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val
/-- An input of `H` among the inputs of all oracles. -/
abbrev spot (z : Bytes) : Point X := .inl (.inl (.inl z))
def Fix.of (g : (z : Point X) → z.Val) : Fix X := ⟨fun z => g (spot z), fun z => g (.inl (.inl (.inr z))), fun z => g (.inl (.inr z)), fun z => g (.inr z)⟩
theorem Fix.of_all (g : (z : Point X) → z.Val) : (Fix.of g).all = g := by funext z; rcases z with ((z | z) | z) | z <;> rfl
def hashes (z : Bytes) : X.Player Out := call (R := Two (fun _ => Out) Firm.Move.Reply) (.inl z)
variable (r : Rules X) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
def allLaws : (z : Point X) → PMF z.Val := Common.laws (Common.laws (Common.laws (fun _ => unif Out) Table.law) After.law) (Ahead.law ν)
/-- The chance that `A` wins from the state `s` and the tables `U` on. -/
def odds (A : X.Player (Bytes × Sig)) (s : X.State) (U : Tab (Point.Val (X := X))) : ℝ≥0∞ :=
  lazy (allLaws ν) (runBy r C C' Q key A s >>= fun y => lift (lift (lift (forged key y.2.2.1.desk.book y.1)))) U True
theorem pr_gameBy (A : X.Player (Bytes × Sig)) :
    Pr (gameBy r C C' Q ν fun _ => A) = (mean (ideal Stock.key) fun key => odds r C C' Q ν key A ({}, {}, {}) fun _ => none).toReal := by
  have same : (gameBy r C C' Q ν fun _ => A).Same (sample (ideal Stock.key) >>= fun key =>
      closed ν (runBy r C C' Q key A ({}, {}, {})) >>= fun y => forged key y.2.2.1.desk.book y.1) := Prog.Same.right _ fun key => Prog.Same.sample_const _ _
  rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample]
  refine congrArg _ (mean_congr _ fun key _ => ?_)
  rw [Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), law_eq_lazy, closed, ← Plays.aside_lift, ← Plays.aside_lift, ← Plays.aside_lift, lazy_aside, lazy_aside,
    lazy_aside]
  rfl
variable {r C C' Q ν key} {s : X.State} {U : Tab (Point.Val (X := X))} {x : ℝ≥0∞}
theorem odds_seq (A : X.Player α) (f : α → X.Player (Bytes × Sig)) : odds r C C' Q ν key (A >>= f) s U =
    mean (lawWith (ro (allLaws ν)) (runBy r C C' Q key A s) U) fun y => odds r C C' Q ν key (f y.1.1) y.1.2 y.2 := by
  simp only [odds, runBy]; rw [serve_seq, LawfulMonad.bind_assoc, lazy_seq]
/-- One call of the hash. -/
theorem odds_hash (z : Bytes) (f : Out → X.Player (Bytes × Sig)) : odds r C C' Q ν key (hashes z >>= f) s U =
    mean (ro (allLaws ν) (spot z) U) fun y => odds r C C' Q ν key (f y.1) s y.2 := by
  rw [odds_seq]
  exact (mean_bind _ _ _).trans (mean_congr _ fun y _ => mean_pure _ _)
/-- The end, if each function that agrees with the tables gives a win. -/
theorem odds_sure {A : X.Player (Bytes × Sig)} (h : ∀ G : Fix X, Extends G.all U →
    Ends r C C' Q G key (fun y s => Valid G.H key.pub.pk y.1 y.2 ∧ s.2.1.desk.book.key ≠ none ∧ y.1 ∉ s.2.1.desk.book.signed) A s) :
    odds r C C' Q ν key A s U = 1 := lazy_sure _ fun g e a ha => by
  rw [← Fix.of_all g] at e ha
  rw [fixed_bind, PMF.mem_support_bind_iff] at ha
  obtain ⟨y, hy, ha⟩ := ha
  have w := h _ e y hy
  rw [all_lift, rear_lift, RobustTables.lift, fixed_via _ _ (Fix.of g).H fun _ => rfl] at ha
  exact (Plays.forged_iff _ a ha).2 w.1 w.2.1 w.2.2

/-! ## Moves that call no hash -/
/-- All moves but calls of the hash, later requests, showings, (Z1) and (Z2). -/
def Calm : Bytes ⊕ X.Move → Prop
  | .inl _ | .inr (.late (.call (.step ..) _)) => False
  | .inr (.late (.call ..)) | .inr (.name ..) | .inr (.lock ..) | .inr (.ready ..) | .inr (.pass ..) | .inr (.hold ..) | .inr (.commit ..) | .inr (.audit ..) => True
  | _ => False
/-- A call that is no call of the hash, in the families of two, three and four oracles. -/
def off {A : Type} : Bytes ⊕ A → Prop | .inl _ => False | .inr _ => True
def off₂ {A B : Type} : (Bytes ⊕ A) ⊕ B → Prop | .inl z => off z | .inr _ => True
def off₃ : Point X → Prop | .inl z => off₂ z | .inr _ => True
theorem calm_booked {x : Call p} (hx : ∀ j n t l m, x ≠ .step j n t l m) (F) (s : Desk X.R × Vault p) : Only off (booked C Q key F x s) := by
  refine only_serve (T := off) ?_ (fun z hz V => ?_) _
  · unfold Book.step
    split
    · cases x with
      | step => exact (hx _ _ _ _ _ rfl).elim
      | ask n =>
        simp only [Book.act]
        cases s.1.book.records n with
        | none => trivial
        | some r => simp only [Option.elim_some]; split; exacts [only_ite (only_map _ (only_call trivial)) trivial, trivial]
      | _ => simp only [Book.act]; repeat' first | trivial | exact only_map _ (only_call trivial) | apply only_ite
    · split
      · exact only_ite trivial (only_map _ (only_call trivial))
      · trivial
  · rcases z with z | z
    · exact hz.elim
    · exact only_ite (only_sample _) trivial
theorem calm_send (σ o j) (l : Label p) : Only off₂ (Firm.send (X := X) C C' σ o j l) := by
  have a {z : Table X.R} : Only off (look (Q := Bytes) (A := fun _ => Out) z) := only_call trivial
  have b {z : X.Late} : Only off₂ (asked z) := only_call trivial
  refine only_bind (only_lift ?_) fun s => only_bind (only_bind (only_lift a) fun _ => only_bind b fun _ => trivial) fun π => only_bind (only_lift ?_) fun _ =>
    only_bind (only_lift ?_) fun _ => only_bind ?_ fun _ => trivial
  all_goals cases l <;> try trivial
  · exact only_bind a fun _ => only_bind (only_each fun _ => a) fun _ => trivial
  · exact only_each fun _ => only_ite (only_map _ a) trivial
  · exact only_map _ (only_each fun _ => only_ite a trivial)
  · simp only [tags]
    repeat' first | trivial | exact b | apply only_ite | refine only_each fun _ => ?_ | refine only_bind ?_ fun _ => ?_
theorem calm_step {x : Call p} (hx : ∀ j n t l m, x ≠ .step j n t l m) (named) (s : X.Held × Vault p) : Only off₂ (step C C' Q key (.call x named) s) := by
  refine only_ite (only_bind (only_lift (calm_booked hx _ _)) fun y => ?_) trivial
  dsimp only
  split
  · exact only_bind (calm_send ..) fun _ => trivial
  · trivial
theorem calm_move {x : X.Move} (hx : Calm (X := X) (.inr x)) (s : X.State) : Only off₃ (moveBy r C C' Q key x s) := by
  have a {z : X.Early} : Only off₃ (early z) := only_call trivial
  have t {F V b j} : Only off₃ (truth (X := X) C' F V b j) := only_map _ (only_call trivial)
  obtain ⟨F, W, V⟩ := s
  cases x with
  | late x => cases x with
    | call x named => cases x with
      | step => exact hx.elim
      | hold => trivial
      | _ => refine only_map _ (only_lift ?_); simp only [stepBy]; refine calm_step ?_ _ _; nofun
    | _ => exact hx.elim
  | lock j b =>
    simp only [moveBy, remake]
    repeat' first | trivial | exact a | exact t | exact only_sample _ | apply only_ite | refine only_each fun _ => ?_ | refine only_mapM (fun _ => ?_) _ |
      refine only_bind ?_ fun _ => ?_
  | hold => refine only_ite (only_map _ (only_lift (calm_step ?_ _ _))) trivial; nofun
  | commit => refine only_ite (only_bind (only_lift (only_lift (calm_booked ?_ _ _))) fun _ => trivial) trivial; nofun
  | audit => exact only_ite (only_map _ t) trivial
  | name | ready | pass => trivial
  | _ => exact hx.elim
/-- A part of the run that calls no hash. -/
theorem odds_calm {A : X.Player α} {f : α → X.Player (Bytes × Sig)} {P : α → X.State → Prop} (calm : Only Calm A) (h : ∀ G, Ends r C C' Q G key P A s)
    (nx : ∀ a s U', P a s → (∀ z, U' (spot z) = U (spot z)) → x ≤ odds r C C' Q ν key (f a) s U') : x ≤ odds r C C' Q ν key (A >>= f) s U := by
  rw [odds_seq]
  refine le_mean _ fun y hy => ?_
  obtain ⟨g, hg⟩ := ro_fixed _ hy
  rw [← Fix.of_all g] at hg
  refine nx _ _ _ (h _ _ hg) fun z => ro_keeps _ (T := off₃) (only_serve calm (fun z hz s => ?_) _) _ y hy _ id
  rcases z with z | z
  exacts [hz.elim, calm_move hz s]

end RobustTables.Witness.Controls
