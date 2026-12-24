import Graupel.Witness.IdealKeygen.Game
import Graupel.Witness.IdealKeygen.Resharing.Spec
import Graupel.Witness.Resharing.ReleaseTied
/-! # Graupel across resharing after the ideal key generation: runs after a fixed choice and change -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all forged forged_accepted)
open Graupel.Reshare.Control (Conf Shape dealer inner)
open Graupel.Luck.Tie (Only)
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Test)
open Graupel.IdealKeygen (Choice fill)
open Graupel.IdealKeygen.Control (passes)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {α : Type} (test : Test E)
  {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings Short

/-! ## Up to the change -/
/-- The stores, the dealer's keys and coefficients, and the keys after the choice. -/
abbrev Drawn (L : Line) (kem : Kem) := Rings L kem × Keys × (Fin (L.t 0 - 1) → RQ) × Keys
variable (L kem) in
def front (c : Choice) : Prog Oracles Oracles.Ans (Drawn L kem) := closed (rings L kem) >>= fun k => dealer >>= fun κ =>
  sample (unif _) >>= fun a => (k, κ, a, ·) <$> sample (c.draw κ)
/-- The run from the change on. -/
def back (d : Change) (p : Table → Prog (Call F) (Reply F) α) (win : α → Phase F → Prog Oracles Oracles.Ans Prop) (y : Drawn L kem) :
    Prog Oracles Oracles.Ans Prop := let x := Reshare.Control.shares y.2.1 y.2.2.1; let κ := y.2.2.2
  (p (d.table (fill (κ.table.bodiesSk, κ.table.bodiesOk) y.2.1.table))).serve (answer F C test y.1 x)
    (.running (d.moved κ) d.handle (changed F C d κ x y.1) [] []) >>= fun r => win r.1 r.2
theorem game_after (c d) (p : Table → Prog (Call F) (Reply F) α) (win) : (do
    let k ← closed (rings L kem); let y ← (dealing L).via fun z => call (Sum.inl z)
    let r ← (after F c d p (view F (issued C k) y.1.table y.2)).serve (answer F C test k y.2) (.dealt y.1)
    win r.1 r.2) = front L kem c >>= back F C test d p win := by
  have e : (dealing L).via (fun z => call (Sum.inl z)) = dealer >>= fun κ => sample (unif _) >>= fun a =>
      (pure (κ, Reshare.Control.shares κ a) : Prog Oracles Oracles.Ans _) := Hop.via_bind ..
  simp only [e, front, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bm]
  exact bind_congr fun k => bind_congr fun κ => bind_congr fun a => rfl
theorem measure_front (c : Choice) (P : Keys → Prop) : ((Env.random Oracles.dist).law (front L kem c)).toOuterMeasure {y | P y.2.2.2} =
    (keyGenDist.bind c.draw).toOuterMeasure {κ | P κ} := by
  have skip {γ δ : Type} (p : Closed γ) (q : Prog Oracles Oracles.Ans δ) (t) :
      lazy Oracles.dist (closed p >>= fun _ => q) t = lazy Oracles.dist q t := by
    induction p with
    | ret => rfl
    | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
    | ask e => exact e.elim
  have e : lazy Oracles.dist dealer (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Oracles.dist
    Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
  have : ((Env.random Oracles.dist).law (front L kem c)).map (·.2.2.2) = keyGenDist.bind c.draw := by
    rw [Graupel.Out.law_random, ← lazy_map, front]
    simp only [mb, mm]
    rw [skip, lazy_bind, ← e, lazy_eq_map dealer, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.bind_const, comp_def]
    exact (PMF.map_id _).trans (PMF.bind_pure _)
  rw [← this, PMF.toOuterMeasure_map_apply]; rfl
/-- The state at the change, on shares of the key that lie on a polynomial. -/
def atChange (d : Change) (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) : Phase F :=
  .running (d.moved κ) d.handle (changed F C d κ (Reshare.Control.shares κ a) k) [] []
theorem sure_front (c) {M : Rings L kem → Prop} (rings : Sure g (closed (rings L kem)) M) : Sure g (front L kem c) fun y => M y.1 ∧
    (∃ s, Graupel.Control.Opens y.2.2.2.table.pk s) ∧ y.2.1.ok = y.2.2.2.ok ∧
      fill (y.2.2.2.table.bodiesSk, y.2.2.2.table.bodiesOk) y.2.1.table = y.2.2.2.table :=
  rings.bind fun k m => Reshare.Control.sure_dealer.bind fun κ o a _ κ' u => by
    have all : Sure g (sample (c.draw κ)) fun κ' => κ'.ok = κ.ok ∧ ∃ b, κ'.table = fill b κ.table := by
      intro _ u
      simp only [Choice.draw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := u
      exact ⟨rfl, _, rfl⟩
    obtain ⟨ok, b, e⟩ := all κ' u
    exact ⟨m, e ▸ o, ok.symm, e ▸ rfl⟩
variable {F C test} in
theorem back_eq {d} {p : Table → Prog (Call F) (Reply F) α} {win} {k κ₀ a κ} (ok : κ₀.ok = κ.ok)
    (table : fill (κ.table.bodiesSk, κ.table.bodiesOk) κ₀.table = κ.table) : back F C test d p win (k, κ₀, a, κ) =
    (p (d.moved κ).table).serve (answer F C test k (Reshare.Control.shares κ a)) (atChange F C d k κ a) >>= fun r => win r.1 r.2 := by
  have e : Reshare.Control.shares κ₀ a = Reshare.Control.shares κ a := by unfold Reshare.Control.shares; rw [ok]
  unfold back
  dsimp only
  rw [table, e]; rfl
theorem sure_running (p : Prog (Call F) (Reply F) α) {k x κ h w l f} : Sure g (p.serve (answer F C test k x) (.running κ h w l f))
    fun r => ∃ w l f, r.2 = .running κ h w l f := by
  induction p generalizing w l f with
  | ret a => exact ⟨_, _, _, rfl⟩
  | draw q p ih => exact fun b _ => ih b
  | ask y p ih => rcases y with (y | d) | c; exacts [sure_bind.2 (sure_map.2 (sure_all _ fun _ => ih _)), ih _, ih _]
/-- If the test on errors and Q decide each run, they give the chance. -/
theorem after_sure (c d) (p : Table → Prog (Call F) (Reply F) α) (win) (Q : Prop) {M : Rings L kem → Prop}
    (rings : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (h : ∀ g k κ a, M k → (∃ s, Graupel.Control.Opens κ.table.pk s) →
      Sure g ((p (d.moved κ).table).serve (answer F C test k (Reshare.Control.shares κ a)) (atChange F C d k κ a)) fun r =>
        Sure g (win r.1 r.2) (· ↔ Short (d.moved κ) ∧ Q)) :
    (Env.random Oracles.dist).Pr (front L kem c >>= back F C test d p win) = if Q then passes c d else 0 := by
  rw [Tamper.Control.pr_first _ _ _ (fun y => Short (d.moved y.2.2.2) ∧ Q) fun g => (sure_front c (rings g)).mono
    fun ⟨k, κ₀, a, κ⟩ ⟨m, o, ok, table⟩ => (back_eq ok table).symm ▸ sure_bind.2 (h g k κ a m o),
    measure_front c fun κ => Short (d.moved κ) ∧ Q]
  split_ifs with q <;> simp [q, passes]
theorem forge_sure (c d) (p : Table → Prog (Call F) (Reply F) (Forgery (types L kem.EK))) (Q : Prop) {M : Rings L kem → Prop}
    (rings : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (h : ∀ g k κ a, M k → (∃ s, Graupel.Control.Opens κ.table.pk s) →
      Short (d.moved κ) → Sure g ((p (d.moved κ).table).serve (answer F C test k (Reshare.Control.shares κ a)) (atChange F C d k κ a)) fun r =>
        ∃ w l f, r.2 = .running (d.moved κ) d.handle w l f ∧
          Sure g ((model F).forged 4 (Release.Unsigned F l) r.1 w) fun v => (∀ y ∈ d.handle, y ∉ f) ∧ v ↔ Q) :
    forge F C test (after F c d p) = if Q then passes c d else 0 := by
  refine (congrArg _ (game_after F C test c d p (goal F))).trans (after_sure F C test c d p _ Q rings fun g k κ a m o => ?_)
  by_cases short : Short (d.moved κ)
  · refine (h g k κ a m o short).mono ?_
    rintro ⟨_, _⟩ ⟨w, l, f, rfl, u⟩
    exact sure_map.2 (u.mono fun _ => and_congr_right')
  refine (sure_running F C test _).mono ?_
  rintro ⟨_, _⟩ ⟨w, l, f, rfl⟩
  exact sure_map.2 (sure_all _ fun _ => iff_of_false (short ·.1) (short ·.1))
theorem ends_sure (c d) (p : Table → Prog (Call F) (Reply F) α) (P) {M : Rings L kem → Prop}
    (rings : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M) (h : ∀ g k κ a, M k → Short (d.moved κ) →
      Sure g ((p (d.moved κ).table).serve (answer F C Tamper.Release.Opens k (Reshare.Control.shares κ a)) (atChange F C d k κ a)) fun r =>
        ∃ w l f, r.2 = .running (d.moved κ) d.handle w l f ∧ P r.1 (d.moved κ) w) : passes c d = ends F C (after F c d p) P := by
  refine Eq.symm ((congrArg _ (game_after F C _ c d p fun a s => pure (match s with | .running κ _ g .. => Short κ ∧ P a κ g | _ => False))).trans
    ((after_sure F C _ c d p _ True rings fun g k κ a m _ => ?_).trans (if_pos trivial)))
  by_cases short : Short (d.moved κ)
  · refine (h g k κ a m short).mono ?_
    rintro ⟨_, _⟩ ⟨w, l, f, rfl, u⟩
    exact and_congr_right' (iff_true_intro u)
  refine (sure_running F C _ _).mono ?_
  rintro ⟨_, _⟩ ⟨w, l, f, rfl⟩
  exact iff_of_false (short ·.1) (short ·.1)

/-! ## After the change -/
abbrev Books := Config (scheme F) × List (Release.Entry L) × List Digest
/-- The answers after the change, with both records. -/
def noting (κ : Keys) (x : Move (scheme F)) (w : Books F) : Prog Oracles Oracles.Ans (x.Reply × Books F) :=
  let core (i : Seat L) := (w.1.state i).1
  (fun r => (r.1, r.2, entries F test κ core x r.1 ++ w.2.1, handles F core x r.1 ++ w.2.2)) <$> (model F).answer x w.1
variable {F C test} {F' : Prims E L kem.CT} {k : Rings L kem} {x : Party → RQ} {κ : Keys} {h : Option Digest}
variable (g test κ) in
/-- Each run of p from the state w, with both records, ends in an output and a state that meet P. -/
def Runs (p : Reshare.Control.Player F' α) (w : Books F) (P : α × Books F → Prop) : Prop :=
  Sure g (p.serve (recast F' (noting F test κ)) w) P
theorem Runs.acting {p : Reshare.Control.Player F' α} {w : Books F} {P : α × Phase F → Prop}
    (u : Runs test g κ p w fun r => P (r.1, .running κ h r.2.1 r.2.2.1 r.2.2.2)) :
    Sure g ((acting F p).serve (answer F C test k x) (.running κ h w.1 w.2.1 w.2.2)) P := by
  induction p generalizing w with
  | ret a => exact u
  | draw q f ih => exact fun b m => ih b (u b m)
  | ask y f ih =>
    have u := sure_bind.1 u
    rcases y with z | ⟨i, r, y⟩ | i | ⟨_, y⟩
    iterate 3 exact sure_bind.2 (sure_map.2 ((sure_map.1 u).mono fun r v => ih r.1 v))
    exact y.elim
/-- What each move keeps holds at the end. -/
theorem Runs.keeps {p : Reshare.Control.Player F' α} {c : Move (scheme F') → Prop} (only : Only c p) {I : Books F → Prop}
    (step : ∀ y w, c y → I w → Sure g (recast F' (noting F test κ) y w) fun r => I r.2) {w} (u : I w) :
    Runs test g κ p w fun r => I r.2 := by
  induction p generalizing w with
  | ret a => exact u
  | draw q f ih => exact fun b _ => ih b (only b) u
  | ask y f ih => exact (step y w only.1 u).bind fun r v => ih r.1 (only.2 _) v
/-- The forger's signature. -/
abbrev signed (g : (z : Oracles) → z.Ans) (pk : PK) (msg : Bytes) : Forgery (types L kem.EK) :=
  ⟨⟨pk, committee 0⟩, msg, (forged 0 0 (inner g) pk msg).sig⟩
theorem sure_forger {msg t w l f P} (u : P (signed g t.pk msg, .running κ h w l f)) :
    Sure g ((forger F msg t).serve (answer F C test k x) (.running κ h w l f)) P := u
/-- The signature counts if moves go to committee r alone and no request was released. -/
theorem sure_counts {w : Conf F} {pub n cmd msg l} {r : L.Place} (sh : Shape pub C n cmd w.log) (fits : Fits C) (tol : Tolerated C r)
    (toward : ∀ a new aux, cmd (.reshare a new aux) → new = committee r) (opens : ∃ s, Graupel.Control.Opens pub.1.pk s)
    (left : l = [] ∨ ∀ q, ¬ cmd (.sign q)) : Sure g ((model F).forged 4 (Release.Unsigned F l) (signed g pub.1.pk msg) w) id := by
  have listed {key a} (l : (model F).Reach w.log true ⟨key, committee 0⟩ a) : ∃ p : L.Place, a = ⟨key, committee p⟩ ∧ Tolerated C p := by
    induction l with
    | first => exact ⟨0, rfl, (card_filter_le ..).trans_lt fits.1⟩
    | next _ s ih =>
      obtain ⟨p, rfl, t⟩ := ih
      obtain ⟨aux, s⟩ := s
      obtain ⟨c, i, -, run, s⟩ := Reshare.Control.one_of sh t s
      exact ⟨r, congrArg _ (toward _ _ _ (sh.started _ _ _ s)), tol⟩
  have reach {key a} (l : (model F).Line w.log true ⟨key, committee 0⟩ a) : (model F).Reach w.log true ⟨key, committee 0⟩ a := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  have valid : Sure g ((model F).valid w.log 4 (signed g pub.1.pk msg)) id :=
    ⟨forged_accepted (T := 0) (N := 0) (g := inner g) (msg := msg) opens, .inl (sh.pub ▸ rfl),
      fun k l => by obtain ⟨p, rfl, t⟩ := listed l; exact Reshare.Control.few sh _ t⟩
  refine valid.bind fun _ v => ⟨v, fun y z a line => ?_⟩
  obtain ⟨p, rfl, t⟩ := listed (reach line)
  rintro ⟨q, -, enough, -⟩
  obtain ⟨_, -, _, s, m⟩ := Reshare.Control.one_of sh t enough
  rcases left with rfl | no
  exacts [List.not_mem_nil m, no _ (sh.started _ _ _ s)]
theorem shape_changed (d κ x) (k : Rings L kem) : Shape (d.table κ.table, k.1) C 0 (fun _ => False) (changed F C d κ x k).log :=
  Reshare.Control.shape_start (F := F) k (d.moved κ) 0
theorem won : Won := fun _ _ _ F C test c d _ fits =>
  ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ =>
      ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩, ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩,
    (forge_sure F C test c d _ True (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial) fun _ k κ _ _ opens _ =>
      sure_forger ⟨_, _, _, rfl, (sure_counts (r := 0) (shape_changed d κ _ k) fits ((card_filter_le ..).trans_lt fits.1)
        (fun _ _ _ => False.elim) opens (.inl rfl)).mono fun _ v => iff_true_intro ⟨fun _ _ => List.not_mem_nil, v⟩⟩).trans (if_pos trivial)⟩
end Graupel.Reshare.AfterKeygen.Control
