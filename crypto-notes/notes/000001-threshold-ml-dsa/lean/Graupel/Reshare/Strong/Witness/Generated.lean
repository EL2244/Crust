import Graupel.Reshare.Strong.Proof.Generated.Linked
import Graupel.Reshare.Strong.Witness.Runs
import Graupel.Witness.IdealKeygen.Resharing.Move
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the controls with no release -/
noncomputable section
namespace Graupel.Reshare.Strong.Control.Generated
open Classical Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_serve_bind)
open Graupel.LastMessage (Does)
open Graupel.Luck.Tie (Only)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Test Opens)
open Graupel.IdealKeygen.Control (passes)
open Graupel.Reshare.AfterKeygen (Phase Seated playing picking dealing view)
open Graupel.Reshare.AfterKeygen.Control (after forger atChange game_after after_sure sure_running runs_move)
open Strong.Generated (course linked toStores functions)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}
  (test : Test E)
attribute [local irreducible] rings Short dealing pointGoal
set_option maxRecDepth 100000

/-! ## The real run -/
/-- The goal at the end of the run. -/
def closing (win : Win E L kem α) (a : α) : Phase F → Prog Oracles Oracles.Ans Prop
  | .running κ h w l formed => if Short κ ∧ ∀ y ∈ h, y ∉ formed then win F l a w.log else pure False
  | _ => pure False
theorem success_eq (win : Win E L kem α) (A) : (course F C test).success win A = (Env.random Oracles.dist).Pr (do
    let k ← closed (rings L kem); let y ← (dealing L).via fun z => call (Sum.inl z)
    let r ← (A (view F (issued C k) y.1.table y.2)).serve (AfterKeygen.answer F C test k y.2) (.dealt y.1)
    closing win r.1 r.2) := by
  have last (p a s) : ending (course F C test) win a (p, s) = closing win a s := by
    obtain _ | _ | _ := s
    exacts [rfl, rfl, by simp only [ending, course, closing]; split_ifs <;> rfl]
  unfold Course.success
  refine congrArg _ (bind_congr fun k => bind_congr fun y => ?_)
  exact (congrArg (· >>= _) (Text.serve_along (h := AfterKeygen.answer F C test k y.2) (Prod.mk (k, y.2)) (fun _ _ => rfl) _ _)).trans
    ((Text.map_then ..).trans (bind_congr fun r => last ..))
theorem same_real (A : AfterKeygen.Adversary F) : (course F C test).success plain A = AfterKeygen.forge F C test A := by
  have both (g a) (s : Phase F) : ∃ P, Sure g (closing plain a s) (· = P) ∧ Sure g (AfterKeygen.goal F a s) (· = P) := by
    obtain _ | _ | ⟨κ, h, w, l, f⟩ := s
    iterate 2 exact ⟨_, rfl, rfl⟩
    have v : Sure g ((model F).forged 4 (Release.Unsigned F l) a w) (· = (_ ∧ Release.Unsigned F l w.log a)) := (sure_valid a).next rfl
    refine ⟨_, ?_, v.image⟩
    rw [closing]
    split_ifs with c
    exacts [(sure_valid a).image.mono fun _ e => e.trans (propext ⟨fun u => ⟨c.1, c.2, u⟩, fun u => u.2.2⟩),
      propext ⟨False.elim, fun u => c ⟨u.1, u.2.1⟩⟩]
  rw [success_eq, AfterKeygen.forge]
  simp only [← LawfulMonad.bind_assoc]
  exact le_antisymm (pr_le fun g => sure_all _ fun r => let ⟨_, a, b⟩ := both g r.1 r.2; ⟨_, _, a, b, id⟩)
    (pr_le fun g => sure_all _ fun r => let ⟨_, a, b⟩ := both g r.1 r.2; ⟨_, _, b, a, id⟩)
theorem sound_real : Sound (course F C test) := by
  refine sound_of (fun g s => ∀ κ h w l f, s.2 = .running κ h w l f → Traced g w.log fun i => (w.state i).1) (fun _ _ _ _ => nofun)
    (fun g x ⟨⟨k, y⟩, s⟩ u => sure_map.2 ?_) fun g ⟨_, s⟩ u e m => ?_
  · rcases x with (x | d) | c <;> rcases s with κ | κ | ⟨κ, h, w, l, f⟩
    · exact sure_map.2 (sure_all _ fun _ => nofun)
    · exact sure_map.2 (sure_all _ fun _ => nofun)
    · exact sure_map.2 (((u _ _ _ _ _ rfl).move x).mono fun _ v _ _ _ _ _ e => by cases e; exact v.1)
    · exact u
    · rintro _ _ _ _ _ ⟨⟩
      show Traced g _ (AfterKeygen.machines F _ _ _ _)
      rw [AfterKeygen.machines_naming]
      exact .cores ..
    · exact u
    exacts [fun _ _ => nofun, u, u]
  · rcases s with κ | κ | ⟨κ, h, w, l, f⟩ <;> simp only [course, Option.mem_def] at m
    any_goals cases m
    split_ifs at m; cases m
    exact ⟨_, u _ _ _ _ _ rfl⟩
theorem after_wins (c d) (p : Table → Prog (AfterKeygen.Call F) (AfterKeygen.Reply F) α) (win : Win E L kem α)
    {M : AfterKeygen.Rings L kem → Prop} (rings : ∀ g : (z : Oracles) → z.Ans, Sure g (closed (rings L kem)) M)
    (h : ∀ g k κ a, M k → (∃ s, Graupel.Control.Opens κ.table.pk s) → Short (d.moved κ) →
      Sure g ((p (d.moved κ).table).serve (AfterKeygen.answer F C test k (Reshare.Control.shares κ a)) (atChange F C d k κ a)) fun r =>
        ∃ w l f, r.2 = .running (d.moved κ) d.handle w l f ∧ (∀ y ∈ d.handle, y ∉ f) ∧ Sure g (win F l r.1 w.log) id) :
    (course F C test).success win (after F c d p) = passes c d := by
  refine (success_eq ..).trans ((congrArg _ (game_after F C test c d p (closing win))).trans
    ((after_sure F C test c d p _ True rings fun g k κ a m o => ?_).trans (if_pos trivial)))
  by_cases short : Short (d.moved κ)
  · refine (h g k κ a m o short).mono ?_
    rintro ⟨_, _⟩ ⟨w, l, f, rfl, u, v⟩
    rw [closing, if_pos ⟨short, u⟩]
    exact v.mono fun _ e => iff_of_true e ⟨short, trivial⟩
  refine (sure_running F C test _).mono ?_
  rintro ⟨_, _⟩ ⟨w, l, f, rfl⟩
  rw [closing, if_neg (short ·.1)]
  exact iff_of_false id (short ·.1)

/-! ## The run with ideal links -/
section
variable {Q Q' Z Z' σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
/-- The test ok on the replies of one family of calls, and no test on the other. -/
def onRight (ok : (z : Z) → V z → Prop) : (x : Q ⊕ Z) → Two R V x → Prop | .inl _, _ => True | .inr z, y => ok z y
def onLeft (ok : (z : Z) → V z → Prop) : (x : Z ⊕ Q) → Two V R x → Prop | .inl z, y => ok z y | .inr _, _ => True
variable {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {P : α → Prop} {p : Prog Q R α}
theorem does_true (p : Prog Q R α) : Does ok (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun y _ => ih y⟩
theorem does_serve (h : Does ok (fun _ => True) P p) {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (u : ∀ x s, Does ok' (fun _ => True) (fun y => ok x y.1) (H x s)) (s) : Does ok' (fun _ => True) (fun y => P y.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (u x s).bind fun y e => ih _ (h.2 _ e) _
theorem does_via (h : Does ok (fun _ => True) P p) {r : (x : Q) → Prog Q' R' (R x)}
    (u : ∀ x, Does ok' (fun _ => True) (ok x) (r x)) : Does ok' (fun _ => True) P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (u x).bind fun y e => ih _ (h.2 _ e)
theorem does_sure {G : (x : Q) → R x} (h : Does (fun x y => y = G x) (fun _ => True) P p) : Sure G p P := by
  induction p with
  | ret a => exact h
  | draw _ k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ih _ (h.2 _ rfl)
end
theorem does_comp {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (A : Common.Layer I R α I' R' α')
    (B : Common.Layer I' R' α' I'' R'' α'') {ok : (z : A.Z) → A.V z → Prop} (J : A.σ → Prop) (x) (s : A.σ × B.σ)
    (h : Does (onRight ok) (fun _ => True) (fun r => J r.2) (A.host x s.1)) :
    Does (onRight (onLeft ok)) (fun _ => True) (fun r => J r.2.1) ((A.comp B).host x s) :=
  Does.map (P := fun r : (_ × A.σ) × B.σ => J r.1.2) (does_serve h (by
    rintro (y | z) t; exacts [does_true _, ⟨trivial, fun _ => id⟩]) _) fun _ k => k
variable (g) in
/-- The players hold a log with its trace. -/
def Seats (s : Σ n, Seated F n) : Prop := Traced g s.2.2.1.log s.2.2.1.core
theorem players_traced {p : Players F} (h : Traced g p.log p.core) (x) : Does (onRight fun z y => y = g z) (fun _ => True)
    (fun r => Traced g r.2.log r.2.core) ((players F C fun _ _ => pure ()).host x p) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact ⟨trivial, fun _ _ => h⟩
  · dsimp only [players]
    split_ifs with ok
    swap; · exact h
    refine Does.map (does_serve (h.step ok.2.2) ?_ _) fun _ u => u.1
    rintro (z | (y | y) | y) l
    exacts [⟨trivial, fun _ => id⟩, rfl, rfl, does_true _]
  · exact h
  · exact x.elim
theorem playing_traced {fin : ∀ n, Forgery (types L kem.EK) → Players (F.naming n) → List (Release.Entry L) → Prog Oracles Oracles.Ans Bool}
    (x) (s : (playing F C fin false test).σ) (h : Seats g s.2.2) : Does (onRight fun z y => y = g z) (fun _ => True)
    (fun r => Seats g r.2.2.2) ((playing F C fin false test).host x s) := by
  obtain ⟨u, b, n, y, p, l⟩ := s
  rcases x with (x | d) | c
  · simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs
    any_goals exact h
    refine Does.map (P := fun r : _ × Option Bool × Σ n, Seated F n => Seats g r.2.2)
      (Does.map (P := fun r : _ × Σ n, Seated F n => Seats g r.2) (does_via (ok := onRight fun z y => y = g z) ?_ ?_) fun _ k => k) fun _ k => k
    swap; · rintro (y | z) <;> exact ⟨trivial, fun _ => id⟩
    refine Does.map (P := fun r : _ × Seated F n => Seats g ⟨n, r.2⟩) ?_ fun _ k => k
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    exacts [⟨trivial, fun _ _ => h⟩, Does.map (players_traced (C := C) h (.step i r x)) fun _ k => k, h, x.elim]
  · simp only [playing, IdealKeygen.drawn, Tamper.late]
    split_ifs
    any_goals exact h
    exact ⟨trivial, fun _ _ => Traced.cores ..⟩
  · cases u
    exacts [h, fun _ => h]
theorem ended_linked {s e} (m : e ∈ (linked F C test).ended s) :
    e = ⟨F.naming s.1.1.1.2.2.1, s.1.1.1.2.2.2.2.1.log, s.1.1.1.2.2.2.2.2⟩ := by
  obtain ⟨⟨⟨⟨_, _, n, y, p, l⟩, _⟩, _⟩, _⟩ := s
  simp only [linked, Option.mem_def] at m
  split_ifs at m; cases m; rfl
theorem sure_linked {J : (Σ n, Seated F n) → Prop} (x) (s : (linked F C test).σ) (h : Does (onRight fun z y => y = g z) (fun _ => True)
    (fun r => J r.2.2.2) ((playing F C (fun n => verdict (F.naming n) (Apart (F.naming n))) false test).host x s.1.1.1)) :
    Sure g ((linked F C test).answer x s) fun r => J r.2.1.1.1.2.2 := by
  have a := does_comp (playing F C (fun n => verdict (F.naming n) (Apart (F.naming n))) false test) (picking F C Bool)
    (J ·.2.2) x s.1.1 h
  have b := does_comp (toStores F C test) (toPrf F C 6) (J ·.1.2.2) x s.1 a
  refine sure_map.2 (does_sure (does_serve b ?_ s.2))
  rintro (c | (z | z) | c) U
  exacts [does_true _, ⟨trivial, fun _ => id⟩, z.elim, does_true _]
theorem sound_linked : Sound (linked F C test) :=
  sound_of (fun g s => Seats g s.1.1.1.2.2) (fun _ _ _ _ => Traced.cores ..)
    (fun _ x s h => sure_linked test x s (playing_traced test x s.1.1.1 h)) fun _ _ h _ m => ended_linked test m ▸ ⟨_, h⟩
/-- A call of an oracle, the change or the choice. -/
def Quiet : AfterKeygen.Call F → Prop | .inl (.inl x) => x.isOracle | _ => True
/-- Such calls leave the record empty. -/
theorem quiet_run {p : Prog (AfterKeygen.Call F) (AfterKeygen.Reply F) α} (only : Only Quiet p) (s) (h : s.1.1.1.2.2.2.2.2 = []) :
    Sure g (p.serve (linked F C test).answer s) fun r => r.2.1.1.1.2.2.2.2.2 = [] := by
  induction p generalizing s with
  | ret a => exact h
  | draw _ k ih => exact fun b _ => ih b (only b) s h
  | ask x k ih =>
    refine (sure_linked test (J := (·.2.2.2 = [])) x s ?_).bind fun r e => ih _ (only.2 _) _ e
    obtain ⟨⟨⟨⟨_ | _, _ | _, n, y, p, l⟩, _⟩, _⟩, _⟩ := s <;> rcases x with ((z | _ | _ | _) | d) | c <;>
      first | exact h | exact ⟨trivial, fun _ _ => h⟩ | exact ⟨trivial, fun _ _ => rfl⟩ | exact fun _ => h | cases only.1
theorem same_linked (A : AfterKeygen.Adversary F) : (linked F C test).success plain A =
    (prfs F false).chance ((toPrf F C 6).run ((AfterKeygen.toStores F C test).run A)) := by
  have e : (fun (n : Hashed E L) f (p : Players (F.naming n)) l => (fun ok => decide (ok ∧ Apart (F.naming n) p.trace)) <$>
      plain (F.naming n) l f p.log) = fun n => Release.verdict (F.naming n) (Apart (F.naming n)) := by
    funext n f p l
    exact (Text.map_twice ..).trans (congrArg (· <$> _) (funext fun _ => by simp only [and_assoc]))
  exact (Strong.Generated.Functions.success_linked F C test plain A).trans (by rw [Strong.Generated.Functions.caller, e]; rfl)
open Strong.Generated (Held answers ends Along along_step along_ends twins_then closes) in
/-- A goal that does not read the record has one chance under all tests. -/
theorem blind (win : Win E L kem α) (A) : (linked F C test).success (fun F _ => win F []) A =
    (linked F C Tamper.Release.Answered).success (fun F _ => win F []) A := by
  have flip {Q β γ : Type} {R : Q → Type} {P : β → γ → Prop} {p : Prog Q R β} {q} (h : AfterKeygen.Twins P p q) :
      AfterKeygen.Twins (fun a b => P b a) q p := by
    induction h with
    | ret e => exact .ret e
    | draw μ _ ih => exact .draw μ ih
    | ask x _ ih => exact .ask x ih
  let last (test) (r : α × Held F) : Prog Oracles Oracles.Ans Bool :=
    (fun b : Prop => decide b) <$> (ends F C test r.2).elim (pure False) fun e => win e.1 [] r.1 e.2.1
  let whole (test) := closed (rings L kem) >>= fun k => (AfterKeygen.dealing L).via baseOracle >>= fun y =>
    (A (view F (issued C k) y.1.table y.2)).serve (answers F C test) ((((some (), none, AfterKeygen.seated F C (issued C k) y.1 y.2
      (AfterKeygen.title none y.1.table)), fun _ => none), k, .start C 6 k.2), fun _ => none) >>= last test
  have form (test) : (linked F C test).success (fun F _ => win F []) A =
      (lazy Oracles.dist (whole test) (fun _ => none) true).toReal := Strong.Generated.success_eq ..
  have same (g) (a b : α × Held F) (u : a.1 = b.1 ∧ Along F a.2 b.2) :
      fixed g (last Tamper.Release.Answered a) true = fixed g (last test b) true := by
    obtain ⟨v, v'⟩ | ⟨_, _, _, _, -, v, v'⟩ := along_ends F C test _ _ u.2 <;> simp only [last, v, v', u.1, Option.elim]
  have run (p : Prog _ (AfterKeygen.Reply F) α) (k : AfterKeygen.Rings L kem) (κ x) := AfterKeygen.Twins.hosts (along_step F C test) p
    ((((some (), none, AfterKeygen.seated F C (issued C k) κ x (AfterKeygen.title none κ.table)), fun _ => none), k, .start C 6 k.2), fun _ => none)
    _ ⟨⟨rfl, rfl, _, _, _, _, _, rfl, rfl, List.Subset.refl _⟩, rfl, rfl, rfl⟩
  rw [form, form]
  refine congrArg _ (le_antisymm ?_ ?_) <;> refine Text.lazy_of_fixed _ fun g => twins_then (.refl _) g fun _ _ e => e ▸
    twins_then (.refl _) g fun _ _ e => e ▸ ?_
  exacts [twins_then (flip (run ..)) g fun a b u => (same g b a u).ge, twins_then (run ..) g fun a b u => (same g a b u).le]
/-- With an empty record, no message under a protected key counts as signed. -/
theorem unsigned_nil {w : Log (scheme F)} {f : Forgery (types L kem.EK)} (safe : (model F).Protects w true f.origin) :
    Release.Unsigned F [] w f := fun y z h line ⟨r, _, enough, _⟩ => by
  have reach {h} (line : (model F).Line w true f.origin h) : (model F).Reach w true f.origin h := by
    induction line with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  refine (safe.2 h (reach line)).not_ge (enough.trans (Finset.card_le_card fun c m => ?_))
  exact Finset.mem_filter.2 ((Finset.mem_filter.1 m).imp_right fun u => u.resolve_left fun ⟨_, _, _, u⟩ => nomatch u)

/-! ## The claims -/
theorem same : Same := fun _ _ _ _ _ A test => ⟨same_real test A, same_linked test A⟩
theorem sound {G} (m : G ∈ [course F C test, linked F C test]) : Sound G := by
  rcases List.mem_pair.1 m with rfl | rfl
  exacts [sound_real test, sound_linked test]
theorem plainWins : PlainWins := fun _ _ _ _ _ test A _ m => (sound test m).wins A
theorem onePoint : OnePoint := fun _ _ _ _ _ test A _ m => (sound test m).few A
theorem won_real (c d msg) (fits : Fits C) : Strong.Generated.forge F C test (copies 1 (after F c d (forger F msg))) = passes c d :=
  after_wins test c d (fun t => listed 1 <$> forger F msg t) pointGoal (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial)
    fun _ k κ _ _ opens _ => ⟨_, _, _, rfl, fun _ _ => List.not_mem_nil, (signed_wins (pub := (d.table κ.table, k.1)) fits opens :)⟩
theorem empty {A : Given F → Prog _ (AfterKeygen.Reply F) α} (only : ∀ y, Only Quiet (A y)) :
    Sure g (played (linked F C test) A) fun r => r.2.1.1.1.2.2.2.2.2 = [] := by
  unfold played
  exact sure_skip fun _ => sure_skip fun _ => quiet_run _ (only _) _ rfl
/-- For an adversary that sends no message to a machine, the test does not matter. -/
theorem quiet_eq {A : AfterKeygen.Adversary F} (only : ∀ y, Only Quiet (A y)) :
    (linked F C test).success offPick A = (linked F C Opens).success offPick A := by
  have one (test) : (linked F C test).success offPick A = (linked F C test).success (fun F _ => offPick F []) A := by
    rw [success_played, success_played]
    refine le_antisymm ?_ ?_ <;> refine ending_le (f := id) (f' := id) fun g => (empty test only).mono fun r none e m => ?_ <;>
      rw [ended_linked _ m, none] <;> exact ⟨_, _, sure_off _, sure_off _, id⟩
  rw [one, one, blind, blind Opens]
theorem quiet_forger (c d msg y) : Only Quiet (after F c d (forger F msg) y) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem won : Won := fun E L kem F C c d msg fits => by
  intro A
  have plainly := (AfterKeygen.Control.won E L kem F C Opens c d msg fits).1
  have b : Bounded (AfterKeygen.isOracle F) A 4 2 1 := fun x =>
    ⟨Law.calls_map.2 (plainly x).1, Law.calls_map.2 (plainly x).2, leaves_map _ fun _ => le_rfl⟩
  obtain ⟨B, u, v⟩ := quantum_of b
  refine ⟨b, fun test => won_real test c d msg fits, fun apart test => ?_, B, u, v ▸ won_real _ c d msg fits⟩
  refine (offWins _ _ _ _ _ _ _ _).trans ((quiet_eq test (quiet_forger c d msg)).trans ((offWins _ _ _ _ _ _ _ _).symm.trans ?_))
  have ideal := (same_linked Opens _).trans (AfterKeygen.Control.idealWon E L kem F C c d msg fits apart)
  refine le_antisymm ?_ (ideal.ge.trans ((sound_linked _).wins _))
  rw [← ideal, success_played _ plain, copies_eq]
  refine ending_le (f := listed 1) (f' := id) fun g => (empty Opens (quiet_forger c d msg)).mono fun r none e m =>
    ⟨_, _, sure_point _, (sure_valid _).image, ?_⟩
  rw [ended_linked _ m, none]
  rintro ⟨a, ⟨s, n, u, -⟩ | ⟨s, n, -, -, u, -⟩⟩ <;> cases List.mem_singleton.1 n <;> exact ⟨⟨u, a⟩, unsigned_nil a⟩
theorem twinsWin : TwinsWin := fun _ _ _ _ _ _ _ r fits opened later many old new most c d _ aligned miss test _ =>
  after_wins test c d _ pointGoal (fun _ => Reshare.Control.sure_rings opened) fun _ _ _ _ m opens short => sure_serve_bind.2
    (AfterKeygen.Control.Runs.acting (Sure.mono (runs_move ⟨fits, later, many, old, new⟩ most m short aligned)
      fun _ ⟨⟨_, _, sh⟩, _, formed⟩ => ⟨_, _, _, rfl, fun y u n => let ⟨_, _, e⟩ := formed.1 y n; miss y u _ _ e.symm,
        (paired_wins opens (safe (r := r) sh fits ((Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j u lt =>
          let ⟨_, e, c⟩ := (Finset.mem_filter.1 u).2; new j lt (Fin.ext e ▸ c))).trans_lt (fits.2 r).1)
          fun _ _ _ e => (Command.reshare.inj e).2.1) :)⟩))
end Graupel.Reshare.Strong.Control.Generated
