import LateApproval.Proof.Engine.ToRuns
import MoulinTables.Proof.Engine.Whole

/-! # From the engine to ideal batches, for each test on views -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Wire MoulinTables.Run.Frame MoulinTables.Run.Kernel
open MoulinTables.Run.Over (O Z ZV ν Move' left lateLeft firstLeft first right firstRight Left Right)
open MoulinTables.Run.Normal (mean_aside runs_abs J_none runsCode bothCode func_answer lazy_true accepts_via serve_hashes serveRuns_eq J gameCode wireCode
  wire_abs onH serveWire_eq)
open MoulinTables.Run.Late (lateBy touchP early fill Cells keeps step serve_early late_eq Tabs quiet_tabs move_tabs)
open MoulinTables.Run.Unread
open MoulinCores (Blur)
open scoped ENNReal
variable [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (T : Book p → Bytes → Prop) (N : ℕ) (X : F.Rules C C')

/-- The last test. -/
def last (key : Key) (m : Bytes × Sig) (B : Book p) : O F C C' Prop := do pure ((← accepts Frame.hashed 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ ¬ T B m.1)
def whole {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ))
    (book : σ → Book p) (s : σ) : O F C C' Prop := P.serve (Over.host k) s >>= fun r => last T key r.1 (book r.2)
def gameL (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds)); let t ← sample (unif (F.Dg → F.Sources × F.Values))
  whole T (P w) key (left N X key υ) (·.1.desk.book) ({}, first t)
def gameP (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole T (P w) key (lateBy N X touchP key) (·.1.desk.book) firstLeft
def gameLL (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole T (P w) key (lateLeft N X key) (·.1.desk.book) firstLeft
def gameR (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : O F C C' Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); whole T (P w) key (right N X key) (·.2.1.book) firstRight
/-- The game on ideal batches. -/
def gameAt (A : Draws.W → Wire.Player F.R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key)
  let r ← aside Table.law ((A w).serve (gameCode (C := C) (C' := C') N key) ({}, {}))
  pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.book.key ≠ none ∧ ¬ T r.2.1.book r.1.1)
omit [Draws] in
theorem whole_mean {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key)
    (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ)) (book : σ → Book p) (s : σ) (U) :
    mean (lawWith (ro ν) (whole T P key k book s) U) (fun r => ind r.1) = mean (lawWith (ro ν) (P.serve (Over.host k) s) U) fun r =>
      mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via Frame.hashed) r.2) fun y =>
        ind (y.1 ∧ (book r.1.2).key ≠ none ∧ ¬ T (book r.1.2) r.1.1.1) := by
  rw [whole, mean_lawWith_seq]
  congr 1
  funext r
  rw [last, accepts_via]
  simp only [mean_lawWith_seq, mean_lawWith_pure]

theorem left_normal (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : onRunsAt T N X P = (lazy ν (gameL T N X P) (fun _ => none) True).toReal := by
  have e : onRunsAt T N X P = (mean (unif (F.Dg → F.Sources × F.Values)) fun t =>
      mean (lawWith (Common.under (ro (Setting.Hash.law _)) (bothCode X))
      (playAt T N (F.runPorts C C') P) (first t, fun _ => none)) fun r => ind r.1).toReal := by
    rw [onRunsAt, Env.pr_eq_mean, func_answer]
    exact congrArg ENNReal.toReal ((mean_bind _ _ _).trans (congrArg _ (funext fun t => (mean_map _ _ _).trans (mean_pure _ _))))
  rw [e, lazy_true, gameL]
  simp only [mean_lawWith_sample_seq]
  refine congrArg _ (Eq.trans ?_ ((mean_comm _ _ _).trans (congrArg _ (funext fun key => (mean_comm _ _ _).trans (congrArg _ (funext fun w => mean_comm _ _ _))))))
  refine congrArg _ (funext fun t => ?_)
  rw [playAt, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs X _ _ _ _ _))).trans ?_
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (runsCode X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun υ => ?_)
  rw [whole_mean, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 2
  · congr 1; funext x s
    rcases x with z | x
    · simp only [serve_map, Frame.hashed, serve_call, runsCode, Over.host, Swap.hosting, Functor.map_map]
    · rw [← Normal.serveRuns_eq]; rfl
  · funext r
    obtain ⟨⟨⟨msg, σ'⟩, s', f⟩, T'⟩ := r
    simp only [serve_seq]
    rw [accepts_via, serve_hashes _ Frame.hashed _ fun z s => by rw [Frame.hashed, serve_call]; rfl]
    simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]

theorem right_normal (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    Pr (gameAt (C := C) (C' := C') T N fun w => translate X (P w)) = (lazy ν (gameR T N X P) (fun _ => none) True).toReal := by
  rw [gameAt, lazy_true, gameR, Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun key => ?_))
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_lawWith_seq, mean_aside]
  rw [mean_lawWith_serve]
  rw [Frame.translate, mean_lawWith_map, mean_aside]
  let φ (r : ((Bytes × Sig) × F.Copy C C') × (Desk F.R × Vault p) × Tab (ZV F C C')) : ℝ≥0∞ :=
    mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via Frame.hashed) r.2.2) fun y =>
      ind (y.1 ∧ r.2.1.1.book.key ≠ none ∧ ¬ T r.2.1.1.book r.1.1.1)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (wire_abs N _ _ _ key _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, ⟨W, V⟩, c, b⟩ := r
    simp only [φ, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure]
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (wireCode N key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [whole_mean, serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, Frame.relay, serve_call, wireCode, Over.host, Functor.map_map]
  · rw [← serveWire_eq]; rfl

theorem early_same (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : (gameL T N X P).Same (gameP T N X P) := by
  refine Prog.Same.right _ fun key => Prog.Same.right _ fun w => ?_
  generalize P w = P
  have a := Kernel.serve_fill (k := Over.host (early N X key)) (k' := Over.host (lateBy N X touchP key)) (unif (Cells F)) fill Late.Inv
    (by rintro (z | x) u h
        exacts [leaves_map (leaves_all _ fun _ => h), keeps N X key x u h])
    (by rintro (z | x) u h
        · simp only [Over.host, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; exact Prog.Same.sample_comm _ _ _
        · exact step N X key x u h) P firstLeft ⟨by simp [firstLeft, first], by simp [firstLeft, first], by simp [firstLeft]⟩
  have b := a.left fun r => last (F := F) (C := C) (C' := C') T key r.1 r.2.1.1.desk.book
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] at b
  refine .trans ?_ (b.trans (.trans (Prog.Same.right _ fun r => Prog.Same.sample_const _ (last T key r.1 r.2.1.desk.book)) (.refl _)))
  refine (Prog.Same.sample_pair _ _ _).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv (Equiv.arrowProdEquivProdArrow ..) _).symm.trans (.of_eq (congrArg _ (funext fun c => ?_)))
  rw [whole, show fill c firstLeft = (({}, first fun r => (c r).2), fun r => (c r).1) from rfl, serve_early, bind_map_left]
  rfl

theorem tables_le (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    lazy ν (gameP T N X P) (fun _ => none) True ≤ lazy ν (gameLL T N X P) (fun _ => none) True := by
  rw [gameP, gameLL]
  simp only [late_eq]
  rw [← mean_ind_true, ← mean_ind_true, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, mean_map, mean_map,
    mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun w _ => ?_
  generalize P w = P
  have S : MoulinCores.Sim (fun a b : Left F C C' × Tab (ZV F C C') => a.1 = b.1 ∧ Tabs a.1.2.2 a.2 b.2)
      (Common.under (ro ν) (Over.host (lateBy N X touchP key))) (Common.under (ro ν) (Over.host (lateBy N X Over.touchL key))) := by
    rintro (z | x) ⟨u, T⟩ ⟨_, T'⟩ ⟨rfl, t⟩
    · simp only [Common.under, Over.host, lawWith_map, PMF.map_comp]
      exact Coupled.map ((quiet_tabs (x := Frame.hashed z) (Prog.Calls.call_zero rfl 0) t).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
    · exact Coupled.map ((move_tabs N X key x u t).mono (fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩) le_rfl le_rfl)
  let φ (r : (Bytes × Sig) × Left F C C' × Tab (ZV F C C')) :=
    mean (lawWith (ro ν) (last (F := F) (C := C) (C' := C') T key r.1 r.2.1.1.desk.book) r.2.2) fun y => ind y.1
  have := S.run P (s := (firstLeft, fun _ => none)) (t := (firstLeft, fun _ => none)) ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩ φ φ
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a b e => by
      have q : (last (F := F) (C := C) (C' := C') T key b.1 b.2.1.1.desk.book).Calls keyCell 0 :=
        zero_bind (by simpa using Prog.Calls.accepts (k := 0) (fun z => Prog.Calls.call_zero rfl 0) ..) fun _ => trivial
      simpa [φ, e.1, e.2.1] using (quiet_tabs q e.2.2).mean_fst_le (fun _ _ d => d.1) ind_le_one
  rw [one_mul, add_zero] at this
  simp only [whole, mean_lawWith_seq]
  exact (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).trans_le
    (this.trans_eq (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm)

theorem agree (g key) {ε} (G : Given X ε) (x : Move' F C C') : Over.Agree N X g key x := by
  cases x
  case read | start => exact simTouch lawTouch p F C C' X N g key ε _ G trivial
  case engine => exact simEngine valuesShown p F C C' X N g key ε _ G trivial
  case collect => exact simCollect valuesOut p F C C' X N g key ε _ G trivial
  case commit | «show» | late => exact simLate p F C C' X N g key ε _ G trivial
  all_goals exact simSmall p F C C' X N g key ε _ G trivial
theorem sim_le (hT : Reads T) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) {ε} (g) (G : Given X ε) :
    fixed g (gameLL T N X P) True ≤ fixed g (gameR T N X P) True := by
  rw [gameLL, gameR, fixed_bind, fixed_bind, fixed_sample, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun key _ => ?_
  rw [fixed_bind, fixed_bind, fixed_sample, mean_bind, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [whole, whole, fixed_bind, fixed_bind, Run.fixed_served, Run.fixed_served, mean_bind, mean_bind]
  have S : MoulinCores.Sim (Over.Rel X g key) (fun x s => fixed g (Over.host (lateLeft N X key) x s)) fun x s => fixed g (Over.host (right N X key) x s) := by
    rintro (z | x) l r R
    · simp only [Over.host, fixed_map]
      exact Coupled.map ((Coupled.refl _).mono (fun a b e => ⟨e, R⟩) le_rfl le_rfl)
    · exact agree N X g key G x l r R
  have := S.run (P w) (rel_first X g key) (fun r => mean (fixed g (last T key r.1 r.2.1.desk.book)) ind) (fun r => mean (fixed g (last T key r.1 r.2.2.1.book)) ind)
    (fun r => mean_le_one _ ind_le_one) fun a a' e => by
      simp only [last, e.1, hT a.2.1.desk.book a'.2.2.1.book (by rw [e.2.desks.book]), show a.2.1.desk.book.key = a'.2.2.1.book.key by rw [e.2.desks.book], le_refl]
  rwa [one_mul, add_zero] at this

theorem over_at (hT : Reads T) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) {k ε} (J : Joined X k ε) :
    onRunsAt T N X P ≤ Pr (gameAt (C := C) (C' := C') T N fun w => translate X (P w)) := by
  rw [left_normal, right_normal]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (((early_same T N X P).lazy_eq ν _ ▸ tables_le T N X P :).trans ?_)
  have z (g : (z : Z F C C') → ZV F C C' z) : fixed g (pure False : O F C C' Prop) True = 0 := by
    rw [fixed_pure]; exact PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : O F C C' Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Whole.lift ν (gameLL T N X P) (gameR T N X P) (pure False) (pure False) 1 0 fun g => by
    simpa [z] using sim_le T N X hT P g ⟨J.profile, J.rings, J.frame, J.rules, J.sets.2⟩
  simpa [z'] using this
theorem both_at (hT : Reads T) (P : Draws.W → F.MailPlayer C C' (Bytes × Sig)) {k h h' h'' m b ε} (J : Joined X k ε) (hP : ∀ w, MailCalls (P w) h h' h'' m b) :
    (real X.profile).Pr (playAt T N (F.mailPorts C C') P) ≤ F.error k h'' m + Pr (gameAt (C := C) (C' := C') T N fun w => translate X (through X (P w))) := by
  linarith [to_by T N programGood (fun _ F _ _ => setting_ok F) SeedEngine.realizes P J hP, over_at T N X hT (fun w => through X (P w)) J]

omit [Draws] in
theorem toBatches : ToBatches := by
  intro p F C C' X N T k h h' h'' m b ε hT J
  refine ⟨fun P hP => ?_, fun s P hP => ?_⟩
  · have := @both_at exactDraws p F C C' T N X hT (fun _ => P) k h h' h'' m b ε J fun _ => hP
    have e (key υ) : played (exactNoise 17 p.dev · 0) N (F.mailPorts C C') key υ P =
        P.serve (@Swap.hosting exactDraws p F C C' _ _ _ _ _ N (F.mailPorts C C') key υ) {} := by
      refine congrArg (fun g => Prog.serve g P ({} : F.Home)) (funext₂ ?_)
      rintro (z | x) t
      · rfl
      · cases x
        case commit j a =>
          simp only [Swap.hosting, turn_exact, turnWith, turn, Mine.noise, Mine.shares, exactNoise, Option.elim_some, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]
        all_goals rfl
    have a : playBut (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) T (fun _ => P) =
        @playAt exactDraws p F C C' T N _ _ _ _ _ (F.mailPorts C C') fun _ => P := by
      simp only [playBut, playAt, e]; rfl
    have e' (key) (A : Wire.Player F.R (Bytes × Sig)) : A.serve (@gameCode p F C C' N exactDraws key) ({}, {}) = Clerk.played C C'.1 N key A := by
      refine congrArg (fun g => Prog.serve g A _) (funext₂ ?_)
      rintro (z | x) t
      exacts [rfl, congrFun₂ (move_exact C C'.1 N key) x t]
    have c : (@gameAt exactDraws p F C C' T N fun _ => translate X (through X P)).Same (Three.Wire.but C C'.1 N T (translate X (through X P))) := by
      refine Prog.Same.right _ fun key => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
      rw [e']
    rw [a, ← MoulinCores.Hash.pr_same c]; exact this
  · have := @both_at (drawsBy s) p F C C' T N X hT P k h h' h'' m b ε J hP
    have e (key υ w) : played s N (F.mailPorts C C') key υ (P w) = (P w).serve (@Swap.hosting (drawsBy s) p F C C' _ _ _ _ _ N (F.mailPorts C C') key υ) {} := by
      refine congrArg (fun g => Prog.serve g (P w) ({} : F.Home)) (funext₂ ?_)
      rintro (z | x) t
      exacts [rfl, (congrFun₂ (turn_with N (F.mailPorts C C') s key υ) x t).symm]
    have a : playBut s N (F.mailPorts C C') (fun key => maskedKey key.2) T P = @playAt (drawsBy s) p F C C' T N _ _ _ _ _ (F.mailPorts C C') P := by
      simp only [playBut, playAt, e]; rfl
    have c (A : KeyShown → Wire.Player F.R (Bytes × Sig)) : @gameAt (drawsBy s) p F C C' T N A = Three.Wire.butShown C C'.1 N s T A := by
      unfold gameAt Three.Wire.butShown
      refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
      refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g (A w) _)) (funext₂ ?_)) rfl
      rintro (z | x) t
      exacts [rfl, congrFun₂ (move_with C C'.1 N s key) x t]
    rw [a, ← c]; exact this

end LateApproval.Three.Run
