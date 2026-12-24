import OutsideTables.Proof.Engine.Over.Plan
import MoulinTables.Proof.Engine.Normal

/-! # Both games as one program under one family of random oracles -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores (Blur)
open MoulinTables.Run.Normal (join join_left join_right keeps_inl keeps_inr mean_aside accepts_via serve_hashes)
open scoped ENNReal
namespace Normal

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C') {α : Type}
/-- The three tables as one. -/
def J (a : Tab (Hash.Ans (F.setting C C'))) (b : Tab fun _ : Bytes => Out) (c : Tab (Table.Val (R := F.R))) : Tab (ZV F C C') :=
  join (join a b) c
variable (a : Tab (Hash.Ans (F.setting C C'))) (b : Tab fun _ : Bytes => Out) (c : Tab (Table.Val (R := F.R)))
theorem roG (z) : ro ν (.inl (.inl z)) (J a b c) = (ro (Setting.Hash.law _) z a).map fun r => (r.1, J r.2 b c) := by
  rcases h : a z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inl (.inl z)) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [J, comp]; rw [join_left, join_left]; congr!)
  · rw [ro_some _ h, ro_some ν (z := .inl (.inl z)) h, PMF.pure_map]
theorem roH (z) : ro ν (.inl (.inr z)) (J a b c) = (ro (fun _ => unif Out) z b).map fun r => (r.1, J a r.2 c) := by
  rcases h : b z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inl (.inr z)) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [J, comp]; rw [@join_right _ _ _ _ (fun _ _ => propDecidable _) (fun _ _ => propDecidable _),
      @join_left _ _ _ _ (fun _ _ => propDecidable _) (fun _ _ => propDecidable _)])
  · rw [ro_some _ h, ro_some ν (z := .inl (.inr z)) h, PMF.pure_map]
theorem roT (z) : ro ν (.inr z) (J a b c) = (ro Table.law z c).map fun r => (r.1, J a b r.2) := by
  rcases h : c z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inr z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [J, comp]; rw [join_right]; congr!)
  · rw [ro_some _ h, ro_some ν (z := .inr z) h, PMF.pure_map]
theorem portG (x : Prog (F.setting C C').Hash (Hash.Ans _) α) :
    lawWith (ro ν) (port (F := F) x) (J a b c) = (lawWith (ro (Setting.Hash.law _)) x a).map fun r => (r.1, J r.2 b c) := by
  rw [port, lawWith_via]
  exact (lawWith_abs (fun a => J a b c) (fun z a => by rw [lawWith_call, roG]) x a).symm
theorem onH (x : P α) : lawWith (ro ν) (x.via (hashed (F := F) (Q := (F.setting C C').Hash) (A := Hash.Ans _))) (J a b c) =
    (lawWith (ro fun _ => unif Out) x b).map fun r => (r.1, J a r.2 c) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun b => J a b c) (fun z b => by rw [hashed, lawWith_call, roH]) x b).symm
theorem onWith (x : With F.R Bytes (fun _ => Out) α) :
    lawWith (ro ν) (x.via fun | .inl z => hashed (Q := (F.setting C C').Hash) (A := Hash.Ans _) z | .inr z => look z) (J a b c) =
    (lawWith (Common.under (ro fun _ => unif Out) (keeps Table.law)) x (c, b)).map fun r => (r.1, J a r.2.2 r.2.1) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun s : _ × _ => J a s.2 s.1) (fun z s => ?_) x (c, b)).symm
  rcases z with z | z
  · rw [keeps_inl, PMF.map_comp]; exact (by rw [hashed, lawWith_call, roH]; rfl : lawWith (ro ν) (hashed z) _ = _).symm
  · rw [keeps_inr, PMF.map_comp]; exact (by rw [look, lawWith_call, roT]; rfl : lawWith (ro ν) (look z) _ = _).symm
theorem J_none : J (F := F) (C := C) (C' := C') (fun _ => none) (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; rcases z with (z | z) | z <;> rfl
theorem lazy_true (x : O F C C' Prop) (T) : lazy ν x T True = mean (lawWith (ro ν) x T) fun r => ind r.1 := by
  rw [← mean_ind_true, Blur.lazy_ro, mean_map]
/-- The code that answers the adversary. -/
def hostCode {σ : Type} (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ)) :
    (x : Bytes ⊕ Move' F C C') → σ → O F C C' (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) x × σ)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => k x s
theorem whole_eq {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key)
    (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ)) (book : σ → Book p) (won) (s : σ) (T) :
    mean (lawWith (ro ν) (Over.whole P key k book won s) T) (fun r => ind r.1) = mean (lawWith (ro ν) (P.serve (hostCode k) s) T) fun r =>
      mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashed) r.2) fun y =>
        ind (won r.1.2 (y.1 ∧ (book r.1.2).key ≠ none ∧ r.1.1.1 ∉ (book r.1.2).signed)) := by
  rw [Over.whole, mean_lawWith_seq]
  congr 1
  funext r
  rw [accepts_via]
  simp only [mean_lawWith_seq, mean_lawWith_pure]

/-! ## The left side -/
variable [Draws]
/-- The code that answers the calls of honest code by the functionality. -/
def runsCode : (x : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R) → (F.setting C C').Func →
    O F C C' (Two (Two (Both.Ans _) fun _ => Out) Table.Val x × (F.setting C C').Func)
  | .inl (.inl (.inl u)), f => port (user X.profile u f)
  | .inl (.inl (.inr z)), f => port (adversary matching z f)
  | .inl (.inr z), f => (·, f) <$> hashed z
  | .inr z, f => (·, f) <$> look z
theorem serveRuns_eq (x : F.Code (F.setting C C').Both (Both.Ans _) α) (f) : serveRuns X x f = x.serve (runsCode X) f := by
  rfl
/-- The functionality as code on its hash. -/
def bothCode : (x : (F.setting C C').Both) → (F.setting C C').Func → Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func)
  | .inl c => user X.profile c | .inr c => adversary matching c
theorem func_answer : (func X.profile matching).answer = Common.under (ro (Setting.Hash.law _)) (bothCode X) := by
  unfold func; dsimp only; congr 1; funext x; rcases x with x | x <;> rfl
theorem runs_abs (x : F.Code (F.setting C C').Both (Both.Ans _) α) (f) :
    (lawWith (Common.under (Common.under (Common.under (ro (Setting.Hash.law _)) (bothCode X)) (keeps fun _ => unif Out)) (keeps Table.law)) x (c, b, f, a)).map
      (fun r => (r.1, r.2.2.2.1, J r.2.2.2.2 r.2.2.1 r.2.1)) = lawWith (Common.under (ro ν) (runsCode X)) x (f, J a b c) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.2.1, J s.2.2.2 s.2.1 s.1)) (fun z s => ?_) x (c, b, f, a)
  obtain ⟨c, b, f, a⟩ := s
  rcases z with ((u | z) | z) | z
  · rw [keeps_inl, keeps_inl]
    simp only [Common.under, runsCode, portG, PMF.map_comp, bothCode]; rfl
  · rw [keeps_inl, keeps_inl]
    simp only [Common.under, runsCode, portG, PMF.map_comp, bothCode]; rfl
  · rw [keeps_inl, keeps_inr]
    simp only [Common.under, runsCode, lawWith_map, hashed, lawWith_call, PMF.map_comp]; rw [roH, PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [Common.under, runsCode, lawWith_map, look, lawWith_call, PMF.map_comp]; rw [roT, PMF.map_comp]; rfl

theorem trimmed_false {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key υ x s) :
    trimmed Cs cap false E key υ x s = turnBy Cs cap E key υ x s := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | x | _
  case late => cases x <;> rfl
  all_goals rfl
theorem left_normal (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : onRunsBy Cs cap X P = (lazy ν (gameL Cs cap X false Or P) (fun _ => none) True).toReal := by
  have e : onRunsBy Cs cap X P = (mean (unif (F.Dg → F.Sources × F.Values)) fun t =>
      mean (lawWith (Common.under (ro (Setting.Hash.law _)) (bothCode X))
      (playBy Cs cap (F.runPorts C C') P) (first t, fun _ => none)) fun r => ind r.1).toReal := by
    rw [onRunsBy, Env.pr_eq_mean, func_answer]
    exact congrArg ENNReal.toReal ((mean_bind _ _ _).trans (congrArg _ (funext fun t => (mean_map _ _ _).trans (mean_pure _ _))))
  rw [e, lazy_true, gameL]
  simp only [mean_lawWith_sample_seq]
  refine congrArg _ (Eq.trans ?_ ((mean_comm _ _ _).trans (congrArg _ (funext fun key => (mean_comm _ _ _).trans (congrArg _ (funext fun w => mean_comm _ _ _))))))
  refine congrArg _ (funext fun t => ?_)
  rw [playBy, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs X _ _ _ _ _))).trans ?_
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (runsCode X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun υ => ?_)
  rw [whole_eq, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 2
  · congr 1; funext x s
    rcases x with z | x
    · simp only [serve_map, hashed, serve_call, runsCode, hostCode, Functor.map_map]
    · rw [← serveRuns_eq]; simp only [hostCode, Over.left, trimmed_false]
  · funext r
    obtain ⟨⟨⟨msg, σ'⟩, s', f⟩, T'⟩ := r
    simp only [serve_seq]
    rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [hashed, serve_call]; rfl]
    simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]

/-! ## The right side -/
/-- The code that answers the translator by the game on ideal batches. -/
def wireCode (key : Key) : (x : (Bytes ⊕ Wire.Move F.R) ⊕ (F.setting C C').Hash) → Desk F.R × Vault p →
    O F C C' (Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _) x × Desk F.R × Vault p)
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => (moveBy C C'.1 Cs cap key x s).via fun | .inl z => hashed z | .inr z => look z
  | .inr z, s => (·, s) <$> port (call z)
theorem serveWire_eq (key : Key) (x : F.Relay C C' α) (w) : serveWire Cs cap key x w = x.serve (wireCode Cs cap key) w := rfl
/-- The host of the game on ideal batches. -/
def gameCode (key : Key) : (x : Bytes ⊕ Wire.Move F.R) → Desk F.R × Vault p →
    With F.R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk F.R × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => moveBy C C'.1 Cs cap key x s
theorem wire_abs (key : Key) (x : F.Relay C C' α) (w) :
    (lawWith (Common.under (Common.under (Common.under (ro fun _ => unif Out) (keeps Table.law)) (gameCode (C := C) (C' := C') Cs cap key)) (keeps (Setting.Hash.law _))) x
      (a, w, c, b)).map (fun r => (r.1, r.2.2.1, J r.2.1 r.2.2.2.2 r.2.2.2.1)) = lawWith (Common.under (ro ν) (wireCode Cs cap key)) x (w, J a b c) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.1, J s.1 s.2.2.2 s.2.2.1)) (fun z s => ?_) x (a, w, c, b)
  obtain ⟨a, v, c, b⟩ := s
  rcases z with (z | z) | z
  · rw [keeps_inl, Common.under, gameCode, lawWith_map, lawWith_call, keeps_inl]
    simp only [Common.under, wireCode, lawWith_map, hashed, lawWith_call, PMF.map_comp]; rw [roH, PMF.map_comp]; rfl
  · rw [keeps_inl, Common.under, gameCode]
    conv_rhs => rw [Common.under, wireCode, onWith]
    simp only [PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [Common.under, wireCode, lawWith_map, portG, lawWith_call, PMF.map_comp]; rfl
theorem game_eq (A : Draws.W → Wire.Player F.R (Bytes × Sig)) : gameBy C C'.1 Cs cap A = (do
    let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key)
    let r ← aside Table.law ((A w).serve (gameCode (C := C) (C' := C') Cs cap key) ({}, {}))
    pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.book.signed)) := by
  rw [gameBy]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
  congr 3
  funext x s; rcases x with x | x <;> rfl

theorem right_normal (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) :
    Pr (gameBy C C'.1 Cs cap fun w => Frame.translate X (P w)) = (lazy ν (gameR Cs cap X P) (fun _ => none) True).toReal := by
  rw [game_eq, lazy_true, gameR, Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun key => ?_))
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_lawWith_seq, mean_aside]
  rw [mean_lawWith_serve]
  rw [Frame.translate, mean_lawWith_map, mean_aside]
  let φ (r : ((Bytes × Sig) × F.Copy C C') × (Desk F.R × Vault p) × Tab (ZV F C C')) : ℝ≥0∞ :=
    mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashed) r.2.2) fun y =>
      ind (y.1 ∧ r.2.1.1.book.key ≠ none ∧ r.1.1.1 ∉ r.2.1.1.book.signed)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (wire_abs Cs cap _ _ _ key _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, ⟨W, V⟩, c, b⟩ := r
    simp only [φ, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure]
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (wireCode Cs cap key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [whole_eq, serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, Frame.relay, serve_call, wireCode, hostCode, Functor.map_map]
  · rw [← serveWire_eq]; rfl
end Normal

theorem normal [Draws] : Normal := fun _ _ _ _ Cs cap X P => ⟨Normal.left_normal Cs cap X P, Normal.right_normal Cs cap X P⟩

end OutsideTables.Run
