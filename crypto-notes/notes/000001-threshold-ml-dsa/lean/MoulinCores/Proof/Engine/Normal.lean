import MoulinCores.Proof.Engine.First.StarPlan
import MoulinCores.Proof.Engine.Runs.Ports

/-! # Both games as one program under one family of random oracles -/
noncomputable section
namespace MoulinCores.Run
variable [D : Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
open scoped ENNReal
namespace Normal

section Tables
variable {Z Z' Q α τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}
/-- Two tables as one. -/
def join (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
theorem join_left [DecidableEq Z] [DecidableEq (Z ⊕ Z')] (T : Tab V) (T' : Tab V') (z : Z) (v) : join (update T z v) T' = update (join T T') (.inl z) v := by
  funext y; rcases y with y | y
  · by_cases h : y = z
    · subst h; simp [join]
    · rw [update_of_ne (by simpa using h)]; exact update_of_ne h _ _
  · rw [update_of_ne (by simp)]; rfl
theorem join_right [DecidableEq Z'] [DecidableEq (Z ⊕ Z')] (T : Tab V) (T' : Tab V') (z : Z') (v) : join T (update T' z v) = update (join T T') (.inr z) v := by
  funext y; rcases y with y | y
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : y = z
    · subst h; simp [join]
    · rw [update_of_ne (by simpa using h)]; exact update_of_ne h _ _
variable (ν' : (z : Z') → PMF (V' z)) (g : (x : Q) → τ → PMF (R x × τ))
theorem keeps_inl (x : Q) (T : Tab V') (t : τ) : under g (keeps ν') (.inl x) (T, t) = (g x t).map fun r => (r.1, T, r.2) := by
  show (lawWith g ((·, T) <$> call x) t).map _ = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_inr (z : Z') (T : Tab V') (t : τ) : under g (keeps ν') (.inr z) (T, t) = (ro ν' z T).map fun r => (r.1, r.2, t) := by
  rcases h : T z with _ | v
  · rw [ro_none ν' h, PMF.map_comp]
    simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some ν' h, PMF.pure_map]
    simp only [under, keeps, h]; exact PMF.pure_map ..
theorem mean_aside (c : Prog (Q ⊕ Z') (Two R V') α) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g (aside ν' c) t) φ = mean (lawWith (under g (keeps ν')) c (fun _ => none, t)) fun r => φ (r.1, r.2.2) := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve]
end Tables

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type}
/-- The three tables as one. -/
def J (a : Tab (Hash.Ans (F.setting C C'))) (b : Tab fun _ : Bytes => Out) (c : Tab (Table.Val (R := F.rings))) : Tab (ZV F C C') :=
  join (join a b) c
variable (a : Tab (Hash.Ans (F.setting C C'))) (b : Tab fun _ : Bytes => Out) (c : Tab (Table.Val (R := F.rings)))
theorem roG (z) : ro ν (.inl (.inl z)) (J a b c) = (ro (Setting.Hash.law _) z a).map fun r => (r.1, J r.2 b c) := by
  rcases h : a z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inl (.inl z)) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [J, comp]; rw [join_left, join_left]; congr!)
  · rw [ro_some _ h, ro_some ν (z := .inl (.inl z)) h, PMF.pure_map]
theorem roH (z) : ro ν (.inl (.inr z)) (J a b c) = (ro (fun _ => unif Out) z b).map fun r => (r.1, J a r.2 c) := by
  rcases h : b z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inl (.inr z)) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [J, comp]; rw [@join_right _ _ _ _ _ (fun _ _ => propDecidable _), join_left]; congr!)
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
theorem onWith (x : With (R := F.rings) Bytes (fun _ => Out) α) :
    lawWith (ro ν) (x.via fun | .inl z => hashed (Q := (F.setting C C').Hash) (A := Hash.Ans _) z | .inr z => look z) (J a b c) =
    (lawWith (under (ro fun _ => unif Out) (keeps Table.law)) x (c, b)).map fun r => (r.1, J a r.2.2 r.2.1) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun s : _ × _ => J a s.2 s.1) (fun z s => ?_) x (c, b)).symm
  rcases z with z | z
  · rw [keeps_inl, PMF.map_comp]; exact (by rw [hashed, lawWith_call, roH]; rfl : lawWith (ro ν) (hashed z) _ = _).symm
  · rw [keeps_inr, PMF.map_comp]; exact (by rw [look, lawWith_call, roT]; rfl : lawWith (ro ν) (look z) _ = _).symm
theorem J_none : J (F := F) (C := C) (C' := C') (fun _ => none) (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; rcases z with (z | z) | z <;> rfl

/-! ## The left side -/
/-- The code that answers the calls of honest code by the functionality. -/
def runsCode : (x : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.rings) → (F.setting C C').Func →
    O F C C' (Two (Two (Both.Ans _) fun _ => Out) Table.Val x × (F.setting C C').Func)
  | .inl (.inl (.inl u)), f => port (user X.profile u f)
  | .inl (.inl (.inr z)), f => port (adv X z f)
  | .inl (.inr z), f => (·, f) <$> hashed z
  | .inr z, f => (·, f) <$> look z
theorem serveRuns_eq (x : F.Code (F.setting C C').Both (Both.Ans _) α) (f) : serveRuns X x f = x.serve (runsCode X) f := by
  rfl
theorem runs_abs (x : F.Code (F.setting C C').Both (Both.Ans _) α) (f) :
    (lawWith (under (under (under (ro (Setting.Hash.law _)) (starCode X)) (keeps fun _ => unif Out)) (keeps Table.law)) x (c, b, f, a)).map
      (fun r => (r.1, r.2.2.2.1, J r.2.2.2.2 r.2.2.1 r.2.1)) = lawWith (under (ro ν) (runsCode X)) x (f, J a b c) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.2.1, J s.2.2.2 s.2.1 s.1)) (fun z s => ?_) x (c, b, f, a)
  obtain ⟨c, b, f, a⟩ := s
  rcases z with ((u | z) | z) | z
  · rw [keeps_inl, keeps_inl]
    simp only [under, runsCode, portG, PMF.map_comp, starCode]; rfl
  · rw [keeps_inl, keeps_inl]
    simp only [under, runsCode, portG, PMF.map_comp, starCode]; rfl
  · rw [keeps_inl, keeps_inr]
    simp only [under, runsCode, lawWith_map, hashed, lawWith_call, PMF.map_comp]; rw [roH, PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [under, runsCode, lawWith_map, look, lawWith_call, PMF.map_comp]; rw [roT, PMF.map_comp]; rfl

/-- The code of a host. -/
def hostCode {σ : Type} (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p) :
    (x : Q F C C') → σ → O F C C' (QV F C C' x × σ)
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => k x s
  | .inr _, s => pure (((book s).key, (book s).signed), s)
theorem host_eq {σ : Type} (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p) :
    Over.host k book = under (ro ν) (hostCode k book) := by
  rfl
theorem accepts_via {Q' : Type} {R' : Q' → Type} (h : Bytes → Prog Q' R' Out) (pk : PK) (msg : Bytes) (σ : Sig) :
    accepts h 55 pk msg σ = (accepts (call : Bytes → P Out) 55 pk msg σ).via h := by
  rw [via_accepts']; simp only [via_call]
theorem serve_hashes {Q' Q'' σ : Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : Bytes → Prog Q' R' Out) (g : Bytes → Prog Q'' R'' Out)
    (k : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (e : ∀ z s, (h z).serve k s = (·, s) <$> g z) (x : P α) (s : σ) :
    (x.via h).serve k s = (·, s) <$> x.via g := by
  rw [serve_via, ← serve_still]; congr 1; funext z s; exact e z s
/-- The chance beside a host, as the run of the adversary and then the last test. -/
theorem chance_eq {σ : Type} (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key)
    (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p) (s : σ) (T) :
    chance P key (Over.host k book) (s, T) = mean (lawWith (ro ν) (P.serve (fun x => hostCode k book (.inl x)) s) T) fun r =>
      mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashed) r.2) fun y =>
        ind (y.1 ∧ (book r.1.2).key ≠ none ∧ r.1.1.1 ∉ (book r.1.2).signed) := by
  have := mean_lawWith_serve (ro ν) (hostCode k book) (judged P key.pub.pk) s T fun r => ind r.1.1
  rw [chance, host_eq, ← this, judged, serve_seq, serve_via, mean_lawWith_seq]
  simp only [serve_call]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨⟨msg, σ'⟩, s'⟩, T'⟩ := r
  simp only [serve_seq, serve_call, hostCode, pure_bind]
  rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [serve_call]; rfl]
  simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]

theorem left_star {W : Type} (μ : PMF (Key × W)) (P : W → F.RunPlayer C C' (Bytes × Sig)) (t) :
    (mean (lawWith (under (ro (Setting.Hash.law _)) (starCode X)) (Swap.playOn (Draws.law p) N μ (F.runPorts C C') P) (first t, fun _ => none))
      fun r => ind r.1) = mean μ fun kw => chance (P kw.2) kw.1 (hostL N X kw.1) (({}, first t), fun _ => none) := by
  rw [Swap.playOn, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs X _ _ _ _ _))).trans ?_
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (runsCode X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [chance_eq, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 2
  · congr 1; funext x s
    rcases x with z | x
    · simp only [Swap.hosting, serve_map, hashed, serve_call, runsCode, Functor.map_map]; rfl
    · rw [← serveRuns_eq]; rfl
  · funext r
    obtain ⟨⟨⟨msg, σ'⟩, s', f⟩, T'⟩ := r
    simp only [serve_seq]
    rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [hashed, serve_call]; rfl]
    simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]

theorem left_normal (s : StarLeft) (g : Given X) {W : Type} (μ : PMF (Key × W)) (P : W → F.RunPlayer C C' (Bytes × Sig)) :
    (func X.profile X.matching).Pr (Swap.playOn (Draws.law p) N μ (F.runPorts C C') P) = (mean μ fun kw => mean (unif _) fun τ =>
      mean (unif _) fun t => chance (P kw.2) kw.1 (@hostL (D.withTau F τ) p F C C' N X kw.1) (({}, first t), fun _ => none)).toReal := by
  rw [Env.Pr, ← mean_ind_true, s D p F C C' X g, mean_comm μ]
  refine congrArg _ (congrArg _ (funext fun τ => ?_))
  rw [mean_comm μ]
  exact congrArg _ (funext fun t => @left_star (D.withTau F τ) p F C C' N X W μ P t)

/-! ## The right side -/
/-- The code that answers the translator by the game on ideal batches. -/
def wireCode (key : Key) : (x : (Bytes ⊕ Wire.Move F.rings) ⊕ (F.setting C C').Hash) → Wire.State (R := F.rings) →
    O F C C' (Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _) x × Wire.State (R := F.rings))
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => (Draws.move C C'.1 N key x s).via fun | .inl z => hashed z | .inr z => look z
  | .inr z, s => (·, s) <$> port (call z)
theorem serveWire_eq (key : Key) (x : F.Relay C C' α) (w) : serveWire N key x w = x.serve (wireCode N key) w := rfl
/-- The host of the game on ideal batches. -/
def gameCode (key : Key) : (x : Bytes ⊕ Wire.Move F.rings) → Wire.State (R := F.rings) →
    With (R := F.rings) Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Wire.State (R := F.rings))
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => Draws.move C C'.1 N key x s
theorem wire_abs (key : Key) (x : F.Relay C C' α) (w) :
    (lawWith (under (under (under (ro fun _ => unif Out) (keeps Table.law)) (gameCode (C := C) (C' := C') N key)) (keeps (Setting.Hash.law _))) x
      (a, w, c, b)).map (fun r => (r.1, r.2.2.1, J r.2.1 r.2.2.2.2 r.2.2.2.1)) = lawWith (under (ro ν) (wireCode N key)) x (w, J a b c) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.1, J s.1 s.2.2.2 s.2.2.1)) (fun z s => ?_) x (a, w, c, b)
  obtain ⟨a, v, c, b⟩ := s
  rcases z with (z | z) | z
  · rw [keeps_inl, under, gameCode, lawWith_map, lawWith_call, keeps_inl]
    simp only [under, wireCode, lawWith_map, hashed, lawWith_call, PMF.map_comp]; rw [roH, PMF.map_comp]; rfl
  · rw [keeps_inl, under, gameCode]
    conv_rhs => rw [under, wireCode, onWith]
    simp only [PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [under, wireCode, lawWith_map, portG, lawWith_call, PMF.map_comp]; rfl

/-- The game on ideal batches, in the same form. -/
def gameBy {W : Type} (μ : PMF (Key × W)) (A : W → Wire.Player F.rings (Bytes × Sig)) : P Prop := do
  let kw ← sample μ
  let r ← aside Table.law ((A kw.2).serve (gameCode (C := C) (C' := C') N kw.1) ({}, {}, 0))
  pure ((← accepts call 55 kw.1.pub.pk r.1.1 r.1.2) ∧ r.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.book.signed)
theorem right_normal {W : Type} (μ : PMF (Key × W)) (P : W → F.RunPlayer C C' (Bytes × Sig)) :
    Pr (gameBy (C := C) (C' := C') N μ fun w => translate N X (P w)) = (mean μ fun kw =>
      chance (P kw.2) kw.1 (Core.hostT N X kw.1) (firstRight, fun _ => none)).toReal := by
  rw [Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map, gameBy, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ⟨key, u⟩ => ?_))
  rw [mean_lawWith_seq, mean_aside]
  rw [mean_lawWith_serve]
  rw [Frame.translate, mean_lawWith_map, mean_aside]
  let φ (r : ((Bytes × Sig) × F.Copy C C') × Wire.State (R := F.rings) × Tab (ZV F C C')) : ℝ≥0∞ :=
    mean (lawWith (ro ν) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashed) r.2.2) fun y =>
      ind (y.1 ∧ r.2.1.1.book.key ≠ none ∧ r.1.1.1 ∉ r.2.1.1.book.signed)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (wire_abs N _ _ _ key _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, ⟨W, V⟩, c, b⟩ := r
    simp only [φ, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure]
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (wireCode N key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [chance_eq, serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, Frame.relay, serve_call, wireCode, Functor.map_map]; rfl
  · rw [← serveWire_eq]; rfl

/-- The step from the functionality to ideal batches, for each sampler and each value that is shown first. -/
theorem over_by (s : StarLeft) (b : ∀ D, @StepLeft D) (c : ∀ D, @StepSim D) (d : ∀ D, @StepRight D) (e : TauPlain) (g : Given X) {W : Type}
    (μ : PMF (Key × W)) (P : W → F.RunPlayer C C' (Bytes × Sig)) :
    (func X.profile X.matching).Pr (Swap.playOn (Draws.law p) N μ (F.runPorts C C') P) ≤ Pr (gameBy (C := C) (C' := C') N μ fun w => translate N X (P w)) := by
  rw [left_normal N X s g, right_normal]
  refine ENNReal.toReal_mono (mean_ne_top _ fun kw => (mean_mono _ fun _ _ => ind_le_one _).trans (mean_const _ _).le) (mean_mono _ fun kw _ => ?_)
  rw [← e p F C C' X N kw.1 (P kw.2) g]
  exact mean_mono _ fun τ _ => @chance_le (D.withTau F τ) (b _) (c _) (d _) p F C C' X N (P kw.2) kw.1 g
end Normal

end MoulinCores.Run
