import MoulinCores.Proof.Engine.First.Client
import MoulinCores.Proof.Engine.First.StarPlan
import MoulinCores.Proof.Engine.Normal
import MoulinCores.Proof.Joined.FirstKind

/-! # The games of the first kind as code on one family of oracles -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core Normal
open scoped ENNReal
variable [D : Draws]
namespace Client
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {α σ : Type} (T : Tab (ZV F C C')) (t : Tab (Wire.First.Table.Val (R := F.rings)))
theorem ro_left (z) : ro law (.inl z) (join T t) = (ro ν z T).map fun r => (r.1, join r.2 t) := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none law (z := .inl z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (by
      have := (@join_left _ _ _ _ _ (fun _ _ => propDecidable _) (fun _ _ => propDecidable _) T t z (some v)).symm
      simp only [comp]; convert this using 2))
  · rw [ro_some _ h, ro_some law (z := .inl z) h, PMF.pure_map]
theorem ro_right (z) : ro law (.inr z) (join T t) = (ro Wire.First.Table.law z t).map fun r => (r.1, join T r.2) := by
  rcases h : t z with _ | v
  · rw [ro_none _ h, ro_none law (z := .inr z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [comp]; rw [join_right]; congr!)
  · rw [ro_some _ h, ro_some law (z := .inr z) h, PMF.pure_map]
theorem up_joined (x : O F C C' α) : lawWith (ro law) (up x) (join T t) = (lawWith (ro ν) x T).map fun r => (r.1, join r.2 t) := by
  rw [up, lawWith_via]
  exact (lawWith_abs (fun T => join T t) (fun z T => by rw [lawWith_call, ro_left]) x T).symm
theorem join_none (k) : join (fun _ => none : Tab (ZV F C C')) (update (fun _ => none) .tagKeys (some k)) = tables k := by
  rw [join_right, tables]; congr!; rename_i z; rcases z with z | z <;> rfl
/-- The chance as one run. -/
theorem wins_eq (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k) (won : σ → Bytes → Prop) (s : σ) (T : Tab (YV F C C')) :
    wins P key k won s T = mean (lawWith (ro law) (P.serve k s >>= fun r =>
      (accepts call 55 key.pub.pk r.1.1 r.1.2).via hashY >>= fun b => pure (b ∧ won r.2 r.1.1)) T) fun r => ind r.1 := by
  simp only [wins, mean_lawWith_seq, mean_lawWith_pure]
/-- The tag keys may be drawn first. -/
theorem wins_early (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k) (won : σ → Bytes → Prop) (s : σ) :
    wins P key k won s (fun _ => none) = mean (unif _) fun k₀ => wins P key k won s (tables k₀) := by
  simp only [wins_eq]
  refine (ro_early law (.inr .tagKeys) _ _ rfl (φ := fun r => ind r.1) fun _ _ _ => rfl).trans ?_
  congr!; rw [tables]; congr!

/-! ## The client over a service -/
theorem odds_eq (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p)
    (e : (x : Extra F) → σ → O F C C' (x.Reply × σ)) (fin : σ → Prop) (hf : ∀ s, e .fine s = pure (fin s, s)) (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k₀) (s : σ) :
    Core.odds (caller panel N P key k₀) (wider (Over.host k book) e) (s, fun _ => none) =
      wins P key (upon panel N key (service k book e)) (fun u msg => (Won (book u.2) msg ∧ ¬ u.1.lost) ∧ fin u.2) ({}, s) (tables k₀) := by
  have ab (x : Code F C C' Prop) (t s T) : (lawWith (under (wider (Over.host k book) e) (keeps Wire.First.Table.law)) x (t, s, T)).map
      (fun r => (r.1, r.2.2.1, join r.2.2.2 r.2.1)) = lawWith (under (ro law) (service k book e)) x (s, join T t) := by
    refine lawWith_abs (fun u : _ × _ × _ => (u.2.1, join u.2.2 u.1)) (fun z u => ?_) x (t, s, T)
    obtain ⟨t, s, T⟩ := u
    rcases z with (((z | z) | z) | z) | z
    · rw [keeps_inl]
      simp only [wider, Over.host, under, service, lawWith_map, hashed, hashY, lawWith_call, PMF.map_comp]; rw [ro_left, PMF.map_comp]; rfl
    · rw [keeps_inl]
      simp only [wider, Over.host, under, service, up_joined, PMF.map_comp]; rfl
    · rw [keeps_inl]
      simp only [wider, Over.host, under, service, lawWith_pure, PMF.pure_map]
    · rw [keeps_inl]
      simp only [wider, under, service, up_joined, PMF.map_comp]; rfl
    · rw [keeps_inr]
      simp only [under, service, lawWith_map, lawWith_call, PMF.map_comp]; rw [ro_right, PMF.map_comp]; rfl
  rw [Core.odds, caller, mean_lawWith_map, mean_lawWith_serve]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (ab _ _ _ _))).trans ?_
  rw [join_none]
  refine (mean_lawWith_serve (ro law) (service k book e) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [wins, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 1
  funext r
  obtain ⟨⟨⟨msg, σ'⟩, m, s'⟩, T'⟩ := r
  simp only [serve_seq, extra, core, serve_call, service, pure_bind, hf, up, via_pure]
  rw [accepts_via, serve_hashes _ hashY _ fun z s => by rw [hashC, core, serve_call]; rfl]
  simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure, Won]
theorem odds_left (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k₀ f) : Core.odds (caller panel N P key k₀) (coreL N X key) (({}, f), fun _ => none) =
    wins P key (codeB panel N X key) (fun s msg => Won s.2.1.desk.book msg ∧ ¬ s.1.lost) ({}, {}, f) (tables k₀) :=
  (odds_eq panel N _ _ _ (fun _ => True) (fun _ => rfl) P key k₀ _).trans (by simp only [and_true]; rfl)
theorem odds_right (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k₀) : Core.odds (caller panel N P key k₀) (coreT N X key) startR =
    wins P key (codeC panel N X key) (fun s msg => (Won s.2.1.2.1.book msg ∧ ¬ s.1.lost) ∧ Fine s.2.1.1 s.2.1.2.1) ({}, startR.1) (tables k₀) := by
  have : Core.beside (hostT N X key) = Over.host (movesT N X key) (·.1.2.1.book) := by
    funext x u
    rcases x with (z | x) | z <;> simp only [Core.beside, Over.host, under, movesT, lawWith_map, lawWith_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  rw [coreT, this]; exact odds_eq panel N _ _ (extraT N key) (fun s : Core.Right F C C' => Fine s.1.1 s.1.2.1) (fun _ => rfl) P key k₀ _

/-! ## The left side -/
/-- The code that answers the calls of honest code by the functionality. -/
def runsA : (x : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.First.Table F.rings) → (F.setting C C').Func →
    W F C C' (Two (Two (Both.Ans _) fun _ => Out) Wire.First.Table.Val x × (F.setting C C').Func)
  | .inl (.inl (.inl u)), f => up (port (user X.profile u f))
  | .inl (.inl (.inr z)), f => up (port (adv X z f))
  | .inl (.inr z), f => (·, f) <$> hashY z
  | .inr z, f => (·, f) <$> call (R := YV F C C') (.inr z)
theorem left_form {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → First.RunPlayer F C C' (Bytes × Sig)) (f) :
    mean (lawWith (under (ro (Setting.Hash.law _)) (starCode X)) (First.play panel N (D.law p) (First.runPorts F C C') show' P) (f, fun _ => none))
      (fun r => ind r.1) = mean (ideal Stock.key) fun key => mean (show' key.2.1) fun w => mean (unif _) fun k₀ =>
        wins (P w) key (codeA panel N X key) (fun s => Won s.1.base.desk.book) ({}, f) (tables k₀) := by
  have ab (x : First.Code F (F.setting C C').Both (Both.Ans _) Prop) (a b t f) :
      (lawWith (under (under (under (ro (Setting.Hash.law _)) (starCode X)) (keeps fun _ => unif Out)) (keeps Wire.First.Table.law)) x (t, b, f, a)).map
        (fun r => (r.1, r.2.2.2.1, join (J r.2.2.2.2 r.2.2.1 fun _ => none) r.2.1)) =
      lawWith (under (ro law) (runsA X)) x (f, join (J a b fun _ => none) t) := by
    refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.2.1, join (J s.2.2.2 s.2.1 fun _ => none) s.1)) (fun z s => ?_) x (t, b, f, a)
    obtain ⟨t, b, f, a⟩ := s
    rcases z with ((u | z) | z) | z
    · rw [keeps_inl, keeps_inl]
      simp only [under, runsA, up_joined, portG, PMF.map_comp, starCode]; rfl
    · rw [keeps_inl, keeps_inl]
      simp only [under, runsA, up_joined, portG, PMF.map_comp, starCode]; rfl
    · rw [keeps_inl, keeps_inr]
      simp only [under, runsA, lawWith_map, hashY, lawWith_call, PMF.map_comp]; rw [ro_left, roH, PMF.map_comp, PMF.map_comp]; rfl
    · rw [keeps_inr]
      simp only [under, runsA, lawWith_map, lawWith_call, PMF.map_comp]; rw [ro_right, PMF.map_comp]; rfl
  rw [First.play, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (ab _ _ _ _ _))).trans ?_
  rw [J_none, show join (fun _ => none : Tab (ZV F C C')) (fun _ => none) = fun _ => none from funext fun z => by rcases z with z | z <;> rfl]
  refine (mean_lawWith_serve (ro law) (runsA X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  rw [← wins_early, wins, serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  congr 2
  · congr 1; funext x s
    rcases x with z | x
    · simp only [serve_map, First.outer, serve_call, runsA, Functor.map_map]; rfl
    · rfl
  · funext r
    obtain ⟨⟨⟨msg, σ'⟩, s', f⟩, T'⟩ := r
    simp only [serve_seq]
    rw [accepts_via, serve_hashes _ hashY _ fun z s => by rw [First.outer, serve_call]; rfl]
    simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure, Won]

/-! ## The right side -/
variable [E : FirstDraws]
def runsE (key : Key) : (x : (Bytes ⊕ Wire.First.Move F.rings) ⊕ (F.setting C C').Hash) → Wire.First.State F.rings →
    W F C C' (Two (Two (fun _ => Out) Wire.First.Move.Reply) (Hash.Ans _) x × Wire.First.State F.rings)
  | .inl (.inl z), g => (·, g) <$> hashY z
  | .inl (.inr x), g => onFirst (E.move panel C C'.1 N key x g)
  | .inr z, g => (·, g) <$> call (R := YV F C C') (.inl (.inl (.inl z)))
omit E in
theorem onFirst_law (x : Wire.First.Code F.rings α) (a b) : lawWith (ro law) (onFirst (C := C) (C' := C') x) (join (J a b fun _ => none) t) =
    (lawWith (under (ro fun _ => unif Out) (keeps Wire.First.Table.law)) x (t, b)).map fun r => (r.1, join (J a r.2.2 fun _ => none) r.2.1) := by
  rw [onFirst, lawWith_via]
  refine (lawWith_abs (fun s : _ × _ => join (J a s.2 fun _ => none) s.1) (fun z s => ?_) x (t, b)).symm
  rcases z with z | z
  · rw [keeps_inl, PMF.map_comp]
    exact (by rw [hashY, lawWith_call, ro_left, roH, PMF.map_comp]; rfl : lawWith (ro law) (hashY z) _ = _).symm
  · rw [keeps_inr, PMF.map_comp]; exact (by rw [lawWith_call, ro_right]; rfl : lawWith (ro law) (call (R := YV F C C') (.inr z)) _ = _).symm
theorem right_form (key : Key) (P : First.RunPlayer F C C' (Bytes × Sig)) :
    mean (lawWith (ro fun _ => unif Out) (aside Wire.First.Table.law ((First.translate panel N X P).serve
      (Joined.FirstKind.hostOf (E.move panel C C'.1 N key)) {}) >>= Joined.FirstKind.ending key) fun _ => none) (fun r => ind r.1) =
      mean (unif _) fun k₀ => wins P key (codeE panel N X key) (fun s => Won s.2.desk.book) startG (tables k₀) := by
  have ab (x : First.Relay F C C' ((Bytes × Sig) × First.Copy F C C')) (a g t b) :
      (lawWith (under (under (under (ro fun _ => unif Out) (keeps Wire.First.Table.law)) (Joined.FirstKind.hostOf (E.move panel C C'.1 N key)))
        (keeps (Setting.Hash.law _))) x (a, g, t, b)).map (fun r => (r.1, r.2.2.1, join (J r.2.1 r.2.2.2.2 fun _ => none) r.2.2.2.1)) =
      lawWith (under (ro law) (runsE panel N key)) x (g, join (J a b fun _ => none) t) := by
    refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.1, join (J s.1 s.2.2.2 fun _ => none) s.2.2.1)) (fun z s => ?_) x (a, g, t, b)
    obtain ⟨a, g, t, b⟩ := s
    rcases z with (z | z) | z
    · rw [keeps_inl, under, Joined.FirstKind.hostOf, lawWith_map, lawWith_call, keeps_inl]
      simp only [under, runsE, lawWith_map, hashY, lawWith_call, PMF.map_comp]; rw [ro_left, roH, PMF.map_comp, PMF.map_comp]; rfl
    · rw [keeps_inl, under, Joined.FirstKind.hostOf]
      conv_rhs => rw [under, runsE, onFirst_law]
      simp only [PMF.map_comp]; rfl
    · rw [keeps_inr]
      simp only [under, runsE, lawWith_map, lawWith_call, PMF.map_comp]; rw [ro_left, roG, PMF.map_comp, PMF.map_comp]; rfl
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve, First.translate, mean_lawWith_map, mean_aside, ← wins_early]
  let φ (r : ((Bytes × Sig) × First.Copy F C C') × Wire.First.State F.rings × Tab (YV F C C')) : ℝ≥0∞ :=
    mean (lawWith (ro law) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashY) r.2.2) fun y => ind (y.1 ∧ Won r.2.1.desk.book r.1.1.1)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (ab _ _ _ _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, g, t, b⟩ := r
    have e : (accepts call 55 key.pub.pk msg σ').via (hashY (F := F) (C := C) (C' := C')) = up ((accepts call 55 key.pub.pk msg σ').via hashed) := by
      rw [up, via_via]; congr 1
    simp only [φ, e, up_joined, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure, Joined.FirstKind.ending, Won]
  rw [J_none, show join (fun _ => none : Tab (ZV F C C')) (fun _ => none) = fun _ => none from funext fun z => by rcases z with z | z <;> rfl]
  refine (mean_lawWith_serve (ro law) (runsE panel N key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [wins, serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, First.relay, serve_call, runsE, Functor.map_map]; rfl
  · rfl
end Client

end MoulinCores.Run
