import Ml87.Nilas.Proof.Steps.Core
import Ml87.Nilas.Proof.LateTools
-- A copy of `Nilas.Proof.Steps.LateBase` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The late box of all runs and the one-signer game at a fixed table -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

variable (P U) in
abbrev VBox := Veiled.Late (Handle P U) Seed Dig Pair (Label.Pd P.b)
variable (P U) in
/-- The handles of run `u`. -/
abbrev mine (u : ℕ) : Set (Handle P U) := {h | h.1.val = u}
theorem place_law (z : Priv I.PK P.b ⊕ Bytes) : (laws Point.law Veiled.Cell.law (place P I z)).map (cast' P I z) =
    laws Priv.law (fun _ => unif Out) z := by
  rcases z with x | y
  · cases x <;> exact PMF.map_id _
  · exact PMF.map_id _

/-! ## One law follows another -/
section Tracks
variable {α β α' β' γ : Type} {M : α → β → Prop} {bad : α → Prop}
/-- The left law is lost on bad values and matched by the right law on the others. -/
def Tracks (M : α → β → Prop) (bad : α → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ y, bad y → F y = 0) → (∀ y y', M y y' → F y ≤ F' y') → avg p F ≤ avg p' F'
theorem Tracks.pure {y y'} (h : M y y') : Tracks M bad (.pure y) (.pure y') := fun _ _ _ H => by
  rw [avg_pure, avg_pure]; exact H y y' h
theorem Tracks.lost {p : PMF α} {p' : PMF β} (h : ∀ y ∈ p.support, bad y) : Tracks M bad p p' := fun _ _ z _ =>
  ((avg_le_avg fun y hy => (z _ (h y hy)).le).trans (avg_const ..).le).trans zero_le
theorem Tracks.bind (q : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ y ∈ q.support, Tracks M bad (f y) (f' y)) :
    Tracks M bad (q.bind f) (q.bind f') := fun F F' z H => by
  rw [avg_bind', avg_bind']; exact avg_le_avg fun y hy => h y hy F F' z H
theorem Tracks.seq {M' : α' → β' → Prop} {bad' : α' → Prop} {p : PMF α'} {p' : PMF β'} {f : α' → PMF α} {f' : β' → PMF β}
    (h : Tracks M' bad' p p') (k : ∀ y y', M' y y' → Tracks M bad (f y) (f' y'))
    (l : ∀ y, bad' y → ∀ z ∈ (f y).support, bad z) : Tracks M bad (p.bind f) (p'.bind f') := fun F F' z H => by
  rw [avg_bind', avg_bind']
  exact h _ _ (fun y b => le_antisymm ((avg_le_avg fun x hx => (z _ (l y b x hx)).le).trans (avg_const ..).le) zero_le)
    fun y y' m => k y y' m F F' z H
end Tracks

/-! ## The left side -/
variable (g : Table P I) (u : ℕ) {α β : Type}
def left (p : Boxed P I U α) (b : VBox P U) : PMF (α × VBox P U) :=
  fixed g (p.serve (under Point.Ans (Veiled.lateHost (mine P U u))) b)
theorem left_pure (a : α) (b : VBox P U) : left g u (pure a) b = .pure (a, b) := rfl
theorem left_bind (p : Boxed P I U α) (f : α → Boxed P I U β) (b) :
    left g u (p >>= f) b = (left g u p b).bind fun y => left g u (f y.1) y.2 :=
  (congrArg (fixed g) (Law.serve_bind p f b)).trans (fixed_bind ..)
theorem left_map (p : Boxed P I U α) (f : α → β) (b) : left g u (f <$> p) b = (left g u p b).map fun y => (f y.1, y.2) :=
  left_bind g u p _ b
theorem left_call (c : BoxCall P U) (b) :
    left g u (toBoxCall P I U c) b = fixed (fun z => g (.inr z)) (Veiled.lateHost (mine P U u) c b) :=
  (congrArg (fixed g) (bind_pure _)).trans (fixed_second ..)
theorem fixed_read (b : VBox P U) (p) : fixed (fun z => g (.inr z)) (b.read p) = .pure (cellAt g b.cells p) := by
  unfold Veiled.Late.read cellAt; cases b.cells p <;> rfl
theorem left_route (x : Point I.PK P.b) (b : VBox P U) : left g u (route P I U x) b = .pure (seen g b.cells x, b) := by
  cases x with
  | share h i op => exact (left_call ..).trans ((fixed_map ..).trans (by rw [fixed_read, PMF.pure_map]; rfl))
  | nonce h i op => exact (left_call ..).trans ((fixed_map ..).trans (by rw [fixed_read, PMF.pure_map]; rfl))
  | _ => rfl
/-- A look at the point finds no known commitment with its digest and another pad. -/
def Clean (b : VBox P U) : Point I.PK P.b → Prop
  | .share h i op => ∀ pad, ⟨.share h i, (cellAt g b.cells (.share h i, op)).1, pad⟩ ∈ b.known →
      pad = (cellAt g b.cells (.share h i, op)).2
  | .nonce h i op => ∀ pad, ⟨.nonce h i, (cellAt g b.cells (.nonce h i, op)).1, pad⟩ ∈ b.known →
      pad = (cellAt g b.cells (.nonce h i, op)).2
  | _ => True
theorem left_own (x : Point I.PK P.b) (b : VBox P U) : ∃ L, left g u (routeOwn P I U x) b =
    .pure (seen g b.cells x, { b with lost := L }) ∧ (¬ L → ¬ b.lost ∧ Clean g b x) := by
  cases x with
  | share h i op =>
    exact ⟨b.lost ∨ ∃ pad, ⟨.share h i, (cellAt g b.cells (.share h i, op)).1, pad⟩ ∈ b.known ∧
      pad ≠ (cellAt g b.cells (.share h i, op)).2, (left_call ..).trans ((fixed_map ..).trans (by rw [fixed_read, PMF.pure_map]; rfl)),
      fun n => ⟨fun l => n (.inl l), fun pad m => not_not.1 fun c => n (.inr ⟨pad, m, c⟩)⟩⟩
  | nonce h i op =>
    exact ⟨b.lost ∨ ∃ pad, ⟨.nonce h i, (cellAt g b.cells (.nonce h i, op)).1, pad⟩ ∈ b.known ∧
      pad ≠ (cellAt g b.cells (.nonce h i, op)).2, (left_call ..).trans ((fixed_map ..).trans (by rw [fixed_read, PMF.pure_map]; rfl)),
      fun n => ⟨fun l => n (.inl l), fun pad m => not_not.1 fun c => n (.inr ⟨pad, m, c⟩)⟩⟩
  | _ => exact ⟨b.lost, rfl, fun n => ⟨n, trivial⟩⟩
/-- Code with no draw gives its value, and the game is lost unless each look was clean. -/
theorem left_eval {p : Code I.PK P.b α} (nd : NoDraw p) (b : VBox P U) : ∃ L, left g u (p.via (routeOwn P I U)) b =
    .pure (eval (seen g b.cells) p, { b with lost := L }) ∧ (¬ L → ¬ b.lost ∧ ∀ z ∈ asked (seen g b.cells) p, Clean g b z) := by
  induction p generalizing b with
  | ret a => exact ⟨b.lost, rfl, fun n => ⟨n, fun _ m => nomatch m⟩⟩
  | draw q k ih => exact nd.elim
  | ask x k ih =>
    obtain ⟨L, e, c⟩ := left_own g u x b
    obtain ⟨L', e', c'⟩ := ih (seen g b.cells x) (nd _) { b with lost := L }
    refine ⟨L', (left_bind g u (routeOwn P I U x) _ b).trans (by rw [e, PMF.pure_bind]; exact e'), fun n => ?_⟩
    obtain ⟨nl, all⟩ := c' n
    refine ⟨(c nl).1, fun z m => (List.mem_append.1 m).elim (fun m => ?_) fun m => ?_⟩
    · have := all z m; cases z <;> exact this
    · rw [List.mem_singleton.1 m]; exact (c nl).2
/-- Any code follows its law at the table, and only the flag of the box may change. -/
theorem tracks_own (p : Code I.PK P.b α) (b : VBox P U) :
    Tracks (fun y a => a ∈ (fixed (seen g b.cells) p).support ∧ ∃ L, y = (a, { b with lost := L })) (fun _ => False)
      (left g u (p.via (routeOwn P I U)) b) (fixed (seen g b.cells) p) := by
  induction p generalizing b with
  | ret a => exact .pure ⟨(PMF.mem_support_pure_iff ..).2 rfl, b.lost, rfl⟩
  | draw q k ih =>
    exact .bind q fun y hy F F' z H => ih y b F F' z fun x a m =>
      H x a ⟨(PMF.mem_support_bind_iff ..).2 ⟨y, hy, m.1⟩, m.2⟩
  | ask x k ih =>
    obtain ⟨L, e, -⟩ := left_own g u x b
    have := (left_bind g u (routeOwn P I U x) (fun r => (k r).via (routeOwn P I U)) b).trans (by rw [e, PMF.pure_bind])
    exact fun F F' z H => (congrArg (avg · F) this).trans_le (ih (seen g b.cells x) { b with lost := L } F F' z H)
theorem late_lost (c : BoxCall P U) {b : VBox P U} (l : b.lost) : Leaves (fun r => r.2.lost) (Veiled.lateHost (mine P U u) c b) := by
  cases c with
  | ask x n => exact leaves_map _ fun _ => l
  | look x n => exact leaves_map _ fun _ => .inl l
  | note x d => exact l
  | commit k x p f =>
    rw [Veiled.lateHost]; split_ifs
    · exact l
    · exact leaves_seq _ fun _ => .inl l
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => .inl l
  | «show» k =>
    rw [Veiled.lateHost]; split
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => l
    · exact l
theorem left_lost (p : Boxed P I U α) : ∀ b : VBox P U, b.lost → ∀ y ∈ (left g u p b).support, y.2.lost := by
  induction p with
  | ret a => intro b l y hy; rw [show left g u (.ret a) b = .pure (a, b) from rfl, PMF.mem_support_pure_iff] at hy; exact hy ▸ l
  | draw q k ih =>
    intro b l y hy
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih x b l y hx
  | ask x k ih =>
    intro b l y hy
    rcases x with c | z
    · obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 ((left_bind g u (toBoxCall P I U c) k b) ▸ hy :)
      rw [left_call] at hx
      exact ih x.1 x.2 (leaves_fixed _ (late_lost u c l) x hx) y hy
    · exact ih _ b l y hy
theorem left_leaves {X : α → Prop} {p : Boxed P I U α} (h : Leaves X p) (b) : ∀ y ∈ (left g u p b).support, X y.1 :=
  leaves_fixed g (leaves_out h _ _)
theorem left_notes (label : ℕ → Label) (S : List ℕ) (ds : List Dig) (b : VBox P U) : ∃ N,
    left g u (notes P I U label S ds) b = .pure ((), { b with noted := N }) ∧ (∀ p ∈ b.noted, p ∈ N) ∧
      ∀ x ∈ S.zip ds, (label x.1, x.2) ∈ N := by
  unfold notes
  induction S.zip ds generalizing b with
  | nil => exact ⟨b.noted, rfl, fun _ m => m, fun _ m => nomatch m⟩
  | cons x l ih =>
    obtain ⟨N, e, a, c⟩ := ih { b with noted := (label x.1, x.2) :: b.noted }
    refine ⟨N, (left_bind g u (toBoxCall P I U (.note (label x.1) x.2)) _ b).trans ?_, fun p m => a p (.tail _ m),
      fun y m => (List.mem_cons.1 m).elim (fun k => k ▸ a _ (.head _)) (c y)⟩
    rw [left_call]; exact (PMF.pure_bind ..).trans e
/-- The box holds the commitment `v` of run `ℓ` under the number `k`. -/
def Holds (b : VBox P U) (ℓ k : ℕ) (v : (x : Label) × Dig × x.Pd P.b × PMF Pair × (Pair → x.Pd P.b)) : Prop :=
  ∃ h, handle P U ℓ k = some h ∧ b.made h = some v
theorem left_show {b : VBox P U} {ℓ k h x dg body p f} (e : handle P U ℓ k = some h) (m : b.made h = some ⟨x, dg, body, p, f⟩) :
    left g u (showAt P I U ℓ k) b = p.bind fun w => (unif Seed).map fun n => (some (n, w), ⟨b.used, update b.made h none,
      ⟨x, dg, body - f w⟩ :: b.known, b.noted, update b.cells (x, n) (some (dg, body - f w)), b.lost⟩) := by
  rw [showAt, e]
  dsimp only
  rw [left_call, Veiled.lateHost, m]
  simp only [fixed_bind, fixed_pure, fixed_draw', PMF.map, comp_def]
  congr!
theorem handle_eq {ℓ k : ℕ} {h : Handle P U} : handle P U ℓ k = some h ↔ h.1.val = ℓ ∧ h.2.val = k := by
  unfold handle
  constructor
  · intro e; split_ifs at e; cases e; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rw [dif_pos ⟨h.1.isLt, h.2.isLt⟩]
theorem left_commit_mine {b : VBox P U} {k h x p f} (e : handle P U u k = some h) (m : h ∉ b.used) :
    left g u (commitAt P I U u k x p f) b = (unif (Dig × x.Pd P.b)).map fun v => (some v, ⟨h :: b.used,
      update b.made h (some ⟨x, v.1, v.2, p, f⟩), b.known, b.noted, b.cells, b.lost ∨ (x, v.1) ∈ b.noted⟩) := by
  rw [commitAt, e]
  dsimp only
  rw [left_call, Veiled.lateHost, if_neg m, if_pos (show h ∈ mine P U u from (handle_eq.1 e).1)]
  simp only [fixed_bind, fixed_pure, fixed_draw', PMF.map, comp_def]
  congr!
theorem left_commit_other {b : VBox P U} {ℓ k h x p f} (ne : ℓ ≠ u) (e : handle P U ℓ k = some h) (m : h ∉ b.used) :
    left g u (commitAt P I U ℓ k x p f) b = p.bind fun w => (unif (Dig × x.Pd P.b)).map fun v => (some (v.1, f w + v.2),
      ⟨h :: b.used, update b.made h (some ⟨x, v.1, f w + v.2, PMF.pure w, f⟩), ⟨x, v⟩ :: b.known, b.noted, b.cells,
        b.lost ∨ (x, v.1) ∈ b.noted⟩) := by
  rw [commitAt, e]
  dsimp only
  rw [left_call, Veiled.lateHost, if_neg m, if_neg fun c : h ∈ mine P U u => ne ((handle_eq.1 e).1.symm.trans c)]
  simp only [fixed_bind, fixed_pure, fixed_draw', PMF.map, comp_def]
  congr!

/-! ## The right side -/
def _root_.Nilas.Desk.cells (d : Desk P I) : (p : Label × Seed) → Option (Dig × p.1.Pd P.b)
  | (.share h i, op) => d.shareCells (h, i, op)
  | (.nonce kid i, op) => d.nonceCells (kid, i, op)
def _root_.Nilas.Desk.pads (d : Desk P I) : (p : Label × Dig) → Option (p.1.Pd P.b)
  | (.share h i, dg) => d.sharePads (h, i, dg)
  | (.nonce kid i, dg) => d.noncePads (kid, i, dg)
theorem right_answer (d : Desk P I) (x : Point I.PK P.b) (t) : right' g (answerG P I d x) t = .pure (seen g d.cells x, t) := by
  cases x with
  | share h i op =>
    show right' g (answerG P I d (.share h i op)) t = .pure (cellAt g d.cells (.share h i, op), t)
    unfold answerG cellAt Desk.cells; dsimp only; cases d.shareCells (h, i, op) <;> rfl
  | nonce h i op =>
    show right' g (answerG P I d (.nonce h i op)) t = .pure (cellAt g d.cells (.nonce h i, op), t)
    unfold answerG cellAt Desk.cells; dsimp only; cases d.nonceCells (h, i, op) <;> rfl
  | h y => exact (right_core ..).trans rfl
  | _ => rfl
theorem right_via (d : Desk P I) (p : Code I.PK P.b α) (t) :
    right' g (p.via (answerG P I d)) t = (fixed (seen g d.cells) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (right_bind g (answerG P I d x) _ t).trans (by rw [right_answer, PMF.pure_bind]; exact ih _)
theorem via_hash (d : Desk P I) {γ : Type} (q : Prog Bytes (fun _ => Out) γ) :
    (q.via fun y => core P I (.hash y)) = (onH P I q).via (answerG P I d) := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
theorem via_full (d : Desk P I) (p : Full P I α) :
    p.via (answerFull P I d) = (p.via (signing P I d.g.keys)).via (answerG P I d) := by
  have e (x) : answerFull P I d x = (signing P I d.g.keys x).via (answerG P I d) := by
    rcases x with x | ⟨p, m⟩
    · exact (bind_pure _).symm
    · unfold answerFull signing; dsimp only; cases d.g.keys[p]? with
      | none => rfl
      | some k => exact via_hash d _
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact ((Hop.via_bind _ (signing P I d.g.keys x) _).trans (by rw [← e]; exact congrArg _ (funext fun _ => (ih _).symm))).symm
theorem right_generic (a) (x : Move P I) (d : Desk P I) (t) : right' g (generic P I a x d) t =
    (fixed (seen g d.cells) ((host P I a x d.g).via (signing P I d.g.keys))).map fun r => ((r.1, { d with g := r.2 }), t) := by
  rw [generic, Plan.right_map, via_full, right_via, PMF.map_comp]; rfl
/-- The pad that `toCore` takes for a digest: a kept one, or the table's. -/
def padNow (d : Desk P I) (x : Label) (dg : Dig) : x.Pd P.b := (d.pads (x, dg)).getD (padAt g x dg)
theorem right_othersShare (d : Desk P I) (h S ds r place) (t) : right' g (othersShare P I d h S ds r place) t =
    .pure (othersOf (fun j => padNow g d (.share h j)) S ds r place, t) := by
  rw [othersShare, right_bind, right_mapM g _ (v := fun x => if x.2 = place then 0 else
    rot (turn r x.2) (padNow g d (.share h x.1.1) x.1.2)) fun x t => ?_, PMF.pure_bind]
  · rfl
  split_ifs
  · rfl
  · unfold padNow Desk.pads; dsimp only; cases d.sharePads (h, x.1) <;> rfl
theorem right_othersNonce (d : Desk P I) (h S ds r place) (t) : right' g (othersNonce P I d h S ds r place) t =
    .pure (othersOf (fun j => padNow g d (.nonce h j)) S ds r place, t) := by
  rw [othersNonce, right_bind, right_mapM g _ (v := fun x => if x.2 = place then 0 else
    rot (turn r x.2) (padNow g d (.nonce h x.1.1) x.1.2)) fun x t => ?_, PMF.pure_bind]
  · rfl
  split_ifs
  · rfl
  · unfold padNow Desk.pads; dsimp only; cases d.noncePads (h, x.1) <;> rfl
end Nilas.Steps
