import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.SlotSpecified.Proof.CellsFront
/-! # The run splits into key generation and the calls under the key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Joined.Proof.Label (Only leaves_serve_result)
open SeedEngine.Setting (Call Real Has)
open SeedEngine.Specified (Joint salted stream taking above gate)
open SeedEngine.Specified.Witness
open SeedEngine.Setup.Setting (Serves Look fromRun)
open SeedEngine.Setup.Proof (under_keeps_inl under_keeps_inr)
open SeedEngine.Setup.Proof.Stored (lawWith_one)
open SeedEngine.Setup.Proof.Feed (value fromRun_still)
open SeedEngine.Keyed.Proof (Inv IsFix)
open Specified.Proof.Cells (Ask askHash askUnder Fine Sound tenant_via tenant_fine taking_only taking_leaves has_lift Covers
  covers_of)
open scoped ENNReal

section Tools
variable {Q Q₁ Q₂ σ τ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Two ways to answer the calls of a program that agree call by call. -/
theorem via_same {g : (x : Q₁) → σ → PMF (R₁ x × σ)} {g' : (x : Q₂) → τ → PMF (R₂ x × τ)} (put : τ → σ) {ok : Q → Prop}
    {k : (c : Q) → Prog Q₁ R₁ (R c)} {k' : (c : Q) → Prog Q₂ R₂ (R c)}
    (e : ∀ c t, ok c → lawWith g (k c) (put t) = (lawWith g' (k' c) t).map fun r => (r.1, put r.2))
    {p : Prog Q R α} (hp : Only ok p) (t : τ) :
    lawWith g (p.via k) (put t) = (lawWith g' (p.via k') t).map fun r => (r.1, put r.2) := by
  induction p using Prog.induction_do generalizing t with
  | hp a => exact (PMF.pure_map (fun r : α × τ => (r.1, put r.2)) (a, t)).symm
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hp b) t)
  | hc c f ih =>
    simp only [via_bind, via_call, lawWith_seq, PMF.map_bind, e c t hp.1, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem only_all (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ⟨trivial, ih⟩
/-- A host that is seen through a part of its state, while an invariant holds. -/
theorem law_put {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (put : τ → σ) {I : τ → Prop}
    (e : ∀ x t, I t → h x (put t) = (h' x t).map fun r => (r.1, put r.2)) (keep : ∀ x t, I t → ∀ r ∈ (h' x t).support, I r.2)
    (p : Prog Q R α) {t : τ} (ht : I t) : lawWith h p (put t) = (lawWith h' p t).map fun r => (r.1, put r.2) := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_map (fun r : α × τ => (r.1, put r.2)) (a, t)).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun b => ih b ht)
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, e x t ht, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (keep x t ht r hr)
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {α : Type}

section Store
variable {kid : S.Kid} (r : Proof.Told Z (mat kid)) (key : G.H → G.Wires)
/-- Calls of the hash, and fixed answers. -/
def plainly : (c : Ask Z kid) → (Z.Y (mat kid)).Code c.Ans
  | .inl z => call z
  | .inr (_, l) => pure (r l)
variable (H) in
/-- A call under the key, on fixed answers. -/
def stored (x : Under Z (mat kid)) (w : Store Z kid) : PMF (x.Ans × Store Z kid) :=
  (lawWith (ro (Z.Y _).law) ((tenant Z H ∅ kid askHash askUnder key x w.1).via (plainly r)) w.2).map fun y => (y.1.1, y.1.2, y.2)
theorem stored_sound (x : Under Z (mat kid)) (w : Store Z kid) (s : Sound w.1) : ∀ y ∈ (stored H r key x w).support, Sound y.2.1 := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact (lawWith_leaves (Joined.Proof.Guess.leaves_via (tenant_fine (ad := fun _ => True) s fun _ _ => trivial).2 _) _ u hu).1
variable {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {u : σ}
  {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)}
theorem onStore_still (hu : ∀ j l, (Covers kid → Has j ((Z.low _).short.keyOf l)) → lawWith g (under j l) u = .pure (r l, u))
    (x : Under Z (mat kid)) (w : Store Z kid) (s : Sound w.1) :
    lawWith g (onStore Z H ∅ kid under key x w) u = (stored H r key x w).map (·, u) := by
  let up := call (R := Two R (Z.Y (mat kid)).Ans)
  let k : (c : Ask Z kid) → Prog (Q ⊕ (Z.Y (mat kid)).Raw) (Two R (Z.Y (mat kid)).Ans) c.Ans := fun
    | .inl z => up (.inr z)
    | .inr (j, l) => (under j l).via fun c => up (.inl c)
  have a := via_same (g := Common.under g (keeps (Z.Y _).law)) (g' := ro (Z.Y _).law) (fun T => (T, u)) (k := k) (k' := plainly r)
    (fun c T ok => by
      rcases c with z | ⟨j, l⟩
      · exact (lawWith_call ..).trans ((under_keeps_inr ..).trans (congrArg (PMF.map _) (lawWith_call ..).symm))
      · have b := lawWith_abs (h := g) (h' := fun c v => lawWith (Common.under g (keeps (Z.Y _).law)) (up (.inl c)) v) (fun v => (T, v))
          (fun c v => ((lawWith_call ..).trans (under_keeps_inl ..)).symm) (under j l) u
        rw [hu j l ok.2.2, PMF.pure_map] at b
        exact (lawWith_via ..).trans (b.symm.trans (PMF.pure_map (fun r : _ × _ => (r.1, r.2, u)) (r l, T)).symm))
    (tenant_fine (H := H) (C := ∅) (key := key) (x := x) (ad := fun _ => True) s fun _ _ => trivial).1 w.2
  rw [tenant_via] at a
  simp only [onStore, lawWith_map, lawWith_serve, stored, PMF.map_comp]
  exact (congrArg (PMF.map _) a).trans (PMF.map_comp ..)
theorem serve_still (hu : ∀ j l, (Covers kid → Has j ((Z.low _).short.keyOf l)) → lawWith g (under j l) u = .pure (r l, u))
    (p : Prog (Under Z (mat kid)) Under.Ans α) {w : Store Z kid} (s : Sound w.1) :
    lawWith g (p.serve (fun x w => onStore Z H ∅ kid under key x w) w) u = (lawWith (stored H r key) p w).map (·, u) := by
  rw [lawWith_serve, law_put (h' := stored H r key) (fun w => (w, u)) (I := fun w => Sound w.1) (fun x w s => ?_)
    (stored_sound r key) p s, PMF.map_comp]
  · rfl
  · exact (congrArg (PMF.map _) (onStore_still r key hu x w s)).trans (PMF.map_comp ..)
theorem sound_start : Sound (Store.start Z kid).1 := ⟨.first _, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
theorem storeFails_eq (p) : storeFails H kid r key p =
    mean (lawWith (stored H r key) p (Store.start Z kid)) fun z => ind ¬ Done H kid key z.1 z.2.1.1 := by
  have := serve_still (H := H) r key (g := Env.closed.answer) (u := ()) (under := fun _ l => pure (r l)) (fun _ _ _ => rfl) p sound_start
  simp only [storeFails, LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind, mean_map] at this ⊢
  rw [this, mean_map]
end Store

variable {P : SeedEngine.Setup.Setting} {B β σ : Type} {RB : B → Type}
/-- The code for calls under keys in the game. -/
abbrev lodging (H : Bytes → Out) (kid : S.Kid) (key : G.H → G.Wires) (x : Under Z (mat kid)) (w : (kid : S.Kid) → Store Z kid) :
    Joint Z.top P B RB (x.Ans × ((kid : S.Kid) → Store Z kid)) :=
  (fun y => (y.1, update w kid y.2)) <$> onStore Z H ∅ kid (streamed kid) key x (w kid)
theorem under_serve {kid : S.Kid} {m : S.Memory} (i₀ : G.H) (all : ∀ i, m.keys i kid ≠ none) (p : Prog (Under Z (mat kid)) Under.Ans α) (w) :
    (p.via fun x => (·.getD (spare x)) <$> call (R := Act.Ans RB) (.under kid x)).serve (parties call ∅ (lodging H)) (m, w) =
      (fun y => (y.1, m, update w kid y.2)) <$>
        p.serve (fun x w => onStore Z H ∅ kid (streamed (P := P) (RB := RB) kid) (fun i => (m.keys i kid).getD 0) x w) (w kid) := by
  induction p using Prog.induction_do generalizing w with
  | hp a => simp only [via_pure, serve_pure, map_pure, update_eq_self]
  | hs _ l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, ih, bind_map_left, _root_.map_bind]
  | hc x f ih =>
    have t : x.Taken m ∅ kid := by
      cases x with
      | ask y =>
        show y.party.elim _ _
        cases y.party
        exacts [⟨i₀, notMem_empty _, all _⟩, all _]
      | hash | oracle => trivial
      | draw | clock => exact all _
    simp only [via_bind, via_call, serve_seq, serve_call, serve_map, parties, if_pos t, bind_map_left, _root_.map_bind, ih,
      Functor.map_map, Option.getD_some, update_self, update_idem]

variable {p : S.E.Plan} {wrap : S.E.H → ℕ → S.E.Msg → S.E.Str} {z : S.E.H → Z.Y₀.Beside} {pre : Prog B RB β} {run : S.E.H → P.Id}
  {K : (kid : S.Kid) → Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)} {φ : S.Test (S.Kid × Bytes × Sig)}
variable (H K φ) in
/-- The second phase. -/
def second (a : S.Kid × S.Memory) : Joint Z.top P B RB Prop :=
  (fun y => φ (a.1, y.1) y.2.1 fun kid => (y.2.2 kid).1.1) <$>
    ((K a.1).via fun x => (·.getD (spare x)) <$> call (R := Act.Ans RB) (.under a.1 x)).serve (parties call ∅ (lodging H))
      (a.2, Store.start Z)
theorem tested_eq : tested H ∅ φ (leads p wrap z pre run K) = (do
    let _ ← pre.via fun c => .ask (.inl (.inl c)) .ret
    admitEach run (univ \ S.E.corrupt).toList
    let r ← ((untilVerdict S.X p wrap).serve (copied ∅) (copy₀ S, ⟨0, fun _ => [], fun _ _ => none⟩)).via (eng fun j _ => z j)
    second H K φ (keyOf p r.2.1 r.1.2.1, r.2.2) : Joint Z.top P B RB Prop) := by
  have a {α : Type} (q : Prog S.E.Call (Call.Ans S.E) α) (μ : Joined.Witness.Keygen.Mirror S) (m : S.Memory) :
      (q.serve Joined.Witness.Keygen.mirror μ).serve (host call ∅ idle) (m, ()) =
      (fun r => ((r.1, r.2.1), r.2.2, ())) <$> q.serve (copied ∅) (μ, m) := by
    rw [serve_serve_pair, ← serve_abs (fun u : Joined.Witness.Keygen.Mirror S × S.Memory × Unit => (u.1, u.2.1)) (h' := copied ∅)
      (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (Joined.Witness.Keygen.mirror x u.1).serve (host call ∅ idle) u.2)
      (fun x u => by rw [Functor.map_map]; rfl) q (μ, m, ()), Functor.map_map]
  simp only [tested, leads, serve_seq, serve_map, LawfulMonad.bind_assoc]
  rw [pass_serve ∅ _ pre _ (fun c => .ask (.inl (.inl c)) .ret) _ fun _ => serve_call .., bind_map_left]
  refine bind_congr fun _ => ?_
  rw [admits_serve, bind_map_left]
  refine bind_congr fun _ => ?_
  rw [caller_serve _ ∅ _ _ (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) mirror_apart (.none _ 0) _), a]
  simp only [via_map, Functor.map_map, bind_map_left, bind_pure_comp, second]

theorem stepOn_inv (v : Z.top.short.Streams) (c : S.E.Call) (x : S.E.Real) (hx : Inv S.X x) :
    Leaves (fun r => Inv S.X r.2) (stepOn v z c x) := by
  have step (c : S.E.Call) (n : ¬ IsFix c) : Leaves (fun r => Inv S.X r.2)
      (SeedEngine.Specified.step S.X (filling Z.fill₀) Z.top call (fun _ l => pure (v l)) c x) :=
    Joined.Proof.Guess.leaves_via (Joined.Proof.Label.leaves_mono (taking_leaves hx n) fun _ h => h.1) _
  cases c
  case fix => exact hx
  case hash => exact Joined.Proof.Label.leaves_map.2 (Joined.Proof.Label.leaves_all (fun _ => hx) _)
  case draw i =>
    simp only [stepOn, salted]
    split
    · rename_i h
      exact fun _ _ => ⟨fun j e => by
        by_cases c : j = i
        · exact c ▸ h
        · exact hx.salt j (by simpa only [update_of_ne c] using e), hx.runs, hx.joined⟩
    · exact hx
  all_goals exact step _ (by rintro ⟨_, ⟨⟩⟩)

theorem splits : Splits := by
  intro Γ G S Z H P B β σ RB T F v p wrap z pre run K msg h u₀ sz fits lasting tells holds
  have hon : S.E.corrupt = ∅ := fits.keys.1.sets.2.1.trans (map_empty _)
  have out (j : S.E.H) : j ∉ S.E.corrupt := hon ▸ notMem_empty j
  let h₁ := Common.under h (keeps Z.Y₀.law)
  let W := SeedEngine.Specified.Witness.top T S.X (filling Z.fill₀) F h₁
  rw [above_eq, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, SeedEngine.Specified.gated,
    mean_lawWith_map, mean_lawWith_serve, tested_eq]
  change mean (lawWith W _ (⟨none, fun _ => none, fun _ => False⟩, .first (Classical.arbitrary _), (fun _ => none, u₀)))
    (fun r => ind ¬ r.1) ≤ _
  rw [mean_lawWith_seq, top_messages, mean_map]
  have first := lawWith_abs (h := fun c u => h (.inl c) u) (h' := fun c u => h₁ (.inl (.inl c)) u)
    (fun u => ((fun _ => none : Tab Z.Y₀.Ans), u)) (fun c u => (under_keeps_inl ..).symm) pre u₀
  rw [← first, mean_map]
  refine mean_le _ fun ⟨b, u⟩ hr => ?_
  obtain ⟨look, n, still, res, vals⟩ := holds (b, u) (by rw [lawWith_via]; simpa only [lawWith_one] using hr)
  have still₁ (Tb) (c) : h₁ (.inl (.inr c)) (Tb, u) = .pure (look c, Tb, u) :=
    (under_keeps_inl ..).trans (by rw [still, PMF.pure_map])
  obtain ⟨gt, tn, tr, e⟩ := admit_all (X := S.X) (I := filling Z.fill₀) T F (still₁ fun _ => none) (univ \ S.E.corrupt).toList
    (fun j _ => res j) ⟨none, fun _ => none, fun _ => False⟩ (.first (Classical.arbitrary _))
    (.inr ⟨List.ne_nil_of_mem (a := p.lead) (by simpa using out _), rfl, id⟩)
  have runs (j) : gt.runs j = some (run j) := by rw [tr, if_pos (by simpa using out j)]
  dsimp only
  rw [mean_lawWith_seq, e, mean_pure, mean_lawWith_seq]
  have hash (w : Z.Y₀.Raw) (Tb) : lawWith h₁ (.ask (.inr w) .ret) (Tb, u) =
      (lawWith (ro Z.Y₀.law) (call w) Tb).map fun r => (r.1, r.2, u) :=
    (lawWith_one ..).trans ((under_keeps_inr ..).trans (congrArg (PMF.map _) (lawWith_call ..).symm))
  have code {γ : Type} (q : Z.Y₀.Code γ) (Tb) : lawWith h₁ (q.via fun w => .ask (.inr w) .ret) (Tb, u) =
      (lawWith (ro Z.Y₀.law) (q.via call) Tb).map fun r => (r.1, r.2, u) :=
    via_same (fun Tb => (Tb, u)) (ok := fun _ => True) (fun w Tb _ => hash w Tb) (only_all q) Tb
  have read (j l) (has : Has j (Z.top.short.keyOf l)) (Tb) :
      lawWith h₁ (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j (run j) l) (Tb, u) = .pure (v l, Tb, u) := by
    rw [← vals j l has]
    exact fromRun_still T F (h := h₁) (look := fun c => .ask (.inl (.inr c)) .ret) (fun c => (lawWith_one h₁ _ _).trans (still₁ Tb c)) ..
  have lifts {γ : Type} {q} {q' : Z.Y₀.Code (γ × S.E.Real)} {Tb} (k : lawWith h₁ q (Tb, u) = (lawWith (ro Z.Y₀.law) q' Tb).map
      fun r => (r.1, r.2, u)) : (lawWith h₁ q (Tb, u)).map (fun r => (r.1.1, gt, r.1.2, r.2)) =
      ((lawWith (ro Z.Y₀.law) q' Tb).map fun r => (r.1.1, r.1.2, r.2)).map fun r => (r.1, gt, r.2.1, r.2.2, u) := by
    rw [k, PMF.map_comp, PMF.map_comp]; rfl
  have he (c) (t : S.E.Real × Tab Z.Y₀.Ans) (hx : Inv S.X t.1) : lawWith W (eng (fun j _ => z j) c) (gt, t.1, t.2, u) =
      (Common.under (ro Z.Y₀.law) (stepOn v z) c t).map fun r => (r.1, gt, r.2.1, r.2.2, u) := by
    obtain ⟨x, Tb⟩ := t
    have st : lawWith h₁ (SeedEngine.Specified.step S.X (filling Z.fill₀) Z.top (fun w => .ask (.inr w) .ret) (fun j l => (gt.runs j).elim
        (pure (Classical.arbitrary _)) (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j · l)) c x) (Tb, u) =
        (lawWith (ro Z.Y₀.law) (SeedEngine.Specified.step S.X (filling Z.fill₀) Z.top call (fun _ l => pure (v l)) c x) Tb).map
          fun r => (r.1, r.2, u) := by
      unfold SeedEngine.Specified.step
      refine via_same (g := h₁) (g' := ro Z.Y₀.law) (fun Tb => (Tb, u)) (fun y Tb ok => ?_) (taking_only (fill := Z.fill₀) (c := c) hx) Tb
      rcases y with y | ⟨j, Q, l⟩
      · exact code _ Tb
      · have b : lawWith h₁ (stream Z.top (fun w => .ask (.inr w) .ret) (fun j l => (gt.runs j).elim
            (pure (Classical.arbitrary _)) (fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j · l)) j (.inl l)) (Tb, u) =
            (lawWith (ro Z.Y₀.law) (stream Z.top call (fun _ l => pure (v l)) j (.inl l)) Tb).map fun r => (r.1, r.2, u) := by
          rw [stream, lawWith_seq, runs, Option.elim_some, read j (.inl l) ok.2.2, PMF.pure_bind]
          exact code _ Tb
        have a {γ δ : Type} (f : γ → δ) {q} {q' : Z.Y₀.Code γ} (k : lawWith h₁ q (Tb, u) = (lawWith (ro Z.Y₀.law) q' Tb).map
            fun r => (r.1, r.2, u)) : lawWith h₁ (f <$> q) (Tb, u) = (lawWith (ro Z.Y₀.law) (f <$> q') Tb).map fun r => (r.1, r.2, u) := by
          rw [lawWith_map, lawWith_map, k, PMF.map_comp, PMF.map_comp]; rfl
        exact a _ b
    replace st := lifts st
    have run' := top_down (X := S.X) (I := filling Z.fill₀) (h := h₁) T F (x := x) (u := (Tb, u)) (c := .run c) (d := .run c gt.runs)
      (f := id) rfl
    cases c
    case fix => simp only [eng, Common.under, stepOn, lawWith_pure, PMF.pure_map]
    case draw i =>
      refine (lawWith_call ..).trans ((top_down T F (f := id) (d := .draw i (z i)) ?_).trans (lifts ?_))
      · exact if_pos (by rw [runs]; rfl)
      have := code (salted call i (z i) x) Tb
      simp only [salted, via_ite, via_bind, via_sample, via_call, via_pure] at this
      exact this
    case hash y =>
      have one (w : Z.Y₀.Raw) (Tb) : lawWith W (call (R := Above.Ans RB) (.inr (.hash w))) (gt, x, Tb, u) =
          (lawWith (ro Z.Y₀.law) (call w) Tb).map fun r => (r.1, gt, x, r.2, u) := by
        refine (lawWith_call ..).trans ((top_down T F (c := .hash w) (d := .hash w) (f := id) rfl).trans ?_)
        show (lawWith h₁ ((·, x) <$> Prog.ask (.inr w) .ret) (Tb, u)).map _ = _
        rw [lawWith_map, hash, PMF.map_comp, PMF.map_comp]; rfl
      refine (via_same (fun Tb => (gt, x, Tb, u)) (ok := fun _ => True) (k' := call) (fun w Tb _ => one w Tb) (only_all _) Tb).trans ?_
      simp only [Common.under, stepOn, lawWith_map, PMF.map_comp, lawWith_via, lawWith_call]
      rfl
    all_goals exact (lawWith_call ..).trans (run'.trans st)
  rw [lawWith_via]
  refine le_trans (le_of_eq (congrArg (mean · _) (law_put (h' := Common.under (ro Z.Y₀.law) (stepOn v z))
    (fun t => (gt, t.1, t.2, u)) (I := fun t => Inv S.X t.1) he (fun c t ht r hr => ?_) _
    (t := ({ Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }, fun _ => none))
    ((Inv.first _).dressed _ fun _ => rfl)))) ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (stepOn_inv v c t.1 ht) _ y hy
  rw [mean_map, madeLaw, mean_map]
  refine mean_mono _ fun r _ => ?_
  generalize (keyOf p r.1.2.1 r.1.1.2.1, r.1.2.2) = a
  obtain ⟨x, Tb⟩ := r.2
  dsimp only
  by_cases good : Gave a
  swap
  · rw [if_neg good]; exact mean_ind_le_one _ _
  rw [if_pos good]
  obtain ⟨kid, m⟩ := a
  obtain ⟨s, named, s₁, s₂, im, keys⟩ := good
  dsimp only at im keys
  have kept (o st) : Suite.Stored ∅ (kid, o) m st := ⟨s, named, s₁, s₂, im, fun i _ => keys i⟩
  have one (j l) (has : Covers kid → Has j ((Z.low _).short.keyOf l)) :
      lawWith W (streamed kid j l) (gt, x, Tb, u) = .pure (part v kid l, gt, x, Tb, u) := by
    have has' := has_lift fits (has (covers_of fits kid))
    have all {i a} {y : Z.top.Other} (k : Has i a) : W (.inr (.stream i a y)) (gt, x, Tb, u) =
        .pure (some (fun k => Fin.elim0 k, (v (.inr (a, y))).2), gt, x, Tb, u) := by
      refine (top_down T F (c := .stream i a y) (f := some) (d := .stream i (run i) a y) (by simp only [gate, runs, if_pos k])).trans ?_
      show (lawWith h₁ ((·, x) <$> stream Z.top _ _ _ _) (Tb, u)).map _ = _
      rw [lawWith_map, stream, lawWith_seq, read i (.inr (a, y)) k, PMF.pure_bind]
      show ((PMF.pure _).map _).map _ = _
      simp only [PMF.pure_map]
      exact congrArg (fun w => PMF.pure (some (w, (v (.inr (a, y))).2), gt, x, Tb, u)) (funext fun k => k.elim0)
    exact (lawWith_map ..).trans ((congrArg (PMF.map _) ((lawWith_call ..).trans (all has'))).trans (PMF.pure_map ..))
  rw [second, under_serve (S.holder.symm p.lead) (fun i => by rw [keys i]; nofun), Functor.map_map, mean_lawWith_map,
    serve_still (part v kid) _ one _ sound_start, mean_map]
  have names := lawWith_leaves (h := stored H (part v kid) fun i => (m.keys i kid).getD 0) (tells kid) (Store.start Z kid)
  split_ifs with odd
  · exact ((mean_ind_eq_zero _ _).2 fun y hy n => n ⟨names y hy, .inr ⟨kept _ _, odd⟩⟩).le
  · rw [storeFails_eq]
    refine mean_ind_mono _ fun y hy n d => n ⟨names y hy, .inl ⟨kept _ _, ?_⟩⟩
    simp only [update_self]
    exact d
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
