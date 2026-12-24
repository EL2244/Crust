import Graupel.Flat.Proof.Known.Step
/-! # Flat Graupel: the ideal box under the sums has the law of the layer toSigner over the ideal signer -/
noncomputable section
namespace Graupel.Flat.Known
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Caps Yields forgesOf)
open Graupel.Proof.Up (Fix Part fix_comp avg_under first_under first_on fin_on compare')
open Graupel.Flat.Signer (Named Try)
open Graupel.Flat.Sums (Tries Ready below calling steerAt filled skipped toSigner)
open Graupel.Flat.Asks
open scoped ENNReal
variable {E : Evaluator} (K : Caps) (T : ℕ) (C : Finset Party) (name : Published → Digest) (g : (z : Top) → z.Ans)

/-! ## The layer over the signer -/
variable (E) in
def layered : Fix (Table × (Party → RQ)) Sums.Call.Reply Signer.Output :=
  ((Signer.sign K name).fix g).under (toSigner E K T C name) fun e => e.elim
variable (E) in
def layeredPart : Part ((toSigner E K T C name).comp (Signer.sign K name)) Top.dist :=
  have : IsEmpty (toSigner E K T C name).Z := inferInstanceAs (IsEmpty Empty)
  (Part.self (Signer.sign K name)).bare (toSigner E K T C name)
theorem layered_eq : Game.fix ((toSigner E K T C name).comp (Signer.sign K name)) ((layeredPart E K T C name).pull g) =
    layered E K T C name g := (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem layered_host (x y t u G) : avg ((layered E K T C name g).host x ((y, t), u)) G = val (boxed K name g)
    (fun r u => G (r.1, (y, r.2), u)) ((calling E C y.1 y.2).serve E K T C y.1 x t) u := (avg_under ..).trans (val_map ..)
theorem layered_fin (a s) (d : Dealt) (u : Signer.Tries Named Try) : (layered E K T C name g).fin a (s, inside d, u, ()) =
    PMF.pure (forgesOf (shakeAt g) d.table.pk a u.freed) true :=
  (val_pure ..).trans ((fin_on ..).trans (congrArg (fun p : PMF Bool => p true) (Sums.yields_forges (Yields.call g) _ _ a).fixed))
/-- The table of the published values, at the table g. -/
def tableAt (pub : Published) : Table :=
  ⟨⟨pub, g (.inr (.expandA pub.ρ)), g (.inr (.halvesSk pub.seed)), g (.inr (.halvesOk pub.seed))⟩,
    g (.inr (.wMatrix (name pub))), g (.inr (.zMatrix pub.seed))⟩
theorem expand_at {Q δ X : Type} {R : Q → Type} {ev : Prog Q R δ → X} {up : (z : Fixed) → Prog Q R z.Ans}
    (h : ∀ z, Yields ev (up z) (g (.inr z))) (pub) : Yields ev (expand up name pub) (tableAt name g pub) :=
  (h _).bind ((h _).bind ((h _).bind ((h _).bind ((h _).bind (.pure _)))))
theorem dealt_at {κ : Keys × Table} (h : κ ∈ (fixed g (keyGen (fun z => call (Sum.inr z)) name)).support) :
    tableAt name g κ.2.toPublished = κ.2 := by
  iterate 9 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
theorem layered_first (F : Primitives E) (G) : avg (fixed g (dealing F T call)) (fun d => G ((d.table, d.z),
    ((d.table, d.z), Tries.start), inside d, Signer.Tries.start, ())) ≤ avg (layered E K T C F.name g).first G := by
  refine le_of_le_of_eq ?_ ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans
    (Hyb.avg_map ..))).symm
  refine ((congrArg (avg · _) (fixed_bind ..)).trans (Hyb.avg_bind' ..)).trans_le (avg_le_avg fun κ hκ => ge_of_eq ?_)
  refine (expand_at _ g (fun z => (reads_below K F.name g).yields _ _ (.inr z)) _ _).trans ((val_bind ..).trans ?_)
  refine (val_sample ..).trans (Eq.trans (congrArg _ (funext fun z => (val_pure ..).trans ?_))
    (Hyb.avg_bind' ..).symm)
  rw [dealt_at _ g hκ]; exact (avg_pure (⟨κ.1, κ.2, z⟩ : Dealt) fun d => G ((d.table, d.z),
    ((d.table, d.z), Tries.start), inside d, Signer.Tries.start, ())).symm

/-! ## One request -/
variable {K T C g} {d : Dealt} (fit : Fitted) (few : #C < T) (ok : Trusted E d) (cap : K.tries ≤ 2 ^ 60)
include fit few ok cap
theorem step {t c u} (tidy : Tidy K (Passed E T C d.table) t c) (s : Tied g d t u) (x : Sums.Call) (F F')
    (go : ∀ {r t c u}, Tidy K (Passed E T C d.table) t c → Tied g d t u → F (r, t) c ≤ F' (r, bared t) (inside d, u, ())) :
    val (flooding g (Flood.ideal · K.bits)) F ((asking E C d).serve E K T C d.table x t) c ≤
      val (boxed K name g) F' ((calling E C d.table d.z).serve E K T C d.table x (bared t)) (inside d, u, ()) := by
  have rd := reads_up g (Flood.ideal · K.bits)
  have rd' := reads_below K name g
  have law {S m v r b k} (f : Fit C d S m v r) := ideal_law (flood_centred (E := E) (b := b) (k := k) f) K.bits
  rcases x with z | x | x | ⟨τ, k, msg, W⟩ | ⟨τ, k, r⟩ | ⟨τ, m, agreed⟩
  · rw [Sums.val_ora rd, Sums.val_ora rd']; exact go tidy s
  · rw [Sums.val_more rd, Sums.val_more rd']
    by_cases room : t.blocks.length + x.extra < K.blocks
    swap
    · exact (if_neg room).trans_le ((go tidy s).trans_eq (if_neg room).symm)
    refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
    refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
      (box_more K name g (by rw [s.blocks, List.length_map]; exact room) _)).symm)
    exact Hyb.avg_mono _ fun v => go (tidy.grown g x v) (s.grown x v)
  · by_cases a : ∃ b, Ready E K T C d.table x t b
    swap
    · rw [Sums.serve_unfixed (not_exists.1 a), Sums.serve_unfixed fun b e => a ⟨b, bared_ready.1 e⟩, val_pure, val_pure]
      exact go tidy s
    obtain ⟨b, a⟩ := a
    rw [asks_fix g _ fit few ok cap tidy a, Sums.val_fix _ (bared_ready.2 a)]
    exact shown_le name s a (honest_pos few a.2.2.2.2.1) (law (fits fit few ok (passed a ())).1)
      (fun w y => F (some w, t.after x b y) (more c .w)) _ fun w y u s =>
        (go (tidy.after a (passed a y)).2 s).trans_eq (by rw [← bared_after])
  · by_cases e : ∃ h, t.stage τ = .fixed h
    swap
    · rw [Sums.serve_unopened (not_exists.1 e), Sums.serve_unopened fun _ n => e (bared_fixed n), val_pure, val_pure]
      exact go tidy s
    obtain ⟨h, e⟩ := e
    have p := (tidy.fixed e).2
    rw [asks_opens g _ fit few ok cap tidy e, Sums.val_opens (h := bare h) rd' _ (congrArg bareStage e)]
    exact keyed_le name s e (honest_pos few p.1) (law (fits fit few ok p).2.1) (fun y => F (some y, _) (more c .key)) _
      fun y u s => (go (tidy.opens e).2 s).trans_eq (by rw [← bared_put]; rfl)
  · by_cases e : ∃ h μ W o, t.stage τ = .opened h μ W ∧ r.Formed ∧ steerAt g d.table μ W r = some o
    swap
    · rw [Sums.val_untold rd _ fun h μ W o a b n => e ⟨h, μ, W, o, a, b, n⟩,
        Sums.val_untold rd' _ fun _ μ W o a b n => (bared_opened a).elim fun h a => e ⟨h, μ, W, o, a, b, n⟩]
      exact go tidy s
    obtain ⟨h, μ, W, o, e, f, a⟩ := e
    have p := (tidy.opened e).2
    have good := Sums.pickAt_good g a
    rw [asks_tell g _ fit few ok cap tidy e f a, Sums.val_tell (h := bare h) rd' _ (congrArg bareStage e) f a]
    exact told_le name s e f a (honest_pos few p.1) (law ((fits fit few ok p).2.2 _ good).1) (fun y => F (some y, _) (more c .value)) _
      fun y u s => (go (tidy.tells e f good).2 s).trans_eq (by rw [← bared_put]; rfl)
  by_cases e : ∃ h μ r o, t.stage τ = .told h μ r o
  · obtain ⟨h, μ, r, o, e⟩ := e
    obtain ⟨⟨-, p⟩, f, good⟩ := tidy.told e
    obtain ⟨l, next⟩ := tidy.closes (W := 0) (.inr e) (filled τ m h.α μ r o) agreed
    obtain ⟨-, fz, fl⟩ := (fits fit few ok p).2.2 _ good
    rw [Sums.val_close _ e, Sums.val_close (h := bare h) _ (congrArg bareStage e)]
    exact (asks_closed g _ fit few ok (m := filled τ m h.α μ r o) agreed p f good (l.imp (·.trans_le cap) (·.trans_le cap)) _).trans_le
      (closed_le name s (m := filled τ m h.α μ r o) e (fun _ => ⟨rfl, rfl, rfl⟩) (honest_pos few p.1) (law (fl _ _ _ f)) (law fz)
        (fun y => F (some y, _) (last c agreed)) _ fun y u s => (go next s).trans_eq (by rw [← bared_shut]; rfl))
  by_cases e' : ∃ h μ W o, t.stage τ = .opened h μ W ∧ m.report.Formed ∧ ¬ agreed ∧ steerAt g d.table μ W m.report = some o
  · obtain ⟨h, μ, W, o, e, f, n, a⟩ := e'
    have p := (tidy.opened e).2
    have good := Sums.pickAt_good g a
    obtain ⟨l, next⟩ := tidy.closes (r := 0) (o := o) (.inl e) (skipped m h.α μ o) agreed
    obtain ⟨-, fz, fl⟩ := (fits fit few ok p).2.2 _ good
    obtain ⟨u', s', told⟩ := box_told (K := K) name s e f a
    rw [Sums.val_skip rd _ e f n a, Sums.val_skip (h := bare h) rd' _ (congrArg bareStage e) f n a]
    refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (told _)).symm)
    exact (asks_closed g _ fit few ok (m := skipped m h.α μ o) agreed p f good (l.imp (·.trans_le cap) (·.trans_le cap)) _).trans_le
      (closed_le name s' (m := skipped m h.α μ o) (update_self ..) (absurd · n) (honest_pos few p.1) (law (fl _ _ _ f)) (law fz)
        (fun y => F (some y, _) (last c agreed)) _ fun y u s => (go next (put_shut .. ▸ s)).trans_eq (by rw [← bared_shut]; rfl))
  rw [Sums.val_unclosed rd _ (fun h μ r o a => e ⟨h, μ, r, o, a⟩) fun h μ W o a b n p => e' ⟨h, μ, W, o, a, b, n, p⟩,
    Sums.val_unclosed rd' _ (fun _ μ r o a => (bared_told a).elim fun h a => e ⟨h, μ, r, o, a⟩)
      fun _ μ W o a b n p => (bared_opened a).elim fun h a => e' ⟨h, μ, W, o, a, b, n, p⟩]
  exact go tidy s
omit cap

/-! ## The whole run -/
theorem flooded_le (F : Primitives E) (p) : let M := flooded T C g (Flood.ideal · caps.bits) F; let M' := layered E caps T C F.name g
    val M.host M.fin p ((d, .start), (0 : Masked → ℕ)) ≤ val M'.host M'.fin p (((d.table, d.z), .start), inside d, .start, ()) := by
  intro M M'
  have cap : caps.tries ≤ 2 ^ 60 := le_of_eq rfl
  refine val_le_rel (fun a b => ∃ t c u, a = ((d, t), c) ∧ b = (((d.table, d.z), bared t), inside d, u, ()) ∧
    Tidy caps (Passed E T C d.table) t c ∧ Tied g d t u) ?_ ?_ p _ _ ⟨_, _, _, rfl, rfl, .start, .start⟩
  · rintro a _ _ ⟨t, c, u, rfl, rfl, -, s⟩
    refine (flooded_fin ..).trans_le (le_of_le_of_eq ?_ (layered_fin ..).symm)
    cases n : forgesOf (shakeAt g) d.table.pk a (freedOf d.κ t.closed)
    · simp
    · rcases a with _ | f
      · cases n
      have := of_decide_eq_true n
      rw [show forgesOf (shakeAt g) d.table.pk (some f) u.freed = true from decide_eq_true ⟨this.1, fun a => this.2 (s.freed a)⟩]
      exact (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm
  · rintro x _ _ G G' ⟨t, c, u, rfl, rfl, tidy, s⟩ next
    refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (layered_host ..).symm)
    exact step F.name fit few ok cap tidy s x (fun r c => G (r.1, (d, r.2), c))
      (fun r u => G' (r.1, ((d.table, d.z), r.2), u)) fun a b => next _ _ _ ⟨_, _, _, rfl, rfl, a, b⟩
end Graupel.Flat.Known
namespace Graupel.Flat
open Classical Common Common.Hop Graupel.Proof.Hops.Tool Graupel.Flat.Asks Graupel.Flat.Known
theorem known : Known := fun fit E F T C B few => by
  have := top_countable
  rw [← chance_comp, ← chance_comp]
  refine Proof.Up.compare' (ν := Top.dist) (floodedPart T C _ F) (layeredPart E caps T C F.name) B B fun g => ?_
  rw [flooded_eq, layered_eq]
  refine (flooded_first ..).trans_le (le_trans (avg_le_avg fun d hd => ?_) (layered_first ..))
  by_cases ok : Sound E d.κ
  · exact flooded_le fit few ⟨ok, dealt_tied T g F hd⟩ F _
  · refine (val_le_falls (fun s => if Sound E s.1.1.κ then 1 else 0) ?_ ?_ _ _).trans ((if_neg ok).trans_le zero_le)
    · rintro o ⟨⟨d, t⟩, c⟩
      refine (flooded_fin ..).trans_le ?_
      split_ifs with e
      exacts [PMF.coe_le_one _ _, by simp [e]]
    · rintro x ⟨⟨d, t⟩, c⟩
      exact (flooded_host ..).trans_le (le_trans (by exact le_rfl) (avg_const ..).le)
end Graupel.Flat
