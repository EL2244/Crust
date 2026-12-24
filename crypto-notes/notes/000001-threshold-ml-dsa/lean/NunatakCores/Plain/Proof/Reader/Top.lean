import NunatakCores.Plain.Proof.Reader.Opens
import NunatakCores.Plain.Proof.Late.Host
/-! # The honest signers keep the rules -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

theorem safe_of {x : Ask p} (h : s.Allows ω Q x) (hx : ∀ a, x ≠ .release a := by nofun) : Safe ω Q key x s V := ⟨h, fun a e => absurd e (hx a)⟩

theorem Inv.act (ok : Γ.Ok) (i : Inv ω Q g key B s V) {n r} (hr : B.At n r) (x : Act p Γ) :
    Runs ω Q g key (fun o s V => Inv ω Q g key o.2 s V) (B.act ω g Q key.pub n r x) s V := by
  have shows {y} (h1 : n ∈ B.spoiled) (h2 : (r.New n y ∨ r.Carries y) ∧ y ∈ B.made ∧ y ∉ B.shown ∧
      ∀ i, r.Names n i y → B.entered (n, i) = none) : s.Takes y := by
    obtain ⟨r', a, b, c⟩ := i.sound.spoiled n h1
    cases hr.unique a
    exact (i.linked.waiting _ n r y hr (B.pending_of (b _ (ok.hidden _)) (c _)) h2.1 h2.2.1 h2.2.2.1).2 h2.2.2.2
  cases x with
  | join j =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff]
    exact ⟨fun h => i.join hr h.1 h.2.1 h.2.2.1 h.2.2.2, fun _ => i⟩
  | fail j => simp only [Book.act, Runs.ite_iff, Runs.pure_iff]; exact ⟨i.fail, fun _ => i⟩
  | pass j =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff]
    exact ⟨fun h => i.pass ok hr h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, fun _ => i⟩
  | nonce k v v' U =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows ω Q (.nonce (n, k) v v' U) := ⟨by_contra fun e => h.2.2.1 ((i.linked.made _).2 e), h.2.2.2⟩
    exact ⟨safe_of a, fun o ho => i.birth hr h.1 h.2.1 h.2.2.1 a ho (fun _ => rfl) rfl ⟨rfl, rfl⟩ nofun fun m => by
      by_cases z : m = (n, k) <;> simp [Seen.note, Seen.mark, z, i.pub.arcs]⟩
  | early k v =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows ω Q (.early (n, k) v) := by_contra fun e => h.2.2 ((i.linked.made _).2 e)
    exact ⟨safe_of a, fun o ho => i.birth hr h.1 h.2.1 h.2.2 a ho (fun _ => rfl) rfl ⟨rfl, rfl⟩ nofun fun m => by
      by_cases z : m = (n, k) <;> simp [Seen.note, Seen.mark, z, i.pub.arcs]⟩
  | arc k v U =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have := i.arc (v := v) ok hr h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨safe_of this.1, this.2⟩
  | block k b v =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows ω Q (.block ((n, k), b) v) := by_contra fun e => h.2.2 ((i.linked.made _).2 e)
    exact ⟨safe_of a, fun o ho => i.birth hr h.1 h.2.1 h.2.2 a ho (fun _ => rfl) rfl ⟨rfl, rfl⟩ nofun i.pub.arcs⟩
  | enter k =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have := i.enters ok hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    exact ⟨safe_of this.1, this.2⟩
  | round k ν =>
    simp only [Book.act]
    split
    next own arc h1 h2 =>
      simp only [Runs.ite_iff, Runs.pure_iff]
      exact ⟨fun h => i.round (a := (n, k)) hr h.1 h.2 h1 h2 ok, fun _ => i⟩
    next => exact i
  | spoil => simp only [Book.act, Runs.ite_iff, Runs.pure_iff]; exact ⟨fun h => i.spoil hr h.1 h.2, fun _ => i⟩
  | showNonce m =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows ω Q (.showNonce m) := shows h.1 h.2
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (P := (· = .nonce m)) (k := .shown) (by rintro _ rfl; exact ⟨h.2.1, h.2.2.1⟩)
      (by simp) a ho rfl nofun fun y => or_comm⟩
  | showBlock m =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows ω Q (.showBlock m) := shows h.1 h.2
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (P := (· = .block m)) (k := .shown) (by rintro _ rfl; exact ⟨h.2.1, h.2.2.1⟩)
      (by simp) a ho rfl nofun fun y => or_comm⟩
  | showAttempt k =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    obtain ⟨r', a, b, c⟩ := i.sound.spoiled n h.1
    cases hr.unique a
    obtain ⟨r', a, d, -, e⟩ := i.sound.entered _ h.2.1
    cases hr.unique a
    have plan := i.linked.plan _ r h.2.1 hr
    have names {y} (hy : (s.tries (n, k)).plan.Names y) : r.Names n k y := ⟨d, plan ▸ hy⟩
    have a : s.Allows ω Q (.spoil (n, k)) := by
      refine ⟨by_contra fun u => ?_, fun y hy => (i.linked.waiting _ n r y hr (B.pending_of (b _ (ok.hidden _)) (c _))
        (names hy).has (e y (names hy)) (h.2.2 y (names hy))).1 k (names hy) h.2.1⟩
      obtain ⟨c', u⟩ := Option.ne_none_iff_exists'.1 u
      obtain ⟨r', m, x, z, -⟩ := i.linked.settled _ c' u
      exact c _ (i.sound.tops (n, k) _ (by rw [z _ (ok.hidden _)]; nofun))
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (k := .spoiled (n, k)) (fun y hy => ⟨(names hy).has, e y (names hy)⟩)
      (by simp) a ho rfl nofun fun y => or_congr_right ⟨fun u => plan ▸ u.2, names⟩⟩
  | top k j msg =>
    simp only [Book.act]
    split
    next v κ h1 h2 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨fun h => ?_, i.top (a := (n, k)) hr h1⟩
      have := i.settle (a := (n, k)) hr h1 h2 h
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | hear k j w =>
    simp only [Book.act]
    split
    next v h1 => exact i.hear h1 w rfl
    next => exact i
  | openBlock k j b =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, h⟩
      rw [← Plan.at_slot] at h ⊢
      refine ⟨fun all => ?_, i.calls (a := (n, k)) hr h1 h⟩
      have := i.low (a := (n, k)) hr h1 h all
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | tell k j ψ' =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff]
      exact ⟨fun _ => i.tell h1 ψ', fun _ => i⟩
    next => exact i
  | openNonce k j =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, h⟩
      rw [← Plan.at_last] at h ⊢
      refine ⟨fun all => ?_, i.calls (a := (n, k)) hr h1 h⟩
      have := i.resp (a := (n, k)) hr h1 h all
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | finish k j ψ =>
    simp only [Book.act]
    split
    next st v κ h1 h2 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, all, tr⟩
      refine ⟨fun test => ⟨fun _ => ⟨i.release ok (a := (n, k)) h2 hr all tr test, fun o ho => ?_⟩, fun _ => (i.close ..).sent _⟩,
        fun _ => i.close ..⟩
      rw [truly, direct_release] at ho
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      exact (i.close ..).sent _
    next => exact i
  | close k j => exact i.close ..

theorem Inv.step (ok : Γ.Ok) (i : Inv ω Q g key B s V) (x : Call p Γ) :
    Runs ω Q g key (fun o s V => Inv ω Q g key o.2 s V) (Book.step ω g Q key.pub x B) s V := by
  cases x with
  | propose r => exact i.propose ok r
  | act n x =>
    simp only [Book.step]
    split
    next r h2 => exact i.act ok h2 x
    next => exact i
  | drop j y =>
    simp only [Book.step, Runs.pure_iff]
    split
    next a h =>
      have : (B.close j a).kept j y = some .free := by simp [Book.close, Book.setPhase, Book.mark, h]
      exact (i.close j a).drop j y (by simp [this]) (by simp [this])
    next k h1 h => exact i.drop j y (by simp [h]) fun a e => h1 a (Option.some.inj (h.symm.trans e))
    next => exact i
  | restart j => exact i.restart j

theorem Inv.start : Inv ω Q g key ({} : Book p Γ) {} {} := by
  refine ⟨.start Q, ?_, ?_, ?_, ?_⟩ <;> constructor <;> simp [Book.At, Book.Pending]

open LowerBounds.Exact (law)
variable (ω g Q key) in
/-- One call under one key, as a distribution. -/
def wholeLaw (x : Call p Γ) (s : KeyState p Γ) : PMF (x.Reply × KeyState p Γ) :=
  (lawWith (keeper ω g key) (Book.step ω g Q key.pub x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem lawWith_whole {Q' τ : Type} {R' : Q' → Type} (h : (x : Q') → τ → PMF (R' x × τ)) (x : Call p Γ) (s : KeyState p Γ) (t : τ) :
    lawWith h (whole ω g Q key x s) t = (wholeLaw ω Q g key x s).map (·, t) := by
  have e {α σ : Type} (H : (y : Ask p) → σ → PMF (y.Reply × σ)) (c : Asker p α) (u : σ) :
      lawWith h (c.serve (fun y u => sample (H y u)) u) t = (lawWith H c u).map (·, t) := by
    induction c generalizing u with
    | ret a => exact (PMF.pure_map (·, t) (a, u)).symm
    | draw l k ih => exact (congrArg l.bind (funext fun b => ih b u)).trans (PMF.map_bind ..).symm
    | ask y k ih => exact (congrArg (H y u).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
  rw [whole, lawWith_map, e, wholeLaw, PMF.map_comp, PMF.map_comp]; rfl
theorem law_whole (x : Call p Γ) (s : KeyState p Γ) : law (whole ω g Q key x s : Shut _) = wholeLaw ω Q g key x s := by
  rw [whole, Gyre.Online.law_map, law_serve]; rfl
/-- The win of a run under one key. -/
def won (g : Bytes → Out) (key : Key) (r : (Bytes × Sig) × KeyState p Γ) : ℝ≥0∞ :=
  accepted g key.pub.pk r.1 * ind (r.1.1 ∉ r.2.1.signed)
theorem law_signing (expandA : Rho → Mat) (A : Network p Γ) : law (signing ω g expandA Q A) True = mean (newKey expandA) fun key =>
    mean (lawWith (wholeLaw ω Q g key) (A key.pub) ({}, {}, {})) (won g key) := by
  refine (law_draw (newKey expandA) _).trans (congrArg _ (funext fun key => ?_))
  let f (r : (Bytes × Sig) × KeyState p Γ) : Shut Prop := accepts (LowerBounds.Exact.fixedHash g) 55 key.pub.pk r.1.1 r.1.2 >>=
    fun b => pure (b ∧ r.1.1 ∉ r.2.1.signed)
  have e := (Gyre.Online.law_bind ((A key.pub).serve (whole ω g Q key) ({}, {}, {})) f).trans (congrArg (PMF.bind · _) (Late.law_served ..))
  refine (congrFun (congrArg _ e) True).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [law_whole, f, Gyre.Online.law_bind, Gyre.Online.law_pure, mean_bind, mean_pure, ind_and, mean_mul_const, mean_ind_true]
  rfl
theorem same_value (ok : Γ.Ok) (A : Network p Γ) : mean (lawWith (wholeLaw ω Q g key) (A key.pub) ({}, {}, {})) (won g key) =
    value ω Q (truly ω g key) {} (around ω g Q A key.pub) (wins g key.pub.pk) := by
  have run := (Runs.serve (Inv ω Q g key) (Book.step ω g Q key.pub) (fun x B s V i => i.step ok x) (A key.pub) {} {} {} .start).same
  have e := mean_lawWith_serve (keeper ω g key) (Book.step ω g Q key.pub) (A key.pub) {} ({}, {}) fun r => won g key (r.1.1, r.1.2, r.2)
  rw [value, around, mean_lawWith_map, ← run.1]
  refine e.symm.trans (mean_congr _ fun r hr => ?_)
  simp only [won, wins, (run.2 r hr).linked.signed]

theorem oneReader : OneReader := fun p Γ ω H expandA Q A ok => by
  intro W
  rw [show game ω H expandA Q (around ω H Q A) = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
    play ω H expandA Q (around ω H Q A) (a, s) (fun _ => trueEntry ω a.2) fun _ => True : Shut Prop) from rfl, pr_matrix]
  refine congrArg ENNReal.toReal ((law_signing expandA A).trans ?_)
  simp only [law_play ω H expandA Q _ (fun M _ => trueEntry ω M), same_value ok, newKey, seeds, mean_bind', mean_pure', mean_map]
end NunatakCores.Plain
