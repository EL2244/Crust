import Graupel.Flat.Proof.Keys.Trim
/-! # The gate key is drawn at fix and the unlock key at close -/
noncomputable section
namespace Graupel.Flat.Signer.Ahead
open Classical Function Common Common.Hop Graupel.Flat.Late
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Rejection (idealBlock)
variable {Q' Z β γ ρ δ σ : Type} {R : Q' → Type} {V : Z → Type}

/-- The rules keep a property of the code's state that each step keeps. -/
theorem serve_keeps {g : (q : Q') → R q} {c : Code R V β γ ρ δ σ} {C : Caps} {pub : PK} (Inv : σ → Prop) {s : σ} (inv : Inv s)
    (ora : ∀ z, ∀ r ∈ (fixed g (c.ora z s)).support, Inv r.2)
    (more : ∀ x n r, some r ∈ (fixed g (c.more x n s)).support → Inv r.2.2)
    (opens : ∀ d μ W, ∀ r ∈ (fixed g (c.opens d μ W s)).support, Inv r.2.2)
    (closes : ∀ x d, ∀ r ∈ (fixed g (c.closes x d s)).support, Inv r.2) (x : Call Z γ) (t : Tries β δ) :
    ∀ r ∈ (fixed g (c.serve C pub x (t, s))).support, Inv r.2.2 := by
  intro r m
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x <;> simp only [Code.serve] at m
  · obtain ⟨a, h, rfl⟩ := mem_map m; exact ora z a h
  · obtain ⟨_ | a, h, rfl⟩ := mem_map m
    exacts [inv, more _ _ a h]
  · split at m
    · split_ifs at m
      · obtain ⟨a, -, rfl⟩ := mem_map m; exact inv
      · rwa [mem_pure m]
    · rwa [mem_pure m]
  · split at m
    · obtain ⟨μ, -, m⟩ := mem_bind m
      obtain ⟨a, h, rfl⟩ := mem_map m; exact opens _ _ _ a h
    · rwa [mem_pure m]
  · split at m
    · split_ifs at m
      · obtain ⟨a, -, rfl⟩ := mem_map m; exact inv
      · rwa [mem_pure m]
    · rwa [mem_pure m]
  · split at m
    · obtain ⟨a, h, rfl⟩ := mem_map m; exact closes _ _ a h
    · rwa [mem_pure m]
variable (g : (z : Inner) → z.Ans)
/-- The written values are those of the table. -/
def Agrees (set : Cover) : Prop := ∀ y v, set y = some v → v = g (.inl (.H y))
variable {g} {set : Cover}
theorem read_true (h : Agrees g set) (y) : 
    fixed g (call (Sum.inl (Base.H y)) : Prog Inner Inner.Ans Out) = fixed g (read call set y) := by
  cases e : set y with
  | none => simp only [read, e, Option.elim]
  | some v => simp only [read, e, Option.elim, h y v e]; rfl
theorem put_true (h : Agrees g set) (y : Fin 16 → Bytes) : Agrees g (set.put y fun j => g (.inl (.H (y j)))) := by
  unfold Cover.put
  generalize List.finRange 16 = l
  induction l generalizing set with
  | nil => exact h
  | cons j l ih =>
    refine ih fun z v e => ?_
    beta_reduce at e
    by_cases a : z = y j
    · subst a; rw [update_self] at e; exact (Option.some.inj e).symm
    · rw [update_of_ne a] at e; exact h z v e
theorem each_true (h : Agrees g set) (y : Fin 16 → Bytes) :
    fixed g (each 16 fun j => read call set (y j)) = .pure fun j => g (.inl (.H (y j))) := by
  simp only [fixed_each, ← read_true h, fixed_call, Lock.each_pmf_pure]
variable (k : Holder) (C : Caps)
theorem keyed_eq (g : (z : Inner) → z.Ans) (pub B) :
    value g (two k C) C pub B (.start, ()) = value g (lateCode C .keyed k) C pub B (.start, fun _ => none, ()) := by
  refine val_late_start (fun (t : Tries PlainBlock Try × Cover × Unit) G =>
      (dress (fun _ => canon) (fun τ => trim fun _ => G τ) t.1, t.2.2))
    (fun t τ μ => μ = unlockKeys ∧ Live (t.1.stage τ)) (fun t => Agrees g t.2.1) (fun o t _ i => ?_)
    (fun x ⟨t, s⟩ i => ?_) (fun x ⟨t, s⟩ i => ?_) B (.start, fun _ => none, ()) (fun _ _ e => by cases e) 0 fun _ _ h => h.2
  · exact congrArg (· true) (forges_congr (read_true i) ..)
  · refine serve_keeps (fun s : Cover × Unit => Agrees g s.1) i (fun z r m => ?_) (fun nb n r m => ?_) (fun d μ W r m => ?_) (fun x d r m => ?_) x t
    · obtain ⟨a, -, rfl⟩ := mem_map m; exact i
    · simp only [lateCode, late, fixed_fresh] at m
      split_ifs at m
      · obtain ⟨ids, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
        cases e; exact i
      · cases (PMF.mem_support_pure_iff ..).1 m
    · obtain ⟨a, h, rfl⟩ := mem_map m
      obtain ⟨o, ho, h⟩ := mem_bind h
      obtain ⟨y, -, rfl⟩ := mem_map h
      rw [each_true i, PMF.mem_support_pure_iff] at ho
      exact ho ▸ put_true i _
    · obtain ⟨a, -, rfl⟩ := mem_map m; exact i
  have mv := moves (g := g) (lateCode C .keyed k) C pub (t := t) x s
  rcases x with z | nb | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x
  · refine .still (fun _ => follows_ora ?_) fun r m j μ w => by rwa [show r.2.1 = t from mv r m] at w
    simp only [two, middle, lastless, whole, real, lateCode, late, fixed_map, PMF.map_comp]
    rcases z with (y | _) | _
    exacts [congrArg _ (read_true i y), rfl, rfl]
  · refine .still (fun _ => follows_more (fresh_map g C (make' := fun _ => idealBlock) (f := canon) (fun _ => rfl) Prod.snd ..)) fun r m j μ w => ?_
    obtain ⟨l, e⟩ := mv r m
    rwa [e] at w
  · by_cases a : ∃ b, Ready C x t b
    · obtain ⟨b, a⟩ := a
      refine ⟨fun _ => [(x.τ, unlockKeys)], .inl ⟨fun G => ?_, fun r m j μ w => ?_⟩⟩
      · simp only [serve_ready _ C pub a, serve_ready _ C pub (ready_dress C a), two, middle, lateCode, late, pairs, begin, fixing,
          fixed_map, fixed_bind, fixed_sample, dither_canon, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, comp_def,
          after, draws, PMF.pure_map]
        refine congrArg _ (funext fun gk => (PMF.bind_comm ..).trans (congrArg _ (funext fun y => congrArg _ (funext fun uk => ?_))))
        rw [dress_took (e := fun τ => trim fun _ => G τ) fun τ' z => by simp only [ne_eq, z, not_false_eq_true, update_of_ne]]
        simp only [update_self]
        rfl
      · simp only [serve_ready _ C pub a] at m
        obtain ⟨v, -, rfl⟩ := mem_map m
        obtain ⟨rfl, w⟩ := w
        by_cases z : x.τ = j
        · exact .inl (by simp [lawOf, z])
        · exact .inr ⟨by simp [lawOf, z], rfl, by simpa only [took, Tries.put, update_of_ne (Ne.symm z)] using w⟩
    · have a := not_exists.1 a
      refine .still (fun G => ?_) fun r m j μ w => ?_
      · simp only [serve_unready _ C pub a, serve_unready _ C pub (unready_dress C a), fixed_pure, PMF.pure_map]
      · rw [serve_unready _ C pub a] at m; rwa [mem_pure m] at w
  · refine .still (fun _ => follows_opens (read_true i) fun d μ => ?_) fun r m j μ w => ⟨w.1, (mv r m).2.2 j w.2⟩
    simp only [two, middle, lastless, whole, real, lateCode, late, looked, fixed_map, fixed_bind, fixed_each, picked_trim,
      read_true i, picked_congr (read_true i), PMF.map_bind, PMF.map_comp]
    rfl
  · exact .still (fun _ => follows_tell fun d => telling_trim k _ (read_true i) d y) fun r m j μ w => ⟨w.1, (mv r m).2.2 j w.2⟩
  · by_cases a : ∃ μ d, t.stage x.τ = .told μ d
    · obtain ⟨μ, d, a⟩ := a
      refine .reads x.τ unlockKeys (fun uk => fixed g ((late C k call (looked k) (fun set => repicked k (read call set)) fun x d s =>
          closing C x d (fun h => (·, s) <$> digitsLock C k x d h uk) (unlockMasks C.bits k.zMatrix uk) s).serve C pub
          (.use (.close x)) (t, s))) ⟨rfl, by rw [a]; trivial⟩ ?_ (fun G => follows_close (fun _ => .rfl) fun d => ?_) fun y r m j ν w => ?_
      · simp only [serve_told _ C pub a, lateCode, late, digits, fixed_map, fixed_bind, fixed_sample, PMF.map_bind]
      · simp only [late, fixed_map, PMF.map_comp]
        exact (PMF.map_id _).symm
      · rw [serve_told _ C pub a] at m
        obtain ⟨v, -, rfl⟩ := mem_map m
        have z : j ≠ x.τ := by rintro rfl; simpa only [Tries.put, update_self, Live] using w.2
        exact ⟨⟨w.1, by simpa only [Tries.put, update_of_ne z] using w.2⟩, z⟩
    · have a : ∀ μ d, t.stage x.τ ≠ .told μ d := fun μ d e => a ⟨μ, d, e⟩
      refine .still (fun G => ?_) fun r m j μ w => ⟨w.1, (mv r m).2.2 j w.2⟩
      rw [serve_untold _ C pub a, serve_untold _ C pub fun μ d e => ?_, fixed_pure, fixed_pure, PMF.pure_map]
      cases z : t.stage x.τ <;> simp_all [dress, restage]
end Ahead
theorem keyed : Keyed := fun s C B => Ahead.tried_le (fun g k B =>
  ((Ahead.lastless_eq k C s g k.pk B).symm.trans ((Ahead.two_eq k C g k.pk B).trans (Ahead.keyed_eq k C g k.pk B))).le) B
end Graupel.Flat.Signer
