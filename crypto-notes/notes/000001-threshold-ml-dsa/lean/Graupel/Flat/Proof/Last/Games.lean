import Graupel.Flat.Proof.Last.Bridge
import Graupel.Flat.Proof.Last.Algebra
/-! # The last lock secret: the two games, with the last streams in a table of their own -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {α : Type} (C : Caps)
instance (z : Inner) : Countable z.Ans := by
  rcases z with (_ | _) | _ <;> exact Finite.to_countable
/-- The symbols of both games, where the last stream is read only if the last secret leads. -/
def probeLock (b : Bool) (k : Holder) (x : Close) (d : Try) (s : Unit) (h : Held) :
    Prog Inner Inner.Ans (x.Symbols × Unit) := do
  let B ← each 4 fun j => call (Sum.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩)
  if Shut x d h then do
    let X ← call (Sum.inl (Base.last d.id d.k d.report))
    (·, s) <$> sample (led C b (k.g 4) x d h (digitsMask B k.g x h) X)
  else (·, s) <$> sample (placed C (x.ask d.uk) (digitsMask B k.g x h))
def direct (z : Inner) (s : Unit) : Prog Inner Inner.Ans (z.Ans × Unit) := (·, s) <$> call z
def probe (b : Bool) (k : Holder) : InCode Named Unit :=
  shaped C k call direct (noting C fun s _ => s) (probeLock C b k)
theorem noting_unit : noting (R := Inner.Ans) C (fun (s : Unit) _ => s) = fresh C named := by
  funext nb n s
  exact (congrArg (· <$> fresh C named nb n s) Option.map_id).trans (id_map _)
theorem tried_le {lock lock' : Holder → (x : Close) → Try → Unit → Held → Prog Inner Inner.Ans (x.Symbols × Unit)}
    (e : ∀ g k x d s h, fixed g (lock k x d s h) = fixed g (lock' k x d s h)) (B) :
    (tried C (fun k => shaped C k call direct (fresh C named) (lock k)) ()).chance B ≤
      (tried C (fun k => shaped C k call direct (fresh C named) (lock' k)) ()).chance B := by
  refine on_le Inner.dist (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 y.2 rfl)
    (fun g x s t F F' r h => ?_) (fun g a s t r => by subst r; exact le_rfl) B
  subst r
  refine le_trans (le_of_eq (congrArg (avg · F) ?_)) (avg_le_avg fun y _ => h y.1 y.2 y.2 rfl)
  obtain ⟨k, t, s⟩ := s
  rcases x with z | nb | (x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x)
  any_goals rfl
  simp only [hosting, fixed_map]
  cases hs : t.stage x.τ with
  | told μ d =>
    rw [serve_told C k _ _ _ _ hs, serve_told C k _ _ _ _ hs]
    simp only [closing]
    cases d.held with
    | none => rfl
    | some a =>
      by_cases ag : x.agreed
      · simp only [Option.elim, if_pos ag, fixed_map, fixed_bind, e]
      · simp only [Option.elim, if_neg ag]
  | _ => simp only [Code.serve, hs]
theorem fixed_cells (g : Values) (x : Close) (d : Try) (h : Held) :
    fixed g (each 4 fun j => call (Sum.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩) : Prog Inner Inner.Ans _) =
      .pure fun j => g (.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩) := by
  simp only [Lock.fixed_told, Lock.told_each, Lock.told_call, Lock.each_pmf_pure]
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem whole_le (B) : (tried C (whole C) ()).chance B ≤ (tried C (probe C true) ()).chance B := by
  unfold probe
  rw [noting_unit]
  refine tried_le C (lock := fun k x d s h => (·, s) <$> fullLock C k call x d h d.uk) (fun g k x d s h => ?_) B
  simp only [fullLock, matrices, probeLock, fixed_map, fixed_bind, fixed_cells, PMF.pure_bind, fixed_pure, fixed_sample]
  split_ifs with c
  · simp only [fixed_bind, fixed_map, fixed_sample, call, fixed, PMF.pure_bind, led, if_true]
  · simp only [fixed_map, fixed_sample, call, fixed, PMF.pure_bind, lastTerm_open _ x d h _ c, add_zero]
theorem le_lastless (B) : (tried C (probe C false) ()).chance B ≤ (tried C (lastless C) ()).chance B := by
  unfold probe
  rw [noting_unit]
  refine tried_le C (lock' := fun k x d s h => (·, s) <$> digitsLock C k x d h d.uk) (fun g k x d s h => ?_) B
  simp only [digitsLock, probeLock, fixed_map, fixed_bind, fixed_cells, PMF.pure_bind]
  split_ifs with c
  · simp only [fixed_bind, fixed_map, fixed_sample, call, fixed, PMF.pure_bind, led, Bool.false_eq_true, if_false]
  · simp only [fixed_map, fixed_bind, fixed_cells, fixed_sample, PMF.pure_bind]

/-! ## The last streams leave the oracle's table -/
def keep : (z : Inner) → Kept → Prog Inner Inner.Ans (z.Ans × Kept)
  | .inl (.last id p r), S => sample (peek S (id, p, r))
  | z, S => (·, S) <$> call z
def laid (T : Tab Inner.Ans) (S : Kept) : Tab Inner.Ans
  | .inl (.last id p r) => S (id, p, r)
  | z => T z
theorem laid_other (T S) (z : Inner) (hz : ∀ id p r, z ≠ .inl (.last id p r)) (v) :
    update (laid T S) z (some v) = laid (update T z (some v)) S := by
  funext z'
  by_cases e : z' = z
  · subst e
    rcases z' with (y | ⟨id, p, r⟩) | c
    · simp only [laid, update_self]
    · exact absurd rfl (hz id p r)
    · simp only [laid, update_self]
  · rw [update_of_ne e]
    rcases z' with (y | ⟨id, p, r⟩) | c <;> simp only [laid, update_of_ne e]
theorem laid_last (T S id p r) (v : LastStream) :
    update (laid T S) (.inl (.last id p r)) (some v) = laid T (update S (id, p, r) (some v)) := by
  funext z'
  by_cases e : z' = .inl (.last id p r)
  · subst e; simp only [laid, update_self]
  · rw [update_of_ne e]
    rcases z' with (y | ⟨id', p', r'⟩) | c
    · rfl
    · exact (update_of_ne (fun h : (id', p', r') = (id, p, r) => e (by cases h; rfl)) _ S).symm
    · rfl
theorem lazy_keep (p : Prog Inner Inner.Ans α) (T S) :
    lazy Inner.dist p (laid T S) = lazy Inner.dist (Prod.fst <$> p.serve keep S) T := by
  induction p generalizing T S with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b T S)
  | ask z f ih =>
    have other (hz : ∀ id p r, z ≠ .inl (.last id p r)) (e : laid T S z = T z) :
        lazy Inner.dist (.ask z f) (laid T S) = lazy Inner.dist (.ask z fun v => Prod.fst <$> (f v).serve keep S) T := by
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ (e.trans h), ih]
      | none => simp only [lazy_ask_none _ h, lazy_ask_none _ (e.trans h), laid_other T S z hz, ih]
    rcases z with (y | ⟨id, p, r⟩) | c
    · exact other nofun rfl
    · show _ = (peek S (id, p, r)).bind fun y => lazy Inner.dist (Prod.fst <$> (f y.1).serve keep y.2) T
      cases h : S (id, p, r) with
      | some v => rw [lazy_ask_some (v := v) _ h, peek, h, Option.elim_some, PMF.pure_bind, ih]
      | none =>
        rw [lazy_ask_none f (T := laid T S) h, peek, h, Option.elim_none, PMF.bind_map]
        exact congrArg _ (funext fun v => by rw [laid_last, ih]; rfl)
    · exact other nofun rfl
def keptWorld (G : Values) (z : Inner) (S : Kept) : PMF (z.Ans × Kept) := fixed G (keep z S)
theorem kept_still (G : Values) : Still call direct G (keptWorld G) :=
  ⟨fun _ _ => lawWith_call .., fun _ _ _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)),
    fun _ _ _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))⟩
theorem with_cells {Q' ω : Type} {R : Q' → Type} {world : (y : Q') → ω → PMF (R y × ω)} {n : ℕ} {f : Fin n → Prog Q' R α}
    {v : Fin n → α} {w : ω} (e : ∀ j, lawWith world (f j) w = .pure (v j, w)) : lawWith world (each n f) w = .pure (v, w) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, lawWith_seq, e, PMF.pure_bind, ih (v := fun j => v j.succ) fun j => e j.succ, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, w)) (Fin.cons_self_tail v)
theorem kept_acts (G : Values) (b : Bool) (k : Holder) (x : Act) (S : Kept) :
    acts (keptWorld G) direct (fun s _ => s) (probeLock C b k) x ((), S) =
      (kept C k G b (k.g 4) x S).map fun r => (r.1, (), r.2) := by
  have look (z : Point) (S : Kept) : lawWith (keptWorld G) (call (Sum.inl (Base.last z.1 z.2.1 z.2.2))) S = peek S z :=
    (lawWith_call ..).trans (fixed_sample ..)
  rcases x with z | l | ⟨x, d, h⟩
  · simp only [acts, kept, direct, lawWith_map, look, PMF.map_comp, comp_def]
  · exact (PMF.pure_map (fun r : Unit × Kept => (r.1, (), r.2)) ((), S)).symm
  · simp only [acts, kept, probeLock, lawWith_seq]
    rw [with_cells (v := fun j => G (.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩)) fun j => lawWith_call .., PMF.pure_bind]
    split_ifs
    · simp only [lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, comp_def]
      exact congrArg₂ PMF.bind (look (spot d) S) rfl
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
      rfl
theorem fst_true {σ : Type} (p : PMF (Bool × σ)) : p.map Prod.fst true = mean p fun r => indB r.1 := map_true p _
/-- Each of the two games, as a program whose chance at fixed values is a mean of runs on the acts. -/
theorem probe_eq (b : Bool) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) : ∃ p : Prog Inner Inner.Ans Bool,
    (tried C (probe C b) ()).chance B = (lazy Inner.dist p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true =
      mean holders fun k => worth C k G (kept C k G b (k.g 4)) (B k.toGiven) .start fun _ => none := by
  have e : (fun _ => none) = laid (fun _ => none) fun _ => none := by
    funext z; rcases z with (_ | _) | _ <;> rfl
  refine ⟨_, (chance_on ..).trans (congrArg (fun q : PMF Bool => (q true).toReal)
    ((congrArg _ e).trans (lazy_keep ..))), fun G => ?_⟩
  rw [fixed_map, Lock.fixed_serve, fst_true]
  refine (play_eq C (fun s _ => s) (probeLock C b) (fun _ => kept_still G) holders () _ B).trans ?_
  exact congrArg _ (funext fun k => worth_proj C k (fun S => ((), S)) (kept_acts C G b k) G _ _ _)
end Graupel.Flat.Signer.Fifth
