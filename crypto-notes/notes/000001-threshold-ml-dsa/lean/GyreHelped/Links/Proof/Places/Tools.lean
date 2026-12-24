import GyreHelped.Links.Proof.Places.Cut
import GyreHelped.Links.Proof.Tables.General
import GyreHelped.Engine.Proof.Lazy.Tools
import Common.Channels.Quantum.Proof.CoreTools
/-! # Fine tables have the distribution of whole ones -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Function Common Common.Channels GyreHelped.Engine
open Common.Channels.Fixed (pinH inline lazy_inline fixed_inline lazy_le_of_fixed)
open GyreHelped.Engine.Lazy (Near bind_congr_leaves)
open scoped ENNReal
variable {p : Setup} {Q G G' Z α β σ τ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type}

/-- The first family of calls through `h`, and the second passed on. -/
def beside (h : (x : G) → Prog G' RG' (RG x)) : (x : G ⊕ Z) → Prog (G' ⊕ Z) (Two RG' V) (Two RG V x)
  | .inl y => (h y).via fun a => call (R := Two RG' V) (.inl a)
  | .inr z => call (R := Two RG' V) (.inr z)
theorem up_keeps' (ν : (z : Z) → PMF (V z)) (c : Prog G RG α) (T) :
    (c.via fun a => call (R := Two RG V) (.inl a)).serve (keeps ν) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem aside_via (ν : (z : Z) → PMF (V z)) (h : (x : G) → Prog G' RG' (RG x)) (c : Prog (G ⊕ Z) (Two RG V) α) :
    (aside ν c).via h = aside ν (c.via (beside h)) := by
  unfold aside
  rw [via_map, via_serve, serve_via]
  congr 2
  funext x T
  rcases x with y | z
  · simp only [keeps, beside, via_map, via_call, up_keeps']
  · simp only [keeps, beside, serve_call]
    cases T z <;> simp only [via_pure, via_map, via_sample]
/-- `serve_abs` along states that keep `I`. -/
theorem serve_abs_on (abs : σ → τ) {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)} {I : σ → Prop}
    (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (k : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (A : Prog Q R α) {s : σ} (hs : I s) : (fun r => (r.1, abs r.2)) <$> A.serve h s = A.serve h' (abs s) := by
  induction A generalizing s with
  | ret a => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b hs)
  | ask x f ih =>
    show _ <$> (h x s >>= _) = h' x (abs s) >>= _
    rw [← e x s hs, _root_.map_bind, bind_map_left]
    exact bind_congr_leaves (k x s hs) fun r hr => ih r.1 hr

theorem via_congr_calls {o : Q → Bool} {c : Prog Q R α} (hc : c.Calls o 0) {h h' : (x : Q) → Prog G RG (R x)}
    (e : ∀ x, o x = false → h x = h' x) : c.via h = c.via h' := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b))
  | ask x k ih =>
    have hx : o x = false := by have := hc.1; cases h : o x <;> simp_all
    show h x >>= _ = h' x >>= _
    rw [e x hx]
    exact bind_congr fun r => ih r (by simpa using hc.2 r)
theorem serve_map_call (h : (x : Q) → σ → Prog G RG (R x × σ)) (x : Q) (f : R x → β) (s : σ) :
    (f <$> call x : Prog Q R β).serve h s = (fun r => (f r.1, r.2)) <$> h x s := by rw [serve_map, serve_call]
theorem law_aside (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → PMF (RG x × σ)) (c : Prog (G ⊕ Z) (Two RG V) α) (s : σ) :
    lawWith h (aside ν c) s = lazy ν (inline h c s) fun _ => none := by
  rw [lazy_inline, aside, lawWith_map]
theorem lazy_eq_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {c c' : Prog Z V α} (e : ∀ g, fixed g c = fixed g c') :
    lazy ν c (fun _ => none) = lazy ν c' fun _ => none := ext_mean fun F => 
  le_antisymm (lazy_le_of_fixed ν c c' F F fun g => by rw [e g]) (lazy_le_of_fixed ν c' c F F fun g => by rw [e g])
theorem fixed_parts {Z' : Type} {V' : Z' → Type} (b : Z' → Z) (π : (z : Z') → V (b z) → V' z) (g : (z : Z) → V z) (c : Prog Z' V' α) :
    fixed g (c.via fun z => π z <$> call (b z)) = fixed (fun z => π z (g (b z))) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _

variable (st : Streams p V)
/-- The entry that holds a cell of the fine table. -/
def entry : Fine st → Z | .inl z => z.1 | .inr x => x.1.1
/-- A cell's part of its entry. -/
def part : (x : Fine st) → V (entry st x) → x.Out st | .inl _, v => v | .inr x, v => (st x.1.1).get x.1.2 v x.2
def put : (x : Fine st) → V (entry st x) → x.Out st → V (entry st x)
  | .inl _, _, a => a
  | .inr x, v, a => ((st x.1.1).get x.1.2).symm (update ((st x.1.1).get x.1.2 v) x.2 a)
/-- The fine table that a whole table gives. -/
def parts (g : (z : Z) → V z) : (x : Fine st) → x.Out st := fun x => part st x (g (entry st x))
def split (ν : (z : Z) → PMF (V z)) (hν : ∀ z e, st z = some e → (unif (Fin p.len → Fq)).map e.symm = ν z) :
    Split (Fine.law st ν) ν where
  b := entry st
  π := part st
  put := put st
  get_put := by rintro (z | x) v a <;> simp [part, put]
  other := by
    rintro (⟨z, hz⟩ | ⟨⟨z, hz⟩, i⟩) (⟨y, hy⟩ | ⟨⟨y, hy⟩, j⟩) h v a ne <;> simp only [entry] at h <;> subst h
    · exact absurd rfl ne
    · simp [hz] at hy
    · simp [hy] at hz
    · have hji : j ≠ i := fun e => ne (by subst e; rfl)
      show (st y).get hy (((st y).get hy).symm (update ((st y).get hy v) i a)) j = (st y).get hy v j
      rw [Equiv.apply_symm_apply, update_of_ne hji]
  law := by
    rintro (z | ⟨⟨z, hz⟩, i⟩) g
    · exact congrArg _ (funext fun a => (mean_const _ _).symm)
    · have e := hν z _ (Option.some_get hz).symm
      show mean (ν z) g = mean (unif Fq) fun a => mean (ν z) fun v => g (put st (.inr (⟨z, hz⟩, i)) v a)
      rw [← e]
      refine (mean_map _ _ (g : V z → ℝ≥0∞)).trans ?_
      simp only [mean_map, put, Equiv.apply_symm_apply]
      exact mean_lens (Ω := Fin p.len → Fq) (U := Fq) (fun v => v i) (fun v a => update v i a) (by simp) (by simp) (by simp)
        fun v => g (((st z).get hz).symm v)
/-- **Fine tables.** Code on a fine table that is the program on each whole table has its distribution. -/
theorem same_fine [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    (hν : ∀ z e, st z = some e → (unif (Fin p.len → Fq)).map e.symm = ν z) {c' : Prog (G ⊕ Fine st) (Two RG (Fine.Out st)) α}
    {c : Prog (G ⊕ Z) (Two RG V) α} (e : ∀ g, c'.via (pinH (parts st g)) = c.via (pinH g)) :
    (aside (Fine.law st ν) c').Same (aside ν c) := fun σ h s => by
  rw [law_aside, law_aside, (split st ν hν).lazy_eq]
  refine lazy_eq_of_fixed ν fun g => ?_
  rw [fixed_inline, ← e g, ← fixed_inline]
  exact fixed_parts _ _ g _
theorem each_pure {M : Type → Type _} [Monad M] [LawfulMonad M] {n : ℕ} (f : Fin n → β) : (each n fun i => (pure (f i) : M β)) = pure f := by
  induction n with
  | zero => exact congrArg pure (funext fun i => i.elim0)
  | succ n ih => simp only [each, ih, pure_bind]; exact congrArg pure (Fin.cons_self_tail f)
/-- On the parts of a whole table, a call reads the table with its streams cut. -/
theorem thin_pin (g : (z : Z) → V z) (x : G ⊕ Z) :
    (thin (RG := RG) st x).via (pinH (parts st g)) = pinH (fun z => cutOut st z (g z)) x := by
  rcases x with y | z
  · simp only [thin, via_call, pinH]
  · simp only [thin, pinH]
    split
    · rename_i h
      simp only [via_call, pinH, cutOut, h, Option.elim_none]
      rfl
    · rename_i e h
      simp only [via_map, eachOf, via_each, peek, via_call, pinH, each_pure, map_pure, cutOut, h, Option.elim_some]
      congr 2
      funext i
      simp only [cutVec, parts, part, entry, h, Option.get_some]
      split
      · rw [Equiv.symm_apply_apply]
      · rfl
theorem peek_pin (g : (z : Z) → V z) (x : Place st) :
    (peek (RG := RG) st x).via (pinH (parts st g)) = pure ((st x.1.1).get x.1.2 (g x.1.1) x.2) := by
  simp only [peek, via_call, pinH]
  rfl
end GyreHelped.Links.Places
