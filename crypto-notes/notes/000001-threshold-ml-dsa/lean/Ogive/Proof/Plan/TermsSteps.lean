import Ogive.Proof.Plan.Terms
import Common.Tools.Mean
/-! # The steps of the proof on terms

A run *stops* at a hit or at the charge ⊤, and from then on the charge stands still. Until a stop both worlds with books are equal to a host that keeps the values of
the handles that are made, and this host is equal to the *kernel*, which draws the value of each handle when it is made. In the kernel a hit within the charge Φ has the
chance Φ at most. -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
namespace Terms
variable {𝒯 : Terms} {α : Type}
def State.Stop (s : 𝒯.State) : Prop := s.hit ∨ s.charge = ⊤
/-- A verdict that reads only the charge after a stop. -/
def cut (φ : ℝ≥0∞ → Prop) (f : Bool → 𝒯.State → Prop) (b : Bool) (s : 𝒯.State) : Prop := if s.Stop then φ s.charge else f b s
/-- The values that a table holds. -/
def fill (T : Tab 𝒯.V) : 𝒯.Vals := fun h => (T h).getD (𝒯.blank h)
/-- The host that keeps values. -/
def kept (late : Bool) : (x : 𝒯.Call) → 𝒯.State × Tab 𝒯.V → 𝒯.Code (x.Reply × 𝒯.State × Tab 𝒯.V)
  | .make h, (s, T) => if h ∈ s.made then pure ((), s.next (fill T) (.make h) (), T) else
      (fun v => ((), s.next (fill (update T h (some v))) (.make h) (), update T h (some v))) <$>
        if late ∧ 𝒯.own h then cell h else cast (𝒯.same h (fill T)) <$> pub (𝒯.point h (fill T))
  | .bind h, (s, T) => if h ∈ s.made then pure ((), s.next (fill T) (.bind h) (), T) else
      (fun v => ((), s.next (fill (update T h (some v))) (.bind h) (), update T h (some v))) <$> cast (𝒯.same h (fill T)) <$> pub (𝒯.point h (fill T))
  | x, (s, T) => (fun y => (y, s.next (fill T) x y, T)) <$> (reply (fill T) (if late then s.written else fun _ => none) x).via pub
variable (𝒯) in
def stored (late : Bool) (fin : Bool → 𝒯.State → Prop) : Game Unit (Call.Reply (𝒯 := 𝒯)) Bool :=
  .on (laws 𝒯.ν 𝒯.μ) (pure ((), .start, fun _ => none)) (kept late) fun b s => pure (decide (fin b s.1))
variable (𝒯) in
/-- The books, the values of handles, and the table of the public oracle. -/
structure Deep where (s : 𝒯.State) (T : Tab 𝒯.V) (G : Tab 𝒯.W)
def kernel : (x : 𝒯.Call) → 𝒯.Deep → PMF (x.Reply × 𝒯.Deep)
  | .ask z, ⟨s, T, G⟩ => (lazyT 𝒯.ν (call z) G).map fun r => (r.1, ⟨s.next (fill T) (.ask z) r.1, T, r.2⟩)
  | .make h, ⟨s, T, G⟩ => if h ∈ s.made then .pure ((), ⟨s.next (fill T) (.make h) (), T, G⟩) else
      (𝒯.μ h).map fun v => ((), ⟨s.next (fill (update T h (some v))) (.make h) (), update T h (some v), G⟩)
  | .bind h, ⟨s, T, G⟩ => if h ∈ s.made then .pure ((), ⟨s.next (fill T) (.bind h) (), T, G⟩) else
      (lazyT 𝒯.ν (call (𝒯.point h (fill T))) G).map fun r => let T' := update T h (some (cast (𝒯.same h (fill T)) r.1))
        ((), ⟨s.next (fill T') (.bind h) (), T', r.2⟩)
  | .unlock P, ⟨s, T, G⟩ => .pure ((), ⟨s.next (fill T) (.unlock P) (), T, write (fill T) G (s.shut.filter P)⟩)
  | .get h, ⟨s, T, G⟩ => .pure (fill T h, ⟨s.next (fill T) (.get h) (fill T h), T, G⟩)
  | .look b, ⟨s, T, G⟩ => .pure (𝒯.view b (fill T), ⟨s.next (fill T) (.look b) (𝒯.view b (fill T)), T, G⟩)
  | .test t, ⟨s, T, G⟩ => .pure (false, ⟨s.next (fill T) (.test t) false, T, G⟩)
  | .note d, ⟨s, T, G⟩ => .pure ((), ⟨s.next (fill T) (.note d) (), T, G⟩)
/-- The chance of fin in the kernel. -/
def deep (fin : Bool → 𝒯.State → Prop) (p : Prog 𝒯.Call Call.Reply Bool) : ℝ≥0∞ :=
  val kernel (fun b st => ind (fin b st.s)) p ⟨.start, fun _ => none, fun _ => none⟩
/-- The handles that a fact reads. -/
def Fact.reads : 𝒯.Fact → List 𝒯.H | seen b _ => 𝒯.reads b | .at h _ => 𝒯.needs h | has h _ => [h]
/-- All that the state names is made. It holds while the charge is finite and no call has hit. -/
structure State.Sane (s : 𝒯.State) : Prop where
  shut : ∀ h ∈ s.shut, h ∈ s.made
  needs : ∀ h ∈ s.made, ∀ d ∈ 𝒯.needs h, d ∈ s.made
  facts : ∀ φ ∈ s.facts, ∀ d ∈ φ.reads, d ∈ s.made
end Terms
open Terms
def TermsPlain : Prop := ∀ (𝒯 : Terms) B, 𝒯.plain.chance B = (𝒯.game false fun b _ => b).chance B
def TermsStored : Prop := ∀ (𝒯 : Terms) B late φ f, (𝒯.game late (cut φ f)).chance B = (𝒯.stored late (cut φ f)).chance B
def TermsUntil : Prop := ∀ (𝒯 : Terms) B late φ f, .ofReal ((𝒯.stored late (cut φ f)).chance B) = deep (cut φ f) (B ())
def TermsRisk : Prop := ∀ (𝒯 : Terms) (p : Prog 𝒯.Call Call.Reply Bool) (Φ : ℝ≥0∞), deep (fun _ s => s.hit ∧ s.charge ≤ Φ) p ≤ Φ

theorem Terms.game_mono {𝒯 : Terms} {late : Bool} {f f' : Bool → 𝒯.State → Prop} (h : ∀ b s, f b s → f' b s) (B) :
    (𝒯.game late f).chance B ≤ (𝒯.game late f').chance B := by
  refine chance_le (𝒯.game late f) (𝒯.game late f') Eq (fun F F' e => avg_le_avg fun y _ => e _ _ _ rfl)
    (fun x s t F F' e k => by subst e; exact avg_le_avg fun y _ => k _ _ _ rfl) ?_ B
  rintro b s _ rfl
  show (PMF.pure (decide (f b s.1)) : PMF Bool) true ≤ (PMF.pure (decide (f' b s.1)) : PMF Bool) true
  by_cases e : f b s.1 <;> simp [e, h b s.1]
theorem Terms.deep_le {𝒯 : Terms} {f f' f'' : Bool → 𝒯.State → Prop} (h : ∀ b s, f b s → f' b s ∨ f'' b s) (p) :
    deep f p ≤ deep f' p + deep f'' p := by
  unfold deep val avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases e : f r.1 r.2.s
  · rcases h _ _ e with k | k <;> simp [ind, e, k]
  · simp [ind, e]
theorem hidesTerms_of (a : TermsPlain) (b : TermsStored) (c : TermsUntil) (d : TermsRisk) : HidesTerms := fun 𝒯 B Φ h => by
  have e late φ f : .ofReal ((𝒯.game late (cut φ f)).chance B) = deep (cut φ f) (B ()) := by rw [b, c]
  have add (φ φ' : ℝ≥0∞ → Prop) (l l' : Bool) (k : ∀ x, φ x → φ' x ∨ x ≤ .ofReal Φ) :
      (𝒯.game l (cut φ fun b _ => b)).chance B ≤ (𝒯.game l' (cut φ' fun b _ => b)).chance B + Φ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg _ _) h), ENNReal.ofReal_add (chance_nonneg _ _) h, e, e]
    refine (deep_le (fun b s => ?_) _).trans (add_le_add_right (d 𝒯 (B ()) (.ofReal Φ)) _)
    unfold cut; split_ifs with m
    · intro x
      rcases k _ x with x | x
      · exact .inl x
      · exact .inr ⟨m.resolve_right fun t => ENNReal.ofReal_ne_top (top_le_iff.1 (t ▸ x)), x⟩
    · exact .inl
  have back (l : Bool) : (𝒯.game l (cut (fun _ => False) fun b _ => b)).chance B ≤ 𝒯.plain.chance B := by
    have : (𝒯.game l (cut (fun _ => False) fun b _ => b)).chance B = (𝒯.game false (cut (fun _ => False) fun b _ => b)).chance B := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (chance_nonneg _ _), e, e]
    rw [this, a]
    exact game_mono (fun b s => by unfold cut; split_ifs <;> simp) B
  refine ⟨?_, ?_, le_trans (game_mono (fun b s => ?_) B) (back true)⟩
  · rw [a]
    refine (game_mono (f' := cut (fun _ => True) fun b _ => b) (fun b s => by unfold cut; split_ifs <;> simp) B).trans
      ((add _ (.ofReal Φ < ·) false true fun x _ => (le_or_gt x _).symm).trans (add_le_add_left (game_mono (fun b s => ?_) B) _))
    unfold cut; split_ifs with m
    · exact .inr
    · exact fun x => .inl ⟨x, fun t => m (.inl t)⟩
  · refine (game_mono (f' := cut (· ≤ .ofReal Φ) fun b _ => b) (fun b s => by unfold cut; split_ifs <;> tauto) B).trans
      ((add _ (fun _ => False) true true fun x => .inr).trans (add_le_add_left (back true) _))
  · unfold cut State.Stop; split_ifs <;> tauto
theorem Terms.game_add {𝒯 : Terms} {late : Bool} {f f' f'' : Bool → 𝒯.State → Prop} (h : ∀ b s, f b s → f' b s ∨ f'' b s) (B) :
    (𝒯.game late f).chance B ≤ (𝒯.game late f').chance B + (𝒯.game late f'').chance B :=
  splits _ _ _ _ (𝒯.game late f) B (Bool × 𝒯.State) (fun b s => pure (b, s)) (fun r => decide (f r.1 r.2)) (fun r => decide (f' r.1 r.2))
    (fun r => decide (f'' r.1 r.2)) fun r => by simpa using h r.1 r.2
/-- Both worlds with books are equal until a stop, and either bounds the plain world. -/
def WatchesTerms : Prop := ∀ (𝒯 : Terms) (B : Caller (Call.Reply (𝒯 := 𝒯))),
  (∀ φ f, (𝒯.game false (cut φ f)).chance B = (𝒯.game true (cut φ f)).chance B) ∧
  (∀ f : Bool → 𝒯.State → Prop, (𝒯.game false fun b s => f b s ∧ ¬ s.Stop).chance B = (𝒯.game true fun b s => f b s ∧ ¬ s.Stop).chance B) ∧
  ∀ (Φ : ℝ) late, 0 ≤ Φ → (𝒯.game late fun _ s => s.hit ∧ s.charge ≤ .ofReal Φ).chance B ≤ Φ ∧
    𝒯.plain.chance B ≤ (𝒯.game late fun b s => b ∧ ¬ s.hit ∨ .ofReal Φ < s.charge).chance B + Φ
/-- From the world with books and no own cells to the late one. -/
def EntersTerms : Prop := ∀ (𝒯 : Terms) (B : Caller (Call.Reply (𝒯 := 𝒯))) (Φ : ℝ), 0 ≤ Φ →
  (𝒯.game false fun b s => (b ∨ s.hit) ∧ s.charge ≤ .ofReal Φ).chance B ≤ (𝒯.game true fun b s => b ∧ ¬ s.Stop).chance B + Φ
theorem watchesTerms_of (a : TermsPlain) (b : TermsStored) (c : TermsUntil) (d : TermsRisk) : WatchesTerms := fun 𝒯 B => by
  have e late φ f : .ofReal ((𝒯.game late (cut φ f)).chance B) = deep (cut φ f) (B ()) := by rw [b, c]
  have swap φ f : (𝒯.game false (cut φ f)).chance B = (𝒯.game true (cut φ f)).chance B := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (chance_nonneg _ _), e, e]
  refine ⟨swap, fun f => ?_, fun Φ late h => ⟨?_, ?_⟩⟩
  · have : (fun b s => f b s ∧ ¬ s.Stop) = cut (fun _ => False) f := by funext b s; unfold cut; split_ifs with m <;> simp [m]
    rw [this, swap]
  · have : (fun _ s => s.hit ∧ s.charge ≤ .ofReal Φ) = cut (𝒯 := 𝒯) (· ≤ .ofReal Φ) fun _ _ => False := by
      funext b s; unfold cut; split_ifs with m
      · exact propext ⟨And.right, fun x => ⟨m.resolve_right fun t => ENNReal.ofReal_ne_top (top_le_iff.1 (t ▸ x)), x⟩⟩
      · exact propext ⟨fun x => m (.inl x.1), False.elim⟩
    rw [← ENNReal.ofReal_le_ofReal_iff h, this, e, ← this]
    exact d 𝒯 _ _
  · have k : (fun (b : Bool) (s : 𝒯.State) => b ∧ ¬ s.hit ∨ .ofReal Φ < s.charge) = cut (.ofReal Φ < ·) fun b s => b ∨ .ofReal Φ < s.charge := by
      funext b s; unfold cut State.Stop; split_ifs with m
      · refine propext ⟨fun x => x.elim (fun x => ?_) id, .inr⟩
        rw [m.resolve_left x.2]; exact ENNReal.ofReal_lt_top
      · exact propext (or_congr_left ⟨And.left, fun x => ⟨x, fun t => m (.inl t)⟩⟩)
    cases late
    · rw [k, swap, ← k]; exact (hidesTerms_of a b c d 𝒯 B Φ h).1
    · exact (hidesTerms_of a b c d 𝒯 B Φ h).1
theorem entersTerms_of (w : WatchesTerms) : EntersTerms := fun 𝒯 B Φ h => by
  refine (game_add (f' := fun b s => b ∧ ¬ s.Stop) (f'' := fun _ s => s.hit ∧ s.charge ≤ .ofReal Φ) (fun b s x => ?_) B).trans
    (add_le_add ((w 𝒯 B).2.1 fun b _ => b).le ((w 𝒯 B).2.2 Φ false h).1)
  by_cases m : s.hit
  · exact .inr ⟨m, x.2⟩
  · exact .inl ⟨x.1.resolve_right m, fun t => ENNReal.ofReal_ne_top (top_le_iff.1 (t.resolve_left m ▸ x.2))⟩
end Ogive
