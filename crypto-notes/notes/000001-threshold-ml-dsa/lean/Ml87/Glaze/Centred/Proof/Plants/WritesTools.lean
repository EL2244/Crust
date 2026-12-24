import Ml87.Glaze.Centred.Proof.Plants.Tidy
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Product
-- A copy of `Glaze.Centred.Proof.Plants.WritesTools` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: tools -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β ι σ τ : Type} {C : Finset (Party Γ.ρ)}

/-! ## Programs that avoid some calls -/
section Quiet
variable {Q Q' : Type} {V : Q → Type} {V' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem q_bind {p : Prog Q V α} {f : α → Prog Q V β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) : (p >>= f).Calls o 0 := hp.bind hf
theorem q_each {k : ℕ} {f : Fin k → Prog Q V α} (h : ∀ i, (f i).Calls o 0) : (each k f).Calls o 0 := by simpa using Prog.Calls.each h
theorem q_across [Fintype ι] {f : ι → Prog Q V α} (h : ∀ i, (f i).Calls o 0) : (across f).Calls o 0 := (q_each fun _ => h _).map
theorem q_members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q V α} (h : ∀ i, (f i).Calls o 0) : (forMembers S d f).Calls o 0 :=
  q_each fun i => by split <;> [exact h i; trivial]
theorem q_elim {x : Option α} {p : Prog Q V β} {f : α → Prog Q V β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) : (x.elim p f).Calls o 0 := by
  cases x <;> [exact hp; exact hf _]
theorem q_via {g : (x : Q) → Prog Q' V' (V x)} (hg : ∀ x, (g x).Calls o' 0) (p : Prog Q V α) : (p.via g).Calls o' 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact q_bind (hg x) ih
theorem q_closed (p : Prog Empty Nil α) : (closed p : Prog Q V α).Calls o 0 := q_via (fun x => x.elim) p
theorem q_serve {h : (x : Q) → σ → Prog Q' V' (V x × σ)} (hh : ∀ x s, (h x s).Calls o' 0) (p : Prog Q V α) (s : σ) : (p.serve h s).Calls o' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact q_bind (hh x s) fun r => ih r.1 r.2
theorem q_ask {x : Q} {k : V x → Prog Q V α} (h : (Prog.ask x k).Calls o 0) : o x = false ∧ ∀ r, (k r).Calls o 0 :=
  ⟨by have := h.1; cases e : o x <;> simp_all, fun r => by simpa using h.2 r⟩
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {c : Prog Q V α} {f : α → Prog Q V β} (h : Leaves P c) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_all {P : α → Prop} (c : Prog Q V α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {P' : β → Prop} (c : Prog Q V α) {f : α → Prog Q V β} (h' : ∀ a, Leaves P' (f a)) : Leaves P' (c >>= f) :=
  leaves_bind (leaves_all (P := fun _ => True) c fun _ => trivial) fun a _ => h' a
theorem leaves_map {P' : β → Prop} (c : Prog Q V α) {f : α → β} (h' : ∀ a, P' (f a)) : Leaves P' (f <$> c) := leaves_seq (f := fun a => pure (f a)) c h'
theorem leaves_serve {I : σ → Prop} {k : (x : Q) → σ → Prog Q' V' (V x × σ)} (hk : ∀ x s, I s → Leaves (fun r => I r.2) (k x s))
    (c : Prog Q V α) {s : σ} (hs : I s) : Leaves (fun r => I r.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b hs
  | ask x f ih => exact leaves_bind (hk x s hs) fun r hr => ih r.1 hr
theorem ends_leaves {h : Host V σ} {P : α → Prop} {p : Prog Q V α} (l : Leaves P p) (s : σ) : ∀ r, .inr r ∈ (ends h p s).support → P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact l
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) s r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb
    · exact ih y.1 (l _) y.2 r hb
/-- A quantity that grows by at most the cost of each call. -/
theorem ends_grows {h : Host V σ} {c : Q → ℕ} {μ : σ → ℕ∞} (hh : ∀ x s r, .inr r ∈ (h x s).support → μ r.2 ≤ μ s + c x) {p : Prog Q V α} {n : ℕ}
    (hp : Paid c p n) (s : σ) : ∀ r, .inr r ∈ (ends h p s).support → μ r.2 ≤ μ s + n := by
  induction p generalizing s n with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact le_self_add
  | draw d k ih => intro r hr; obtain ⟨b, m, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b m) s r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb
    · refine (ih y.1 (hp.2 _) y.2 r hb).trans ((add_le_add_left (hh x s y hy) _).trans ?_)
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
theorem ends_congr {h h' : Host V σ} (e : ∀ x, o x = false → h x = h' x) {p : Prog Q V α} (hp : p.Calls o 0) (s : σ) : ends h p s = ends h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b (hp b) s)
  | ask x k ih =>
    simp only [ends, e x (q_ask hp).1]
    exact congrArg _ (funext fun r => by cases r <;> [rfl; exact ih _ ((q_ask hp).2 _) _])
end Quiet

/-! ## Tables -/
abbrev Cells (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
def drop : Use Γ.ρ → Bool | .piece .. | .noise .. | .agree .. => true | _ => false
/-- The cells that only level 2 reads. -/
def junk : Low π Γ R₀ → Bool | .cell _ u => drop u | _ => false
abbrev Lazy (y : Low π Γ R₀) : Prop := ¬ (y matches .pub (.coin ..) | .pub (.commit ..))
/-- What makes a point unfit for a new deal: the input of a toss, the seed of a matrix, or a salt. -/
def name : Low π Γ R₀ → Option ((Dig × (Party Γ.ρ → Dig)) ⊕ Rho ⊕ Dig)
  | .pub (.toss s c) => some (.inl (s, c)) | .pub (.matrix rho) => some (.inr (.inl rho))
  | .pub (.piece salt ..) | .pub (.noise salt ..) => some (.inr (.inr salt)) | _ => none
def names (T : Cells π Γ R₀) : Set ((Dig × (Party Γ.ρ → Dig)) ⊕ Rho ⊕ Dig) := {a | ∃ y, T y ≠ none ∧ name y = some a}
def Tie (T T' : Cells π Γ R₀) : Prop := ∀ y, junk y = false → T y = T' y
structure Moved (T T₁ : Cells π Γ R₀) : Prop where
  ext : ∀ y a, Lazy y → T y = some a → T₁ y = some a
  keep : ∀ y, junk y → T₁ y = T y
def Stable (b b₁ : Notes π Γ.ρ) : Prop := ∀ p sid, (b.sec p).sid = some sid → (b₁.sec p).sid = some sid ∧ (b₁.sec p).seeds = (b.sec p).seeds
variable {T T' T₁ T₂ : Cells π Γ R₀} {b b₁ b₂ : Notes π Γ.ρ}
theorem Moved.refl (T : Cells π Γ R₀) : Moved T T := ⟨fun _ _ _ h => h, fun _ _ => rfl⟩
theorem Moved.trans (h : Moved T T₁) (h' : Moved T₁ T₂) : Moved T T₂ :=
  ⟨fun y a l e => h'.ext y a l (h.ext y a l e), fun y j => (h'.keep y j).trans (h.keep y j)⟩
theorem Stable.refl (b : Notes π Γ.ρ) : Stable b b := fun _ _ h => ⟨h, rfl⟩
theorem Stable.trans (h : Stable b b₁) (h' : Stable b₁ b₂) : Stable b b₂ := fun p s e =>
  ⟨(h' p s (h p s e).1).1, (h' p s (h p s e).1).2.trans (h p s e).2⟩
theorem names_tie (h : Tie T T') : names T = names T' := by
  ext a; refine exists_congr fun y => and_congr_left fun e => ?_
  rw [h y (by cases y <;> first | rfl | cases e)]
theorem names_ro {y} {r} (hr : r ∈ (ro Low.law y T).support) : (names r.2).encard ≤ (names T).encard + (name y).isSome.toNat := by
  have sub : names r.2 ⊆ names T ∪ {a | name y = some a} := fun a ⟨w, h, e⟩ => by
    by_cases c : w = y
    · exact .inr (c ▸ e)
    · exact .inl ⟨w, by rwa [(mem_ro _ hr).1, update_of_ne c] at h, e⟩
  refine (Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans (add_le_add_right ?_ _))
  rcases name y with _ | a <;> simp [eq_comm]
/-- One program on two tables that differ in cells which it does not read. -/
theorem low_quiet {p : OnLow π Γ R₀ α} (hp : p.Calls junk 0) (t : Tie T T') {F F' : α × Cells π Γ R₀ → ℝ≥0∞}
    (le : ∀ a T₁ T₁', Tie T₁ T₁' → Moved T T₁ → F (a, T₁) ≤ F' (a, T₁')) : mean (lawWith (ro Low.law) p T) F ≤ mean (lawWith (ro Low.law) p T') F' := by
  induction p generalizing T T' with
  | ret a => simpa [lawWith] using le a T T' t (.refl T)
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun a _ => ih a (hp a) t le
  | ask y k ih =>
    obtain ⟨j, hk⟩ := q_ask hp
    simp only [lawWith, mean_bind]
    rcases e : T y with _ | v
    · rw [ro_none _ e, ro_none _ ((t y j).symm.trans e), mean_map, mean_map]
      have mv (v) : Moved T (update T y (some v)) := ⟨fun w a _ h => (update_of_ne (by rintro rfl; simp [e] at h) ..).trans h,
        fun w jw => update_of_ne (by rintro rfl; simp [j] at jw) ..⟩
      exact mean_mono _ fun v _ => ih v (hk v) (fun w jw => by by_cases c : w = y <;> [(subst c; simp); simp [update_of_ne c, t w jw]])
        fun a _ _ t' m => le a _ _ t' ((mv v).trans m)
    · rw [ro_some _ e, ro_some _ ((t y j).symm.trans e), mean_pure, mean_pure]; exact ih v (hk v) t le
def odd (y : Low π Γ R₀) : Bool := junk y || (name y).isSome
theorem low_subset {p : OnLow π Γ R₀ α} (hp : p.Calls odd 0) : ∀ r ∈ (lawWith (ro Low.law) p T).support, names r.2 ⊆ names T := by
  induction p generalizing T with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact le_rfl
  | draw d k ih => intro r hr; obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih a (hp a) r h
  | ask y k ih =>
    intro r hr; obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih a.1 ((q_ask hp).2 _) r h).trans fun x ⟨w, f, e⟩ => ⟨w, ?_, e⟩
    rwa [(mem_ro _ ha).1, update_of_ne (by rintro rfl; simpa [odd, e] using (q_ask hp).1)] at f

/-! ## The safe at level 5 -/
variable {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
def direct : Chan π Γ → Bool | .peek | .put .. => true | _ => false
def single : Chan π Γ → Bool | .pub _ | .use .. => true | _ => false
theorem code_odd (y : Chan π Γ) (hy : single y = false) (b) : (code C 5 z u y b).Calls odd 0 := by
  have pad (i j cm e) : (padAt C 5 z u i j cm e).Calls odd 0 := q_elim (.call_zero rfl _) fun _ => .call_zero rfl _
  have tag (i j cm e x) : (tagAt C 5 z u i j cm e x).Calls odd 0 := q_elim (.call_zero rfl _) fun _ => .call_zero rfl _
  have same (s i j e x) : (sameAt C 5 z u s i j e x).Calls odd 0 := q_elim (.call_zero rfl _) fun _ => .call_zero rfl _
  have root (s : Sec π Γ.ρ) (sid G) : (rootAt (R₀ := R₀) 5 s sid G).Calls odd 0 := .ite (.ite (.call_zero rfl _) trivial) (.call_zero rfl _)
  cases y <;> simp only [code, dealing, taking, greeting, meeting, beside] <;> try cases hy
  all_goals repeat' first
    | exact Prog.Calls.pure .. | exact Prog.Calls.sample _ _ | exact q_closed _ | exact pad .. | exact tag .. | exact same .. | exact root ..
    | exact Prog.Calls.call_zero rfl _ | refine q_bind ?_ fun _ => ?_ | refine q_members fun _ => ?_ | refine q_each fun _ => ?_ | refine q_elim ?_ fun _ => ?_
    | refine Prog.Calls.map ?_ | split
/-- The calls that read a cell of a deal or write a point that a deal can hold. -/
def loud {E : Type} : Sub π Γ E → Bool
  | .safe (.use _ _ y) => drop y | .safe (.put _ w) => decide (∃ y, w y ≠ none ∧ ¬ (y matches .coin .. | .commit ..)) | _ => false
theorem code_stable (h : b.Fine C 5) {y : Chan π Γ} (o : b.Open C R₀ y) : Leaves (fun r => Stable b r.2) (code C 5 z u y b) := by
  have off {i cm s} (st : (b.sec (i, cm)).stage < 3) : Stable b { b with sec := update b.sec (i, cm) s } := fun p sid e => by
    have : p ≠ (i, cm) := by rintro rfl; have := (h.stage i cm).2.1 (by simp [e]); omega
    simp [update_of_ne this, e]
  cases y with
  | pub | root | use => exact leaves_map _ fun _ => .refl b
  | peek | put => exact .refl b
  | deal => exact leaves_seq _ fun _ => leaves_seq _ fun _ => off (by rw [o.2.1]; norm_num)
  | take => exact leaves_seq _ fun _ => off (by rw [o.2.1]; norm_num)
  | greet => exact leaves_seq _ fun _ => leaves_seq _ fun _ => off (by rw [o.2.1]; norm_num)
  | meet i cm =>
    refine leaves_seq _ fun _ => fun p sid e => ?_
    by_cases c : p = (i, cm)
    · subst c; simp [e]
    · simp [update_of_ne c, e]
section World
variable {E : Type} {RE : E → Type} {H : (x : E) → σ → PMF (RE x × σ)} {V : Bool → ℝ≥0∞}
theorem step_code (y : Chan π Γ) (hy : direct y = false) (k) (s : Safe π Γ R₀) :
    step C k z u y s = (lawWith (ro Low.law) (code C k z u y s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  cases y <;> first | rfl | cases hy
theorem step_quiet {y : Chan π Γ} (hy : loud (E := E) (.safe y) = false) (h : b.Fine C 5) (o : b.Open C R₀ y) (t : Tie T T') {F F' : y.Ans × Safe π Γ R₀ → ℝ≥0∞}
    (le : ∀ a b₁ T₁ T₁', Tie T₁ T₁' → Moved T T₁ → Stable b b₁ → b₁.Fine C 5 → F (a, b₁, T₁) ≤ F' (a, b₁, T₁')) :
    mean (step C 5 z u y (b, T)) F ≤ mean (step C 5 z u y (b, T')) F' := by
  rcases c : direct y with _ | _; swap
  · cases y <;> (try cases c) <;> simp only [step, mean_pure]
    · rw [show shown T = shown T' from funext fun y => by simp only [shown, t (.pub y) rfl]]; exact le _ _ _ _ t (.refl T) (.refl b) h
    · next k w =>
      refine le _ _ _ _ (fun y j => by cases y <;> simp only [written, t _ j]) ⟨fun y a l e => ?_, fun y j => by cases y <;> first | rfl | cases j⟩ (.refl b) h
      cases y with
      | pub y =>
        have : w y = none := by_contra fun k => by
          simp only [loud, decide_eq_false_iff_not] at hy
          exact hy ⟨y, k, fun m => l (by cases y <;> first | rfl | cases m)⟩
        simp only [written, this, Option.none_or, e]
      | _ => exact e
  have q : (code C 5 z u y b).Calls junk 0 := by
    rcases d : single y with _ | _
    · exact Prog.Calls.of_le (fun _ j => by simp [odd, j]) (code_odd y d b)
    · cases y <;> try cases d
      · exact .map (.call_zero rfl _)
      · simp only [code, le_refl, if_true]; exact .map (Prog.Calls.call_zero (x := Low.cell _ _) (show junk _ = false from hy) _)
  calc _ ≤ mean (step C 5 z u y (b, T)) fun r => if Stable b r.2.1 ∧ r.2.1.Fine C 5 then F r else 0 := mean_mono _ fun r hr => by
        refine (if_pos ⟨?_, Notes.Fine.step (b := (b, T)) h o r hr⟩).ge
        rw [step_code y c, PMF.mem_support_map_iff] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        exact lawWith_leaves (code_stable h o) _ r' hr'
    _ ≤ _ := by
        rw [step_code y c, step_code y c, mean_map, mean_map]
        refine low_quiet q t fun a T₁ T₁' t' m => ?_
        dsimp only; split
        · next k => exact le _ _ _ _ t' m k.1 k.2
        · exact zero_le
/-- One program on two states whose tables differ in cells which it does not read. -/
theorem quiet {p : Prog (Sub π Γ E) (Sub.Ans RE) α} (hp : p.Calls loud 0) (h : b.Fine C 5) (t : Tie T T') {s : σ} {F F' : α × Safe π Γ R₀ × σ → ℝ≥0∞}
    (le : ∀ a b₁ T₁ T₁' s₁, Tie T₁ T₁' → Moved T T₁ → Stable b b₁ → b₁.Fine C 5 → F (a, (b₁, T₁), s₁) ≤ F' (a, (b₁, T₁'), s₁)) :
    val (world C 5 z u H) V p F ((b, T), s) ≤ val (world C 5 z u H) V p F' ((b, T'), s) := by
  induction p generalizing b T T' s with
  | ret a => rw [val_ret, val_ret]; exact le _ _ _ _ _ t (.refl T) (.refl b) h
  | draw d k ih => rw [val_draw, val_draw]; exact mean_mono _ fun a _ => ih a (hp a) h t le
  | ask y k ih =>
    obtain ⟨j, hk⟩ := q_ask hp
    rw [val_ask, val_ask]
    cases y with
    | stop => exact le_of_eq (by simp [world])
    | ext x => simp only [world, mean_map]; exact mean_mono _ fun r _ => ih _ (hk _) h t le
    | safe y =>
      simp only [world]; split
      · next o =>
        rw [mean_map, mean_map]
        exact step_quiet j h o t fun a _ _ _ t' m st f => ih a (hk a) f t' fun _ _ _ _ _ t₂ m₂ st₂ => le _ _ _ _ _ t₂ (m.trans m₂) (st.trans st₂)
      · simp
theorem world_names (x : Sub π Γ E) (s) (r) (hr : .inr r ∈ (world C 5 z u H x s).support) : (names r.2.1.2).encard ≤ (names s.1.2).encard + x.cost := by
  cases x with
  | stop => cases (PMF.mem_support_pure_iff ..).1 hr
  | ext x => obtain ⟨r', -, e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e; exact le_self_add
  | safe y =>
    simp only [world] at hr; split at hr; swap
    · cases (PMF.mem_support_pure_iff ..).1 hr
    next o =>
    obtain ⟨r', hr', e⟩ := (PMF.mem_support_map_iff ..).1 hr; cases e
    have one (w : Low π Γ R₀) (f : w.Ans → y.Ans × Notes π Γ.ρ) (c : direct y = false) (e : code C 5 z u y s.1.1 = f <$> low w) (pos : 1 ≤ y.cost) :
        (names r'.2.2).encard ≤ (names s.1.2).encard + y.cost := by
      rw [step_code y c, e, lawWith_map, low, lawWith_call, PMF.map_comp, PMF.mem_support_map_iff] at hr'
      obtain ⟨a, ha, rfl⟩ := hr'
      exact (names_ro ha).trans (by gcongr; exact_mod_cast (Bool.toNat_le _).trans pos)
    cases y with
    | pub y => exact one (.pub y) _ rfl rfl le_rfl
    | use i cm y => exact one (.cell _ y) _ rfl rfl one_le_two
    | peek => cases (PMF.mem_support_pure_iff ..).1 hr'; exact le_self_add
    | put k w =>
      cases (PMF.mem_support_pure_iff ..).1 hr'
      have sub : names (written w s.1.2) ⊆ names s.1.2 ∪ (fun y => (name (R₀ := R₀) (.pub y)).getD (.inr (.inr 0))) '' Tab.dom w := fun a ⟨y, k, e⟩ => by
        cases y with
        | pub y => by_cases c : w y = none <;> [exact .inl ⟨.pub y, by simpa [written, c] using k, e⟩; exact .inr ⟨y, c, by simp [e]⟩]
        | _ => cases e
      exact (Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans (add_le_add_right ((Set.encard_image_le ..).trans o.1) _))
    | _ =>
      rw [step_code _ rfl, PMF.mem_support_map_iff] at hr'
      obtain ⟨a, ha, rfl⟩ := hr'
      exact (Set.encard_le_encard (low_subset (code_odd _ rfl _) a ha)).trans le_self_add
end World

end Glaze.Game.Generated.Plants.Writing
