import Gyre.Links.Proof.SplitLate
import Gyre.Links.Proof.Defs
/-! # One random table as two -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {Q α σ τ : Type} {R : Q → Type}

theorem abs_inv (abs : σ → τ) {Inv : σ → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (c : Prog Q R α) {s : σ} (hs : Inv s) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith h c s) (fun r => φ (r.1, abs r.2)) = mean (lawWith h' c (abs s)) φ := by
  induction c generalizing s with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ← e x s hs, mean_map]
    exact mean_congr _ fun r hr => ih r.1 (keep x s hs r hr)

abbrev law₂ : (x : In p π ⊕ In p π) → PMF (Two In.Out In.Out x) := fun | .inl x => x.law | .inr x => x.law
abbrev Tab₂ (p : Setup) (π : Primitives) := Tab (Two (In.Out (p := p) (π := π)) (In.Out (p := p) (π := π)))
variable (z : Seeds p.N π) (keys : ℕ → Party p → Key)
/-- The inputs that honest code reads from the private table. -/
def Private (T : Tab₂ p π) : In p π → Prop
  | .mask b K ct _ _ l _ => b = false ∧ l ∉ p.C ∧ uniformKey p.C True z l ct = some K
  | .kappa k sid i l | .half k sid i l | .tag k sid i l _ | .stream k sid i l => drawn keys sid i l = some k
  | .pad k sid _ _ _ i l => i ≠ l ∧ ∃ a ∈ drawn keys sid i l, ∃ b ∈ drawn keys sid l i, ∃ u v : Key,
      T (.inr (.half a sid i l)) = some u ∧ T (.inr (.half b sid l i)) = some v ∧ k = u + v
  | _ => False
/-- Both halves of the key of a pad between honest parties are in the table. -/
def Ready (T : Tab₂ p π) : In p π → Prop
  | .pad _ sid _ _ _ i l => i ≠ l → ∀ a ∈ drawn keys sid i l, ∀ b ∈ drawn keys sid l i,
      T (.inr (.half a sid i l)) ≠ none ∧ T (.inr (.half b sid l i)) ≠ none
  | _ => True
def joined (T : Tab₂ p π) : Tab (In.Out (p := p) (π := π)) := fun x => if Private z keys T x then T (.inr x) else T (.inl x)
def Tidy (T : Tab₂ p π) : Prop := ∀ x, ¬ Ready keys T x → T (.inl x) = none ∧ T (.inr x) = none
variable {z keys}
/-- `T'` is `T` with the value `v` at the new point `y`. -/
structure Adds {Z : Type} {V : Z → Type} (T : Tab V) (y : Z) (v : V y) (T' : Tab V) : Prop where
  (new : T y = none) (here : T' y = some v) (off : ∀ w, w ≠ y → T' w = T w)
theorem Adds.old {Z : Type} {V : Z → Type} {T T' : Tab V} {y v} (a : Adds T y v T') {w u} (e : T w = some u) : T' w = some u := by
  rwa [a.off w (by rintro rfl; simp [a.new] at e)]
theorem Adds.update {Z : Type} {V : Z → Type} {T : Tab V} {y} (h : T y = none) (v) :
    Adds T y v (@update _ _ (fun _ _ => propDecidable _) T y (some v)) := ⟨h, by simp, fun w h => by simp [h]⟩
theorem Ready.adds {T T' : Tab₂ p π} {x y v} (h : Ready keys T x) (a : Adds T y v T') : Ready keys T' x := by
  have (w) (e : T w ≠ none) : T' w ≠ none := by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 e
    simp [a.old hu]
  cases x <;> try trivial
  exact fun n c hc b hb => ⟨this _ (h n c hc b hb).1, this _ (h n c hc b hb).2⟩
theorem private_adds {T T' : Tab₂ p π} {x y v} (h : Ready keys T x) (a : Adds T y v T') :
    Private z keys T' x ↔ Private z keys T x := by
  cases x <;> try rfl
  refine and_congr_right fun n => exists_congr fun c => and_congr_right fun hc => exists_congr fun b => and_congr_right fun hb => ?_
  rw [a.off _ (by rintro rfl; exact (h n c hc b hb).1 a.new), a.off _ (by rintro rfl; exact (h n c hc b hb).2 a.new)]
theorem joined_adds {T T' : Tab₂ p π} (t : Tidy keys T) {x} (r : Ready keys T x) {y v} (hy : y = .inl x ∨ y = .inr x)
    (a : Adds T y v T') : Tidy keys T' ∧ ∀ w, w ≠ x → joined z keys T' w = joined z keys T w := by
  have off (w) (hw : w ≠ x) : T' (.inl w) = T (.inl w) ∧ T' (.inr w) = T (.inr w) :=
    ⟨a.off _ (by rcases hy with rfl | rfl <;> simp [hw]), a.off _ (by rcases hy with rfl | rfl <;> simp [hw])⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : ¬ Ready keys T w := fun h => hw (h.adds a)
    have : w ≠ x := by rintro rfl; exact hw' r
    rw [(off w this).1, (off w this).2]
    exact t w hw'
  · unfold joined
    rw [(off w hw).1, (off w hw).2]
    by_cases hr : Ready keys T w
    · simp only [private_adds hr a]
    · rw [(t w hr).1, (t w hr).2, ite_self, ite_self]
/-- One read at the right place. -/
theorem route_one {T : Tab₂ p π} (t : Tidy keys T) {x} (r : Ready keys T x) (c : Tabs p π x.Out)
    (hc : (Private z keys T x → c = priv x) ∧ (¬ Private z keys T x → c = pub x)) :
    (lawWith (ro law₂) c T).map (fun r => (r.1, joined z keys r.2)) = ro In.law x (joined z keys T) ∧
    ∀ y ∈ (lawWith (ro law₂) c T).support, Tidy keys y.2 ∧
      (Private z keys T x → y.2 (.inr x) = some y.1) ∧ ∀ w v, T w = some v → y.2 w = some v := by
  by_cases hp : Private z keys T x
  · have j : joined z keys T x = T (.inr x) := if_pos hp
    rw [hc.1 hp, priv, lawWith_call]
    cases h0 : T (.inr x) with
    | some v =>
      rw [ro_some _ h0, ro_some _ (j.trans h0)]
      exact ⟨PMF.pure_map _ _, by simpa using ⟨t, fun _ => h0⟩⟩
    | none =>
      rw [ro_none _ h0, ro_none _ (j.trans h0), PMF.map_comp]
      refine ⟨congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun w => ?_)), fun y hy => ?_⟩
      · dsimp only [comp]
        have a := Adds.update h0 v
        by_cases hw : w = x
        · subst hw; rw [update_self]; exact (if_pos ((private_adds r a).2 hp)).trans a.here
        · rw [update_of_ne hw]; exact (joined_adds t r (.inr rfl) a).2 w hw
      · obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy
        have a : Adds T (.inr x) y.1 y.2 := by subst e; exact ⟨h0, by simp, fun w h => by simp [h]⟩
        exact ⟨(joined_adds (z := z) t r (.inr rfl) a).1, fun _ => a.here, fun _ _ => a.old⟩
  · have j : joined z keys T x = T (.inl x) := if_neg hp
    rw [hc.2 hp, pub, lawWith_call]
    cases h0 : T (.inl x) with
    | some v =>
      rw [ro_some _ h0, ro_some _ (j.trans h0)]
      exact ⟨PMF.pure_map _ _, by simpa using ⟨t, fun h => (hp h).elim⟩⟩
    | none =>
      rw [ro_none _ h0, ro_none _ (j.trans h0), PMF.map_comp]
      refine ⟨congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun w => ?_)), fun y hy => ?_⟩
      · dsimp only [comp]
        have a := Adds.update h0 v
        by_cases hw : w = x
        · subst hw; rw [update_self]; exact (if_neg (mt (private_adds r a).1 hp)).trans a.here
        · rw [update_of_ne hw]; exact (joined_adds t r (.inl rfl) a).2 w hw
      · obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy
        have a : Adds T (.inl x) y.1 y.2 := by subst e; exact ⟨h0, by simp, fun w h => by simp [h]⟩
        exact ⟨(joined_adds (z := z) t r (.inl rfl) a).1, fun h => (hp h).elim, fun _ _ => a.old⟩
/-- The halves that game 0 reads before a pad. -/
def halvesFirst (keys : ℕ → Party p → Key) : In p π → Prog (In p π) In.Out Unit
  | .pad _ sid _ _ _ i l => if i = l then pure () else match drawn keys sid i l, drawn keys sid l i with
    | some a, some b => call (In.half a sid i l) >>= fun _ => call (In.half b sid l i) >>= fun _ => pure ()
    | _, _ => pure ()
  | _ => pure ()
theorem route_step (b : Prop) (m : Mem p π) (x : In p π) {T : Tab₂ p π} (t : Tidy keys T) :
    (lawWith (ro law₂) (look 0 z keys b m x) T).map (fun r => (r.1, joined z keys r.2)) =
      lawWith (ro In.law) (halvesFirst keys x >>= fun _ => call x) (joined z keys T) ∧
    ∀ y ∈ (lawWith (ro law₂) (look 0 z keys b m x) T).support, Tidy keys y.2 := by
  have plain (x : In p π) (r : Ready keys T x) (e : halvesFirst keys x = pure ())
      (hc : (Private z keys T x → look 0 z keys b m x = priv x) ∧ (¬ Private z keys T x → look 0 z keys b m x = pub x)) :
      (lawWith (ro law₂) (look 0 z keys b m x) T).map (fun r => (r.1, joined z keys r.2)) =
        lawWith (ro In.law) (halvesFirst keys x >>= fun _ => call x) (joined z keys T) ∧
      ∀ y ∈ (lawWith (ro law₂) (look 0 z keys b m x) T).support, Tidy keys y.2 := by
    rw [e, pure_bind, lawWith_call]
    exact (route_one t r _ hc).imp id fun h y hy => (h y hy).1
  cases x with
  | pad k sid V G v i l =>
    by_cases hn : i = l
    · exact plain _ (by simp [Ready, hn]) (by simp [halvesFirst, hn]) (by simp [look, Private, hn])
    cases ha : drawn keys sid i l with
    | none => exact plain _ (by simp [Ready, ha]) (by simp [halvesFirst, ha]) (by simp [look, Private, ha])
    | some a => cases hb : drawn keys sid l i with
      | none => exact plain _ (by simp [Ready, hb]) (by simp [halvesFirst, ha, hb]) (by simp [look, Private, ha, hb])
      | some c =>
        have h1 := route_one (z := z) t (x := .half a sid i l) trivial (priv _) ⟨fun _ => rfl, fun h => (h ha).elim⟩
        have h2 (T') (t' : Tidy keys T') := route_one (z := z) t' (x := .half c sid l i) trivial (priv _) ⟨fun _ => rfl, fun h => (h hb).elim⟩
        have h3 (y) (hy : y ∈ (lawWith (ro law₂) (priv (.half a sid i l)) T).support) (y')
            (hy' : y' ∈ (lawWith (ro law₂) (priv (.half c sid l i)) y.2).support) :=
          have e1 := ((h2 _ (h1.2 y hy).1).2 y' hy').2.2 _ _ ((h1.2 y hy).2.1 ha)
          have e2 := ((h2 _ (h1.2 y hy).1).2 y' hy').2.1 hb
          route_one (z := z) ((h2 _ (h1.2 y hy).1).2 y' hy').1 (x := .pad k sid V G v i l) (by simp [Ready, ha, hb, e1, e2])
            (if k = (y.1 : Key) + (y'.1 : Key) then priv (.pad k sid V G v i l) else pub (.pad k sid V G v i l))
            (by simp +contextual [Private, ha, hb, e1, e2, hn])
        simp only [look, halvesFirst, if_neg hn, ha, hb, true_or, or_true, if_true, bind_assoc, pure_bind]
        refine ⟨ext_mean fun φ => ?_, fun y hy => ?_⟩
        · rw [mean_map, mean_lawWith_seq, mean_lawWith_call_seq, ← h1.1, mean_map]
          refine mean_congr _ fun y hy => ?_
          rw [mean_lawWith_seq, mean_lawWith_call_seq, ← (h2 _ (h1.2 y hy).1).1, mean_map]
          refine mean_congr _ fun y' hy' => ?_
          rw [lawWith_call, ← (h3 y hy y' hy').1, mean_map]
        · obtain ⟨y1, a1, hy⟩ := mem_lawWith_seq.1 hy
          obtain ⟨y2, a2, hy⟩ := mem_lawWith_seq.1 hy
          exact ((h3 y1 a1 y2 a2).2 y hy).1
  | _ => exact plain _ trivial rfl (by simp +contextual [look, Private])
/-- A program has the same results on one table and, through the reads of game 0, on two. -/
theorem route (m : Mem p π) (c : Prog (In p π) In.Out α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro law₂) (c.via (look 0 z keys True m)) fun _ => none) (fun r => φ r.1) =
      mean (lawWith (ro In.law) c fun _ => none) fun r => φ r.1 := by
  rw [← via_unused In.law (halvesFirst keys), lawWith_via, lawWith_via]
  have := abs_inv (joined z keys) (Inv := Tidy keys) (fun x _ t => (route_step True m x t).1) (fun x _ t => (route_step True m x t).2)
    c (s := fun _ => none) (fun _ _ => ⟨rfl, rfl⟩) fun r => φ r.1
  rw [this]
  congr 2
  funext x; simp [joined]
end Gyre.Links
