import Ml87.Glaze.Centred.Proof.Plants.LocksTools
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Locks` at the constants of ML-DSA-87.
/-! # Points under a key between honest parties lie apart -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
namespace Locking
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)

/-! ## The two tables -/
/-- The link whose key the capsule to `l` holds. -/
def keyed (l : Party Γ.ρ) (e : Capsule π) : Option (Link Γ R₀) := (linkOf C z l e.1).filter (e.2 = u ·)
/-- The receiver and the capsule that a point names. -/
def capsule : Ora₅ π Γ.ρ → Option (Party Γ.ρ × Capsule π)
  | .pad _ j _ e | .tag _ j _ e _ => some (j, e) | .same _ i _ e _ => some (i, e) | _ => none
def Hit (y : Ora₅ π Γ.ρ) : Prop := ∃ p ∈ capsule y, keyed C z u p.1 p.2 ≠ none
/-- A public point holds a key. -/
def Bad (T : Table π Γ R₀) : Prop := ∃ y, T (.pub y) ≠ none ∧ Hit C z u y
/-- The link is the first one for its ciphertext. -/
def First : Locked Γ R₀ → Prop | .pad _ l _ x | .tag _ l _ x _ | .same _ l _ x _ => linkOf C z l (z.link x).1 = some x
def place : Locked Γ R₀ → Ora₅ π Γ.ρ
  | .pad i j cm x => .pad i j cm ((z.link x).1, u x) | .tag i j cm x bx => .tag i j cm ((z.link x).1, u x) bx
  | .same sid i j x root => .same sid i j ((z.link x).1, u x) root
/-- Where level 1 keeps the value of a point of level 0. -/
def source : (a : Low π Γ R₀) → Option ((c : Low π Γ R₀) × (c.Ans → a.Ans))
  | .pub (.pad i j cm e) => some ((keyed C z u j e).elim ⟨.pub (.pad i j cm e), id⟩ fun x => ⟨.lock (.pad i j cm x), id⟩)
  | .pub (.tag i j cm e bx) => some ((keyed C z u j e).elim ⟨.pub (.tag i j cm e bx), id⟩ fun x => ⟨.lock (.tag i j cm x bx), id⟩)
  | .pub (.same sid i j e root) => some ((keyed C z u i e).elim ⟨.pub (.same sid i j e root), id⟩ fun x => ⟨.lock (.same sid i j x root), id⟩)
  | .lock c => if First C z c then none else some ⟨.lock c, id⟩
  | a => some ⟨a, id⟩
def target : Low π Γ R₀ → Low π Γ R₀ | .lock c => if First C z c then .pub (place z u c) else .lock c | a => a
/-- The table of level 0. -/
def fill (T : Table π Γ R₀) : Table π Γ R₀ := fun a => (source C z u a).bind fun p => (T p.1).map p.2
/-- The read at level 0. -/
def route : (c : Low π Γ R₀) → OnLow π Γ R₀ c.Ans
  | .lock (.pad i j cm x) => if First C z (.pad i j cm x) then low (.pub (.pad i j cm ((z.link x).1, u x))) else low (.lock (.pad i j cm x))
  | .lock (.tag i j cm x bx) => if First C z (.tag i j cm x bx) then low (.pub (.tag i j cm ((z.link x).1, u x) bx)) else low (.lock (.tag i j cm x bx))
  | .lock (.same sid i j x root) => if First C z (.same sid i j x root) then low (.pub (.same sid i j ((z.link x).1, u x) root)) else low (.lock (.same sid i j x root))
  | c => low c
variable {C z u}
theorem linkOf_ct {l c x} (h : linkOf C z l c = some x) : (z.link x).1 = c := by
  unfold linkOf at h; split at h
  · cases h
  · have := List.find?_some h; simp only [decide_eq_true_eq] at this; exact this.2.2.2
theorem keyed_some {l e x} (h : keyed C z u l e = some x) : linkOf C z l (z.link x).1 = some x ∧ ((z.link x).1, u x) = e := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨by rwa [linkOf_ct a], Prod.ext (linkOf_ct a) (of_decide_eq_true b).symm⟩
theorem keyed_first {l x} (h : linkOf C z l (z.link x).1 = some x) : keyed C z u l ((z.link x).1, u x) = some x := by simp [keyed, h]
theorem target_source {a p} (h : source C z u a = some p) : target C z u p.1 = a := by
  rcases a with y | c | x | _
  · cases y
    case pad e | tag e _ | same e _ =>
      cases h
      generalize k : keyed C z u _ e = o
      cases o <;> [rfl; exact (if_pos (keyed_some k).1).trans (by rw [place, (keyed_some k).2])]
    all_goals cases h; rfl
  · by_cases first : First C z c
    · cases (if_pos first).symm.trans h
    · cases (if_neg first).symm.trans h; exact if_neg first
  all_goals cases h; rfl
theorem source_pub {y} (h : ¬ Hit C z u y) : source C z u (.pub y) = some ⟨.pub y, id⟩ := by
  cases y <;> first | rfl | (simp only [Hit, capsule, Option.mem_def, Option.some.injEq, exists_eq_left', not_not] at h; simp only [source, h, Option.elim_none])
theorem read_fill {a c m} (h : source C z u a = some ⟨c, m⟩) (law : (Low.law c).map m = Low.law a) (T : Table π Γ R₀) (g) :
    mean (ro Low.law a (fill C z u T)) g = mean (ro Low.law c T) fun r => g (m r.1, fill C z u r.2) := by
  rcases e : T c with _ | v
  · rw [ro_none _ e, ro_none _ (by simp [fill, h, e]), ← law, mean_map, mean_map, mean_map]
    refine congrArg _ (funext fun v => congrArg g (Prod.ext rfl (funext fun a' => ?_)))
    by_cases s : a' = a
    · subst s; simp [fill, h]
    · simp only [update_of_ne s, fill]
      rcases e' : source C z u a' with _ | p
      · rfl
      · rw [Option.bind_some, Option.bind_some, update_of_ne fun (t : p.1 = c) => s ((target_source e').symm.trans ((congrArg _ t).trans (target_source h)))]
  · rw [ro_some _ e, ro_some _ (v := m v) (by simp [fill, h, e]), mean_pure, mean_pure]
theorem Bad.ro {T : Table π Γ R₀} (h : Bad C z u T) {c} : ∀ r ∈ (ro Low.law c T).support, Bad C z u r.2 := fun r hr => by
  obtain ⟨y, a, b⟩ := h
  refine ⟨y, ?_, b⟩
  rw [(mem_ro _ hr).1]
  by_cases e : Low.pub y = c
  · subst e; simp
  · rwa [update_of_ne e]
theorem call_fill (c : Low π Γ R₀) (T : Table π Γ R₀) (f : c.Ans × Table π Γ R₀ → ℝ≥0∞) :
    mean (ro Low.law c T) (fun r => if Bad C z u r.2 then 0 else f (r.1, fill C z u r.2)) ≤ mean (lawWith (ro Low.law) (route C z u c) (fill C z u T)) f := by
  have drop : mean (ro Low.law c T) (fun r => if Bad C z u r.2 then 0 else f (r.1, fill C z u r.2)) ≤ mean (ro Low.law c T) fun r => f (r.1, fill C z u r.2) :=
    mean_mono _ fun r _ => by split <;> simp
  have same (e : route C z u c = low c) (s : source C z u c = some ⟨c, id⟩) := drop.trans_eq (b := _) (c := mean (lawWith (ro Low.law) (route C z u c) (fill C z u T)) f)
    (by rw [e, low, lawWith_call, read_fill s (PMF.map_id _)]; rfl)
  rcases c with y | c | x | _
  · by_cases hit : Hit C z u y
    · exact (mean_le _ fun r hr => (if_pos ⟨y, by simp [(mem_ro _ hr).1], hit⟩).le).trans zero_le'
    · exact same rfl (source_pub hit)
  · by_cases first : First C z c
    · refine drop.trans_eq ?_
      cases c <;> simp only [route, if_pos first, low, lawWith_call] <;> symm
      case pad i j cm x => exact read_fill (a := .pub (.pad ..)) (c := .lock (.pad i j cm x)) (m := id) (by simp [source, keyed_first first]) (PMF.map_id _) T f
      case tag i j cm x bx => exact read_fill (a := .pub (.tag ..)) (c := .lock (.tag i j cm x bx)) (m := id) (by simp [source, keyed_first first]) (PMF.map_id _) T f
      case same s i j x r => exact read_fill (a := .pub (.same ..)) (c := .lock (.same s i j x r)) (m := id) (by simp [source, keyed_first first]) (PMF.map_id _) T f
    · exact same (by cases c <;> exact if_neg first) (if_neg first)
  all_goals exact same rfl rfl
theorem run_fill (q : OnLow π Γ R₀ α) (T : Table π Γ R₀) (f : α × Table π Γ R₀ → ℝ≥0∞) :
    mean (lawWith (ro Low.law) q T) (fun r => if Bad C z u r.2 then 0 else f (r.1, fill C z u r.2)) ≤
      if Bad C z u T then 0 else mean (lawWith (ro Low.law) (q.via (route C z u)) (fill C z u T)) f := by
  induction q generalizing T with
  | ret a => simp only [lawWith, Prog.via, mean_pure, le_refl]
  | draw l g ih =>
    simp only [lawWith, Prog.via, mean_bind]
    refine (mean_mono _ fun b _ => ih b T).trans ?_
    split <;> simp
  | ask c g ih =>
    simp only [lawWith, Prog.via, mean_bind, lawWith_bind]
    refine (mean_mono _ fun r _ => ih r.1 r.2).trans ?_
    split
    · next h => exact mean_le _ fun r hr => (if_pos (h.ro r hr)).le
    · exact call_fill c T fun r => mean (lawWith (ro Low.law) ((g r.1).via (route C z u)) r.2) f

/-! ## The code of the two levels -/
variable {u' : Link Γ R₀ → Shared32}
theorem pad_via {i j cm e} : (padAt C 1 z u' i j cm e).via (route C z u) = padAt C 0 z u i j cm e := by
  unfold padAt; rcases h : linkOf C z j e.1 with _ | x
  · exact via_call ..
  · obtain ⟨c, _⟩ := e; obtain rfl : _ = c := linkOf_ct h; simp [low, route, First, show linkOf C z _ (z.link x).1 = some x from h]
theorem tag_via {i j cm e bx} : (tagAt C 1 z u' i j cm e bx).via (route C z u) = tagAt C 0 z u i j cm e bx := by
  unfold tagAt; rcases h : linkOf C z j e.1 with _ | x
  · exact via_call ..
  · obtain ⟨c, _⟩ := e; obtain rfl : _ = c := linkOf_ct h; simp [low, route, First, show linkOf C z _ (z.link x).1 = some x from h]
theorem same_via {sid i j e root} : (sameAt C 1 z u' sid i j e root).via (route C z u) = sameAt C 0 z u sid i j e root := by
  unfold sameAt; rcases h : linkOf C z i e.1 with _ | x
  · exact via_call ..
  · obtain ⟨c, _⟩ := e; obtain rfl : _ = c := linkOf_ct h; simp [low, route, First, show linkOf C z _ (z.link x).1 = some x from h]
theorem closed_via (p : Prog Empty Nil α) : (closed p : OnLow π Γ R₀ α).via (route C z u) = closed p :=
  (via_via ..).trans (congrArg p.via (funext fun x => x.elim))
theorem root_via {s : Sec π Γ.ρ} {sid G} : (rootAt 1 s sid G).via (route C z u) = rootAt 0 s sid G := by simp [rootAt, low, route]
theorem code_via (y : Chan π Γ) (b : Notes π Γ.ρ) : (code C 1 z u' y b).via (route C z u) = code C 0 z u y b := by
  cases y with
  | pub y => simp [code, low, route]
  | peek | put => rfl
  | deal i cm count keys =>
    simp [code, dealing, beside, forMembers, via_each, via_ite, apply_dite (Prog.via (route C z u)), pad_via, tag_via, closed_via]
  | take i cm cms parcels => simp [code, taking, beside, forMembers, via_each, via_ite, pad_via, tag_via]
  | greet i cm sid =>
    have e (j x) : (((b.sec (i, cm)).got j).elim (pure 0) fun e => sameAt C 1 z u' sid i j e x).via (route C z u) =
        ((b.sec (i, cm)).got j).elim (pure 0) fun e => sameAt C 0 z u sid i j e x := by cases (b.sec (i, cm)).got j <;> [rfl; exact same_via]
    simp [code, greeting, beside, forMembers, via_each, via_ite, root_via, e]
  | meet i cm same =>
    have e (l) (sid) : (((b.sec (i, cm)).sent l).elim (pure False) fun e => rootAt 1 (b.sec (i, cm)) sid {i, l} >>= fun x => (· = same l) <$> sameAt C 1 z u' sid l i e x).via
        (route C z u) = ((b.sec (i, cm)).sent l).elim (pure False) fun e => rootAt 0 (b.sec (i, cm)) sid {i, l} >>= fun x => (· = same l) <$> sameAt C 0 z u sid l i e x := by
      cases (b.sec (i, cm)).sent l <;> simp [root_via, same_via]
    simp [code, meeting, beside, forMembers, via_each, via_ite, e]
  | root i cm G => simp [code, low, route]
  | use i cm y => cases y <;> simp [code, root_via, Use.read, low, route]

/-! ## The run -/
theorem step_fill {y : Chan π Γ} {b : Notes π Γ.ρ} (o : b.Open C R₀ y) (T : Table π Γ R₀) (f : y.Ans × Safe π Γ R₀ → ℝ≥0∞) :
    mean (step C 1 z u' y (b, T)) (fun r => if Bad C z u r.2.2 then 0 else f (r.1, r.2.1, fill C z u r.2.2)) ≤
      if Bad C z u T then 0 else mean (step C 0 z u y (b, fill C z u T)) f := by
  by_cases h : Coded y
  · rw [step_code h, step_code h, mean_map, mean_map, ← code_via]
    exact run_fill (code C 1 z u' y b) T fun r => f (r.1.1, r.1.2, r.2)
  cases y with
  | peek =>
    have e : shown (fill C z u T) = shown T := funext fun y => by cases y <;> simp [shown, fill, source]
    simp only [step, mean_pure, e, le_refl]
  | put n w =>
    have e : written w (fill C z u T) = fill C z u (written w T) := funext fun a => by
      rcases a with y | c | x | _
      · rcases s : w y with _ | v
        · cases y <;> simp only [written, fill, source, s, Option.none_or, Option.bind_some] <;> generalize keyed C z u _ _ = o <;> cases o <;> simp [written, s]
        · have := o.2 y (by simp [s])
          cases y <;> first | (cases this; done) | simp [written, fill, source, s]
      · simp only [written, fill, source]; split <;> rfl
      all_goals rfl
    simp only [step, mean_pure, e]
    by_cases c : Bad C z u T
    · exact (if_pos (c.imp fun y p => ⟨fun n => p.1 (Option.or_eq_none_iff.1 n).2, p.2⟩)).trans_le zero_le'
    · rw [if_neg c]; split <;> simp
  | _ => exact (h trivial).elim
/-- A point names one key. -/
theorem bad_rare {T : Table π Γ R₀} {Q : ℕ} (h : T.size ≤ Q) : mean (Common.unif _) (fun u => ind (Bad C z u T)) ≤ Q / 2 ^ 256 := by
  have fin : {y | T (.pub y) ≠ none}.encard ≤ Q :=
    le_trans (Set.encard_le_encard_of_injOn (f := Low.pub) (fun _ m => m) fun _ _ _ _ e => Low.pub.inj e) h
  have one (y : Ora₅ π Γ.ρ) : mean (Common.unif (Link Γ R₀ → Shared32)) (fun u => ind (Hit C z u y)) ≤ 1 / 2 ^ 256 := by
    rcases e : (capsule y).bind fun p => (linkOf C z p.1 p.2.1).map (p.2.2, ·) with _ | ⟨κ, x⟩
    · refine (mean_le _ fun u _ => (ind_neg ?_).le).trans zero_le'
      rintro ⟨p, m, a⟩
      simp only [Option.mem_def.1 m, Option.bind_some, Option.map_eq_none_iff] at e
      simp [keyed, e] at a
    · refine (mean_mono (g' := fun u => ind (u x = κ)) _ fun u _ => ind_mono ?_).trans ?_
      · rintro ⟨p, m, a⟩
        simp only [Option.mem_def.1 m, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨_, e, rfl, rfl⟩ := e
        exact not_not.1 fun n => a (by simp [keyed, e, Ne.symm n])
      · refine ((mean_unif_congr (Equiv.funSplitAt x Shared32) fun v => ind (v.1 = κ)).trans ?_).le
        simp only [mean_unif_prod, mean_const, mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        norm_num
  obtain ⟨S, e⟩ := (Set.finite_of_encard_le_coe fin).exists_finset_coe
  refine le_trans (mean_mono _ fun u _ => ind_mono fun ⟨y, a, b⟩ => ⟨y, by simpa [← mem_coe, e] using a, b⟩) ((mean_ind_exists_le S _ fun y u => Hit C z u y).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun y _ => one y).trans ?_
  rw [← e, Set.encard_coe_eq_coe_finsetCard] at fin
  rw [nsmul_eq_mul, mul_one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast fin) _
theorem run {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) {V : Bool → ℝ≥0∞} {F : α → ℝ≥0∞} (hV : ∀ v, V v ≤ 1) (hF : ∀ a, F a ≤ 1) {Q n : ℕ}
    {p : Prog (Sub π Γ E) (Sub.Ans RE) α} (hp : Paid Sub.cost p n) (b : Notes π Γ.ρ) (T : Table π Γ R₀) (s : σ) (h : T.size + n ≤ Q) :
    val (world C 1 z u' H) V p (F ·.1) ((b, T), s) ≤
      mean (Common.unif _) (fun u => if Bad C z u T then 0 else val (world C 0 z u H) V p (F ·.1) ((b, fill C z u T), s)) + Q / 2 ^ 256 := by
  have last {T : Table π Γ R₀} {n} (h : T.size + n ≤ Q) {e} (le : e ≤ 1) : e ≤ mean (Common.unif _) (fun u => if Bad C z u T then 0 else e) + Q / 2 ^ 256 :=
    ((mean_const (Common.unif _) e).symm.trans_le (mean_le_add_bad _ (fun _ => le) fun u _ n => (if_neg n).ge)).trans (add_le_add_right (bad_rare (le_self_add.trans h)) _)
  induction p generalizing n b T s with
  | ret a => simp only [val_ret]; exact last h (hF a)
  | draw l f ih =>
    simp only [val_draw]
    refine (mean_mono _ fun a ha => ih a (hp a ha) b T s h).trans ?_
    rw [mean_add_const, mean_comm]
    exact add_le_add_left (mean_mono _ fun u _ => by split <;> simp) _
  | ask x f ih =>
    simp only [val_ask]
    rcases x with y | x | v
    · simp only [world]
      split
      · next o =>
        simp only [mean_map, Sum.elim_inr]
        refine (mean_mono _ fun r hr => ih r.1 (hp.2 _) r.2.1 r.2.2 s (room h hp.1 (size_step o r hr))).trans ?_
        rw [mean_add_const, mean_comm]
        exact add_le_add_left (mean_mono _ fun u _ => step_fill o T fun r => val (world C 0 z u H) V (f r.1) (F ·.1) (r.2, s)) _
      · simp only [mean_pure, Sum.elim_inl]; exact last h (hV _)
    · simp only [world, mean_map, Sum.elim_inr]
      refine (mean_mono _ fun r _ => ih r.1 (hp.2 _) b T r.2 h).trans ?_
      rw [mean_add_const, mean_comm]
      exact add_le_add_left (mean_mono _ fun u _ => by split <;> simp) _
    · simp only [world, mean_pure, Sum.elim_inl]; exact last h (hV _)
end Locking
open Locking in
theorem locks : Locks := fun Γ π R₀ C z E σ α RE H s p Q _ _ _ hp F le => by
  have e (u) : Locking.fill C z u (fun _ => none) = fun _ => none := funext fun a => by simp [Locking.fill]
  rw [mean_outcome, mean_outcome]
  refine mean_le _ fun u' _ => (run H (F := fun a => F (.inr a)) (fun _ => le _) (fun _ => le _) (Q := Q) hp _ _ s (by simp [Tab.size, Tab.dom])).trans ?_
  simp only [e, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, ENNReal.zero_div, add_zero]
  exact add_le_add_left (mean_mono _ fun u _ => by split <;> [exact zero_le'; exact le_rfl]) _

end Glaze.Game.Generated.Plants
