import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
import Graupel.Adaptive.Keygen.Proof.Net.Join
/-! # Part (b) on the lattice engine: the layer over the code of h against the parties' own code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public)
open Graupel.Keygen.Whole.Mirror (map_same with_left of_left)
open Net (Seat Base World Tosses)
open Back.Gather
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {h : Seat N} {U : Back.Under T N F}

/-! ## The moves of the engine -/
theorem mid_left (x) (τ : Tosses N) (l : Low U) : mid U (.inl x) (τ, l) = (low U x l).map fun r => (r.1, τ, r.2) := by
  simp only [mid, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem law_below {α : Type} (p : Below T N F α) (τ : Tosses N) (l : Low U) :
    lawWith (mid U) (p.via fun z => call (Sum.inl z)) (τ, l) = (lawWith (low U) p l).map fun r => (r.1, τ, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := low U) (fun l => (τ, l)) (fun x l => ((lawWith_call ..).trans (mid_left ..)).symm) p l).symm
/-- A program that calls the tosses alone leaves the host below as it is. -/
theorem below_still {α : Type} {p : Mid T N F α} (few : Law.Calls Sum.isLeft p 0) {s : Tosses N × Low U} :
    ∀ r ∈ (lawWith (mid U) p s).support, r.2.2 = s.2 := fun r hr => by
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (Inv := fun m (t : Tosses N × Low U) => m = 0 ∧ t.2 = s.2) (fun x t m le i y hy => by
    obtain ⟨rfl, i⟩ := i
    rcases x with x | z
    · cases le
    refine ⟨rfl, Eq.trans ?_ i⟩
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    simp only [keeps] at hw
    split at hw
    · rw [mem_lawWith_pure.1 hw]
    · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
      rw [(mem_lawWith_sample.1 hv).2]) few ⟨rfl, rfl⟩ r hr
  exact e
theorem settle_passed {w : World N} {j i d p} : ∀ r ∈ (settle w j i d p).support, r.2.passed = w.passed := fun r hr => by
  obtain ⟨⟨(_ | _) | _, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
attribute [local irreducible] settle advance in
theorem begin_passed {s j i} {w : World N} : ∀ r ∈ (begin N s j i w).support, r.2.2.passed = w.passed := fun r hr => by
  obtain ⟨⟨_ | _, _⟩, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := settle_passed y hy
    exact this
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
theorem reply_passed {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {C toss y} {w : World N} {s} :
    ∀ r ∈ (lawWith g (Net.engine N n C toss (fun _ _ w => pure (none, w)) (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w)
      s).support, r.1.2.passed = w.passed := fun r hr => by
  obtain ⟨j, i, r', x⟩ := y
  simp only [Net.engine] at hr
  rcases e : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [e] at hr
  · rw [mem_lawWith_pure.1 hr]
  rw [Option.elim_some] at hr
  rcases e' : a.wait with _ | v <;> rw [e'] at hr
  · rw [mem_lawWith_pure.1 hr]
  rw [Option.elim_some] at hr
  split_ifs at hr
  · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    exact settle_passed _ (mem_lawWith_sample.1 hr).1
  · rw [mem_lawWith_pure.1 hr]; rfl

/-! ## Two later games under one engine -/
section
variable {τ τ' : Type} {s : Crs (Base N)} {π : Trapdoor (Base N)} {down : τ → Finset Party} {down' : τ' → Finset Party} {H H' enter enter'}
  {Lost : τ → Prop} {Rel : Bool → τ → τ' → Low U → Prop}
variable (Rel) in
def Beside (u : (World N × Firsts N × τ) × Tosses N × Low U) (v : (World N × Firsts N × τ') × Tosses N × Low U) : Prop :=
  u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ u.2 = v.2 ∧ Rel u.1.1.passed u.1.2.2 v.1.2.2 u.2.2
theorem netted_step (same : ∀ p u u' l, Rel p u u' l → down u = down' u')
    (base : ∀ x p u u' l, Rel p u u' l → Coupled (fun r r' => Lost r.1.2 ∨ r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Rel p r.1.2 r'.1.2 r.2) 1 0
      (lawWith (low U) (H x u) l) (lawWith (low U) (H' x u') l))
    (opens : ∀ x y u u' l, Rel false u u' l → Lost (enter x y u) ∨ Rel true (enter x y u) (enter' x y u') l) (x u v) (e : Beside Rel u v) :
    Coupled (fun r r' => Lost r.2.1.2.2 ∨ r.1 = r'.1 ∧ Beside Rel r.2 r'.2) 1 0
      (under (mid U) (netted T N D F n h s π down H enter) x u) (under (mid U) (netted T N D F n h s π down' H' enter') x v) := by
  obtain ⟨⟨w, f, u⟩, t, l⟩ := u
  obtain ⟨⟨_, _, u'⟩, _, _⟩ := v
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, rel⟩ := e
  dsimp only at rel
  have eq := same _ _ _ _ rel
  refine Coupled.map ?_
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j <;> simp only [netted, ← eq]
  · rw [lawWith_map, lawWith_map, law_below, law_below, PMF.map_comp, PMF.map_comp]
    exact Coupled.map ((base x _ u u' l rel).mono (fun r r' m => m.imp_right fun m =>
      ⟨m.1, rfl, rfl, congrArg (t, ·) m.2.1, m.2.2⟩) le_rfl le_rfl)
  · split_ifs
    · rw [lawWith_map, lawWith_map]
      refine map_same _ fun r hr => .inr ⟨rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨a, b⟩ := mem_lawWith_sample.1 hr
      dsimp only
      rw [begin_passed _ a, b]; exact rel
    · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, rel⟩)
  · rw [lawWith_map, lawWith_map]
    refine map_same _ fun r hr => .inr ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [reply_passed r hr, below_still ?_ r hr]
    · exact rel
    refine Net.engine_calls ?_ ?_ ?_ _ _
    exacts [fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial]
  · split_ifs
    · rw [lawWith_map, lawWith_map]
      refine map_same _ fun r hr => .inr ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only
      rw [below_still ?_ r hr]
      exacts [rel, ⟨le_rfl, fun _ => trivial⟩]
    · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, rel⟩)
  · split_ifs with a
    · exact Coupled.pure ((opens _ _ _ _ _ (Bool.eq_false_iff.2 a.1 ▸ rel)).imp_right fun e => ⟨trivial, rfl, rfl, rfl, e⟩)
    · exact Coupled.pure (.inr ⟨trivial, rfl, rfl, rfl, rel⟩)
  · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, rel⟩)
theorem netted_stays (base : ∀ x u l, Lost u → ∀ r ∈ (lawWith (low U) (H x u) l).support, Lost r.1.2)
    (opens : ∀ x y u, Lost u → Lost (enter x y u)) (x u) (lost : Lost u.1.2.2) :
    ∀ r ∈ (under (mid U) (netted T N D F n h s π down H enter) x u).support, Lost r.2.1.2.2 := fun r hr => by
  obtain ⟨⟨w, f, u⟩, t, l⟩ := u
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, z⟩ | z | j <;> simp only [netted] at hy
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    rw [law_below] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact base x u l lost b hb
  · split_ifs at hy
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hy; exact lost
    · rw [mem_lawWith_pure.1 hy]; exact lost
  · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hy; exact lost
  · split_ifs at hy
    · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hy; exact lost
    · rw [mem_lawWith_pure.1 hy]; exact lost
  · rw [mem_lawWith_pure.1 hy]
    split_ifs
    exacts [opens _ _ _ lost, lost]
  · rw [mem_lawWith_pure.1 hy]; exact lost
end

/-! ## The later rounds -/
variable {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded}
/-- The parties' code does not read whether the shares are named. -/
theorem offing_named (g : Party) (x : Call T N F) (q m : Bool) (k : Desk D) :
    (fun r => (r.1, q, r.2.2)) <$> offing g loads D P d b o (.inl x) (true, k) =
      (fun r => (r.1, q, r.2.2)) <$> offing g loads D P d b o (.inl x) (m, k) := by
  rcases x with x | z | ⟨i, x, O, u⟩ | i
  · exact (Functor.map_map ..).trans (Eq.symm (Functor.map_map ..))
  · exact (Functor.map_map ..).trans (Eq.symm (Functor.map_map ..))
  · rw [offing_reply, offing_reply]
    split_ifs
    swap; · rfl
    refine (_root_.map_bind ..).trans (Eq.symm ((_root_.map_bind ..).trans (congrArg _ (funext fun y => ?_))))
    unfold closes
    dsimp only
    split_ifs <;> rfl
  · show _ <$> ite (N ≤ i.val) _ _ = _ <$> ite (N ≤ i.val) _ _
    by_cases e : N ≤ i.val
    · rw [if_pos e, if_pos e]; rfl
    rw [if_neg e, if_neg e]
    exact (Functor.map_map ..).trans (Eq.symm ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun y => by cases y <;> rfl))))
variable (h U) in
def Held (p : Bool) (u : (Prop × Desk D) × Back.Lone) (a : Bool × Desk D) (l : Low U) : Prop :=
  Tied N h.party u.1.2 u.2 a.2 ∧ U.fallen l.2 = a.2.fallen ∧ (p = false → Waits a.2.run) ∧ a.1 = false
theorem ties : Ties := fun T N loads D E F _ n h U P d b o l room most lt _ none s π y x a z X => by
  have fit : Plays.Fit T N h.party := ⟨room, most, (Net.party_val most h).trans_lt lt⟩
  have start : Tied N h.party (bare h.party D y x) (false, .start a.1 z 0, ∅) (desk D (update y h.party a) (update x h.party z)) := by
    generalize h.party = h
    refine ⟨notMem_empty h, rfl, rfl, fun j e => (congrArg Prod.snd (update_of_ne e ..)).symm, ⟨nofun, nofun, nofun, nofun⟩,
      ⟨0, 0, ?_, fun _ => rfl, fun _ => rfl, nofun, nofun, nofun⟩, ⟨(congrArg Prod.fst (update_self h a y)).symm, rfl,
        (update_self h z x).symm, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩⟩
    have e : (fun j => (update y h a j).1) = update (fun j => (y j).1) h a.1 := funext fun j => apply_update (fun _ => Prod.fst) y h a j
    simp only [bare, desk, Plays.masked, Run.start, e, update_idem,
      show update (0 : Party → Keygen.Whole.Held) h 0 = 0 from update_eq_self h 0, show update (0 : Party → Moulin.F) h 0 = 0 from update_eq_self h 0]
  have run := Keygen.Whole.Mirror.run (h := under (mid U) (guessed T N loads D F n h P d b o s π))
    (h' := under (mid U) (owned T N loads D F n h P d b o s π)) (Lost := fun u => u.1.2.2.1.1) (Rel := Beside (Held h U))
    (netted_stays (Lost := fun u : (Prop × Desk D) × Back.Lone => u.1.1) (fun x u l lost r hr => ?_) fun _ _ _ => .inl)
    (netted_step (Lost := fun u : (Prop × Desk D) × Back.Lone => u.1.1) (fun _ _ _ _ e => e.1.fallen) ?_ ?_) X
    (s := ((empty N, fun _ => [], (False, bare h.party D y x), false, .start a.1 z 0, ∅), fun _ => .none, l))
    (t := ((empty N, fun _ => [], false, desk D (update y h.party a) (update x h.party z)), fun _ => .none, l))
    ⟨rfl, rfl, rfl, start, none, fun _ => ⟨fun _ => rfl, rfl⟩, rfl⟩
  · rw [mean_lawWith_serve, mean_lawWith_serve]
    refine (run _ _ (fun _ => U.le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro ⟨f, s⟩ ⟨f', s'⟩ (e | ⟨e, -, -, e', t, -, -, flag⟩)
    · exact (congrArg (U.wins · _) (if_pos e)).trans_le ((U.spoilt ..).trans_le zero_le)
    · dsimp only at e e' t flag ⊢
      rw [flag, ind_pos Bool.false_ne_true, one_mul, ← e, ← e', inCell, kept, t.fallen]
      split_ifs with lost q
      exacts [(U.spoilt ..).trans_le zero_le, by rw [ind_pos q, one_mul], (U.spoilt ..).trans_le zero_le]
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
    exact .inl lost
  · rintro x p ⟨⟨lost, k⟩, m, z, C⟩ ⟨_, a⟩ l ⟨t, fell, waits, ⟨⟩⟩
    dsimp only at t fell waits ⊢
    rw [offing_named _ _ _ m, lawWith_map, lawWith_map]
    by_cases bad : x = .fall h.party ∧ #a.fallen + 1 < T
    · refine of_left _ fun r hr _ => .inl ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inr ⟨bad.1, t.fallen ▸ bad.2⟩
    have alike : Coupled (Alike h.party m) 1 0 (lawWith (low U) ((playing T N h.party F loads D x k).serve (one h.party P d b o) (m, z, C)) l)
        (lawWith (low U) (offing h.party loads D P d b o (.inl x) (m, a)) l) := by
      rcases x with x | q | ⟨i, x, O, pad⟩ | i
      exacts [move_alike x t fell, stream_alike q t fell, reply_alike fit t fell,
        fall_alike fit i t fell fun e => bad ⟨congrArg _ e.1, e.2⟩]
    intro G G' h1 le
    rw [mean_map, mean_map]
    refine (alike _ (fun r' => if p = false → Waits r'.1.2.2.run then G' ((r'.1.1, false, r'.1.2.2), r'.2) else 1) (fun _ => h1 _)
      fun r r' e => ?_).trans (add_le_add_left (mul_le_mul_right (mean_mono _ fun r' hr' =>
        (if_pos fun q => offing_waits x m (waits q) r' hr').le) _) _)
    split_ifs with w
    · exact le _ _ (.inr ⟨e.1, e.2.1, e.2.2.2.2.1, e.2.1 ▸ e.2.2.2.2.2, w, rfl⟩)
    · exact h1 _
  · rintro x (_ | y) ⟨⟨lost, k⟩, m, z, C⟩ a l ⟨t, fell, waits, -⟩
    · exact .inl (.inr rfl)
    have := tied_enter t (waits rfl) (update x h.party (x h.party + (d.whole - y)))
    rw [update_idem, update_self] at this
    exact .inr ⟨this, fell, nofun, rfl⟩
end Graupel.Adaptive.Keygen.NetBack
