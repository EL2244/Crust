import ExactSeeds.Robust.Proof.LuckShape
import ExactSeeds.Robust.Proof.LuckWorld
import ExactSeeds.Robust.Proof.LuckCall
import ExactSeeds.Robust.Proof.LuckGo
import ExactSeeds.Robust.Proof.LuckClash
import ExactSeeds.Robust.Proof.LuckRun
/-! One ask raises the potential by its cost at most. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T T' : X.Tb} {y y' : X.Party} {L : X.BoxLog} {x : X.In}

/-! ## The calls on names and chains -/

section Core
variable {z : X.G.Hash} {a : z.Ans}
theorem core_giving (q : giving z = true) : core T z = T z := by cases z <;> first | rfl | cases q
theorem core_other (q : giving z = false) : core T z = none := by cases z <;> first | rfl | cases q
theorem giving_of {d} (e : gives z a = some d) : giving z = true := by cases z <;> first | rfl | cases e
theorem core_some (e : core T z = some a) : T z = some a := by
  cases q : giving z
  · rw [core_other q] at e; cases e
  · rwa [core_giving q] at e
theorem core_update (q : giving z = true) : core (update T z (some a)) = update (core T) z (some a) := by
  funext z'
  by_cases e : z' = z
  · subst e; rw [core_giving q, update_self, update_self]
  · rw [update_of_ne e]
    cases q' : giving z'
    · rw [core_other q', core_other q']
    · rw [core_giving q', core_giving q', update_of_ne e]
theorem core_other_update (q : giving z = false) : core (update T z (some a)) = core T := by
  funext z'
  cases q' : giving z'
  · rw [core_other q', core_other q']
  · rw [core_giving q', core_giving q', update_of_ne fun e => by simp [e, q] at q']
theorem phi_core : Phi μ m st (core T) = Phi μ m st T := rfl
theorem Ground.core (G : Ground m st T) : Ground m st (core T) :=
  { G with tidy := ⟨fun z z' a a' d e e' => G.tidy.calls z z' a a' d (core_some e) (core_some e'), G.tidy.batches, G.tidy.offers⟩ }
theorem clash_core : X.ClashCall (core T) z a ↔ X.ClashCall T z a :=
  exists_congr fun _ => and_congr_right fun _ => or_congr
    ⟨fun ⟨z', a', e, k⟩ => ⟨z', a', core_some e, k⟩, fun ⟨z', a', e, k⟩ => ⟨z', a', (core_giving (giving_of k)).trans e, k⟩⟩ .rfl
theorem ro_core (q : giving z = true) :
    (ro X.G.uniform z T).map (fun r => core r.2) = (ro X.G.uniform z (core T)).map Prod.snd := by
  rcases c : T z with _ | a
  · rw [ro_none _ c, ro_none _ ((core_giving q).trans c), PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => core_update q)
  · rw [ro_some _ c, ro_some _ ((core_giving q).trans c), PMF.pure_map, PMF.pure_map]
end Core
/-- Other calls keep these entries of the table. -/
theorem host_keeps (z : X.Left) (s : X.BoxLog × X.Tb) (q : marked z = false) :
    ∀ r ∈ (X.leftHost z s).support, core r.2.2 = core s.2 := by
  intro r hr
  rcases z with z | z <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  · rfl
  · rcases c : s.2 z with _ | a
    · rw [ro_none _ c] at hw
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
      exact core_other_update q
    · rw [ro_some _ c] at hw
      rw [(PMF.mem_support_pure_iff _ _).1 hw]

/-! ## Sizes -/

/-- The table and the digests in use leave room for `a` calls and `b` offers. -/
def Sized (n : Counts) (a b : ℕ) (s : X.LeftSt) : Prop := Tab.size (core s.2.2) + a ≤ n.calls ∧ (used s.1.1).encard + b ≤ n.offers
theorem mid_size : ∀ r ∈ (X.mid μ x ((m, y), L, T)).support, Tab.size (core r.2.2.2) ≤ Tab.size (core T) + (hashing x).toNat := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := lawWith_grows (h := X.leftHost) (μ := fun s => Tab.size (core s.2)) (k := 1) (o := marked) (fun z s r hr => ?_)
    (left_calls (μ := μ) x (m, y)).law (L, T) w hw
  · simpa using this
  cases q : marked z
  · rw [host_keeps z s q r hr]; exact le_self_add
  rcases z with z | z
  · cases q
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have : core w.2 ∈ ((ro X.G.uniform z (core s.2)).map Prod.snd).support :=
    ro_core q ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩
  obtain ⟨w', hw', e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  simpa [← e] using ro_size _ hw'
theorem offering_of (o : ¬ ∃ o, x = .inr (.offer o)) : offering x = false := by
  rcases x with _ | x
  · rfl
  · cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ o
theorem mid_used (G : Ground m y.1.1 T) :
    ∀ r ∈ (X.mid μ x ((m, y), L, T)).support, (used r.2.1.1).encard ≤ (used m).encard + (offering x).toNat := by
  intro r hr
  by_cases o : ∃ o, x = .inr (.offer o)
  · obtain ⟨o, rfl⟩ := o
    rcases mid_offer (μ := μ) (m := m) (y := y) (L := L) (T := T) o with e | ⟨-, e⟩ <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact le_self_add
    · obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine (Set.encard_le_encard (t := insert g (used m)) fun d h => ?_).trans (Set.encard_insert_le _ _)
      by_cases q : d = g
      · exact .inl q
      · exact .inr (by simpa [used, Mem.offer, q] using h)
  refine (Set.encard_le_encard ?_).trans le_self_add
  by_cases n : ∃ d, x = .inr (.go d)
  · obtain ⟨g, rfl⟩ := n
    rcases mid_go (μ := μ) (L := L) G g with e | ⟨o, q, f, k, -, -, -, e⟩ <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    · obtain ⟨h, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact fun _ => id
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact fun d h => (congrFun (lawWith_leaves (left_calm G x (offering_of o) (not_exists.1 n)) _ w hw).1.shown d).mp h
theorem Sized.step {n a b s} (G : Ground s.1.1 s.1.2.1.1 s.2.2) (ha : (hashing x).toNat ≤ a) (hb : (offering x).toNat ≤ b)
    (k : Sized n a b s) : ∀ r ∈ (X.mid μ x s).support, Sized n (a - (hashing x).toNat) (b - (offering x).toNat) r.2 := by
  intro r hr
  refine ⟨le_trans ?_ k.1, le_trans ?_ k.2⟩
  · exact (add_le_add (mid_size r hr) le_rfl).trans (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' ha])
  · exact (add_le_add (mid_used G r hr) le_rfl).trans (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hb])

/-! ## The potential -/

variable (X) in
/-- The calls that give digests, the digests named in them, and the digests of offers. -/
def total (n : Counts) : ℕ := (11 + 2 * X.G.most) * n.calls + n.offers
/-- Off clashes, a bad step is one after which the potential is 1. -/
theorem breaks_le {s} {r : In.Ans X x × X.LeftSt} (h : ¬ ∃ z y, s.2.2 z = none ∧ r.2.2.2 z = some y ∧ X.ClashCall s.2.2 z y)
    (h' : ¬ ∃ g, X.drew x r.1 = some g ∧ X.ClashDraw s.1.1 s.2.2 g) :
    (if X.Breaks μ x s r then 1 else Phi μ r.2.1.1 r.2.1.2.1.1 r.2.2.2) ≤ Phi μ r.2.1.1 r.2.1.2.1.1 r.2.2.2 := by
  split_ifs with b
  · exact (phi_safe ((b.resolve_left h).resolve_left h')).ge
  · exact le_rfl
theorem same_table : ¬ ∃ z y, T z = none ∧ T z = some y ∧ X.ClashCall T z y := fun ⟨_, _, e, e', _⟩ => by cases e.symm.trans e'
theorem breaks_same {a L'} (h : ¬ ∃ g, X.drew x a = some g ∧ X.ClashDraw m T g) :
    (if X.Breaks μ x ((m, y), L, T) (a, (m', y'), L', T) then 1 else Phi μ m' y'.1.1 T) ≤ Phi μ m' y'.1.1 T :=
  breaks_le (s := ((m, y), L, T)) (r := (a, (m', y'), L', T)) same_table h
variable (μ x) in
/-- The potential after a step, or 1 after a bad step. -/
def after (s : X.LeftSt) (r : In.Ans X x × X.LeftSt) : ℝ≥0∞ := if X.Breaks μ x s r then 1 else Phi μ r.2.1.1 r.2.1.2.1.1 r.2.2.2
theorem pot_offer {n : Counts} {a b o} (G : Ground m y.1.1 T) (k : Sized n a b ((m, y), L, T)) :
    mean (X.mid μ (.inr (.offer o)) ((m, y), L, T)) (after μ (.inr (.offer o)) ((m, y), L, T)) ≤
      Phi μ m y.1.1 T + total X n / Fintype.card X.G.Dg := by
  rcases mid_offer (μ := μ) (m := m) (y := y) (L := L) (T := T) o with e | ⟨-, e⟩ <;> rw [e]
  · rw [mean_pure]
    exact (breaks_same (x := .inr (.offer o)) fun ⟨_, e, _⟩ => by cases e).trans le_self_add
  · rw [mean_map]
    calc _ ≤ mean (unif X.G.Dg) fun g => Phi μ m y.1.1 T + ind (X.ClashDraw m T g) := mean_mono _ fun g _ => by
          by_cases c : X.ClashDraw m T g
          · rw [ind_pos c]
            exact le_add_left (by unfold after; split_ifs; exacts [le_rfl, phi_le_one])
          · exact ((breaks_same (x := .inr (.offer o)) fun ⟨_, e, q⟩ => by cases e; exact c q).trans
              (phi_offer G c o)).trans le_self_add
      _ ≤ _ := by
          rw [mean_add, mean_const]
          refine add_le_add le_rfl ((clash_draw (T := core T) G.shown (le_self_add.trans k.1) (le_self_add.trans k.2)).trans ?_)
          exact ENNReal.div_le_div_right (Nat.cast_le.2 (by unfold total; nlinarith)) _
theorem pot_go {g} (G : Ground m y.1.1 T) :
    mean (X.mid μ (.inr (.go g)) ((m, y), L, T)) (after μ (.inr (.go g)) ((m, y), L, T)) ≤ Phi μ m y.1.1 T := by
  rcases mid_go (μ := μ) (L := L) G g with e | ⟨o, q, f, k, e₁, e₂, hf, e⟩ <;> rw [e]
  · rw [mean_pure]
    exact breaks_same (x := .inr (.go g)) fun ⟨_, e, _⟩ => by cases e
  · rw [mean_map]
    exact (mean_mono _ fun h _ => breaks_same (x := .inr (.go g)) fun ⟨_, e, _⟩ => by cases e).trans (phi_go G k e₁ e₂ hf)
variable (μ m st T) in
/-- The potential with a new table, or 1 if a new entry clashes. -/
def grown (T' : X.Tb) : ℝ≥0∞ := if ∃ z y, T z = none ∧ T' z = some y ∧ X.ClashCall T z y then 1 else Phi μ m st T'
theorem grown_same : grown μ m st T T = Phi μ m st T := if_neg same_table
theorem grown_core : grown μ m st (core T) (core T') = grown μ m st T T' := by
  refine if_congr (exists₂_congr fun z a => ?_) rfl phi_core
  rw [clash_core]
  refine ⟨fun ⟨e, e', k⟩ => ?_, fun ⟨e, e', k⟩ => ?_⟩ <;> obtain ⟨d, q, -⟩ := id k
  · exact ⟨(core_giving (giving_of q)).symm.trans e, core_some e', k⟩
  · exact ⟨(core_giving (giving_of q)).trans e, (core_giving (giving_of q)).trans e', k⟩
theorem grown_call {n : Counts} (G : Ground m st T) (k : Tab.size T + 1 ≤ n.calls) {z} (g : giving z = true) :
    mean (ro X.G.uniform z T) (fun r => grown μ m st T r.2) ≤ Phi μ m st T + (total X n / Fintype.card X.G.Dg + .ofReal X.G.perCall) := by
  rcases c : T z with _ | y
  · rw [ro_none _ c, mean_map]
    calc _ ≤ mean (X.G.uniform z) fun y => ind (X.ClashCall T z y) +
          if X.ClashCall T z y then 0 else Phi μ m st (update T z (some y)) := mean_mono _ fun y _ => by
          by_cases q : X.ClashCall T z y
          · rw [ind_pos q]
            exact le_add_right (by unfold grown; split_ifs; exacts [le_rfl, phi_le_one])
          · rw [if_neg q]
            refine le_add_left (if_neg fun ⟨z', y', e, e', w⟩ => ?_).le
            rcases new_entry e' with e' | ⟨rfl, e'⟩
            · cases e.symm.trans e'
            · exact q (eq_of_heq e' ▸ w)
      _ ≤ _ := by
          rw [mean_add, add_left_comm]
          refine add_le_add ((clash_call k z).trans ?_) (phi_call G g)
          exact ENNReal.div_le_div_right (Nat.cast_le.2 (by unfold total; nlinarith)) _
  · rw [ro_some _ c, mean_pure, grown_same]; exact le_self_add
theorem after_calm (G : Ground m y.1.1 T) {a L'} (c : Calm m y.1.1 m' y'.1.1) (d : X.drew x a = none) :
    after μ x ((m, y), L, T) (a, (m', y'), L', T') ≤ grown μ m y.1.1 T T' := by
  unfold grown
  split_ifs with q
  · unfold after; split_ifs; exacts [le_rfl, phi_le_one]
  · exact (breaks_le (s := ((m, y), L, T)) (r := (a, (m', y'), L', T')) q fun ⟨_, e, _⟩ => by cases d.symm.trans e).trans
      (phi_calm G c _)
theorem pot_calm {n : Counts} {a b} (G : Ground m y.1.1 T) (o : offering x = false) (q : ∀ d, x ≠ .inr (.go d))
    (ha : (hashing x).toNat ≤ a) (k : Sized n a b ((m, y), L, T)) :
    mean (X.mid μ x ((m, y), L, T)) (after μ x ((m, y), L, T)) ≤
      Phi μ m y.1.1 T + (hashing x).toNat * (total X n / Fintype.card X.G.Dg + .ofReal X.G.perCall) := by
  have calm := lawWith_leaves (h := X.leftHost) (left_calm (μ := μ) G x o q) (L, T)
  refine (mean_map _ _ _).le.trans ((mean_mono (g' := fun w => grown μ m y.1.1 (core T) (core w.2.2)) _ fun w hw =>
    (after_calm G (calm w hw).1 (calm w hw).2).trans grown_core.ge).trans ?_)
  have calls := left_calls (μ := μ) x (m, y)
  cases hx : hashing x <;> rw [hx] at calls ha
  · exact mean_le _ fun w hw => by
      rw [part_stays (π := fun s => core s.2) host_keeps calls _ w hw, grown_same]; exact le_self_add
  · rw [Bool.toNat_true, Nat.cast_one, one_mul]
    refine one_marked (π := fun s => core s.2) (φ := grown μ m y.1.1 (core T)) (t := core T) host_keeps calls
      (grown_same.le.trans le_self_add) (fun z s g e => ?_) (L, T) rfl
    rcases z with z | z
    · cases g
    have := grown_call (μ := μ) G.core (le_trans (add_le_add le_rfl (Nat.cast_le.2 ha)) k.1) g
    rw [← mean_map _ Prod.snd, ← e, ← ro_core g, mean_map, e] at this
    exact (mean_map _ _ _).le.trans this
theorem phi_step {n : Counts} {a b s} (G : Ground s.1.1 s.1.2.1.1 s.2.2) (ha : (hashing x).toNat ≤ a) (k : Sized n a b s) :
    mean (X.mid μ x s) (after μ x s) ≤ Phi μ s.1.1 s.1.2.1.1 s.2.2 +
      ((hashing x).toNat * (total X n / Fintype.card X.G.Dg + .ofReal X.G.perCall) +
        (offering x).toNat * (total X n / Fintype.card X.G.Dg)) := by
  obtain ⟨⟨m, y⟩, L, T⟩ := s
  by_cases o : ∃ o, x = .inr (.offer o)
  · obtain ⟨o, rfl⟩ := o
    exact (pot_offer G k).trans (add_le_add le_rfl (le_add_left (by simp [offering])))
  by_cases q : ∃ d, x = .inr (.go d)
  · obtain ⟨g, rfl⟩ := q
    exact (pot_go G).trans le_self_add
  exact (pot_calm G (offering_of o) (not_exists.1 q) ha k).trans (add_le_add le_rfl le_self_add)
end ExactSeeds.Robust.Proof.Setup.Luck
