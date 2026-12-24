import ExactSeeds.SlotRuns.Proof.LuckShape
import ExactSeeds.SlotRuns.Proof.LuckGo
import ExactSeeds.SlotRuns.Proof.LuckClash
import ExactSeeds.SlotRuns.Proof.LuckWorld
import ExactSeeds.SlotRuns.Proof.LuckCall
import ExactSeeds.SlotRuns.Proof.LuckRun
/-! One ask raises the potential by its cost at most. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {L : BoxLog X.G} {x : X.In}
/-- The table and the digests in use leave room for `a` calls and `b` offers. -/
def Sized (n : Counts) (a b : ℕ) (s : X.LeftSt) : Prop := Tab.size s.2.2 + a ≤ n.calls ∧ (used s.1.1).encard + b ≤ n.offers

theorem Calm.used (c : Calm m st m' st') : used m' ⊆ used m := fun g h => h.imp (c.digest ▸ id) fun h => by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
  simp [(c.offers g y e).1]
theorem mid_size : ∀ r ∈ (X.mid μ x ((m, st), L, T)).support, Tab.size r.2.2.2 ≤ Tab.size T + (hashing x).toNat := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have := lawWith_grows (h := X.below) (μ := fun s => Tab.size s.2) (k := 1) (o := Sum.isRight) (fun z s r hr => ?_)
    (left_calls (μ := μ) x (m, st)).law (L, T) w hw
  · simpa using this
  rcases z with z | z <;> obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  · exact le_self_add
  · simpa using ro_size _ hw
theorem mid_used (G : Ground m st T) :
    ∀ r ∈ (X.mid μ x ((m, st), L, T)).support, (used r.2.1.1).encard ≤ (used m).encard + (offering x).toNat := by
  intro r hr
  by_cases o : ∃ y, x = .inr (.offer y)
  · obtain ⟨y, rfl⟩ := o
    rcases mid_offer (μ := μ) (m := m) (st := st) (L := L) (T := T) y with e | ⟨-, e⟩ <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact le_self_add
    · obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine (Set.encard_le_encard (t := insert g (used m)) fun d h => ?_).trans (Set.encard_insert_le _ _)
      by_cases q : d = g
      · exact .inl q
      · exact .inr (h.imp id fun h => by simpa [Mem.offer, q] using h)
  refine (Set.encard_le_encard ?_).trans le_self_add
  by_cases n : ∃ d, x = .inr (.go d)
  · obtain ⟨g, rfl⟩ := n
    rcases mid_go (μ := μ) (L := L) G g with e | ⟨y, q, f, k, -, -, -, e⟩ <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    · obtain ⟨h, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rintro d (⟨b, h⟩ | h)
      · by_cases q : b = y.b
        · obtain rfl : g = d := by simpa [q] using h
          exact .inr (by simp [k])
        · exact .inl ⟨b, by simpa [q] using h⟩
      · exact .inr h
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine (lawWith_leaves (left_calm G x ?_ (not_exists.1 n)) _ w hw).1.used
  rcases x with _ | x
  · rfl
  · cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ o
theorem Sized.step {n a b s} (G : Ground s.1.1 s.1.2 s.2.2) (ha : (hashing x).toNat ≤ a) (hb : (offering x).toNat ≤ b)
    (k : Sized n a b s) : ∀ r ∈ (X.mid μ x s).support, Sized n (a - (hashing x).toNat) (b - (offering x).toNat) r.2 := by
  intro r hr
  refine ⟨le_trans ?_ k.1, le_trans ?_ k.2⟩
  · exact (add_le_add (mid_size r hr) le_rfl).trans (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' ha])
  · exact (add_le_add (mid_used G r hr) le_rfl).trans (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hb])

/-- Off clashes, a bad step is one after which the potential is 1. -/
theorem breaks_le {s} {r : In.Ans X x × X.LeftSt} (h : ¬ ∃ z y, s.2.2 z = none ∧ r.2.2.2 z = some y ∧ X.ClashCall s.2.2 z y)
    (h' : ¬ ∃ g, X.drew x r.1 = some g ∧ X.ClashDraw s.1.1 s.2.2 g) :
    (if X.Breaks μ x s r then 1 else Phi μ r.2.1.1 r.2.1.2 r.2.2.2) ≤ Phi μ r.2.1.1 r.2.1.2 r.2.2.2 := by
  split_ifs with b
  · exact (phi_safe ((b.resolve_left h).resolve_left h')).ge
  · exact le_rfl
theorem same_table : ¬ ∃ z y, T z = none ∧ T z = some y ∧ X.ClashCall T z y := fun ⟨_, _, e, e', _⟩ => by cases e.symm.trans e'
theorem breaks_same {a L'} (h : ¬ ∃ g, X.drew x a = some g ∧ X.ClashDraw m T g) :
    (if X.Breaks μ x ((m, st), L, T) (a, (m', st'), L', T) then 1 else Phi μ m' st' T) ≤ Phi μ m' st' T :=
  breaks_le (s := ((m, st), L, T)) (r := (a, (m', st'), L', T)) same_table h
variable (μ x) in
/-- The potential after a step, or 1 after a bad step. -/
def after (s : X.LeftSt) (r : In.Ans X x × X.LeftSt) : ℝ≥0∞ := if X.Breaks μ x s r then 1 else Phi μ r.2.1.1 r.2.1.2 r.2.2.2
theorem pot_offer {n : Counts} {a b y} (G : Ground m st T) (k : Sized n a b ((m, st), L, T)) :
    mean (X.mid μ (.inr (.offer y)) ((m, st), L, T)) (after μ (.inr (.offer y)) ((m, st), L, T)) ≤
      Phi μ m st T + X.G.all n / Fintype.card X.G.Dg := by
  rcases mid_offer (μ := μ) (m := m) (st := st) (L := L) (T := T) y with e | ⟨kn, e⟩ <;> rw [e]
  · rw [mean_pure]
    exact (breaks_same (x := .inr (.offer y)) fun ⟨_, e, _⟩ => by cases e).trans le_self_add
  · rw [mean_map]
    calc _ ≤ mean (unif X.G.Dg) fun g => Phi μ m st T + ind (X.ClashDraw m T g) := mean_mono _ fun g _ => by
          by_cases c : X.ClashDraw m T g
          · rw [ind_pos c]
            exact le_add_left (by unfold after; split_ifs; exacts [le_rfl, phi_le_one])
          · exact ((breaks_same (x := .inr (.offer y)) fun ⟨_, e, q⟩ => by cases e; exact c q).trans
              (phi_offer G kn c y)).trans le_self_add
      _ ≤ _ := by
          rw [mean_add, mean_const]
          refine add_le_add le_rfl ((clash_draw (le_self_add.trans k.1) (le_self_add.trans k.2)).trans ?_)
          exact ENNReal.div_le_div_right (Nat.cast_le.2 (by unfold all; nlinarith)) _
theorem pot_go {g} (G : Ground m st T) :
    mean (X.mid μ (.inr (.go g)) ((m, st), L, T)) (after μ (.inr (.go g)) ((m, st), L, T)) ≤ Phi μ m st T := by
  rcases mid_go (μ := μ) (L := L) G g with e | ⟨y, q, f, k, e₁, e₂, hf, e⟩ <;> rw [e]
  · rw [mean_pure]
    exact breaks_same (x := .inr (.go g)) fun ⟨_, e, _⟩ => by cases e
  · rw [mean_map]
    exact (mean_mono _ fun h _ => breaks_same (x := .inr (.go g)) fun ⟨_, e, _⟩ => by cases e).trans (phi_go G k e₁ e₂ hf)
variable (μ m st T) in
/-- The potential with a new table, or 1 if a new entry clashes. -/
def grown (T' : X.Tb) : ℝ≥0∞ := if ∃ z y, T z = none ∧ T' z = some y ∧ X.ClashCall T z y then 1 else Phi μ m st T'
theorem grown_same : grown μ m st T T = Phi μ m st T := if_neg same_table
theorem grown_call {n : Counts} (G : Ground m st T) (k : Tab.size T + 1 ≤ n.calls) (z) :
    mean (ro X.G.uniform z T) (fun r => grown μ m st T r.2) ≤ Phi μ m st T + (X.G.all n / Fintype.card X.G.Dg + .ofReal X.G.perCall) := by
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
          refine add_le_add ((clash_call k z).trans ?_) (phi_call G z)
          exact ENNReal.div_le_div_right (Nat.cast_le.2 (by unfold all; nlinarith)) _
  · rw [ro_some _ c, mean_pure, grown_same]; exact le_self_add
theorem after_calm (G : Ground m st T) {a L' T'} (c : Calm m st m' st') (d : X.drew x a = none) :
    after μ x ((m, st), L, T) (a, (m', st'), L', T') ≤ grown μ m st T T' := by
  unfold grown
  split_ifs with q
  · unfold after; split_ifs; exacts [le_rfl, phi_le_one]
  · exact (breaks_le (s := ((m, st), L, T)) (r := (a, (m', st'), L', T')) q fun ⟨_, e, _⟩ => by cases d.symm.trans e).trans
      (phi_calm G c _)
theorem pot_calm {n : Counts} {a b} (G : Ground m st T) (o : offering x = false) (q : ∀ d, x ≠ .inr (.go d))
    (ha : (hashing x).toNat ≤ a) (k : Sized n a b ((m, st), L, T)) :
    mean (X.mid μ x ((m, st), L, T)) (after μ x ((m, st), L, T)) ≤
      Phi μ m st T + (hashing x).toNat * (X.G.all n / Fintype.card X.G.Dg + .ofReal X.G.perCall) := by
  have calm := lawWith_leaves (h := X.below) (left_calm (μ := μ) G x o q) (L, T)
  refine (mean_map _ _ _).le.trans ((mean_mono (g' := fun w => grown μ m st T w.2.2) _ fun w hw =>
    after_calm G (calm w hw).1 (calm w hw).2).trans ?_)
  have calls := left_calls (μ := μ) x (m, st)
  cases hx : hashing x <;> rw [hx] at calls ha
  · exact mean_le _ fun w hw => by rw [second_stays calls _ _ w hw, grown_same]; exact le_self_add
  · rw [Bool.toNat_true, Nat.cast_one, one_mul]
    exact one_call calls (grown_same.le.trans le_self_add)
      (grown_call G (le_trans (add_le_add le_rfl (Nat.cast_le.2 ha)) k.1)) L
theorem phi_step {n : Counts} {a b s} (G : Ground s.1.1 s.1.2 s.2.2) (ha : (hashing x).toNat ≤ a) (k : Sized n a b s) :
    mean (X.mid μ x s) (after μ x s) ≤ Phi μ s.1.1 s.1.2 s.2.2 +
      ((hashing x).toNat * (X.G.all n / Fintype.card X.G.Dg + .ofReal X.G.perCall) +
        (offering x).toNat * (X.G.all n / Fintype.card X.G.Dg)) := by
  obtain ⟨⟨m, st⟩, L, T⟩ := s
  by_cases o : ∃ y, x = .inr (.offer y)
  · obtain ⟨y, rfl⟩ := o
    exact (pot_offer G k).trans (add_le_add le_rfl (le_add_left (by simp [offering])))
  by_cases q : ∃ d, x = .inr (.go d)
  · obtain ⟨g, rfl⟩ := q
    exact (pot_go G).trans le_self_add
  refine (pot_calm G ?_ (not_exists.1 q) ha k).trans (add_le_add le_rfl le_self_add)
  rcases x with _ | x
  · rfl
  · cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ o
end ExactSeeds.SlotRuns.Proof.Setup
