import Rime.BoundSessions.Proof.KeyGeneration.DrawEarly
import Rime.Proof.KeyGeneration.DrawZero
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' alone)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq Few core cp_next cp_of few tabled tabled_le val_call)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}
def Shared (c : Few G) : Ora T ⊕ Cell G → Prop
  | .inr (.sigma _) => False
  | .inr (.seed _ (.run V _)) => c.pid ≠ some V
  | .inr (.seed i (.mac gid ..)) => ∀ x ∈ c.closed, (x.1, x.2.1) ≠ (i, gid)
  | .inr (.seed i (.box m)) => ∀ x ∈ c.closed, (x.1, x.2.2) ≠ (i, m)
  | _ => True
def Known (c : Few G) (i : Party G) : SeedUse → Prop
  | .host => True
  | .run V r => V ∈ c.roots ∨ c.pid = some V ∧ ∃ m, c.made m = some (i, r)
  | .mac gid .. => (i, gid) ∈ c.macs ∨ ∃ x ∈ c.closed, x.1 = i
  | .box m => (i, m) ∈ c.pads ∨ ∃ x ∈ c.closed, x.1 = i
structure Zero (c : Few G) (U U' : Tab (Below T)) : Prop where
  low : ∀ m, (c.made m).isSome → m < G.W.qRun ∧ c.pid.isSome
  inj : ∀ m m' x, c.made m = some x → c.made m' = some x → m = m'
  same : ∀ z, Shared c z → U z = U' z
  sigma : ∀ m i r p, c.made m = some (i, r) → c.pid = some p → U (.inr (.seed i (.run p r))) = U' (.inr (.sigma m))
  unmade : ∀ m, c.made m = none → U' (.inr (.sigma m)) = none
  known : ∀ i x, U (.inr (.seed i x)) ≠ none → Known c i x
variable {c c' : Few G} {U U' : Tab (Below T)}
theorem Zero.more (r : Zero c U U') (e : c'.pid = c.pid) (e' : c'.made = c.made) (s : ∀ z : Ora T ⊕ Cell G, Shared c' z → Shared c z)
    (k : ∀ i x, Known c i x → Known c' i x) : Zero c' U U' :=
  ⟨e ▸ e' ▸ r.low, e' ▸ r.inj, fun z a => r.same z (s z a), e ▸ e' ▸ r.sigma, e' ▸ r.unmade, fun i x a => k i x (r.known i x a)⟩
theorem Zero.both (r : Zero c U U') {z} (s : Shared c z) (k : ∀ i x, z = .inr (.seed i x) → Known c i x) (v) :
    Zero c (update U z v) (update U' z v) := by
  refine ⟨r.low, r.inj, fun y a => ?_, fun m i x p a b => ?_, fun m a => ?_, fun i x a => ?_⟩
  · by_cases e : y = z
    · subst e; simp
    · rw [update_of_ne e, update_of_ne e, r.same y a]
  · rw [update_of_ne (by rintro rfl; exact s b), update_of_ne (by rintro rfl; exact s), r.sigma m i x p a b]
  · rw [update_of_ne (by rintro rfl; exact s), r.unmade m a]
  · by_cases e : Sum.inr (Cell.seed i x) = z
    · exact k i x e.symm
    · rw [update_of_ne e] at a; exact r.known i x a
theorem Zero.left (r : Zero c U U') {i x} (s : ¬ Shared (T := T) c (.inr (.seed i x))) (k : Known c i x) (n : ∀ V y, x ≠ .run V y) (v) :
    Zero c (update U (.inr (.seed i x)) v) U' := by
  refine ⟨r.low, r.inj, fun y a => ?_, fun m j y p a b => ?_, r.unmade, fun j y a => ?_⟩
  · rw [update_of_ne (by rintro rfl; exact s a), r.same y a]
  · rw [update_of_ne (by intro e; cases e; exact n _ _ rfl), r.sigma m j y p a b]
  · by_cases e : (Sum.inr (Cell.seed j y) : Ora T ⊕ Cell G) = .inr (.seed i x)
    · cases e; exact k
    · rw [update_of_ne e] at a; exact r.known j y a
theorem Zero.pair (r : Zero c U U') {m i x p} (a : c.made m = some (i, x)) (b : c.pid = some p) (v : Option Dig) :
    Zero c (update U (.inr (.seed i (.run p x))) v) (update U' (.inr (.sigma m)) v) := by
  refine ⟨r.low, r.inj, fun y s => ?_, fun n j y q a' b' => ?_, fun n a' => ?_, fun j y k => ?_⟩
  · rw [update_of_ne (by rintro rfl; exact s b), update_of_ne (by rintro rfl; exact s), r.same y s]
  · by_cases e : n = m
    · subst e; rw [a] at a'; rw [b] at b'; cases a'; cases b'; simp
    · rw [update_of_ne (by intro i; cases i; exact e (r.inj _ _ _ a' a)), update_of_ne (by intro i; cases i; exact e rfl), r.sigma n j y q a' b']
  · rw [update_of_ne (by intro i; cases i; simp [a] at a'), r.unmade n a']
  · by_cases e : (Sum.inr (Cell.seed j y) : Ora T ⊕ Cell G) = .inr (.seed i (.run p x))
    · cases e; exact .inr ⟨b, m, a⟩
    · rw [update_of_ne e] at k; exact r.known j y k
theorem Zero.make (r : Zero c U U') {m i x p} (u : c.made m = none) (l : m < G.W.qRun) (n : p ∉ c.roots) (e : ∀ q ∈ c.pid, q = p)
    (new : ∀ m', c.made m' ≠ some (i, x)) : Zero { c with pid := some p, made := update c.made m (some (i, x)) } U U' := by
  have old {k} (e : k ≠ m) : update c.made m (some (i, x)) k = c.made k := update_of_ne e ..
  refine ⟨fun k a => ⟨?_, rfl⟩, fun k k' y a a' => ?_, fun z s => r.same z ?_, fun k j y q a b => ?_, fun k a => ?_, fun j y a => ?_⟩
  · by_cases i : k = m
    · exact i ▸ l
    · exact (r.low k (old i ▸ a)).1
  · by_cases i : k = m <;> by_cases i' : k' = m
    · rw [i, i']
    · subst i; simp only [update_self] at a; cases a; exact (new k' (old i' ▸ a')).elim
    · subst i'; simp only [update_self] at a'; cases a'; exact (new k (old i ▸ a)).elim
    · exact r.inj k k' y (old i ▸ a) (old i' ▸ a')
  · revert s; unfold Shared; split <;> first | exact id | exact fun s i => s (congrArg some (e _ i).symm)
  · cases b
    by_cases i' : k = m
    · subst i'; simp only [update_self] at a; cases a; rw [r.unmade k u]
      by_contra z; exact (r.known _ _ z).elim n fun z => new _ z.2.choose_spec
    · have a' : c.made k = some (j, y) := old i' ▸ a
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (r.low k (by simp [a'])).2
      exact r.sigma k j y _ a' (e q hq ▸ hq)
  · by_cases i : k = m
    · subst i; simp at a
    · exact r.unmade k (old i ▸ a)
  · have := r.known j y a
    cases y <;> try exact this
    refine this.imp id fun ⟨b, k, z⟩ => ⟨congrArg some (e _ b).symm, k, (old ?_).trans z⟩
    rintro rfl; simp [u] at z
abbrev tab (T : Signer G) : Host T (Tab (Below T)) := tabled (lawOf T)
theorem zero_both {z : Ora T ⊕ Cell G} (s : Shared c z) (k : ∀ i x, z = .inr (.seed i x) → Known c i x) :
    Cq (tab T) (tab T) (Zero c) (fun _ => Zero c) (call z) (call z) := fun U U' F F' r e => by
  rw [val_call, val_call]
  exact tabled_le id (PMF.map_id _) (by simp [r.same z s]) (fun _ _ => e _ _ _ r) fun _ v => e _ _ _ (r.both s k _)
theorem zero_base (z : Ora T) : Cq (tab T) (tab T) (Zero c) (fun _ => Zero c) (base z) (base z) := zero_both (z := .inl z) trivial (by simp)
theorem zero_pair {m i x p} (a : c.made m = some (i, x)) (b : c.pid = some p) :
    Cq (tab T) (tab T) (Zero c) (fun _ => Zero c) (cell (.seed i (.run p x))) (cell (.sigma m)) := fun U U' F F' r e => by
  refine (val_call _ (Sum.inr (Cell.seed i (.run p x))) ..).le.trans (le_trans ?_ (val_call _ (Sum.inr (Cell.sigma m)) ..).ge)
  refine tabled_le (z := Sum.inr (Cell.seed i (.run p x))) (z' := Sum.inr (Cell.sigma m)) id (PMF.map_id _)
    (Option.map_id_apply.trans (r.sigma m i x p a b)) (fun _ _ => ?_) fun _ v => ?_
  exacts [e _ _ _ r, e _ _ _ (r.pair a b _)]
attribute [local irreducible] Cp Cq
theorem zero_even (s : Box' T) (m V x) : Even (tab T) (tab T) (Zero (few (core s))) (drawOf 0 s m V x) (drawOf 1 s m V x) :=
  fun D N n => by
    simp only [drawOf, le_refl, if_true, show ¬ 2 ≤ 1 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 1 ≤ 0 by omega, if_false]
    refine cp_got n fun i e => cp_of (fun _ _ r => (r.low m (by simp [few, core, e])).2) fun p => ?_
    obtain ⟨p, p'⟩ := Option.isSome_iff_exists.1 p
    have p'' : s.pid = some p := p'
    rw [p'', show got (T := T) (some p) = pure p from rfl, pure_bind]
    exact cp_next (cp_up (zero_pair (m := m) e p')) fun y => cp_up (zero_base (.h (.draw y V x)))
end Rime.BoundSessions.Keygen.Couple
