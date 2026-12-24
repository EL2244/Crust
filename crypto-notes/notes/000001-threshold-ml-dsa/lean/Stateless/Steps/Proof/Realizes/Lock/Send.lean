import Stateless.Steps.Proof.Realizes.Lock.Plain
import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: the messages of a reply -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Book)

variable {P : Setup} {X : Fix P} {a : St P} {b : St P × Book} {s : Sess} {n : ℕ} {V : B64} {x y : Place}
/-- The two games may send `m` and `m'` from place `y` to place `x` for the first time. -/
def Sendable (X : Fix P) (a b : St P) (s : Sess) (n : ℕ) (V : B64) (y x : Place) (m m' : Body P) : Prop :=
  if X.Holds s y x then shape s n y x m = shape s n y x m'
  else a.kept.chan (s.party y, s.party x, V) = none ∧ b.kept.chan (s.party y, s.party x, V) = none
/-- The links from `i` to parties other than `l` keep their records. -/
def Others (i l : Party) (V : B64) (σ σ' : St P) : Prop := ∀ l' ≠ l, σ'.kept.chan (i, l', V) = σ.kept.chan (i, l', V)
theorem Others.of_update {i l : Party} {σ σ' : St P} {m : Body P} (e : σ'.kept.chan = update σ.kept.chan (i, l, V) (some m)) :
    Others i l V σ σ' := fun l' h => by rw [e, update_of_ne fun c => h (by cases c; rfl)]
theorem Others.trans_none {i l : Party} {σ σ' σ'' : St P} {N : Set (Mac P)} (h : Others i l V σ σ') (k : Moves none N σ' σ'') :
    Others i l V σ σ'' := fun l' e => ((k.chan i l' V).resolve_right nofun).trans (h l' e)

/-- The ciphertext of a message. -/
theorem seal_sync (t : X.Twins a b.1) {m m' : Body P} (h : X.Sendable a b.1 s n V y x m m') :
    X.Sync (Moves (some (s.party y, y, V)) ∅) a b (core (.seal (s.party y) (s.party x) V m))
      (core (.seal (s.party y) (s.party x) V m')) fun v v' a' b' => shape s n y x v = shape s n y x v' ∧
        (∀ u, X.Sent a' s V n y x m (some (.sealed (shape s n y x v), u)) ∧
          X.Sent b' s V n y x m' (some (.sealed (shape s n y x v), u))) ∧
        Others (s.party y) (s.party x) V a a' ∧ Others (s.party y) (s.party x) V b.1 b' := by
  refine Sync.core (SyncS.map ?_)
  unfold Sendable at h
  split_ifs at h with k
  · have e : shape s n y x (m + X.held (.pad (s.party y) (s.party x) V)) =
        shape s n y x (m' + X.held (.pad (s.party y) (s.party x) V)) := by rw [shape_add, shape_add, h]
    have k' : (KeyName.pair s(s.party y, s.party x)).HeldBy X.J := k
    rw [padOf, padOf, if_pos k', if_pos k']
    exact .pure t ⟨e, fun u => ⟨⟨_, u, rfl, by rw [if_pos k]⟩, ⟨_, u, rfl, by rw [if_pos k, e]⟩⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine (padS t k y h.1 h.2 m m').imp ?_
    rintro _ _ a' b' - - t' ⟨u, e, rfl, rfl, c, c'⟩
    simp only [add_sub_cancel]
    refine ⟨trivial, fun v => ⟨⟨_, v, rfl, ?_⟩, ⟨_, v, rfl, ?_⟩⟩, .of_update c, .of_update c'⟩ <;> rw [if_neg k]
    · exact ⟨by rw [c, update_self], u, e, rfl⟩
    · exact ⟨by rw [c', update_self], u, t'.T ▸ e, rfl⟩
/-- A message of steps 1 to 5 with its MAC. -/
theorem encrypt_sealed (t : X.Twins a b.1) {m m' : Body P} (h : X.Sendable a b.1 s n V y x m m') :
    X.Sync (Moves (some (s.party y, y, V)) Set.univ) a b (encrypt s n V y x (.sealed m)) (encrypt s n V y x (.sealed m'))
      fun w w' a' b' => w = w' ∧ X.Sent a' s V n y x m (some w) ∧ X.Sent b' s V n y x m' (some w) ∧
        a'.log.issued ⊆ a.log.issued ∪ {.link (s.party y) (s.party x) V w.1} ∧
        Others (s.party y) (s.party x) V a a' ∧ Others (s.party y) (s.party x) V b.1 b' := by
  refine Sync.bind (Q := fun c c' a' b' => c = c' ∧ (∀ u, X.Sent a' s V n y x m (some (c, u)) ∧ X.Sent b' s V n y x m' (some (c, u))) ∧
    a'.log.issued ⊆ a.log.issued ∧ Others (s.party y) (s.party x) V a a' ∧ Others (s.party y) (s.party x) V b.1 b') (Sync.map ?_) ?_
  · exact (seal_sync t h).mono (fun _ _ k => k.mono (.inr rfl) (Set.empty_subset _)) fun _ _ _ _ w q =>
      ⟨congrArg _ q.1, q.2.1, by simpa using w.one.issued, q.2.2⟩
  rintro c _ a₁ b₁ w₁ ⟨rfl, sent, i, o, o'⟩
  refine Sync.bind (Q := fun u u' a' b' => u = u' ∧ Moves none {.link (s.party y) (s.party x) V c} a₁ a' ∧
    Moves none {.link (s.party y) (s.party x) V c} b₁.1 b') ?_ ?_
  · exact ((plainSpec w₁.twins).issue _).mono (fun _ _ k => k.mono (.inl rfl) (Set.subset_univ _)) fun _ _ _ _ w q => ⟨q, w.one, w.two⟩
  rintro u _ a₂ b₂ w₂ ⟨rfl, k, k'⟩
  exact .pure w₂.twins ⟨rfl, (sent u).1.mono k.later, (sent u).2.mono k'.later,
    k.issued.trans (Set.union_subset_union_left _ i), o.trans_none k, o'.trans_none k'⟩
theorem sealSpec (t : X.Twins a b.1) : X.SealSpec a b := by
  intro s y n V out out' d _ h
  refine (Sync.each (Pre := fun x a b => (out x = none ∧ out' x = none) ∨
      ∃ m m', out x = some (.sealed m) ∧ out' x = some (.sealed m') ∧ X.Sendable a b s n V y x m m')
    (Q := fun x w w' a' b' => w = w' ∧ (out x = none → w = none) ∧ ∀ m m', out x = some (.sealed m) → out' x = some (.sealed m') →
      X.Sent a' s V n y x m w ∧ X.Sent b' s V n y x m' w)
    (New := fun x w => {z | ∃ c u, w = some (.sealed c, u) ∧ z = .link (s.party y) (s.party x) V (.sealed c)})
    (fun x a b t p => ?_) (fun x w w' a b a' b' l l' q => ⟨q.1, q.2.1, fun m m' e e' => (q.2.2 m m' e e').imp (·.mono l) (·.mono l')⟩)
    t h).imp fun w w' _ _ _ q => ⟨funext fun x => (q.1 x).1, q.2, fun x => (q.1 x).2⟩
  rcases p with ⟨e, e'⟩ | ⟨m, m', e, e', p⟩ <;> simp only [e, e', Option.elim]
  · exact .pure t ⟨⟨rfl, fun _ => rfl, nofun⟩, Set.subset_union_left, fun _ _ k => k⟩
  refine Sync.map ((encrypt_sealed t p).imp ?_)
  rintro w _ a' b' - ⟨rfl, sa, sb, i, o, o'⟩
  refine ⟨⟨rfl, nofun, ?_⟩, i.trans (Set.union_subset_union_right _ ?_), fun j ne k => k.imp_right fun ⟨r, r', f, f', k⟩ =>
    ⟨r, r', f, f', ?_⟩⟩
  · rintro _ _ ⟨⟩ ⟨⟩; exact ⟨sa, sb⟩
  · obtain ⟨c, u, ⟨⟩, -⟩ := sa
    rintro _ rfl; exact ⟨c, u, rfl, rfl⟩
  · have ne' : s.party j ≠ s.party x := fun c => ne (Sess.party_inj d c)
    unfold Sendable at k ⊢
    rwa [o _ ne', o' _ ne']

/-- A message of steps 6 to 8 with its MAC. -/
theorem encrypt_clear (t : X.Twins a b.1) {m : Payload P} (h : ∀ c, m ≠ .sealed c) :
    X.Sync (Moves none {.link (s.party y) (s.party x) V m}) a b (encrypt s n V y x m) (encrypt s n V y x m) fun w w' _ _ => w = w' := by
  have e {Memo : Type} : encrypt (Memo := Memo) s n V y x m =
      core (.issue (.link (s.party y) (s.party x) V m)) >>= fun u => pure (m, u) := by
    rcases m with c | c | c | c
    exacts [absurd rfl (h c), rfl, rfl, rfl]
  rw [e, e]
  exact ((plainSpec t).issue _).bind fun _ _ _ _ w q => .pure w.twins (congrArg _ q)
theorem clearSpec (t : X.Twins a b.1) : X.ClearSpec a b := by
  intro s y n V out h
  refine (Sync.each' (Q := fun _ w w' => w = w') (fun x a b t => ?_) t).imp fun _ _ _ _ _ q => funext q
  rcases e : out x with _ | m
  · exact .pure t rfl
  · exact Sync.map ((encrypt_clear t fun c k => h x c (k ▸ e)).mono
      (fun _ _ k => k.mono (.inl rfl) (Set.singleton_subset_iff.2 ⟨x, m, e, rfl⟩)) fun _ _ _ _ _ q => congrArg _ q)

/-- **The operations on oracles, MACs and pads run in step.** -/
theorem opSpecs (X : Fix P) : X.OpSpecs := fun _ _ t => ⟨plainSpec t, sealSpec t, clearSpec t⟩
end Stateless.Steps.Ops.Fix
