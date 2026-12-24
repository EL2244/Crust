import MoulinMajority.Adaptive.Proof.SplitBookBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.TruthAlg
/-! # A run goes on after the commit point -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l : Ledger G} {F : Finset (Party G)} {s : State G} {I : SessionId G} {a : OnlineRun G}
  {P : PostCommit G (Option ReadyBatch)}

/-- The steps P may follow in run a. -/
def Ready (g : Oracles) (l : Ledger G) (F : Finset (Party G)) (s : State G) (a : OnlineRun G) (P : PostCommit G (Option ReadyBatch)) : Prop :=
  (Batch a.transcript ∧ Only (fun _ _ => False) (fun _ => True) P) ∨ ¬ Batch a.transcript ∧ ∃ I, Seat l s a I ∧
    (∀ key share, Ask.store key share ∈ P.asks g → Made l F s (a.party, key, share a.own.2) ∨ Moved l F s (a.party, key, share a.own.2)) ∧
    (∀ b, P.head g = .done b → b = none) ∧ ∀ f k, P.head g = .send f k → Waits l F s I a f k ∧
      (a.party ∈ f.echo → Says l s (a.party, a.transcript, (f.body a.own.2).entry))
theorem foldl_stored (a : OnlineRun G) : ∀ (x : List Ask) (s : State G), s.stored ⊆ (x.foldl (State.did g a) s).stored ∧
    ∀ y ∈ (x.foldl (State.did g a) s).stored, y ∈ s.stored ∨ ∃ key share, Ask.store key share ∈ x ∧ y = (a.party, key, share a.own.2)
  | [], _ => ⟨fun _ => id, fun _ => .inl⟩
  | x :: m, s => by
    obtain ⟨h1, h2⟩ := foldl_stored a m (s.did g a x)
    refine ⟨fun y hy => h1 ?_, fun y hy => (h2 y hy).elim (fun h => ?_) fun ⟨key, share, h, e⟩ => .inr ⟨key, share, List.mem_cons_of_mem _ h, e⟩⟩
    · cases x <;> first | exact hy | exact List.mem_cons_of_mem _ hy
    · cases x with
      | store key share => exact (List.mem_cons.1 h).symm.imp_right fun e => ⟨key, share, List.mem_cons_self, e⟩
      | _ => exact .inl h
theorem Kept.ends (K : Kept l F s) {c : ℕ} (ha : s.runs[c]? = some a) (hw : a.wait = none) (R : Ready g l F s a P) : Kept l F (s.ends g c a P).2 := by
  let _ := Bad.of (G := G) ∅
  have runs : (s.called g a P).runs = s.runs := called_runs ..
  have tags : (s.called g a P).tags = s.tags := Hand.foldl_tags g a _ s
  obtain ⟨st, st'⟩ : s.stored ⊆ (s.called g a P).stored ∧ ∀ y ∈ (s.called g a P).stored, y ∈ s.stored ∨
    ∃ key share, Ask.store key share ∈ P.asks g ∧ y = (a.party, key, share a.own.2) := foldl_stored a _ s
  have fa := K.runs a (List.mem_of_getElem? ha)
  have put {s' : State G} {a' : OnlineRun G} (e : s'.runs = s.runs.set c a') (o : After a a') (tg : s.tags ⊆ s'.tags)
      (same : s'.stored = (s.called g a P).stored) (fine : Up l F s l F s' → Fine l F s' a')
      (new : Up l F s l F s' → ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 = a'.party ∧ τ.2.1 = a'.transcript ∧ (¬ Batch τ.2.1 → Says l s' τ)) : Kept l F s' := by
    have U : Up l F s l F s' := .refl tg (same ▸ st)
    refine K.set ha e o tg U.stored (fun y hy => (st' y (same ▸ hy)).imp_right fun ⟨key, share, h, e⟩ => ?_) (fine U) (new U)
    rcases R with R | ⟨-, I, -, R, -⟩
    exacts [(R.2.asks h).elim, e ▸ (R key share h).imp U.made U.moved]
  have stay : Kept l F (s.called g a P) := put (a' := a) (by
    rw [runs]; exact List.ext_getElem? fun n => by
      rw [List.getElem?_set]; split_ifs with x y
      exacts [x ▸ ha, absurd (List.getElem?_eq_some_iff.1 ha).1 y, rfl]) (.refl a) (tags ▸ fun _ => id) rfl (·.fine fa) fun _ τ h => .inl (tags ▸ h)
  unfold State.ends
  rcases hp : P.head g with b | _ | ⟨f, k⟩ | _
  · refine put (a' := { a with result := b.bind fun x => some (some x) }) ?_ ⟨rfl, .refl _⟩ (tags ▸ fun _ => id) rfl (fun U => ?_) fun _ τ h => .inl (tags ▸ h)
    · show (s.called g a P).runs.modify c _ = _
      rw [runs]
      exact List.ext_getElem? fun n => by
        rw [List.getElem?_set, List.getElem?_modify]; split_ifs with x y
        · subst x; rw [ha]; simp
        · exact absurd (List.getElem?_eq_some_iff.1 ha).1 y
        · cases s.runs[n]? <;> simp [x]
    · rcases R with R | ⟨nb, I, seat, -, R, -⟩
      · exact .inl ⟨R.1, fun k hk => by rw [show Run.wait _ = none from hw] at hk; cases hk⟩
      · have x := U.seat seat
        exact .inr ⟨nb, I, ⟨x.sid, x.no, x.mem, x.one, x.make, x.hand⟩, fun p e => (by cases R b hp; cases e),
          fun k hk => by rw [show Run.wait _ = none from hw] at hk; cases hk⟩
  · exact stay
  · refine put (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) (by rw [← runs]; rfl) ⟨rfl, .refl _⟩ ?_ rfl (fun U => ?_) fun U τ h => ?_
    · show _ ⊆ if _ then _ else _
      rw [tags]; split_ifs
      exacts [List.subset_cons_self .., fun _ => id]
    · rcases R with R | ⟨nb, I, seat, -, -, R⟩
      · refine .inl ⟨R.1, fun k' hk => ?_⟩
        cases hk
        have := hp ▸ R.2.head (g := g)
        cases this; assumption
      · have x := U.seat seat
        refine .inr ⟨nb, I, ⟨x.sid, x.no, x.mem, x.one, x.make, x.hand⟩, ?_, fun k' hk => ?_⟩
        · rcases fa with fa | ⟨-, _, -, fa, -⟩
          exacts [absurd fa.1 nb, fa]
        cases hk
        refine ⟨f, rfl, fun e => ?_, U.waits seat.no (R f k hp).1⟩
        show _ ∈ if _ then _ else _
        rw [if_pos e]; exact List.mem_cons_self
    · change τ ∈ if _ then _ else _ at h
      rw [tags] at h
      split_ifs at h with e
      · refine (List.mem_cons.1 h).symm.imp_right fun x => ?_
        subst x
        refine ⟨rfl, rfl, fun nb => ?_⟩
        rcases R with R | ⟨-, I, -, -, -, R⟩
        exacts [absurd R.1 nb, U.says ((R f k hp).2 e)]
      · exact .inl h
  · exact stay

theorem take_spec {r p} (h : @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p = some (.inr P)) : ∃ k f b v, a.wait = some k ∧
    a.log.head? = some (f, b) ∧ (f.spread = false → v = r.list) ∧ P = k r v ∧ (f.lists → v a.party = b.entry a.party) ∧
      ∀ h ∈ f.echo \ F, h ≠ a.party → ∃ τ ∈ s.tags, τ.1 = h ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = v h := by
  unfold Run.take at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  rcases hl : a.log.head? with _ | ⟨f, b⟩
  · simp [hk, hl] at h
  simp only [hk, hl, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
  refine ⟨k, f, b, if f.spread then p.received false else r.list, rfl, rfl, fun e => by simp [e], ?_⟩
  generalize (if f.spread = true then p.received false else r.list) = v at h ⊢
  split_ifs at h with x
  generalize e : (Finset.min _ : WithTop (Party G)) = m at h
  cases m with
  | coe j => cases h
  | top =>
    refine ⟨(Sum.inr.inj h).symm, fun y => not_not.1 fun z => x ⟨y, z⟩, fun j hj ne => ?_⟩
    have := filter_eq_empty_iff.1 (Finset.min_eq_top.1 e) (mem_erase.2 ⟨ne, (mem_sdiff.1 hj).1⟩)
    by_contra no
    refine this (.inr ⟨fun c => (mem_sdiff.1 hj).2 ?_, .inr fun τ hτ y => no ⟨τ, hτ, y⟩⟩)
    obtain ⟨i, hi, e⟩ := (mem_filter.1 c).2
    exact Fin.ext e ▸ hi
end MoulinMajority.Adaptive.Apart
