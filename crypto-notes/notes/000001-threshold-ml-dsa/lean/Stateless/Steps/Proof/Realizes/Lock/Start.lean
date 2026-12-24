import Stateless.Steps.Proof.Realizes.Lock.Rounds
import Stateless.Steps.Proof.Realizes.Lock.Rules
/-! # Two runs in step: the start of a request and its reports -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Stateless.Sessions (Index Item Book label FactsHold Takes)

variable {P : Setup} {X : Fix P}
/-- What the MACs given so far stand for. -/
def Vouched (X : Fix P) (a : St P) (b : Book) : Prop :=
  ∀ i l f, Mac.cookie i l f ∈ a.log.issued ∨ (∃ j, Mac.directed i j l f ∈ a.log.issued) → X.FactOK b i l f
theorem Vouched.calm {a a' : St P} {b : Book} (h : X.Vouched a b) (c : Calm a a') : X.Vouched a' b := by
  unfold Vouched; rwa [c.issued_eq]

theorem party_cases {s : Sess} {y : Place} (hy : y ≠ 0) {o : Party} (ho : o ∈ ({s.S.D, s.S.E₁, s.S.E₂} : Finset Party))
    (ne : o ≠ s.party y) : o = s.S.D ∨ o = s.party (across y) := by
  simp only [mem_insert, mem_singleton] at ho
  fin_cases y
  · exact absurd rfl hy
  · rcases ho with h | h | h
    exacts [.inl h, absurd h ne, .inr h]
  · rcases ho with h | h | h
    exacts [.inl h, .inr h, absurd h ne]
theorem dealer_ne {s : Sess} (hd : s.S.Distinct) {y : Place} (hy : y ≠ 0) : s.S.D ≠ s.party (across y) := by
  fin_cases y
  exacts [absurd rfl hy, hd.2.1, hd.1]

theorem holds_sync (ops : X.OpSpecs) {a : St P} {b : St P × Book} (t : X.Twins a b.1) (hv : X.Vouched a b.2) {s : Sess}
    (hd : s.S.Distinct) {y : Place} (hy : y ≠ 0) (hJ : s.party y ≠ X.J) (l : Dig) (f : Given) :
    X.SyncO Calm a b (holds s l y f) (holds s l y f) fun _ _ _ _ =>
      Takes X.J b.2.cookies l s.S (s.party y) (factOf f.1) ∧ ∀ ν g, f.1 = .rounded ν g → g = X.g l ν := by
  obtain ⟨f, c | ⟨c, c'⟩⟩ := f
  · refine ((ops a b t).1.check _ _).imp fun _ _ _ _ _ h => ?_
    have := hv _ _ _ (.inl (h.resolve_left hJ))
    exact ⟨.inl this.1, this.2⟩
  · refine ((ops a b t).1.check _ _).bind fun _ _ a' b' w h => ((ops a' b' w.twins).1.check _ _).imp fun _ _ _ _ _ h' => ?_
    rw [w.one.issued_eq] at h'
    have key {i : Party} (k : (Mac.directed (P := P) i (s.party y) l f).key.HeldBy X.J ∨ Mac.directed i (s.party y) l f ∈ a.log.issued) :
        i = X.J ∨ X.FactOK b.2 i l f := by
      refine k.imp (fun k => ?_) fun k => hv _ _ _ (.inr ⟨_, k⟩)
      rcases Sym2.mem_iff.1 k with e | e
      exacts [e.symm, absurd e.symm hJ]
    refine ⟨.inr fun o ho ne => ?_, ?_⟩
    · rcases party_cases hy ho ne with rfl | rfl
      exacts [(key h).imp_right And.left, (key h').imp_right And.left]
    · rcases key h with e | k
      · rcases key h' with e' | k
        exacts [absurd (e.trans e'.symm) (dealer_ne hd hy), k.2]
      · exact k.2

theorem facts_sync (ops : X.OpSpecs) {s : Sess} (hd : s.S.Distinct) {y : Place} (hy : y ≠ 0) (hJ : s.party y ≠ X.J) (l : Dig)
    (fs : List Given) : ∀ {a : St P} {b : St P × Book}, X.Twins a b.1 → X.Vouched a b.2 →
    X.SyncO Calm a b (fs.forM (holds s l y)) (fs.forM (holds s l y)) fun _ _ _ _ => ∀ f ∈ fs,
      Takes X.J b.2.cookies l s.S (s.party y) (factOf f.1) ∧ ∀ ν g, f.1 = .rounded ν g → g = X.g l ν := by
  induction fs with
  | nil => exact fun t _ => .pure t (by simp)
  | cons f fs ih =>
    intro a b t hv
    refine (holds_sync ops t hv hd hy hJ l f).bind fun _ _ a' b' w h =>
      (ih w.twins (w.book ▸ hv.calm w.one)).imp fun _ _ _ _ _ h' => ?_
    rw [w.book] at h'
    exact List.forall_mem_cons.2 ⟨h, h'⟩

theorem givenG_mem {fs : List Given} {ν : Index} {g : Vec 5 (ZMod 8)} (h : givenG fs ν = some g) : ∃ f ∈ fs, f.1 = .rounded ν g := by
  obtain ⟨f, hf, e⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨f, hf, ?_⟩
  split at e
  · split_ifs at e with k
    cases e; subst k; assumption
  · cases e

/-- The start of a request. -/
theorem start_sync (ops : X.OpSpecs) {a : St P} {b : St P × Book} (t : X.Twins a b.1) (hv : X.Vouched a b.2) (l : Dig) (rq : Request P)
    (hJ : rq.party ≠ X.J) : X.SyncO Calm a b (start l rq) (start l rq) fun v v' _ _ => v' = v ∧ rq.sess.Valid ∧
      rq.sess.party v.1 = rq.party ∧ (v.1 ≠ 0 → rq.sess.kind = .attempts →
        FactsHold X.J b.2.cookies l rq.sess.S rq.party ∧ ∀ i ∈ rq.sess.list, v.2 i.1 = X.g l i.1) := by
  refine (SyncO.need t Iff.rfl).bind fun _ _ a b' w ⟨hs, _, ea, eb⟩ => ?_
  obtain rfl : b' = b := Prod.ext eb w.book
  subst ea
  rcases e : (List.finRange 3).find? fun y => decide (rq.sess.party y = rq.party) with _ | y
  · exact .fail t
  have hy : rq.sess.party y = rq.party := by simpa using List.find?_some e
  show X.SyncO Calm a b' (if y = 0 ∨ _ then _ else _) (if y = 0 ∨ _ then _ else _) _
  split_ifs with c
  · exact .pure t ⟨rfl, hs, hy, fun h0 hk => by rcases c with c | c; exacts [absurd c h0, by simp [hk] at c]⟩
  rw [not_or] at c
  refine (facts_sync ops hs.1 c.1 (hy ▸ hJ) l rq.facts t hv).bind fun _ _ a' b'' w h =>
    (SyncO.need w.twins Iff.rfl).bind fun _ _ _ _ w' ⟨hn, _⟩ => .pure w'.twins ⟨rfl, hs, hy, fun _ _ => ⟨fun ν => ?_, fun i hi => ?_⟩⟩
  · rw [hy] at h
    have given {f : Known} (k : f ∈ rq.facts.map Prod.fst) : Takes X.J b'.2.cookies l rq.sess.S rq.party (factOf f) := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 k; exact (h x hx).1
    refine ⟨fun r hr => ⟨?_, fun a ha => given (((hn ν).1 r hr).2 a ha)⟩, fun k k' => given ((hn ν).2 k k')⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((hn ν).1 r hr).1
    obtain ⟨f, hf, e⟩ := givenG_mem hg
    have := (h f hf).1; rwa [e] at this
  · obtain ⟨r, hr, -⟩ := Sess.mem_list.1 hi
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 ((hn i.1).1 r hr).1
    obtain ⟨f, hf, e⟩ := givenG_mem hg
    simp only [hg, Option.getD_some]
    exact (h f hf).2 _ _ e

/-- The MACs on the facts of a list. -/
def reportSet (i : Party) (l : Dig) (fs : List Known) : Set (Mac P) := {x | ∃ f ∈ fs, x = .cookie i l f ∨ ∃ j, x = .directed i j l f}
theorem each_sync {N : Set (Mac P)} {κ : Option Key} {α : Type} {n : ℕ} {f : Fin n → Code P Unit α} {f' : Fin n → Code P Shown α}
    (h : ∀ i a b, X.Twins a b.1 → X.Sync (Moves κ N) a b (f i) (f' i) fun v v' _ _ => v = v') :
    ∀ a b, X.Twins a b.1 → X.Sync (Moves κ N) a b (each n f) (each n f') fun v v' _ _ => v = v' := by
  induction n with
  | zero => exact fun a b t => .pure t rfl
  | succ n ih =>
    exact fun a b t => (h 0 a b t).bind fun _ _ a' b' w e => (ih (fun i => h i.succ) a' b' w.twins).bind fun _ _ _ _ w' e' =>
      .pure w'.twins (by rw [e, e'])
/-- The reports of a request. -/
theorem reports_sync (ops : X.OpSpecs) (i : Party) (l : Dig) (fs : List Known) {N : Set (Mac P)} (hN : reportSet i l fs ⊆ N) :
    ∀ a b, X.Twins a b.1 → X.Sync (Moves none N) a b (fs.mapM (report i l)) (fs.mapM (report i l)) fun v v' _ _ => v = v' := by
  have one {x : Mac P} (hx : x ∈ N) a b (t : X.Twins a b.1) :
      X.Sync (Moves none N) a b (core (.issue x)) (core (.issue x)) fun v v' _ _ => v = v' := ((ops a b t).1.issue x).mono
    (fun _ _ m => m.mono (.inl rfl) (Set.singleton_subset_iff.2 hx)) fun _ _ _ _ _ e => e
  induction fs with
  | nil => exact fun a b t => by simpa using Sync.pure t rfl
  | cons f fs ih =>
    intro a b t
    simp only [List.mapM_cons]
    refine Sync.bind (Q := fun v v' _ _ => v = v') ?_ fun _ _ a' b' w e =>
      (ih (fun x ⟨f', hf, k⟩ => hN ⟨f', .tail _ hf, k⟩) a' b' w.twins).bind fun _ _ _ _ w' e' => .pure w'.twins (by rw [e, e'])
    refine (one (hN ⟨f, .head _, .inl rfl⟩) a b t).bind fun _ _ a' b' w e => (each_sync (fun j a b t => ?_) a' b' w.twins).bind
      fun _ _ _ _ w' e' => .pure w'.twins (by rw [e, e'])
    split_ifs
    exacts [.pure t rfl, one (hN ⟨f, .head _, .inr ⟨j, rfl⟩⟩) a b t]
end Stateless.Steps.Ops.Fix
