import Freshet.Dealing.Proof.Agree
import RangeKeys.Proof.Inv
/-! # An echoed plan is well formed and rests on the held deal (proof of `Apart`)

An honest process sets its deal, its plan, each key and its table once each, after the tests of the request, and no step
changes them later. So what a party held when it passed a test it still holds at the end of the run. The proof follows range keys'
(`RangeKeys.Proof.Inv`). -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
variable {G : Setting}

namespace Echoed
variable {s s' : State G} {κ : Fin G.U} {l : Party G}

theorem quorum_mono {p p' : Party G → Prop} (h : Quorum p) (i : ∀ j, p j → p' j) : Quorum p' := by
  refine le_trans h (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, i j hj.2⟩
theorem put_proc (s : State G) (κ l p κ' l') :
    (s.put κ l p).proc κ' l' = if κ' = κ ∧ l' = l then p else s.proc κ' l' := by
  unfold State.put
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : l' = l
    · subst h2; simp
    · simp [h2]
  · simp [h1]

/-- Echoes of deals and plans stay. -/
structure Le (s s' : State G) : Prop where
  deal : ∀ κ j d, (s.proc κ j).deal = some d → (s'.proc κ j).deal = some d
  plan : ∀ κ j π, (s.proc κ j).plan = some π → (s'.proc κ j).plan = some π
theorem Le.holdsDeal (h : Le s s') {d : Deal G} (x : s.HoldsDeal κ l d) : s'.HoldsDeal κ l d :=
  ⟨h.deal _ _ _ x.1, quorum_mono x.2 fun _ => h.deal _ _ _⟩
theorem Le.holdsPlan (h : Le s s') {π : Plan G} (x : s.HoldsPlan κ l π) : s'.HoldsPlan κ l π :=
  ⟨h.plan _ _ _ x.1, quorum_mono x.2 fun _ => h.plan _ _ _⟩

/-- What the state says of one process: the tests that its deal, its plan, its table and its keys passed. -/
structure Sound (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) : Prop where
  deal : ∀ d, p.deal = some d → d.Ok
  plan : ∀ π, p.plan = some π → π.Ok ∧ s.HoldsDeal κ l π.deal
  table : ∀ tab entries, p.table = some (tab, entries) → ∃ π, s.HoldsPlan κ l π ∧ π.Entries entries
  keys : ∀ k, p.keys k ≠ none → ∃ π, s.HoldsPlan κ l π
theorem Sound.lift {p : Process G} (h : Sound s κ l p) (le : Le s s') : Sound s' κ l p :=
  ⟨h.deal, fun π e => ⟨(h.plan π e).1, le.holdsDeal (h.plan π e).2⟩,
    fun t x e => (h.table t x e).imp fun _ y => ⟨le.holdsPlan y.1, y.2⟩, fun k e => (h.keys k e).imp fun _ => le.holdsPlan⟩
/-- The invariant: every process is sound. -/
def Inv (s : State G) : Prop := ∀ κ l, Sound s κ l (s.proc κ l)

theorem inv_empty : Inv (State.empty : State G) := fun _ _ =>
  ⟨fun _ h => by simp [State.empty, Process.empty] at h, fun _ h => by simp [State.empty, Process.empty] at h,
    fun _ _ h => by simp [State.empty, Process.empty] at h, fun _ h => by simp [State.empty, Process.empty] at h⟩
theorem Inv.of_proc (h : Inv s) (e : s'.proc = s.proc) : Inv s' := fun κ l => by
  rw [e]; exact (h κ l).lift ⟨fun _ _ _ x => by rw [e]; exact x, fun _ _ _ x => by rw [e]; exact x⟩
/-- A process may change if it keeps its echoes and is sound. -/
theorem Inv.put (h : Inv s) {p : Process G} (hd : ∀ d, (s.proc κ l).deal = some d → p.deal = some d)
    (hp : ∀ π, (s.proc κ l).plan = some π → p.plan = some π) (hs : Sound s κ l p) : Inv (s.put κ l p) := by
  have le : Le s (s.put κ l p) := by
    refine ⟨fun κ' j d x => ?_, fun κ' j π x => ?_⟩ <;> rw [put_proc] <;> split
    · rename_i e; rw [e.1, e.2] at x; exact hd _ x
    · exact x
    · rename_i e; rw [e.1, e.2] at x; exact hp _ x
    · exact x
  intro κ' l'
  rw [put_proc]; split
  · rename_i e; rw [e.1, e.2]; exact hs.lift le
  · exact (h κ' l').lift le
/-- A change that leaves the deal, the plan, the table and the keys alone. -/
theorem Inv.keep (h : Inv s) {p : Process G} (e1 : p.deal = (s.proc κ l).deal) (e2 : p.plan = (s.proc κ l).plan)
    (e3 : p.table = (s.proc κ l).table) (e4 : p.keys = (s.proc κ l).keys) : Inv (s.put κ l p) :=
  h.put (fun _ x => e1.trans x) (fun _ x => e2.trans x)
    ⟨fun d x => (h κ l).deal d (e1.symm.trans x), fun π x => (h κ l).plan π (e2.symm.trans x),
      fun t y x => (h κ l).table t y (e3.symm.trans x), fun k x => (h κ l).keys k (e4 ▸ x)⟩
theorem Inv.deal (h : Inv s) {d : Deal G} (h0 : (s.proc κ l).deal = none) (hd : d.Ok) :
    Inv (s.put κ l { s.proc κ l with deal := some d }) :=
  h.put (fun _ x => by simp [h0] at x) (fun _ => id)
    ⟨fun _ x => Option.some.inj x ▸ hd, (h κ l).plan, (h κ l).table, (h κ l).keys⟩
theorem Inv.plan (h : Inv s) {π : Plan G} (h0 : (s.proc κ l).plan = none) (hd : s.HoldsDeal κ l π.deal) (hp : π.Ok) :
    Inv (s.put κ l { s.proc κ l with plan := some π }) :=
  h.put (fun _ => id) (fun _ x => by simp [h0] at x)
    ⟨(h κ l).deal, fun _ x => Option.some.inj x ▸ ⟨hp, hd⟩, (h κ l).table, (h κ l).keys⟩
theorem Inv.table (h : Inv s) {π : Plan G} {tab : Dig} {entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))}
    (hp : s.HoldsPlan κ l π) (he : π.Entries entries) :
    Inv (s.put κ l { s.proc κ l with table := some (tab, entries) }) :=
  h.put (fun _ => id) (fun _ => id)
    ⟨(h κ l).deal, (h κ l).plan, fun _ _ x => ⟨π, hp, (Prod.mk.inj (Option.some.inj x)).2 ▸ he⟩, (h κ l).keys⟩
theorem Inv.key (h : Inv s) {π : Plan G} {ks : Fin G.K → Option (Vec 6 Fq)} (hp : s.HoldsPlan κ l π) :
    Inv (s.put κ l { s.proc κ l with keys := ks }) :=
  h.put (fun _ => id) (fun _ => id) ⟨(h κ l).deal, (h κ l).plan, (h κ l).table, fun _ _ => ⟨π, hp⟩⟩

theorem leaves_if {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α}
    (h : c → Leaves P p) (h' : Leaves P p') : Leaves P (if c then p else p') := by
  split
  · exact h ‹_›
  · exact h'
theorem leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h

/-- A step of an honest process keeps the invariant, on any answers of the oracles. -/
theorem act_inv (h : Inv s) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) :
    Leaves (fun r => Inv r.2) (act s κ l a x) := by
  cases x with
  | echoDeal d =>
    simp only [act]; refine leaves_pure ?_; split
    · rename_i c; exact h.deal c.1 c.2.1
    · exact h
  | echoPlan π =>
    simp only [act]; refine leaves_pure ?_; split
    · rename_i c; exact h.plan c.1 c.2.1 c.2.2
    · exact h
  | table entries =>
    simp only [act]; split
    · exact leaves_if (fun c => RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ =>
        leaves_pure (h.table c.1 c.2.2.2)) h
    · exact h
  | key k ops =>
    simp only [act]; split
    · exact leaves_if (fun c => RangeKeys.leaves_any _ fun _ => leaves_if (fun _ => leaves_pure (h.key c.1)) h) h
    · exact h
  | _ =>
    simp only [act]
    repeat' first
      | exact leaves_pure h
      | exact leaves_pure (h.of_proc rfl)
      | exact leaves_pure (h.keep rfl rfl rfl rfl)
      | (refine leaves_if (fun _ => ?_) ?_)
      | (apply RangeKeys.leaves_any; intro)
      | split

theorem host_inv (a : Rho × Mat) (x : Move G) (s : State G) (h : Inv s) : Leaves (fun r => Inv r.2) (host a x s) := by
  cases x with
  | call z =>
    cases z <;> simp only [host] <;>
      first
      | exact leaves_pure h
      | exact RangeKeys.leaves_map _ fun _ => h
      | exact leaves_if (fun _ => RangeKeys.leaves_map _ fun _ => h) h
  | submit κ i sub =>
    simp only [host]; refine leaves_pure ?_; split
    · exact h.of_proc rfl
    · exact h
  | ask κ l x =>
    simp only [host]; split
    · exact h
    · exact RangeKeys.leaves_via (act_inv h κ l a x) _
  | sign i m =>
    simp only [host]
    exact leaves_if (fun _ => RangeKeys.leaves_map _ fun _ => h) h

theorem play_inv (a : Rho × Mat) (𝒜 : Adversary G) : Leaves (fun e => Inv e.s) (play a 𝒜) :=
  RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_bind
    (RangeKeys.leaves_via (RangeKeys.leaves_serve_inv (I := Inv) (host_inv a) _ inv_empty) _)
    fun _ h => RangeKeys.leaves_any _ fun _ => h

/-- An event that follows from the invariant has chance 1. -/
theorem chance_sure (𝒜 : Adversary G) {P : Ending G → Prop} (h : ∀ e : Ending G, Inv e.s → P e) : chance 𝒜 P = 1 := by
  have : Leaves (· = True) (P <$> game 𝒜) := RangeKeys.leaves_bind (P := P)
    (RangeKeys.leaves_any _ fun a => RangeKeys.leaves_mono (play_inv a 𝒜) h) fun e he => eq_true he
  have h1 := RangeKeys.lazy_leaves Point.law this fun _ => none
  have h2 : lazy Point.law (P <$> game 𝒜) (fun _ => none) True = 1 :=
    (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm (fun x hx => h1 x hx) fun x hx => by
      obtain ⟨y, hy⟩ := PMF.support_nonempty (lazy Point.law (P <$> game 𝒜) fun _ => none)
      rw [Set.mem_singleton_iff.1 hx, ← h1 y hy]; exact hy)
  rw [chance, h2]; rfl
end Echoed

theorem apart_holds : Apart := fun G hG 𝒜 => Echoed.chance_sure 𝒜 fun e h κ l _ =>
  ⟨fun π hp => let x := (h κ l).plan π hp
    ⟨x.1, (h κ l).deal _ x.2.1, fun l' d y => (agree G hG e.s κ l' l).1 d _ y x.2⟩, (h κ l).keys, (h κ l).table⟩

end Freshet.Dealing
