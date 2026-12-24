import Refine.Nunatak.Proof.JoinedBound.Defs
import Refine.Nunatak.Proof.Joined.MeanTable
import Refine.Nunatak.Proof.Keygen.Bound.Counted
import Nunatak.Whole.Bound.Proof.Top
/-! # The instances of key generation under the reads of the hand-over, and the notes of the named pair -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Whole (Raw leaves_via leaves_map leaves_all calls_inl)
open _root_.Nunatak.Whole.Bound (Wins)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open _root_.Nunatak.Engine.Keygen.Bind (hostOn More Paired Unbound note_at at_note)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} (F : Prf B) (c : Party) (keys : Identity) (g : Keygen.Game.Coded)
theorem serve_share {i : Party} (z : i ≠ c) (k) (rs : Both B) :
    ((Pairs B c).share k i).serve (real F c keys g) rs = pure (keptAt (fused c rs k) 0 i, rs) := by
  refine (serve_call ..).trans (congrArg (fun u => (pure (u, rs) : Prog _ _ _)) ?_)
  simp only [Bind.shareOf, if_neg z, keptAt, fused, List.getElem?_map, List.getElem?_cons_zero, Option.bind_some]
  cases rs[runOf c k i]? <;> rfl
theorem serve_link (k i) (rs : Both B) : ((Pairs B c).link k i).serve (real F c keys g) rs = pure (linkAt c (fused c rs k) 0 i, rs) := by
  refine (serve_map ..).trans ((congrArg _ (serve_call ..)).trans (congrArg (fun u => (pure (u, rs) : Prog _ _ _)) ?_))
  simp only [Bind.linkAt, linkAt, fused, List.getElem?_map, List.getElem?_cons_zero, Option.bind_some, linkOf]
  cases rs[runOf c k i]?
  · exact congrArg _ (if_neg fun x => absurd x.2 (by decide : ¬ 3 ≤ 0)).symm
  · rfl
theorem serve_bytes (k i p s) (rs : Both B) :
    ((Pairs B c).bytes k i p s).serve (real F c keys g) rs = pure (recAt F c (fused c rs k) 0 i p s, rs) := by
  refine (serve_call ..).trans (congrArg (fun u => (pure (u, rs) : Prog _ _ _)) ?_)
  simp only [Bind.batchOf, recAt, fused, List.getElem?_map, List.getElem?_cons_zero, Option.bind_some]
  cases rs[runOf c k i]?
  · exact (if_pos (.inr (.inr rfl))).symm
  · rfl

/-! ## Kept shares stand -/

abbrev bare (rs : Both B) : Held B := rs.map (·.run)
theorem done_fused {rs : Both B} (d : Done (bare rs)) (k) : Done (fused c rs k) := fun j r e i s => by
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e)
  dsimp only at s ⊢
  rcases a : rs[runOf c k i]? with _ | r <;> rw [a] at s
  · cases s
  · exact d (runOf c k i) r.run (by rw [List.getElem?_map, a]; rfl) i s
theorem stand_fused {rs rs' : Both B} (s : Stand (bare rs) (bare rs')) (k) : Stand (fused c rs k) (fused c rs' k) := by
  refine ⟨done_fused c s.1 k, fun j i x => ?_⟩
  rcases j with _ | j
  swap
  · rfl
  have e := s.2 (runOf c k i) i
  simp only [keptAt, partyAt, fused, List.getElem?_map, List.getElem?_cons_zero, Option.bind_some, Option.map_some] at e x ⊢
  rcases a : rs[runOf c k i]? with _ | r <;> rw [a] at e x
  · cases x
  rcases b : rs'[runOf c k i]? with _ | r' <;> rw [b] at e
  · cases e x
  · exact e x
theorem stand_real (x) {rs : Both B} (d : Done (bare rs)) : Leaves (fun r => Stand (bare rs) (bare r.2)) (real F c keys g x rs) := by
  have same : Stand (bare rs) (bare rs) := ⟨d, fun _ _ _ => rfl⟩
  rcases x with z | ρ | ⟨k, i, bad, peer, dd, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, s⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => same
  · refine fun a b e => ?_
    have := Joined.stand_real F c g (.inl (.inr (.start ρ))) d a b e
    show Stand _ (List.map _ (_ ++ _))
    rw [List.map_append]
    exact this
  · simp only [real, hostOn]
    split
    · exact same
    rename_i r e
    split
    · exact same
    rename_i n
    have e' : (bare rs)[k]? = some r.run := by rw [List.getElem?_map, e]; rfl
    have none' : (r.run.party i).kept = none := by
      by_contra h; exact n (.inr (.inr (d k r.run e' i (Option.isSome_iff_ne_none.2 h))))
    refine Nunatak.Whole.leaves_bind (P := fun y => ∀ a, y.2 = some a → a.2.kept = none ∨ a.2.stage = 10) ?_ fun y hy => ?_
    · refine Nunatak.Whole.leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ib _ => ?_
      unfold Bind.act
      rcases ib with _ | ib
      · exact nofun
      refine Nunatak.Whole.leaves_bind (leaves_via (ends_step none' _ _ _) _) fun o ho => ?_
      rcases o with _ | o
      · exact nofun
      · exact leaves_map _ (leaves_all (fun _ => ho) _)
    rw [Bind.mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun w => ?_) _)
    show Stand _ (List.map _ (rs.set k _))
    rw [List.map_set]
    rcases y with ⟨o, _ | a⟩
    · exact Stand.set d e' none' (fun j b => update_of_ne b _ _) (.inl (by simp only [Run.after, update_self, PState.stop]; exact none'))
    · exact Stand.set d e' none' (fun j b => update_of_ne b _ _) (by simp only [Run.after, update_self]; exact hy a rfl)
  iterate 3 exact same
  simp only [real, hostOn]
  split
  · exact same
  rename_i r e
  split
  · exact same
  show Stand _ (List.map _ (rs.set k _))
  rw [List.map_set, set_same (by rw [List.getElem?_map, e]; rfl)]
  exact same

/-! ## The named instances stay unopened -/

def isNamed (k : ℕ) : (Pairs B c).O → Bool
  | .inr (.opens j i) => decide (named c k j i)
  | _ => false
/-- The notes have grown, and no instance of pair k was opened since. -/
def Keeps (k : ℕ) (rs rs' : Both B) : Prop := Bind.Inv c rs' ∧ More rs rs' ∧
  ∀ i r', rs'[runOf c k i]? = some r' → r'.note.opened i → ∃ r, rs[runOf c k i]? = some r ∧ r.note.opened i
theorem quiet_real (k x) (n : isNamed c k x = false) (rs : Both B) : Leaves (fun y => ∀ i r', y.2[runOf c k i]? = some r' →
    r'.note.opened i → ∃ r, rs[runOf c k i]? = some r ∧ r.note.opened i) (real F c keys g x rs) := by
  have same : ∀ i r', rs[runOf c k i]? = some r' → r'.note.opened i → ∃ r, rs[runOf c k i]? = some r ∧ r.note.opened i :=
    fun _ r e o => ⟨r, e, o⟩
  have set {j r u} (e : rs[j]? = some r) (o : ∀ i, j = runOf c k i → u.note.opened i = r.note.opened i) :
      ∀ i r', (rs.set j u)[runOf c k i]? = some r' → r'.note.opened i → ∃ r, rs[runOf c k i]? = some r ∧ r.note.opened i := by
    intro i r' a b
    by_cases x : j = runOf c k i
    · rw [← x, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at a
      obtain rfl := Option.some.inj a
      exact ⟨r, x ▸ e, o i x ▸ b⟩
    · rw [List.getElem?_set_ne x] at a; exact ⟨r', a, b⟩
  rcases x with z | ρ | ⟨j, i, bad, peer, dd, src, xs⟩ | ⟨j, i⟩ | ⟨j, i, p, s⟩ | ⟨j, i⟩ | ⟨j, i⟩
  · exact fun _ => same
  · refine leaves_map _ (leaves_all (fun w i r' a b => ?_) _)
    by_cases l : runOf c k i < rs.length
    · rw [List.getElem?_append_left l] at a; exact ⟨r', a, b⟩
    · rw [List.getElem?_append_right (by omega)] at a
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a)
      cases b
  · simp only [real, hostOn]
    split
    · exact same
    rename_i r e
    split
    · exact same
    refine Nunatak.Whole.leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
    rw [Bind.mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun w => set e fun i _ => ?_) _)
    unfold Bind.noteAfter
    split_ifs <;> rfl
  iterate 3 exact same
  simp only [real, hostOn]
  split
  · exact same
  rename_i r e
  split
  · exact same
  refine set e fun i' x => update_of_ne ?_ _ _
  rintro rfl
  exact of_decide_eq_false n x
theorem keeps_serve (k) {α : Type} {p : Above B α} (n : p.Calls (isNamed c k) 0) {rs : Both B} (I : Bind.Inv c rs) :
    Leaves (fun y => Keeps c k rs y.2) (p.serve (real F c keys g) rs) := by
  refine Nunatak.Whole.leaves_mono (Nunatak.Whole.leaves_serve_calls (Inv := fun m s => m = 0 ∧ Keeps c k rs s) (fun x s m hm hs => ?_) n
    ⟨rfl, I, .refl _, fun _ r e o => ⟨r, e, o⟩⟩) fun _ ⟨_, y⟩ => y.2
  obtain ⟨rfl, a, b, d⟩ := hs
  refine Nunatak.Whole.leaves_mono (Bind.leaves_and (Bind.host_next c _ _ _ F expandA _ (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)
    (quiet_real F c keys g k x (by simpa using hm) s)) fun y ⟨u, v⟩ => ⟨Nat.zero_sub _, u.inv a, fun m r e => ?_, fun i r' e o => ?_⟩
  · obtain ⟨r₁, e₁, g₁⟩ := b m r e
    obtain ⟨r₂, e₂, g₂⟩ := (u.tidy fun r hr => (a r hr).1).2 m r₁ e₁
    exact ⟨r₂, e₂, g₂.roles.trans g₁.roles, fun j h x => g₂.own j h (g₁.own j h x), fun j h x => g₂.peer j h (g₁.peer j h x),
      fun j h x => ⟨(g₂.digest j h (g₁.digest j h x).1).1, (g₂.digest j h (g₁.digest j h x).1).2.trans (g₁.digest j h x).2⟩,
      fun j h x => g₂.passed j h (g₁.passed j h x), fun j x => g₂.opened j (g₁.opened j x)⟩
  · obtain ⟨r₁, e₁, o₁⟩ := v i r' e o
    exact d i r₁ e₁ o₁
/-- A pair that counts when it is named counts at the end, or some check passed on another instance than the one pair. -/
theorem Keeps.wins {k} {rs rs' : Both B} (K : Keeps c k rs rs') (I : Bind.Inv c rs) (w : Wins c (k, True) (rs.map (·.note))) :
    Wins c (k, True) (rs'.map (·.note)) ∨ Unbound c (rs'.map (·.note)) := by
  obtain ⟨-, i, n, e, pa, no, op⟩ := w
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨-, u, d, eu, dr, du⟩ := ((I r (List.mem_of_getElem? er)).2 i).2 _ pa
  obtain ⟨r', er', gr⟩ := K.2.1 _ r er
  obtain ⟨u', eu', gu⟩ := K.2.1 _ u eu
  refine (Classical.em _).elim .inr fun nu => .inl ⟨trivial, i, r'.note, at_note er', gr.passed _ _ pa, fun o => ?_, fun a n' p e' o => ?_⟩
  · obtain ⟨r₀, e₀, o₀⟩ := K.2.2 i r' er' o
    rw [er] at e₀; cases e₀; exact no o₀
  obtain rfl : a = runOf c k (third i c) := by
    by_contra x
    exact nu ⟨_, i, _, _, at_note er', gr.passed _ _ pa, fun y => x ((y a).1 p)⟩
  obtain rfl : u'.note = n' := Option.some.inj ((at_note eu').symm.trans e')
  obtain ⟨u₀, e₀, o₀⟩ := K.2.2 _ u' eu' o
  rw [eu] at e₀; cases e₀
  obtain ⟨m, m', a, a', -, -, ρ, h⟩ := p
  obtain rfl : r'.note = m := Option.some.inj ((at_note er').symm.trans a)
  obtain rfl : u'.note = m' := Option.some.inj ((at_note eu').symm.trans a')
  exact op _ _ ⟨_, _, at_note er, at_note eu, by rw [dr]; rfl, by rw [du]; rfl, gu.roles.symm.trans (ρ.trans gr.roles),
    (gu.digest _ d du).2.symm.trans (h.trans (gr.digest _ d dr).2)⟩ (at_note eu) o₀
theorem relay_unnamed (k) (m : Run B) (N) : (relay c (named c k) m N).Calls (isNamed c k) 0 := by
  cases m with
  | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
  | deliver => exact Keygen.Bound.calls_deliver c _ 0 (fun _ _ _ _ _ _ _ => le_rfl) _ _ _ _ _
  | oracle => exact .map (.call_zero rfl _)
  | opens j i =>
    simp only [relay]
    split
    · trivial
    · exact .map (.call_zero (show isNamed c k (.inr (.opens j i)) = false from decide_eq_false ‹_›) _)
theorem second_unnamed (mac k) (p : Second B Output) (N key both) :
    (second c mac k p N key both).Calls (Sum.elim (isNamed c k) fun _ => false) 0 := by
  refine Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun m s => ?_) (.none _ _) _
  rcases m with m | m
  · exact (calls_inl (relay_unnamed c k m s.1)).map
  · exact Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)

end Refine.Nunatak.Joined.Bound
