import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Later
/-! # All rounds under keys: the record of names follows the runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Keyed (Keeps keeps_all)
open Net (Seat Base)
open Rounds (Joint Line moves tags tested emit)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n : ℕ} (K : Keys m) (C : Finset Party)

def Sound (i : Party) (names : Party → Naming m) : Prop :=
  ∀ j, (names j).isLeft ∨ ∃ k, names j = .inr k ∧ j ∈ C ∧ ∀ e, K.1 (min i j, max i j) e ≠ k
def Dead (w : Net.World N) (j : Seat N) (i : ℕ) : Prop := ∃ a ∈ (w.runs j)[i]?, a.wait = none ∧ a.kept = none
structure Tied (b : Book (N := N) m) (f : Rounds.Front (joint J m)) : Prop where
  sound : ∀ j i, Sound K C j.party (f.lines j i).names
  went : ∀ p y, f.went p = some y → y.1.names = b.went p ∧ Sound K C p y.1.names
  names : ∀ j i, (b.named j i).getD default = (f.lines j i).names ∨ Dead f.world j i
  heard : ∀ j i, (b.named j i).isSome → ∃ a ∈ (f.world.runs j)[i]?, a.dg ≠ []
  alive : ∀ j i a, (f.world.runs j)[i]? = some a → a.dg ≠ [] → a.wait.isSome ∨ a.kept.isSome → (b.named j i).isSome
/-- The calls below the moves that keep the order. -/
def Calm : Wire.Call (joint J m).late T N F ⊕ Rounds.Below (joint J m) → Prop
  | .inl y => Mild K C y | .inr (.inl z) => Neat K (.inl z) | .inr (.inr _) => True
variable {K C}
theorem sound_proper (i : Party) (names) : Sound K C i (proper K C i names) := fun j => by
  unfold proper
  rcases names j with _ | k
  · exact .inl rfl
  by_cases a : j ∈ C
  swap
  · exact .inl (congrArg Sum.isLeft (if_pos a))
  by_cases e : ∃ b, K.1 (min i j, max i j) b = k
  exacts [.inl (congrArg Sum.isLeft ((if_neg (not_not.2 a)).trans (dif_pos e))),
    .inr ⟨k, (if_neg (not_not.2 a)).trans (dif_neg e), a, fun x d => e ⟨x, d⟩⟩]
theorem Sound.mono {C' : Finset Party} {i names} (h : Sound K C i names) (s : C ⊆ C') : Sound K C' i names :=
  fun j => (h j).imp_right fun ⟨k, a, b, c⟩ => ⟨k, a, s b, c⟩
theorem Sound.fits {i names} (h : Sound K C i names) (hi : i ∉ C) : Fits K i names {j ∈ C | (if (names j).isRight then (1 : Key) else 0) ≠ 0} := by
  have one : (1 : Key) ≠ 0 := fun c => by simpa using congrFun c 0
  refine ⟨fun l => hi (mem_filter.1 l).1, fun j => ?_⟩
  rcases h j with l | ⟨k, a, b, c⟩
  · rw [if_neg]; exacts [l, fun x => (mem_filter.1 x).2 (if_neg (by rw [Sum.isRight_eq_false.2 l]; nofun))]
  · rw [if_pos]; exacts [⟨k, a, c⟩, mem_filter.2 ⟨b, by rw [a]; exact one⟩]
theorem Tied.mono {C' : Finset Party} {b b' : Book m} {f : Rounds.Front (joint J m)} (h : Tied K C b f) (s : C ⊆ C') (e : b'.named = b.named)
    (e' : b'.went = b.went) : Tied K C' b' f :=
  ⟨fun j i => (h.sound j i).mono s, fun p y l => ⟨e' ▸ (h.went p y l).1, (h.went p y l).2.mono s⟩, e ▸ h.names, e ▸ h.heard, e ▸ h.alive⟩

/-! ## A step of one run -/
theorem settled {w : Net.World N} {j i d p y} (h : y ∈ (w.settle j i d p).support) : ∃ a : Net.Run N,
    y.2.runs = update w.runs j ((w.runs j).set i a) ∧ a.dg = d ∧ (y.1 = none → a.wait = none ∧ a.kept = none) := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rcases x with ⟨(_ | k) | ⟨y, k⟩, t⟩
  exacts [⟨_, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨_, rfl, rfl, nofun⟩, ⟨_, rfl, rfl, nofun⟩]
variable {b : Book (N := N) m} {f : Rounds.Front (joint J m)} (h : Tied K C b f)
include h
/-- Run i of party j becomes a, with the line l and the record x. -/
theorem Tied.put {w : Net.World N} {j i} {a : Net.Run N} {l : Line (joint J m)} {x : Option (Party → Naming m)}
    (runs : ∀ j' i', (j', i') ≠ (j, i) → (w.runs j')[i']? = (f.world.runs j')[i']?) (run : (w.runs j)[i]? = some a)
    (sound : Sound K C j.party l.names) (names : x.getD default = l.names ∨ a.wait = none ∧ a.kept = none) (heard : x.isSome → a.dg ≠ [])
    (alive : a.dg ≠ [] → a.wait.isSome ∨ a.kept.isSome → x.isSome) :
    Tied K C { b with named := update b.named j (update (b.named j) i x) } (f.put w j i l) := by
  have at' {β : Type} (g : Seat N → ℕ → β) (y : β) (j' i') : update g j (update (g j) i y) j' i' = if (j', i') = (j, i) then y else g j' i' := by
    by_cases e : j' = j
    · subst e; rw [update_self]
      by_cases e' : i' = i
      · subst e'; simp
      · simp [e']
    · simp [e]
  refine ⟨fun j' i' => ?_, h.went, fun j' i' => ?_, fun j' i' => ?_, fun j' i' a' => ?_⟩ <;> simp only [Rounds.Front.put, at', Dead] <;>
    split_ifs with e
  · cases e; exact sound
  · exact h.sound _ _
  · cases e; exact names.imp_right fun q => ⟨a, run, q⟩
  · rw [runs _ _ e]; exact h.names ..
  · cases e; exact fun q => ⟨a, run, heard q⟩
  · rw [runs _ _ e]; exact h.heard _ _
  · cases e; rw [run]; rintro ⟨⟩; exact alive
  · rw [runs _ _ e]; exact h.alive _ _ _
omit h in
theorem same_named (j i) : ({ b with named := update b.named j (update (b.named j) i (b.named j i)) } : Book m) = b := by simp
omit h in
theorem runs_set {w w' : Net.World N} {j i a} (e : w'.runs = update w.runs j ((w.runs j).set i a)) (j' i') (ne : (j', i') ≠ (j, i)) :
    (w'.runs j')[i']? = (w.runs j')[i']? := by
  rw [e]
  by_cases q : j' = j
  · subst q; rw [update_self, List.getElem?_set_ne fun c => ne (by rw [c])]
  · rw [update_of_ne q]

/-! ## The moves -/
variable (s : Crs (Base N))
omit h in
theorem stays_tags {l : Line (joint J m)} {i : Seat N} (sound : Sound K C i.party l.names) (e d x) :
    Stays (Calm K C) (fun _ => True) (tags (Rounds.own T (joint J m) F s).tag l i e d x) := stays <| Keeps.each fun _ =>
  .ite (fun _ => ⟨⟨rfl, (sound _).imp_right fun ⟨k, a, _, c⟩ => ⟨k, a, c⟩⟩, fun _ => trivial⟩) fun _ => trivial
omit h in
theorem stays_tested {l : Line (joint J m)} {i : Seat N} (sound : Sound K C i.party l.names) (e d x t) :
    Stays (Calm K C) (fun _ => True) (tested (Rounds.own T (joint J m) F s).tag C l i e d x t) := stays <| Keeps.map (P := fun _ => True)
  (Keeps.each fun j => .ite (fun _ => ⟨⟨by rw [min_comm, max_comm], (sound _).imp_right fun ⟨k, a, _, c⟩ =>
    ⟨k, a, by rwa [between, min_comm, max_comm]⟩⟩, fun _ => trivial⟩) fun _ => trivial) fun _ _ => trivial
omit h in
theorem stays_emit {l : Line (joint J m)} {j : Seat N} (sound : Sound K C j.party l.names) (i ns d y) :
    Stays (Calm K C) (fun r => r.1.isSome = y.1.isSome ∧ ∃ x, r.2 = f.put y.2 j i { l with listed := x })
      (emit (Rounds.own T (joint J m) F s) f j i l ns d y) := by
  unfold emit
  refine Stays.bind (P := fun _ => True) ?_ fun x _ => Stays.bind (P := fun _ => True) ?_ fun _ _ => ⟨by simp, x, rfl⟩
  · generalize Option.filter _ _ = o; cases o; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  · generalize Option.bind _ _ = o; cases o; exacts [trivial, stays_tags s sound ..]
theorem stays_reply (j i r x t) {names} (sound : Sound K C j.party names) : Stays (Calm K C) (fun y => Tied K C
    (if y.1.isSome ∧ b.named j i = none then { b with named := update b.named j (update (b.named j) i names) } else b) y.2)
      (moves n (Rounds.own T (joint J m) F s) C (.reply j i r x t names) f) := by
  have still : Tied K C (if (none : Option (Rounds.Message N)).isSome ∧ b.named j i = none then
      { b with named := update b.named j (update (b.named j) i names) } else b) f := by rwa [if_neg (by simp)]
  simp only [moves]
  rcases run : (f.world.runs j)[i]? with _ | a
  · exact still
  rcases wait : a.wait with _ | y
  · simp only [Option.bind_some, wait]; exact still
  rcases nonces : (f.lines j i).nonces with _ | ns
  · simp only [Option.bind_some, wait]; exact still
  simp only [Option.bind_some, wait, Option.map_some, Option.elim_some]
  refine .ite (fun _ => still) fun _ => Stays.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => still) fun _ =>
    Stays.bind (P := fun _ => True) ?_ fun o _ => ?_
  · cases y.1; exacts [trivial, stays_tested s (h.sound _ _) ..]
  · generalize Option.filter _ _ = o; cases o; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  rcases o with _ | o
  · exact still
  intro z hz
  obtain ⟨a', runs, dg, dead⟩ := settled hz
  have lt : i < (f.world.runs j).length := (List.getElem?_eq_some_iff.1 run).1
  have run' : (z.2.runs j)[i]? = some a' := by rw [runs, update_self, List.getElem?_set_self lt]
  have ne : a'.dg ≠ [] := dg ▸ nofun
  have sound' : Sound K C j.party (if a.dg = [] then names else (f.lines j i).names) := by split_ifs; exacts [sound, h.sound _ _]
  refine (stays_emit s (f := f) (l := ⟨(f.lines j i).first, some ns, if a.dg = [] then names else (f.lines j i).names,
    (f.lines j i).listed⟩) sound' i ns _ z).mono ?_
  rintro ⟨y', _⟩ ⟨some', x', rfl⟩
  dsimp only at some' ⊢
  by_cases first : a.dg = []
  · have new : b.named j i = none := by
      by_contra c
      obtain ⟨_, q, q'⟩ := h.heard j i (Option.isSome_iff_ne_none.2 c)
      rw [run] at q; cases q; exact q' first
    rw [if_pos first]
    split_ifs with q
    · exact h.put (runs_set runs) run' sound (.inl rfl) (fun _ => ne) fun _ _ => rfl
    · have none' := dead (by rw [← Option.not_isSome_iff_eq_none, ← some']; exact fun c => q ⟨c, new⟩)
      rw [← same_named (b := b) j i]
      exact h.put (runs_set runs) run' sound (.inr none') (fun _ => ne) fun _ c => by simp [none'.1, none'.2] at c
  · have old := h.alive j i a run first (.inl (by rw [wait]; rfl))
    rw [if_neg fun c => by simp [c.2] at old, if_neg first, ← same_named (b := b) j i]
    refine h.put (runs_set runs) run' (h.sound _ _) (.inl ((h.names j i).resolve_right ?_)) (fun _ => ne) fun _ _ => old
    rintro ⟨_, q, q', -⟩
    rw [run] at q; cases q; simp [wait] at q'
theorem stays_pass (j i t) : Stays (Calm K C) (fun y => Tied K C
    (if y.1 then { b with went := update b.went j.party ((b.named j i).getD default) } else b) y.2)
      (moves n (Rounds.own T (joint J m) F s) C (.pass j i t) f) := by
  simp only [moves]
  rcases run : (f.world.runs j)[i]? with _ | a
  · exact h
  rcases kept : a.kept with _ | k
  · simp only [Option.bind_some, kept]; exact h
  simp only [Option.bind_some, kept, Option.map_some, Option.elim_some]
  refine .ite (fun _ => h) fun _ => (stays_tested s (h.sound _ _) ..).bind fun _ _ => .ite (fun _ => h) fun _ => ⟨trivial, fun _ => ?_⟩
  have e := (h.names j i).resolve_right (by rintro ⟨_, q, -, q'⟩; rw [run] at q; cases q; simp [kept] at q')
  refine ⟨h.sound, fun p y l => ?_, h.names, h.heard, h.alive⟩
  rw [if_pos rfl]
  dsimp only at l ⊢
  by_cases q : p = j.party
  · subst q; rw [update_self] at l ⊢; cases l; exact ⟨e.symm, h.sound _ _⟩
  · rw [update_of_ne q] at l ⊢; exact h.went p y l
theorem stays_order (i x y z) : Stays (Calm K C) (fun r => Tied K C b r.2)
    (moves n (Rounds.own T (joint J m) F s) C (.late (.order i (.begin x y z fun j => if (b.went i j).isRight then 1 else 0))) f) := by
  simp only [moves]
  rcases went : f.went i with _ | l
  · exact h
  · obtain ⟨e, sound⟩ := h.went i l went
    exact ⟨fun hi => e ▸ sound.fits hi, fun _ => h⟩
theorem stays_start (j) : Stays (Calm K C) (fun r => Tied K C b r.2) (moves n (Rounds.own T (joint J m) F s) C (.start j) f) := by
  refine .ite (fun _ => h) fun _ z hz => ?_
  obtain ⟨a, runs, dg, -⟩ := settled hz
  have new : b.named j (f.world.runs j).length = none := by
    by_contra c
    obtain ⟨_, q, -⟩ := h.heard j _ (Option.isSome_iff_ne_none.2 c)
    simp at q
  show Tied K C b _
  rw [← same_named (b := b) j (f.world.runs j).length]
  refine h.put (a := a) (fun j' i' ne => (runs_set runs j' i' ne).trans ?_) (by simp [runs, Net.World.fresh]) (h.sound _ _)
    (.inl ((h.names ..).resolve_right (by simp [Dead]))) (by simp [new]) fun c => absurd dg c
  by_cases q : j' = j
  · subst q
    have : i' ≠ (f.world.runs j').length := fun c => ne (by rw [c])
    simp only [Net.World.fresh, update_self]
    rcases lt_or_gt_of_ne this with l | l
    · exact List.getElem?_append_left l
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none l.le]
  · simp only [Net.World.fresh, update_of_ne q]
theorem stays_begin (j i ns) : Stays (Calm K C) (fun r => Tied K C b r.2) (moves n (Rounds.own T (joint J m) F s) C (.begin j i ns) f) := by
  refine .ite (fun _ => h) fun q => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ?_⟩⟩⟩
  obtain ⟨a, run⟩ : ∃ a, (f.world.runs j)[i]? = some a := ⟨_, List.getElem?_eq_getElem (by simp only [not_or, not_le] at q; exact q.2.2.2)⟩
  show Tied K C b _
  rw [← same_named (b := b) j i]
  refine h.put (fun _ _ _ => rfl) run (h.sound _ _) ((h.names j i).imp_right ?_) (fun c => ?_) (h.alive j i a run)
  · rintro ⟨_, x, y⟩; rw [run] at x; cases x; exact y
  · obtain ⟨_, x, y⟩ := h.heard j i c; rw [run] at x; cases x; exact y
end Graupel.Adaptive.Keygen.RoundsKeyed
