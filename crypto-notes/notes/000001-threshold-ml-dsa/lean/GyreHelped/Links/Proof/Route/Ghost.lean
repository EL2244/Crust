import GyreHelped.Links.Proof.Route.Core
/-! # The record of game A while no digest or nonce has met another

`Ghost.Good` holds at the start, and each read of a cell and each signal keeps it while the record is not bad: the inputs
hashed are the cells of the hash that were read, each has one digest and no two share one, each meaning comes from the input of
its digest, and no two digests share a meaning but stray labels. A read then changes no meaning of a digest that was named or
made before. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {cap : Cap p}

namespace Ghost
variable {u : Ghost p L κ}
/-- The cells of the hash and of nonces, which the record follows. -/
def _root_.GyreHelped.Links.Own.Fresh : Own p L κ → Prop
  | .inl (.hash _) | .inr (.inr (.nonce ..)) => True
  | _ => False
theorem step_hash (y : Node p) (d : Digest) : u.step cap (.inl (.hash y)) d = if .inl (.hash y) ∈ u.seen then u else
    { u with core := u.core.note cap y d, seen := .inl (.hash y) :: u.seen, made := (y, d) :: u.made
             bad := u.bad ∨ (∃ e ∈ u.made, e.2 = d) ∨ ∃ w ∈ .inl (.hash y) :: u.seen, w.names = some d } := rfl
theorem step_nonce (a : (net p L).P) (n : ℕ) (v : Digest) : u.step cap (.inr (.inr (.nonce a n))) v =
    if .inr (.inr (.nonce a n)) ∈ u.seen then u else
    { u with seen := .inr (.inr (.nonce a n)) :: u.seen, drawn := (a, v) :: u.drawn
             bad := u.bad ∨ (a, v) ∈ u.drawn ∨ ∃ w ∈ u.seen, w.Nonced a v } := rfl
theorem step_other {x : Own p L κ} (h : ¬ x.Fresh) (v : x.Out) : u.step cap x v = { u with seen := x :: u.seen } := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (h trivial).elim
/-- The three kinds of cell. -/
theorem _root_.GyreHelped.Links.Own.kinds (x : Own p L κ) :
    (∃ y, x = .inl (.hash y)) ∨ (∃ a n, x = .inr (.inr (.nonce a n))) ∨ ¬ x.Fresh := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;>
    first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr id)
theorem mem_step {x w : Own p L κ} {v : x.Out} : w ∈ (u.step cap x v).seen ↔ w = x ∨ w ∈ u.seen := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | h
  · rw [step_hash]; split
    · next h => exact ⟨.inr, fun e => e.elim (· ▸ h) id⟩
    · exact List.mem_cons
  · rw [step_nonce]; split
    · next h => exact ⟨.inr, fun e => e.elim (· ▸ h) id⟩
    · exact List.mem_cons
  · rw [step_other h]; exact List.mem_cons
theorem bad_step {x : Own p L κ} {v : x.Out} (hb : u.bad) : (u.step cap x v).bad := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | h
  · rw [step_hash]; split; exacts [hb, .inl hb]
  · rw [step_nonce]; split; exacts [hb, .inl hb]
  · rw [step_other h]; exact hb
theorem le_step (x : Own p L κ) (v : x.Out) : u.core.Grows (u.step cap x v).core := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | h
  · rw [step_hash]; split; exacts [.refl _, Core.le_note ..]
  · rw [step_nonce]; split <;> exact .refl _
  · rw [step_other h]; exact .refl _
theorem made_step {x : Own p L κ} {v : x.Out} {e} (h : e ∈ u.made) : e ∈ (u.step cap x v).made := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · rw [step_hash]; split; exacts [h, List.mem_cons_of_mem _ h]
  · rw [step_nonce]; split <;> exact h
  · rw [step_other hx]; exact h
theorem drawn_step {x : Own p L κ} {v : x.Out} {e} (h : e ∈ u.drawn) : e ∈ (u.step cap x v).drawn := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · rw [step_hash]; split <;> exact h
  · rw [step_nonce]; split; exacts [h, List.mem_cons_of_mem _ h]
  · rw [step_other hx]; exact h
/-- A read changes only the meanings, and the inputs hashed, of the record's core. -/
theorem step_kids (x : Own p L κ) (v : x.Out) : (u.step cap x v).core.kids = u.core.kids ∧
    (u.step cap x v).core.starts = u.core.starts ∧ (u.step cap x v).core.nonces = u.core.nonces := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · rw [step_hash]; split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨Core.note_kids .., Core.note_starts .., Core.note_nonces ..⟩
  · rw [step_nonce]; split <;> exact ⟨rfl, rfl, rfl⟩
  · rw [step_other hx]; exact ⟨rfl, rfl, rfl⟩
/-- While the record is not bad, a read changes no meaning of a digest that a cell names or that was made. -/
theorem get_step {x : Own p L κ} {v : x.Out} (hb : ¬ (u.step cap x v).bad) {e : Digest}
    (he : (∃ w ∈ x :: u.seen, w.names = some e) ∨ ∃ y, (y, e) ∈ u.made) : (u.step cap x v).core.get e = u.core.get e := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · rw [step_hash] at hb ⊢; split
    · rfl
    · next h =>
      rw [if_neg h] at hb
      refine Core.get_note_ne fun ed => hb (.inr ?_)
      subst ed
      exact he.elim .inr fun ⟨y', h'⟩ => .inl ⟨_, h', rfl⟩
  · rw [step_nonce]; split <;> rfl
  · rw [step_other hx]

/-- What holds while no digest or nonce has met another. -/
structure Good (cap : Cap p) (u : Ghost p L κ) : Prop where
  hashed : ∀ y, y ∈ u.core.hashed ↔ .inl (.hash y) ∈ u.seen
  made : ∀ y, (∃ d, (y, d) ∈ u.made) ↔ y ∈ u.core.hashed
  one : ∀ y d d', (y, d) ∈ u.made → (y, d') ∈ u.made → d = d'
  apart : ∀ y y' d, (y, d) ∈ u.made → (y', d) ∈ u.made → y = y'
  source : ∀ d m, u.core.get d = some m → ∃ y, (y, d) ∈ u.made ∧ u.core.Means cap y m
  inj : u.core.Inj
  drawn : u.drawn.Nodup
theorem good_empty : Good cap (.empty : Ghost p L κ) :=
  ⟨fun _ => by simp [empty, Core.empty], fun _ => by simp [empty, Core.empty], fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), List.nodup_nil⟩
/-- The meaning of a digest comes from its input. -/
theorem Good.means (g : Good cap u) {y d m} (h : (y, d) ∈ u.made) (e : u.core.get d = some m) : u.core.Means cap y m := by
  obtain ⟨y', h', k⟩ := g.source d m e
  rwa [g.apart y y' d h h']
/-- A new digest gets the meaning of its input. -/
theorem Good.get_new (g : Good cap u) {y : Node p} {d : Digest} (h : .inl (.hash y) ∉ u.seen)
    (hb : ¬ (u.step cap (.inl (.hash y)) d).bad) : (u.step cap (.inl (.hash y)) d).core.get d = u.core.meaning cap y := by
  rw [step_hash, if_neg h] at hb ⊢
  have old : u.core.get d = none := by
    cases e : u.core.get d with
    | none => rfl
    | some m => obtain ⟨y', h', -⟩ := g.source d m e; exact (hb (.inr (.inl ⟨_, h', rfl⟩))).elim
  dsimp only
  rw [Core.get_note, if_neg (mt (g.hashed y).1 h), old, if_pos rfl, Option.none_or]
theorem Good.step (g : Good cap u) {x : Own p L κ} {v : x.Out} (hb : ¬ (u.step cap x v).bad) : Good cap (u.step cap x v) := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · by_cases h : .inl (.hash y) ∈ u.seen
    · rwa [step_hash, if_pos h]
    have new := g.get_new h hb
    have le := le_step (u := u) (cap := cap) (.inl (.hash y)) v
    have hy : y ∉ u.core.hashed := mt (g.hashed y).1 h
    have ny (d) : (y, d) ∉ u.made := fun e => hy ((g.made y).1 ⟨d, e⟩)
    rw [step_hash, if_neg h] at hb new le ⊢
    have nv (y') : (y', v) ∉ u.made := fun e => hb (.inr (.inl ⟨_, e, rfl⟩))
    dsimp only at new le
    have cases (d m) (e : (u.core.note cap y v).get d = some m) :
        d = v ∧ u.core.meaning cap y = some m ∨ d ≠ v ∧ u.core.get d = some m := by
      by_cases hd : d = v
      · exact .inl ⟨hd, new ▸ hd ▸ e⟩
      · exact .inr ⟨hd, Core.get_note_ne hd ▸ e⟩
    refine ⟨fun w => ?_, fun w => ?_, fun w d d' h1 h2 => ?_, fun w w' d h1 h2 => ?_, fun d m e => ?_, fun d d' m hm e e' => ?_, g.drawn⟩
    · dsimp only
      rw [Core.mem_note, List.mem_cons, g.hashed]
      exact or_congr_left ⟨fun e => e ▸ rfl, fun e => by cases e; rfl⟩
    · dsimp only
      rw [Core.mem_note, ← g.made]
      constructor
      · rintro ⟨d, e⟩
        rcases List.mem_cons.1 e with e | e
        exacts [.inl (congrArg Prod.fst e), .inr ⟨d, e⟩]
      · rintro (rfl | ⟨d, e⟩)
        exacts [⟨v, List.mem_cons_self⟩, ⟨d, List.mem_cons_of_mem _ e⟩]
    · rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (ny _ h2).elim
      · cases h2; exact (ny _ h1).elim
      · exact g.one _ _ _ h1 h2
    · rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (nv _ h2).elim
      · cases h2; exact (nv _ h1).elim
      · exact g.apart _ _ _ h1 h2
    · rcases cases d m e with ⟨hd, f⟩ | ⟨-, f⟩
      · exact ⟨y, hd ▸ List.mem_cons_self, (Core.means_of f).mono le⟩
      · obtain ⟨y', h1, h2⟩ := g.source d m f
        exact ⟨y', List.mem_cons_of_mem _ h1, h2.mono le⟩
    · have clash (d') (e : u.core.meaning cap y = some m) (e' : u.core.get d' = some m) : False := by
        obtain ⟨y', h1, h2⟩ := g.source d' m e'
        exact ny d' ((Core.means_of e).unique g.inj hm h2 ▸ h1)
      rcases cases d m e with ⟨hd, f⟩ | ⟨-, f⟩ <;> rcases cases d' m e' with ⟨hd', f'⟩ | ⟨-, f'⟩
      · exact hd.trans hd'.symm
      · exact (clash _ f f').elim
      · exact (clash _ f' f).elim
      · exact g.inj _ _ _ hm f f'
  · by_cases h : .inr (.inr (.nonce a n)) ∈ u.seen
    · rwa [step_nonce, if_pos h]
    rw [step_nonce, if_neg h] at hb ⊢
    exact ⟨fun y => (g.hashed y).trans (by simp), g.made, g.one, g.apart, g.source, g.inj,
      List.nodup_cons.2 ⟨fun e => hb (.inr (.inl e)), g.drawn⟩⟩
  · rw [step_other hx]
    refine ⟨fun y => (g.hashed y).trans ⟨List.mem_cons_of_mem _, fun e => ?_⟩, g.made, g.one, g.apart, g.source, g.inj, g.drawn⟩
    exact (List.mem_cons.1 e).resolve_left fun e => hx (e ▸ trivial)
theorem Good.after (g : Good cap u) (x : Signal p L) : Good cap { u with core := u.core.after x } :=
  ⟨fun y => by dsimp only; rw [Core.after_hashed]; exact g.hashed y, fun y => by dsimp only; rw [Core.after_hashed]; exact g.made y,
    g.one, g.apart, fun d m e => by
      dsimp only at e; rw [Core.get_after] at e
      obtain ⟨y, h1, h2⟩ := g.source d m e
      exact ⟨y, h1, h2.mono (Core.le_after x)⟩,
    fun d d' m hm e e' => by dsimp only at e e'; rw [Core.get_after] at e e'; exact g.inj d d' m hm e e', g.drawn⟩
/-- A read of the hash gives the record that the simulator keeps. -/
theorem Good.core_hash (g : Good cap u) (y : Node p) (d : Digest) :
    (u.step cap (.inl (.hash y)) d).core = u.core.note cap y d := by
  rw [step_hash]; split
  · next h => rw [Core.note, if_pos ((g.hashed y).2 h)]
  · rfl
theorem core_other {x : Own p L κ} (h : ∀ y, x ≠ .inl (.hash y)) (v : x.Out) : (u.step cap x v).core = u.core := by
  rcases x.kinds with ⟨y, rfl⟩ | ⟨a, n, rfl⟩ | hx
  · exact (h y rfl).elim
  · rw [step_nonce]; split <;> rfl
  · rw [step_other hx]
end Ghost
end GyreHelped.Links
