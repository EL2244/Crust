import Rime.BoundSessions.Proof.Identity.OnceView
import Rime.Proof.Identity.OnceInv
open Common.Hop
namespace Rime.BoundSessions.Identity
export Rime.Identity (asks_map asks_mono hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Identity.Once
export Rime.Identity.Once (leaves_and viewOf)
end Rime.BoundSessions.Identity.Once
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (leaves_mono leaves_via slot)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (leaves_via serve_then)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Identity.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
variable {G : Setting} {T : Signer G} {α β : Type}
abbrev Runs (G : Setting) := List (Party G × Option (Run G))
def Inv (I : Runs G) (s : Logs T) : Prop :=
  (∀ c ∈ s.1, ∃ y, I[c.1]? = some y ∧ ∀ a ∈ y.2, 2 ≤ a.round ∧ Viewed 1 c.2 s.2) ∧ (Apart mark s.2 → s.1.Nodup)
theorem Inv.mono {I : Runs G} {s s' : Logs T} (h : Inv I s) (e : s'.1 = s.1) (u : s.2 ⊆ s'.2) : Inv I s' :=
  ⟨fun c hc => let ⟨y, a, b⟩ := h.1 c (e ▸ hc); ⟨y, a, fun x hx => ⟨(b x hx).1, (b x hx).2.mono u⟩⟩,
    fun k => e ▸ h.2 fun a ha b hb => k a (u ha) b (u hb)⟩
theorem Inv.append {I : Runs G} {s : Logs T} (h : Inv I s) (J : Runs G) : Inv (I ++ J) s :=
  ⟨fun c hc => let ⟨y, a, b⟩ := h.1 c hc
    ⟨y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, b⟩, h.2⟩
section
variable {I : Runs G} {s : Logs T} {m : ℕ} {i : Party G} {a : Run G} {o : Option (Run G)}
theorem Inv.set (h : Inv I s) (e : I[m]? = some (i, some a)) (n : After a o) : Inv (I.set m (i, o)) s := by
  refine ⟨fun c hc => ?_, h.2⟩
  obtain ⟨y, u, v⟩ := h.1 c hc
  by_cases k : m = c.1
  · subst k
    obtain rfl : (i, some a) = y := Option.some.inj (e.symm.trans u)
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, fun b hb =>
      ⟨by have := (v a rfl).1; have := (n b hb).1; omega, (v a rfl).2⟩⟩
  · exact ⟨y, (List.getElem?_set_ne k).trans u, v⟩
theorem Inv.sign (h : Inv I s) (e : I[m]? = some (i, some a)) (n : After a o) (r : a.round = 1 ∨ a.round = 4) {U : Dig}
    (w : Viewed a.round U s.2) : Inv (I.set m (i, o)) ((m, U) :: s.1, s.2) := by
  have top (b : Run G) : b.round ≤ 4 := by cases b <;> simp [Run.round]
  refine ⟨fun c hc => ?_, fun k => List.nodup_cons.2 ⟨fun hc => ?_, h.2 k⟩⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, fun b hb => ?_⟩
      have := (n b hb).1; have := top b
      obtain r : a.round = 1 := by omega
      exact ⟨by omega, r ▸ w⟩
    · exact (h.set e n).1 c hc
  · obtain ⟨y, u, v⟩ := h.1 _ hc
    obtain rfl : (i, some a) = y := Option.some.inj (e.symm.trans u)
    obtain ⟨two, V, es, x⟩ := v a rfl
    obtain ⟨V', es', x'⟩ := w
    have := k _ x _ x' rfl
    simp only [Sum.inl.injEq, Ora.h.injEq, Point.view.injEq] at this
    omega
end
abbrev Kept (r : (α × St T) × Logs T) : Prop := Inv r.1.2.1.1.runs r.2
theorem settle_keeps {t : St T} {m i a r j} {s : Logs T}
    (h : Inv (t.1.1.runs.set m (i, (job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2).1.1.bind (·.2))) s) :
    Leaves Kept ((settle t m i a r j).serve (both m) s) := by
  refine Keygen.leaves_mono (keeps (P := fun y => y.2.1.1.runs = t.1.1.runs.set m
    (i, (job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2).1.1.bind (·.2))) (asks_map _ ?_) (leaves_map _ fun _ => rfl) s)
    fun y k => ?_
  · cases (job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2).1.1
    exacts [off_near i (near_spill ..), trivial]
  · unfold Kept; rw [k.1]; exact h.mono k.2.1 k.2.2
theorem stepped_keeps {t : St T} {p m i a r} {s : Logs T} (e : t.1.1.runs[m]? = some (i, some a)) (h : Inv t.1.1.runs s) :
    Leaves Kept ((stepped p m i a r t).serve (both m) s) := by
  rw [stepped, serve_then]
  have w : Leaves (fun y => a.round = 1 ∨ a.round = 4 → ∀ x ∈ y.1, Viewed a.round (viewOf x) y.2.2)
      (((todo p i a r).run.via (priv i)).serve (both m) s) := by
    by_cases k : a.round = 1 ∨ a.round = 4
    · exact Keygen.leaves_mono (saw_todo p a r k s) fun _ u _ => u
    · exact Keygen.leaves_mono (leaves_true _) fun _ _ u => (k u).elim
  refine leaves_bind (leaves_and (keeps (off_near i (near_todo p i a r)) (Keygen.leaves_via _ (shape_todo p i a r)) s) w) ?_
  rintro ⟨y, s'⟩ ⟨⟨sh, l, g⟩, w⟩
  have h := h.mono l g
  rw [serve_then]
  rcases y with _ | ⟨b | ⟨c, d, U, k⟩, gid⟩
  · exact settle_keeps (h.set e nofun)
  · exact settle_keeps (h.set e (sh _ rfl))
  · obtain ⟨r14, -, n⟩ := sh _ rfl
    refine fun rnd => settle_keeps (j := some (.sign c d rnd k, gid)) (h.sign e ?_ r14 (w r14 _ rfl))
    simp only [Option.map_some, job]
    split_ifs
    · dsimp only
      cases Option.filter _ _
      exacts [nofun, n _]
    · exact nofun
theorem step_inv {c : Call T} (o : ¬ c.isOra) (u : ∀ j x, c = .away j x → ∀ z r, x ≠ .run z r) (t : St T) {s : Logs T}
    (h : Inv t.1.1.runs s) : Leaves Kept ((step c t).serve (both (slot t.1.1 c)) s) := by
  have aside (k : Aside c) : Leaves Kept ((step c t).serve (both (slot t.1.1 c)) s) :=
    Keygen.leaves_mono (keeps (asks_mono (step_quiet k t) off_quiet) (step_keeps k t) s) fun y e => by
      unfold Kept; rw [e.1]; exact h.mono e.2.1 e.2.2
  cases c with
  | ora z => exact (o rfl).elim
  | name | recover | request => exact aside trivial
  | away j x => exact aside (by cases x <;> first | trivial | exact (u j _ rfl _ _ rfl).elim)
  | start j =>
    rw [step_start]
    cases t.1.1.description with
    | none => exact h
    | some p =>
      rw [Option.elim_some]; split_ifs
      · refine Keygen.leaves_mono (keeps (P := fun y => ∃ J, y.2.1.1.runs = t.1.1.runs ++ J) (p := started p j t)
          ⟨trivial, fun _ _ => ⟨trivial, fun _ => asks_map _ (off_near j (near_opened ..))⟩⟩
          (fun _ _ _ => leaves_map _ fun _ => ⟨_, rfl⟩) s) fun y ⟨⟨J, e⟩, e'⟩ => ?_
        unfold Kept; rw [e]; exact (h.mono e'.1 e'.2).append J
      · exact h
  | step m r =>
    rw [step_step]; split_ifs
    · exact h
    rw [serve_then]
    refine leaves_bind (keeps (asks_mono (quiet_brought ..) off_quiet) (leaves_true _) s) fun y e => ?_
    have h := h.mono e.2.1 e.2.2
    split
    · exact h
    split
    · exact stepped_keeps ‹_› h
    · exact h
end Rime.BoundSessions.Identity.Once
