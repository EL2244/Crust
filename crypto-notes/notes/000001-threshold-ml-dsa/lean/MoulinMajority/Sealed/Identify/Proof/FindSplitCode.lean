import MoulinMajority.Sealed.Identify.Proof.FindSplitWalk
import MoulinMajority.Proof.Findings.Union
/-! # Steps of the coordinator that give no empty finding -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Find (Good2)
variable {fair : Fair D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ}
def Solid (f : Finding G) : Prop := f.Nonempty ∧ Good2 f
theorem sorted_good (s S : Finset (Party G)) (w due) : Good2 (sorted s S w due) := fun e m => by
  obtain ⟨j, -, u⟩ := List.mem_filterMap.1 m
  split at u
  · split_ifs at u; cases u; exact card_le_two
  · cases u
theorem good_blamed (l : List (Party G)) : Good2 ({ blamed := l } : Finding G) := nofun
theorem solid_blamed {l : List (Party G)} (u : l ≠ []) : Solid ({ blamed := l } : Finding G) := ⟨.inl u, nofun⟩
theorem sorted_some {s S : Finset (Party G)} {w} (u : s ≠ ∅) : (sorted s S w fun _ _ => False).Nonempty := by
  obtain ⟨j, m⟩ := nonempty_iff_ne_empty.2 u
  have m' : j ∈ s.sort (· ≤ ·) := (mem_sort _).2 m
  by_cases a : w j matches .nothing
  · exact .inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨m', a⟩))))
  by_cases b : ∃ i ∈ S.erase j, w j = .complaint i
  · obtain ⟨i, mi, e⟩ := b
    exact .inr (.inl (List.ne_nil_of_mem (List.mem_filterMap.2 ⟨j, m', by rw [e]; exact if_pos mi⟩)))
  · exact .inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨m', by simp only [decide_eq_true_eq]; exact fun e => e.elim id fun e => e.elim a b⟩))
theorem elim_keeps {γ : Type} {P : α → Prop} {p : Coordinator D α} {f : γ → Coordinator D α} (o : Option γ) (a : Keeps fair p P) (b : ∀ x, Keeps fair (f x) P) :
    Keeps fair (o.elim p f) P := by cases o; exacts [a, b _]
theorem keeps_gather (s : Finset (Party G)) {v : Seen G V} (hv : v.salt = none) (opens : Bool) (x : Party G → Order G V) :
    Keeps fair (gather (D := D) s v opens x) fun w => ∀ j ∈ s \ G.corrupt, w j = .nothing ∨
      ∃ r, fair (.step j 0 (.inr (x j))) r ∧ w j = r.elim .nothing (·.1.1) := by
  refine (Keeps.hear hv).bind fun a _ => Keeps.bind (Keeps.each (P := fun j y => y = .nothing ∨ ∃ r, fair (.step j 0 (.inr (x j))) r ∧ y = r.elim .nothing (·.1.1))
    fun j => .ite (fun _ => .map ((Keeps.move _).mono fun r f => .inr ⟨r, f, rfl⟩)) fun _ => .pure (.inl rfl)) fun y u => ?_
  refine Keeps.bind (Keeps.hear hv) fun b _ => Keeps.bind (Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩)) fun _ _ => ?_
  refine Keeps.pure ?_
  intro j m
  dsimp only
  split_ifs with e e'
  · exact .inl rfl
  · exact absurd e' (mem_sdiff.1 m).2
  · exact u j
theorem keeps_give (s : Finset (Party G)) (opens : Bool) (x : Party G → Input G V) : Keeps fair (give (D := D) s opens c x) fun _ => True :=
  (keeps_gather s rfl opens _).any
theorem keeps_unwrapped (l v) (s S : Finset (Party G)) (last w) :
    Keeps fair (unwrapped (D := D) l v s S last c w) fun y => ∀ f, y = .inl f → Solid f := by
  unfold unwrapped; dsimp only
  refine .ite (fun e => .pure fun f u => by cases u; exact ⟨e, sorted_good _ _ _ _⟩) fun _ => ?_
  refine Keeps.bind (Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩)) fun _ _ => ?_
  refine Keeps.bind (Keeps.each (P := fun _ _ => True) fun i => .ite (fun _ => .map (Keeps.point _).any) fun _ => .pure trivial) fun m _ => ?_
  refine Keeps.bind (Keeps.each (P := fun _ _ => True) fun i => .ite (fun _ => .filterMapM (fun _ => .map (Keeps.point _).any) _) fun _ => .pure trivial) fun misses _ => ?_
  refine .ite (fun e => .pure fun f u => ?_) fun _ => .ite (fun _ => .pure nofun) fun e => (keeps_give _ _ _).bind fun w' _ => .pure fun f u => ?_
  · cases u
    refine ⟨?_, fun x m => ?_⟩
    · obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ e
      by_cases k : misses i = []
      · exact .inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mi, decide_eq_true k⟩))
      · obtain ⟨j, mj⟩ := List.exists_mem_of_ne_nil _ k
        exact .inr (.inl (List.ne_nil_of_mem (List.mem_flatMap.2 ⟨i, mi, List.mem_map.2 ⟨j, mj, rfl⟩⟩)))
    · obtain ⟨i, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      exact card_le_two
  · cases u; exact ⟨sorted_some e, sorted_good _ _ _ _⟩
theorem keeps_opened (s : Finset (Party G)) (last w) : Keeps fair (h.opened (D := D) dec t s last c w) fun y => ∀ f, y = .inl f → Solid f := by
  unfold Record.opened
  refine (keeps_unwrapped _ _ _ _ _ _).bind fun y u => ?_
  rcases y with f | m
  · exact .pure fun _ e => by cases e; exact u f rfl
  dsimp only
  refine .ite (fun e => .pure fun _ u => by cases u; exact solid_blamed e) fun _ => .map ((Keeps.each (P := fun _ _ => True) fun j => ?_).mono fun _ _ => nofun)
  refine Keeps.bind (Keeps.each (P := fun _ _ => True) fun k => elim_keeps _ (.pure trivial) fun _ => .map (Keeps.point _).any) fun _ _ => Keeps.pure (P := fun _ => True) trivial
theorem keeps_wrap (s : Finset (Party G)) (m v) : Keeps fair (h.wrap (D := D) s m v) fun y =>
    ∃ th, y.1 = { h with th := th, log.rounds := h.log.rounds ++ [(fun j => (m j).1.1, v)] } := by
  unfold Record.wrap
  refine Keeps.bind (Keeps.each (P := fun _ _ => True) fun _ => .ite (fun _ => (Keeps.point _).any) fun _ => .pure trivial) fun _ _ => ?_
  refine Keeps.bind (Keeps.point _) fun th _ => Keeps.pure ?_
  exact ⟨th, rfl⟩
theorem keeps_unbound (a m) : Keeps fair (h.unbound (D := D) t a m) fun _ => True := by
  unfold Record.unbound
  exact Keeps.bind (Keeps.each (P := fun _ _ => True) fun i => .ite (fun _ => (Keeps.each (P := fun _ _ => True) fun k => .ite
    (fun _ => elim_keeps _ (.pure trivial) fun _ => .map (Keeps.point _).any) fun _ => .pure trivial).any) fun _ => .pure trivial) fun _ _ => Keeps.pure (P := fun _ => True) trivial
theorem keeps_late (i : Party G) (phase : Option ℕ) (p : PostCommit G β) : ∀ h x opens due,
    Keeps fair (late (D := D) dec t i c phase p h x opens due) fun y => ∀ f, y = .inl f → Solid f := by
  have last (b : Option β) (h : Record G) (x : Party G → Input G V) : Keeps fair (do
      let y := sorted t.signers t.parties (← give (D := D) t.signers false c x) fun _ _ => True
      pure (if y.disputes ≠ [] then .inl { disputes := y.disputes } else .inr (b, h)) : Coordinator D (Finding G ⊕ Option β × Record G))
      fun y => ∀ f, y = .inl f → Solid f := (keeps_give _ _ _).bind fun w _ => .pure fun f u => by
    split_ifs at u with e
    cases u; exact ⟨.inr (.inl e), sorted_good t.signers t.parties w fun _ _ => True⟩
  induction p with
  | done b => exact fun h x _ _ => last (some b) h x
  | fail => exact fun h x _ _ => last none h x
  | ask z k ih => exact fun h x opens due => (Keeps.oracles _).bind fun y _ => ih y h x opens due
  | send s k ih =>
    intro h x opens due
    rw [late]
    refine Keeps.bind (keeps_give _ _ _) fun w _ => ?_
    extract_lets jp y₀
    have tail (y) (u : ∀ f, y = .inl f → Solid f) : Keeps fair (jp y) fun y => ∀ f, y = .inl f → Solid f := by
      rcases y with f | m
      · exact .pure fun _ e => by cases e; exact u f rfl
      dsimp only [jp]
      refine .ite (fun e => .pure fun _ u => by cases u; exact solid_blamed e) fun _ => ?_
      split
      swap; · exact .pure fun _ u => by cases u; exact ⟨.inr (.inr (.inr rfl)), nofun⟩
      refine .ite (fun _ => .pure nofun) fun _ => Keeps.bind (P := fun _ => True) ?_ fun y _ => ih _ _ _ _ _ _
      cases phase
      exacts [(keeps_wrap _ _ _).any, .pure trivial]
    refine .ite (fun _ => Keeps.bind (keeps_opened _ _ _) tail) fun _ => Keeps.bind (Keeps.pure ?_) tail
    intro f u
    split_ifs at u with e
    cases u; exact ⟨e, sorted_good _ _ _ _⟩
theorem keeps_phases (pub i) (n : ℕ) : ∀ p signed, Keeps fair (phases (D := D) dec t pub i c h n p signed) fun y => ∀ f ∈ y.1, Solid f := by
  induction n with
  | zero => exact fun _ _ => .pure nofun
  | succ n ih =>
    intro p signed
    rw [phases]
    refine (Keeps.hear rfl).bind fun a _ => ?_
    split
    swap; · exact .pure nofun
    refine (keeps_late _ _ _ _ _ _ _).bind fun y u => ?_
    rcases y with f | y
    · exact .pure fun _ e => by cases e; exact u f rfl
    · exact (Keeps.hear rfl).bind fun _ _ => ih _ _
end MoulinMajority.Sealed.Identify.Split
