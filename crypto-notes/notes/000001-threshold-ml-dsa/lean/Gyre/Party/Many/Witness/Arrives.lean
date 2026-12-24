import Gyre.Party.Many.Witness.Reach
/-! # The states that a list of moves reaches at any machine, and the move that brought each share -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Common.Threshold
open Gyre.Engine (Setup)
variable {p : Setup} (κ : Fixed) {K : ℕ} (ids : Fin p.N → Seed) (g : Table) (M : Machine) (links : Fin K → Seed) (wide : Bool)

/-- The moves can lead to the state, on the given draws. -/
inductive Arrives : List (Move p) → State p M.σ M.Held → Prop
  | start : Arrives [] ⟨[], [], [], [], [], []⟩
  | move {l s} (x : Move p) (y : x.Reply × State p M.σ M.Held) : Arrives l s → y ∈ (Env.closed.law (answer κ K ids g M links wide x s)).support →
      Arrives (l ++ [x]) y.2
/-- The machine's call for a newcomer returned the share, on the inputs of a move in the list. -/
def Received (l : List (Move p)) (e : Entry p M.Held) : Prop := ∃ (v : Seed) (c : Committee) (old : Sharing) (n : Unread) (held : _) (u σ : Bytes),
  .receive e.party c old e.record u n ∈ l ∧
  M.receive (identity κ ids e.party (List.ofFn v)) ((Job.reshare old.name e.record n).task c wide (some old)) (place κ ids e.party e.record)
    (List.ofFn (Circuit.nth links e.slot)) held u = .ok (e.held, σ)
variable {κ ids g M links wide} {l : List (Move p)} {s : State p M.σ M.Held}
theorem disk_grows (x : Move p) (s : State p M.σ M.Held) : Leaves (fun r => ∀ e ∈ r.2.disk, e ∈ s.disk ∨ e.root = (M.sharing e.held).name ∨
    Received κ ids M links wide [x] e) (answer κ K ids g M links wide x s) := by
  have hs : ∀ e ∈ s.disk, e ∈ s.disk ∨ e.root = (M.sharing e.held).name ∨ Received κ ids M links wide [x] e := fun _ => .inl
  cases x with
  | hash x => exact hs
  | link j c old =>
    simp only [answer]; split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
    · exact hs
  | join j c job =>
    simp only [answer]
    cases s.slot j (c.purpose (oracles κ g)) with
    | none => exact hs
    | some a =>
      simp only [Option.elim_some]; split
      · refine Leaves.map _ (Leaves.of_forall (fun v => ?_) _)
        generalize M.join _ _ _ _ _ _ = o
        cases o <;> exact hs
      · exact hs
  | deliver n b =>
    simp only [answer]; split
    · exact hs
    cases s.procs[n]? with
    | none => exact hs
    | some x => exact fun e he => (List.mem_append.1 he).elim (hs e) fun he => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; exact .inr (.inl rfl)
  | approve n ctx m =>
    simp only [answer]; split
    · exact hs
    rcases s.procs[n]? with _ | ⟨j, a, c, _ | ⟨nm, B, w⟩ | _, x⟩
    any_goals exact hs
    simp only [Option.elim_some]
    cases s.stored M.sharing j nm <;> exact hs
  | endorse j r k m =>
    simp only [answer]; split
    · exact hs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hs) _)
  | receive j c old next b n =>
    simp only [answer]
    cases s.slot j (next.purpose (oracles κ g)) with
    | none => exact hs
    | some a =>
      simp only [Option.elim_some]; split
      swap; · exact hs
      refine Leaves.map _ (Leaves.of_forall (fun v => ?_) _)
      split
      · next y e =>
        exact fun z hz => (List.mem_append.1 hz).elim (hs z) fun hz =>
          List.mem_singleton.1 hz ▸ .inr (.inr ⟨v, c, old, n, _, b, y.2, List.mem_cons_self, e⟩)
      · exact hs
  | erase j name =>
    simp only [answer]
    cases s.stored M.sharing j name <;> exact hs
/-- A member made the share, which is then the first of its key, or a newcomer took it in a move of the list. -/
theorem Arrives.came (h : Arrives κ ids g M links wide l s) : ∀ e ∈ s.disk, e.root = (M.sharing e.held).name ∨ Received κ ids M links wide l e := by
  have mono {l l' e} (sub : l ⊆ l') : Received κ ids M links wide l e → Received κ ids M links wide l' e :=
    fun ⟨v, c, o, n, held, u, σ, a, b⟩ => ⟨v, c, o, n, held, u, σ, sub a, b⟩
  induction h with
  | start => nofun
  | move x y _ hy ih =>
    exact fun e he => (Party.Witness.leaves_closed (disk_grows x _) hy e he).elim (fun z => (ih e z).imp_right (mono (List.subset_append_left ..)))
      (·.imp_right (mono (List.subset_append_right ..)))
theorem Arrives.led (h : Arrives κ ids g M links wide l s) {α : Type} : ∀ (k : Prog (Move p) Move.Reply α) r,
    r ∈ (lawWith (fun x u => Env.closed.law (answer κ K ids g M links wide x u)) k s).support →
    r ∈ (lawWith (fun x u => Env.closed.law (answer κ K ids g M links wide x u)) (plays l k) ⟨[], [], [], [], [], []⟩).support := by
  induction h with
  | start => exact fun _ _ h => h
  | move x y _ hy ih =>
    intro k r h
    rw [plays, List.foldr_append]
    exact ih (.ask x fun _ => k) r ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, h⟩)
/-- A test after the moves passes with a positive chance if it can pass in the reached state. -/
theorem Arrives.pos {M : Table → Machine} {s} (h : Arrives κ ids g (M g) links wide l s) {α : Type} (out : α)
    {k : (g : Table) → (Fin p.N → Seed) → (Fin K → Seed) → α × State p (M g).σ (M g).Held → Prog Empty (fun _ => Unit) Prop} {P : Prop}
    (hk : P ∈ (Env.closed.law (k g ids links (out, s))).support) (hP : P) : 0 < Env.closed.Pr (do
      let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin K → Seed))
      let r ← (plays l (.ret out)).serve (answer κ K ids g (M g) links wide) ⟨[], [], [], [], [], []⟩
      k g ids links r) := by
  refine pr_pos ?_ hP
  simp only [Env.law_sample_seq, Seeds.closed_bind, PMF.mem_support_bind_iff]
  exact ⟨g, PMF.mem_support_uniformOfFintype _, ids, PMF.mem_support_uniformOfFintype _, links, PMF.mem_support_uniformOfFintype _,
    (out, s), (Seeds.closed_serve ..).symm ▸ h.led _ _ ((PMF.mem_support_pure_iff ..).2 rfl), hk⟩
end Gyre.Party.Many.Witness
