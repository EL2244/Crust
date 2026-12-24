import MoulinHelped.Adaptive.Proof.WrapOnDrive
/-! # The entry after the commit point, as a release or as a shadow -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {a a' b γ : OnlineRun G} {s : State G} {c : ℕ} {L : List (Task G)} {h : Held G} {w' : World G} {t : τ}
  {links : Pads G} {opened : List (Party G × Task G × ℕ)} {e e' : Entry G} {i : ℕ} {r : Broadcast G}

theorem enter_kit [Bad] (e : Entry G) (s : State G) :
    State.enter (K.hooks g C) e s = State.settle (K.hooks g C) s.runs.length e.flow (s.add (e.run s 0)) := by
  rw [enter_eq]
  have : e.draw (K.hooks g C) = pure 0 := by unfold Entry.draw; split <;> rfl
  rw [this, pure_bind]
theorem run_trim (e : Entry G) (v : OutputShares) (s : State G) (u : Vals) :
    Entry.run { e.trim with out := e.trim.out + v } s u = Entry.run { e with out := e.out + v } s u := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => rfl
  | batch S key K => rfl
  | reshare S key ρ =>
    simp only [Entry.run, Entry.trim]
    congr 3
    funext x
    by_cases hj : j ∈ S
    · cases x <;> simp [fill, hj]
      congr 1; abel
    · cases x <;> simp [fill, hj]
theorem Cut.share {s' : State G} (cut : Cut C s s') {j : Party G} (hj : j ∉ C) (t : Task G) : s'.share t j = s.share t j := by
  have (key : KeyInfo) : (s'.stored.find? fun y => y.1 = j ∧ y.2.1 = key) = s.stored.find? fun y => y.1 = j ∧ y.2.1 = key := by
    rw [cut.stored, List.find?_filter]
    congr 1; funext y
    by_cases h : y.1 = j <;> simp [h, hj]
  cases t <;> simp only [State.share, this]
theorem share_veilS {j : Party G} (hj : j ∈ C) (t : Task G) : (veilS C s).share t j = s.share t j := by
  have (key : KeyInfo) : (((veilS C s).stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)) =
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) := by
    simp only [veilS, List.find?_map, Option.map_map]
    refine Option.map_congr fun y hy => ?_
    have := List.find?_some hy
    simp only [Function.comp, decide_eq_true_eq] at this
    simp [this.1, hj]
  cases t <;> simp only [State.share, this]
theorem veil_length : (veilS C s).runs.length = s.runs.length := List.length_map _
theorem veil_add (e : veilO C a' = veilO C a) : veilS C ((veilS C s).add a') = veilS C (s.add a) := by
  have := veilS_idem (C := C) (s := s)
  simp only [veilS, State.add, List.map_append, List.map_cons, List.map_nil, e, State.mk.injEq] at this ⊢
  simp only [this, and_self]
theorem Homes.add (homes : Homes L s) (home : Home L a.own.1 a.transcript.task a.party) : Homes L (s.add a) := fun b hb => by
  rcases List.mem_append.1 hb with hb | hb
  exacts [homes b hb, List.mem_singleton.1 hb ▸ home]
theorem get_add (s : State G) (a : OnlineRun G) : (s.add a).runs[s.runs.length]? = some a := List.getElem?_concat_length ..
theorem num_add : num C (s.add a) s.runs.length = (s.runs.filter (·.party ∉ C)).length ∧
    gnum C (s.add a) s.runs.length = (s.runs.filter (·.party ∈ C)).length := by
  simp only [num, gnum, State.add, List.take_left', List.countP_eq_length_filter, and_self]

theorem enter_out (S : Set K g C) (far : Far K C s links opened h) (homes : Homes L s) (home : Home L e.runNo e.transcript.task e.party) (inv : K.Inv t)
    (same : e' = { e with out := e'.out }) (he : e.party ∉ C) (hi : i ∉ h.used) {e₀ : Entry G} (buf : h.buf[i]? = some e₀.trim) (head : e₀.rehead r = e) :
    Pair (Lands K C L links opened w' h (i :: h.used)) ((K.live g C F).enter e (s, t))
      (lawWith (K.static g C) (enterB g C (veilS C s) e' i r) (w', h, t)) := by
  have hp : e'.party ∉ C := by rw [same]; exact he
  have fl : e'.flow = e.flow := by rw [same]; rfl
  simp only [enterB, if_neg hp, pure_bind, law_drive, Kit.live, fl, veil_length]
  rw [if_neg hp, static_next, @reply_release _ _ _ (Bad.of C) _ _ _ _ _ _ hi buf]
  simp only [onK_bind, onK_map, Kit.plus, enter_kit, rehead_trim, head, PMF.bind_map, driven, PMF.map_bind]
  refine Pair.draw _ fun v _ => ?_
  let a := Entry.run { e with out := e.out + v } s 0
  have ea : Entry.run { e.trim with out := e.trim.out + v } h.s 0 = a := by
    rw [run_trim]; simp only [a, Entry.run, far.cut.share he]
  have far' : Far K C (s.add a) links opened { h with s := h.s.add a, used := i :: h.used } :=
    ⟨by simp [State.add, far.runs, a, Entry.run, he], far.tags, far.stored, far.sessions, far.spent,
      by simpa [State.add, a, Entry.run, he] using far.ghosts, far.fast.add⟩
  have := drive_out (p := e.flow) (w' := w') S far' (homes.add home) inv (get_add s a) he
    (veil_add (a' := Entry.run { e' with out := e'.out + 0 } (veilS C s) 0) (by rw [same]; simp only [veilO, a, Entry.run, if_neg he]; exact if_neg he))
    (veil_length (C := C) (s := s) ▸ get_add ..) far.fast.free_end
  rw [num_add.1, ← far.runs] at this
  simp only [Function.comp_def, ea, driven, PMF.map_comp] at this ⊢
  exact this
theorem enter_in (S : Set K g C) (far : Far K C s links opened h) (homes : Homes L s) (home : Home L e.runNo e.transcript.task e.party) (inv : K.Inv t)
    (he : e.party ∈ C) (mem : e.party ∈ e.transcript.task.parties ∪ e.transcript.task.receivers) {e₀ : Entry G} (buf : h.buf[i]? = some e₀)
    (head : { e₀.rehead r with party := e.party, out := 0 } = { e with out := 0 }) :
    Pair (Lands K C L links opened w' h h.used) ((K.live g C F).enter e (s, t)) (lawWith (K.static g C) (enterB g C (veilS C s) e i r) (w', h, t)) := by
  have et : e₀.transcript.task = e.transcript.task := congrArg (·.transcript.task) head
  obtain ⟨_, _, _, m⟩ := id home
  simp only [enterB, if_pos he, Kit.live, onK_bind, Kit.plus, enter_kit, S.fine.add_in _ _ _ _ inv he m, PMF.bind_map, PMF.map_bind]
  refine Pair.draw (wideLaw g e.transcript.task) fun v _ => ?_
  let a := Entry.run { e with out := e.out + v } s 0
  have ea : Entry.run { e with out := e.out + v } (veilS C s) 0 = a := by simp only [a, Entry.run, share_veilS he]
  show Pair _ _ (lawWith _ (drive g C _ _ _ _ _) _)
  simp only [law_drive, veil_length, ea]
  rw [if_pos he, static_next, @reply_shadow _ _ _ (Bad.of C) _ _ _ _ _ _ _ buf (by rw [et, corrupt_of]; exact mem_inter.2 ⟨mem, he⟩), head]
  have cut : Cut C (s.add a) h.s := ⟨by simp [State.add, far.runs, a, Entry.run, he], far.tags, far.stored, far.sessions⟩
  have := drive_in (p := e.flow) (w' := w') (k := 0) (xs := h.s.add (Entry.run { e with out := 0 } h.s 0)) (put := (h.ghosts ++ ·)) S cut far.spent
    (homes.add home) inv (get_add s a) he (veil_add (a' := a) rfl) (veil_length (C := C) (s := s) ▸ get_add ..) far.fast.add far.fast.free_end rfl rfl
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ fun f a₂ γ₂ _ gh => by
      have : (s.add a).runs.filter (·.party ∈ C) = s.runs.filter (·.party ∈ C) ++ [a] := by simp [State.add, a, Entry.run, he]
      rw [this, num_add.2, List.set_append_right _ _ le_rfl, Nat.sub_self]
      exact List.rel_append far.ghosts (.cons gh .nil)
  erw [@enter_kit _ _ K g C (Bad.of C) { e with out := 0 } h.s]
  exact this
end MoulinHelped.Adaptive.Wrap
