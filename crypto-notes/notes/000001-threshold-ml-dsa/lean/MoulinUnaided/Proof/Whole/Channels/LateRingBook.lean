import MoulinUnaided.Proof.Whole.Channels.LateNetBase
import MoulinUnaided.Proof.Whole.Channels.LateNetWent
import MoulinUnaided.Proof.Whole.Channels.LateRingKeys
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Ring
open Classical Finset Function MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.Ring
open _root_.Common (Tab)
open _root_.Common (Game)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {view : Λ.σ → View G It} {Tie : List (Moulin.Engine.Task G) → Λ.σ → Prop}
  {b : Book G It} {v v' : View G It} {s : Λ.σ}

noncomputable def tasks (b : Book G It) : List (Moulin.Engine.Task G) := b.gates.map (·.d.1)
variable (Pad Share Long) in
noncomputable def see (b : Book G It) : Look G (chained G It Pad Share Long) := ⟨fun c => b.runs[c]?.map fun y => (y.seat, y.task), b.rid, tasks b⟩
def Sent (b : Book G It) : Prop := ∀ y ∈ b.sent, ∀ e, y.name = .inl e → ∃ c, b.rid c = some y.hold.rid ∧ ∃ w ∈ b.runs[c]?, w.seat = y.seat
variable (B view Tie) in
structure Ties : Prop where
  act : ∀ y z ts, (∀ c rid, y ≠ .gate c rid) → Tie ts z.1 → ∀ r ∈ (run Λ (B.act y) z).support, Tie ts r.2.1
  gate : ∀ c rid z ts, Tie ts z.1 → ∀ y ∈ (view z.1).runs[c]?, ∀ r ∈ (run Λ (B.act (.gate c rid)) z).support,
    Tie (if r.1.isSome then ts ++ [y.2.1.1] else ts) r.2.1
  regate : ∀ ts s P π, Tie ts s → Tie ts (B.regate P π s).2
  repad : ∀ ts s g L j π, Tie ts s → Tie ts (B.repad g L j π s).2
variable (I A nb B view Tie) in
def eye : Eye (net (I := I) A B) (Book G It × Λ.σ) where
  Good z := ¬ z.1.Lost A B ∧ z.1.Sound A nb B ∧ Sent z.1 ∧ Tie (tasks z.1) z.2
  lost z := z.1.Lost A B
  see z := see Pad Share Long z.1
  aim z x := z.1.aim A B (view z.2) x
  head d := d.1

theorem quiet {T : Kinds} (m : Look G T) (a) : Went m a .nothing m := .still nofun nofun fun _ _ _ _ _ => nofun
theorem waved {T : Kinds} (m : Look G T) (a n d) : Went m a (.wave n d) m := .still nofun nofun fun _ _ _ _ _ => nofun
theorem aimed_at (hG : G.Ok) (hs : b.Sound A nb B) (hl : ¬ b.Lost A B) {x a} (ha : b.aim A B (view s) x = some a) :
    Aimed (T := chained G It Pad Share Long) (·.1) (see Pad Share Long b) a := by
  have h := aimed (I := I) (Good := fun _ => True) (Has := fun _ _ _ => True) (T := fun _ => none) hG hs hl ha
  refine ⟨h.born, fun d y e r hr => ?_⟩
  have : b.root d = some (a.task, r) := (h.test _ d y e r hr).1
  unfold Book.root at this
  split_ifs at this
  exact (Prod.mk.inj (Option.some.inj this)).2.symm
theorem heard (hG : G.Ok) (hs : b.Sound A nb B) (hl : ¬ b.Lost A B) (ht : Sent b) {y e} (hy : y ∈ b.sent) (hn : y.name = .inl e) {c j t}
    (hc : (see Pad Share Long b).Is c j t y.hold.rid) : ∃ c', (see Pad Share Long b).Is c' y.seat t y.hold.rid := by
  obtain ⟨c', h1, w, h2, h3⟩ := ht y hy e hn
  obtain ⟨w', h4, ⟨⟩⟩ := Option.map_eq_some_iff.1 hc.1
  exact ⟨c', by rw [← h3, ← (rid_eq hG hs (names_of hl) h1 hc.2 h2 h4).1]; exact congrArg (Option.map _) h2, h1⟩
variable {o N x n off y}
theorem sent_step (ht : Sent b) (h : Noting A B b v v' o N x n) : Sent n.2 := by
  have le := h.le
  have old {z} (hz : z ∈ b.sent) (e) (he : z.name = .inl e) : ∃ c, n.2.rid c = some z.hold.rid ∧ ∃ w ∈ n.2.runs[c]?, w.seat = z.seat :=
    let ⟨c, h1, w, h2, h3⟩ := ht z hz e he; ⟨c, le.rid _ _ h1, w, prefix_get le.runs h2, h3⟩
  have pad (w) (e : n = b.pad A B w) : Sent n.2 := fun z hz => old (by
    rcases pad_cases (A := A) (B := B) (b := b) w with e' | ⟨_, _, _, _, _, e'⟩ <;> rw [e, e'] at hz <;> exact hz)
  cases h with
  | first c r ns held y d e d' x _ h1 =>
    exact List.forall_mem_cons.2 ⟨fun _ _ => ⟨c, update_self .., y, (of_sees h1).1, rfl⟩, fun _ => old⟩
  | next c r ns held y d e d' e' ρ n x _ h1 _ _ h2 =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] at old ⊢
    exacts [fun _ => old, List.forall_mem_cons.2 ⟨fun _ _ => ⟨c, h2, y, (of_sees h1).1, rfl⟩, fun _ => old⟩]
  | opened | turned => exact pad _ rfl
  | told => exact List.forall_mem_cons.2 ⟨nofun, fun _ => old⟩
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact List.forall_mem_cons.2 ⟨nofun, fun _ => old⟩
  | _ => exact fun _ => old
theorem went_step (hG : G.Ok) (hs : b.Sound A nb B) (hd : b.deed A B nb v off x = some y) (h : Noting A B b v v' o N x n)
    (hl : ¬ n.2.Lost A B) : Went (see Pad Share Long b) (b.aim A B v x) n.1 (see Pad Share Long n.2) := by
  have le := h.le
  have hs' := h.sound hs hd
  have pad (w) : Went (see Pad Share Long b) (b.aim A B v x) (b.pad A B w).1 (see Pad Share Long (b.pad A B w).2) := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e]
    exacts [quiet _ _, waved _ _ _ _]
  have told {c j t st n d y} (ha : b.aim A B v x = some ⟨c, j, t, st⟩) (hp : Plain st) :
      Went (see Pad Share Long b) (b.aim A B v x) (.echo n d y) (see Pad Share Long b) :=
    .still nofun nofun fun a ha' _ _ e => by cases ha.symm.trans ha'; cases e; exact hp.elim
  cases h with
  | idle | offered => exact quiet _ _
  | started j t name =>
    have e : see Pad Share Long { b with runs := b.runs ++ [⟨j, t, named B t name, N⟩] } = { see Pad Share Long b with
        born := update (see Pad Share Long b).born b.runs.length (some (j, t)) } := by
      refine congrArg (Look.mk · _ _) (funext fun c => ?_)
      rcases lt_trichotomy c b.runs.length with h | rfl | h
      · rw [update_of_ne h.ne, List.getElem?_append_left h]; rfl
      · simp
      · rw [update_of_ne h.ne', List.getElem?_eq_none (by simp; omega), see]; simp only [List.getElem?_eq_none h.le]
    rw [e]
    refine .started (b := ⟨b.runs.length, j, t, .start⟩) rfl (Option.eq_none_iff_forall_ne_some.2 fun ρ hρ => ?_)
    obtain ⟨_, hy, -⟩ := hs.rid _ ρ hρ
    exact (List.getElem?_eq_some_iff.1 hy).1.false
  | first c r ns held y d e d' m _ h1 h2 _ h3 h4 =>
    rw [show b.aim A B v (.reply c r ns held) = some ⟨c, y.seat, y.task, .first (y.named, (parties y.task).map ns)
      (if Reshares y.task then .inr y.named else .inl y.named.roster)⟩ by simp only [Book.aim, h1, Option.map_some, h2, if_true]]
    refine .first (b := ⟨c, _, _, _⟩) rfl h4 fun c' t ⟨h5, h6⟩ => ?_
    obtain ⟨y', hy', e⟩ := Option.map_eq_some_iff.1 h5
    cases (rid_eq hG hs' (names_of hl) (le.rid _ _ h6) (update_self ..) hy' (of_sees h1).1).2 (by_contra fun h => hl (.inl h))
      (Prod.mk.inj e).1
    cases h4.symm.trans h6
  | next c r ns held y d e d' e' ρ n m _ h1 h2 _ h3 =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ m with e | ⟨_, _, _, e⟩ <;> rw [e]
    · exact quiet _ _
    · refine told (by simp only [Book.aim, h1, Option.map_some, h2, if_false]; rfl) ?_
      rw [h3]; cases Option.filter _ _ <;> trivial
  | gated c z ρ _ h1 h2 =>
    obtain ⟨z', ρ', -, h3, -, -, -, -, ha⟩ := of_deed_gate hd
    cases h1.symm.trans h3
    have := Went.gated (m := see Pad Share Long b) (b := ⟨c, z.1.seat, z.1.task, _⟩) (d := Hold.chain A B ⟨true, z.2.1, ρ', []⟩) (y := fun _ => []) rfl
    rw [ha]
    simpa only [see, tasks, List.length_map, List.map_append, List.map_singleton, (of_sees h1).2.2] using this
  | opened | turned => exact pad _
  | told r j i z e m h1 => exact let ⟨_, ha, hp⟩ := aim_through (A := A) h1 i; told ha hp
  | took r j l g last z _ h1 _ e =>
    subst e
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 hd
    have ha := (Option.filter_eq_some_iff.1 ha).1
    obtain ⟨z', h2, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact told ha trivial
theorem tie_step (hT : Ties B view Tie) {T} (ht : Tie (tasks b) s) (hd : b.deed A B nb (view s) off x = some y)
    {o : Option B.Out × Λ.σ × Tab Λ.V} (ho : o ∈ (run Λ (B.act y) (s, T)).support) :
    Tie (tasks (b.note A B (view s) v' o.1 N x).2) o.2.1 := by
  by_cases hx : ∃ c, x = .gate c
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨z, ρ, h', h1, h2, -, h4, rfl, -⟩ := of_deed_gate hd
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 h4
    have := hT.gate _ _ (s, T) _ ht w hw o ho
    rw [e] at this
    rcases o with ⟨_ | _, o⟩ <;> simpa [Book.note, h1, h2, tasks] using this
  have hn := noting (A := A) (B := B) (b := b) (v := view s) (v' := v') o.1 N x
  have pad (w) : (b.pad A B w).2.gates = b.gates := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e]
  rw [tasks, show (b.note A B (view s) v' o.1 N x).2.gates = b.gates from ?_]
  · refine hT.act y (s, T) _ (fun c rid e => ?_) ht o ho
    subst e
    cases x with
    | gate c => exact hx ⟨c, rfl⟩
    | start => cases (Option.ite_none_right_eq_some.1 hd).2
    | other => cases hd
    | early => cases hd
    | _ => obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 hd
  · generalize b.note A B (view s) v' o.1 N x = m at hn
    cases hn with
    | gated c => exact (hx ⟨c, rfl⟩).elim
    | next c r ns held y d e d' e' ρ n x =>
      rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e]
      rfl
    | opened | turned => exact pad _
    | took _ _ _ _ _ _ _ _ _ e => subst e; rfl
    | _ => rfl
theorem pass_step (hG : G.Ok) (hT : Ties B view Tie) {T r} (hr : r ∈ (passing A nb view x off ((b, s), T)).support)
    (hg : (eye I A nb B view Tie).Good (b, s)) : r.2.1.1.Lost A B ∨ (eye I A nb B view Tie).Good r.2.1 ∧
      Went (see Pad Share Long b) (b.aim A B (view s) x) r.1.2 (see Pad Share Long r.2.1.1) := by
  refine (Classical.em _).imp_right fun hl => ?_
  rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho, N, rfl⟩
  · exact ⟨hg, quiet _ _⟩
  · have hn := noting (A := A) (B := B) (b := b) (v := view s) (v' := view o.2.1) o.1 N x
    exact ⟨⟨hl, hn.sound hg.2.1 hd, sent_step hg.2.2.1 hn, tie_step hT hg.2.2.2 hd ho⟩, went_step hG hg.2.1 hd hn hl⟩
end MoulinUnaided.Whole.DigestLayer.Ring
