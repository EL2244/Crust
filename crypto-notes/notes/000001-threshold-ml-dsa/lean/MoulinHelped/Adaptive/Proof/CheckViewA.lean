import MoulinHelped.Adaptive.Proof.CheckHostA
/-! # What the view reads -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z z' : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a b : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem find_elim_rel {α β : Type} {P : α → Bool} {f f' : α → β} {d : β} : ∀ {l l' : List α},
    (∀ (c : ℕ) a, l[c]? = some a → ∃ b, l'[c]? = some b ∧ P b = P a ∧ (P a → f' b = f a)) →
    (∀ (c : ℕ) b, l'[c]? = some b → l.length ≤ c → P b = false) → (l'.find? P).elim d f' = (l.find? P).elim d f
  | [], l', _, h => by
    rw [List.find?_eq_none.2 fun b hb => ?_]
    · rfl
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    simp [h c b hc (Nat.zero_le _)]
  | a :: l, [], h, _ => by obtain ⟨b, hb, -⟩ := h 0 a rfl; simp at hb
  | a :: l, b :: l', h, h' => by
    obtain ⟨b', hb, e, ef⟩ := h 0 a rfl
    obtain rfl : b = b' := by simpa using hb
    simp only [List.find?_cons, e]
    cases hP : P a
    · exact find_elim_rel (fun c a' hc => h (c + 1) a' hc) fun c b' hc hl => h' (c + 1) b' hc (Nat.succ_le_succ hl)
    · exact ef hP

/-- The run is a run of the crew in the session. -/
def Spot.In (S : Spot G) (a : PrepRun G) : Prop := a.party ∈ S.crew ∧ a.transcript.sid = some S.I
/-- The two states give the crew the same streams and tags in the session. -/
structure Twins (S : Spot G) (z z' : Stand G) : Prop where
  runs : ∀ (c : ℕ) a, z.w.runs[c]? = some a → ∃ b, z'.w.runs[c]? = some b ∧ b.party = a.party ∧ (S.In b ↔ S.In a) ∧
    (S.In a → (owned z' b).streams = (owned z a).streams)
  extra : ∀ (c : ℕ) b, z'.w.runs[c]? = some b → z.w.runs.length ≤ c → ¬ S.In b
  look : (∃ a ∈ z.w.runs, S.In a) → z'.w.tables.lookup S.I = z.w.tables.lookup S.I
  tags : z'.w.tags.filter (fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I) = z.w.tags.filter fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I
theorem Twins.keys (h : Twins S z z') {i : Party G} (hi : i ∈ S.crew) : keys S z' i = keys S z i := by
  refine find_elim_rel (fun c a hc => ?_) fun c b hc hl => ?_
  · obtain ⟨b, hb, e, hin, ho⟩ := h.runs c a hc
    refine ⟨b, hb, decide_eq_decide.2 ⟨fun q => ?_, fun q => ?_⟩, fun q => ho ?_⟩
    · exact ⟨e ▸ q.1, (hin.1 ⟨q.1 ▸ hi, q.2⟩).2⟩
    · exact ⟨e.trans q.1, (hin.2 ⟨q.1 ▸ hi, q.2⟩).2⟩
    · have q := of_decide_eq_true q
      exact ⟨q.1 ▸ hi, q.2⟩
  · exact decide_eq_false fun q => h.extra c b hc hl ⟨q.1 ▸ hi, q.2⟩
theorem Twins.some (h : Twins S z z') : (∃ a ∈ z'.w.runs, S.In a) ↔ ∃ a ∈ z.w.runs, S.In a := by
  refine ⟨fun ⟨b, hb, q⟩ => ?_, fun ⟨a, ha, q⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    by_cases hl : z.w.runs.length ≤ c
    · exact absurd q (h.extra c b hc hl)
    obtain ⟨b', hb', -, hin, -⟩ := h.runs c _ (List.getElem?_eq_getElem (Nat.lt_of_not_le hl))
    cases hc.symm.trans hb'
    exact ⟨_, List.getElem_mem _, hin.1 q⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨b, hb, -, hin, -⟩ := h.runs c a hc
    exact ⟨b, List.mem_of_getElem? hb, hin.2 q⟩
theorem Twins.view (h : Twins S z z') : view S z' = { view S z with runs := z'.w.runs.mapIdx (seen S z') } := by
  have e : (Chk.view S z').tables = (Chk.view S z).tables := by
    simp only [Chk.view]
    refine if_ctx_congr h.some (fun q => ?_) fun _ => rfl
    congr 2
    funext i j
    simp only [table, h.look q]
    split_ifs with h1 h2 h3
    · rfl
    · rw [h.keys h2]
    · rw [h.keys h3]
    · rfl
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  exact h.tags

theorem owned_congr (hf : z'.fallen = z.fallen) (hs : a.transcript.sid = some I) (hl : z'.w.tables.lookup I = z.w.tables.lookup I) :
    owned z' a = owned z a := by
  simp only [owned, World.own, corrupt_of, hf, hs, Option.bind_some, hl]
theorem seen_congr (h : S.In a → (owned z' a).streams = (owned z a).streams) : seen S z' c a = seen S z c a := by
  unfold seen
  refine if_ctx_congr Iff.rfl (fun q => if_ctx_congr Iff.rfl (fun q' => ?_) fun _ => rfl) fun _ => rfl
  simp only [mask, h ⟨q.1, q'⟩]
theorem view_get : (view S z).runs[c]? = (z.w.runs[c]?).map (seen S z c) := List.getElem?_mapIdx
/-- A run of the crew in the session sits at the place that the session names. -/
theorem Tame.seat (ht : Tame z) (hc : z.w.runs[c]? = some a) (h : S.In a) : S.Seat c a :=
  letI := Bad.of S.C; ⟨h.1, (Stop.rid_task h.2).symm, ((ht c a hc).2.1 _ h.2).1⟩
theorem Tame.none (ht : Tame z) (hT : z.w.tables.lookup S.I = none) (ha : a ∈ z.w.runs) : a.transcript.sid ≠ some S.I := fun h => by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have := ((ht c a hc).2.1 _ h).2
  rw [hT] at this
  cases this
theorem seen_in (hs : S.Seat c a) (h : a.transcript.sid = some S.I) : seen S z c a = mask S z a := by
  rw [seen, if_pos hs, if_pos h]
theorem seen_sid (h : a.transcript.sid ≠ some S.I) : (seen S z c a).transcript.sid = none := by
  unfold seen
  split_ifs <;> rfl

/-- One run changes, and the streams of the crew in the session stay. -/
theorem view_set (hc : z.w.runs[c]? = some a) (hr : z'.w.runs = z.w.runs.set c b) (hf : z'.fallen = z.fallen)
    (look : (∃ a ∈ z.w.runs, S.In a) → z'.w.tables.lookup S.I = z.w.tables.lookup S.I)
    (tags : z'.w.tags.filter (fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I) = z.w.tags.filter fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I)
    (hp : b.party = a.party) (hin : S.In b ↔ S.In a) (ho : S.In a → (owned z b).streams = (owned z a).streams) :
    view S z' = { view S z with runs := (view S z).runs.set c (seen S z c b) } := by
  have hlt := (List.getElem?_eq_some_iff.1 hc).1
  have own {y : PrepRun G} (q : S.In y) (e : ∃ a ∈ z.w.runs, S.In a) : owned z' y = owned z y := owned_congr hf q.2 (look e)
  have kin : Twins S z z' := by
    refine ⟨fun n y hy => ?_, fun n y hy hl => ?_, look, tags⟩
    · by_cases e : n = c
      · subst e
        cases hc.symm.trans hy
        refine ⟨b, by rw [hr, List.getElem?_set_self hlt], hp, hin, fun q => ?_⟩
        rw [own (hin.2 q) ⟨a, List.mem_of_getElem? hc, q⟩, ho q]
      · exact ⟨y, by rw [hr, List.getElem?_set_ne (Ne.symm e), hy], rfl, Iff.rfl, fun q => by rw [own q ⟨y, List.mem_of_getElem? hy, q⟩]⟩
    · have := (List.getElem?_eq_some_iff.1 hy).1
      rw [hr, List.length_set] at this
      omega
  rw [kin.view]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_mapIdx, hr]
  by_cases e : n = c
  · subst e
    rw [List.getElem?_set_self hlt, List.getElem?_set_self (by simpa [view] using hlt)]
    exact congrArg some (seen_congr fun q => by rw [own q ⟨a, List.mem_of_getElem? hc, hin.1 q⟩])
  · rw [List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm e), view_get]
    rcases hy : z.w.runs[n]? with _ | y
    · rfl
    · exact congrArg some (seen_congr fun q => by rw [own q ⟨y, List.mem_of_getElem? hy, q⟩])
theorem view_same (hr : z'.w.runs = z.w.runs) (hf : z'.fallen = z.fallen)
    (look : (∃ a ∈ z.w.runs, S.In a) → z'.w.tables.lookup S.I = z.w.tables.lookup S.I) (tags : z'.w.tags = z.w.tags) :
    view S z' = view S z := by
  have own {y : PrepRun G} (hy : y ∈ z.w.runs) (q : S.In y) : owned z' y = owned z y := owned_congr hf q.2 (look ⟨y, hy, q⟩)
  have kin : Twins S z z' := ⟨fun n y hy => ⟨y, hr ▸ hy, rfl, Iff.rfl, fun q => by rw [own (List.mem_of_getElem? hy) q]⟩,
    fun n y hy hl => by have := (List.getElem?_eq_some_iff.1 hy).1; rw [hr] at this; omega, look, by rw [tags]⟩
  rw [kin.view]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx, hr]
  rcases hy : z.w.runs[n]? with _ | y
  · rfl
  · exact congrArg some (seen_congr fun q => by rw [own (List.mem_of_getElem? hy) q])

/-- What one move of the static kind makes of the state before the commit point. -/
theorem host_form {m : Move G} : ∀ y ∈ (Host g (.move m) z).support, y.2.falls = z.falls ∧ letI := Bad.of z.fallen
    (y.2.w = z.w ∨ (∃ j t, t.Ok ∧ j ∈ t.parties ∪ t.receivers ∧ z.w.runs.length < G.maxRuns ∧ y.2.w = z.w.begun Task.plan j t) ∨
      (∃ c a, m = .abort c ∧ z.w.runs[c]? = some a ∧ y.2.w = { z.w with runs := z.w.runs.set c { a with wait := none } }) ∨
      ∃ c r p, m = .reply c r p ∧ ∃ μ : Mode G Id, y.2.w = (answer Task.plan μ (.reply c r (z.names c p)) z.w).2) := by
  let _ := Bad.of z.fallen
  refine Sure.fixed ?_ g
  show Sure _ (z.move realHooks (mode realHooks fun _ _ _ => pure 0) (rounds G) m)
  generalize (mode realHooks fun _ _ _ => pure 0 : Mode G _) = μ
  match m with
  | .start j t =>
    have : Sure (fun y => y.2 = z.w ∨ t.Ok ∧ j ∈ t.parties ∪ t.receivers ∧ z.w.runs.length < G.maxRuns ∧ y.2 = z.w.begun Task.plan j t)
        (begin μ j t z.w) := by
      rw [begin_eq]
      refine (Sure.any _).bind fun b _ => .pure ?_
      split_ifs with hs
      exacts [.inr ⟨hs.1, (mem_sdiff.1 hs.2.1).1, hs.2.2.1, rfl⟩, .inl rfl]
    exact (this.run z.s).map fun _ h => ⟨rfl, h.imp_right fun h => .inl ⟨j, t, h⟩⟩
  | .online (.sign c ts msg) => exact (Sure.any _).map fun _ _ => ⟨rfl, .inl rfl⟩
  | .online (.fastSign ..) => exact (Sure.any _).map fun _ _ => ⟨rfl, .inl rfl⟩
  | .online (.fastNext ..) => exact (Sure.any _).map fun _ _ => ⟨rfl, .inl rfl⟩
  | .online (.peek c r) => exact (sure_host μ (.online (.peek c r)) _).map fun y ⟨μ', e⟩ => ⟨rfl, .inl (congrArg Prod.snd e).symm⟩
  | .reply c r p =>
    exact (sure_host μ (.reply c r (z.names c p)) _).map fun _ ⟨μ', e⟩ => ⟨rfl, .inr (.inr (.inr ⟨c, r, p, rfl, μ', by rw [e]⟩))⟩
  | .abort c =>
    refine (sure_host μ (.abort c) _).map fun y ⟨μ', e⟩ => ⟨rfl, ?_⟩
    rw [answer_stop] at e
    have e' : y.2.1 = _ := (congrArg Prod.snd e).symm
    rcases ha : z.w.runs[c]? with _ | a
    · simp only [ha] at e'; exact .inl e'
    · simp only [ha] at e'; exact .inr (.inr (.inl ⟨c, a, rfl, ha, e'⟩))
  | .look => exact (sure_host μ .look _).map fun y ⟨μ', e⟩ => ⟨rfl, .inl (congrArg Prod.snd e).symm⟩
  | .online (.ora o) => exact (sure_host μ (.online (.ora o)) _).map fun y ⟨μ', e⟩ => ⟨rfl, .inl (congrArg Prod.snd e).symm⟩
  | .online (.next c r p) => exact (sure_host μ (.online (.next c r p)) _).map fun y ⟨μ', e⟩ => ⟨rfl, .inl (congrArg Prod.snd e).symm⟩
  | .online .look => exact (sure_host μ (.online .look) _).map fun y ⟨μ', e⟩ => ⟨rfl, .inl (congrArg Prod.snd e).symm⟩
theorem host_fell {j : Party G} : ∀ y ∈ (Host g (.fall j) z).support, y.2 = z ∨ z.May j ∧ y.2 = z.without j := by
  let _ := Bad.of z.fallen
  refine Sure.fixed (p := fun y : (Act.fall j).Reply × Stand G => y.2 = z ∨ z.May j ∧ y.2 = z.without j) ?_ g
  refine Sure.pure ?_
  split_ifs with h
  exacts [.inr ⟨h, rfl⟩, .inl rfl]
end MoulinHelped.Adaptive.Chk
