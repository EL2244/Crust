import MoulinHelped.Proof.LinkFindTotalInv
import MoulinHelped.Proof.LinkStepMoves
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place MoulinHelped.ByteBlame.Road
open Common.Hop (avg_le_avg fixed_map fixed_pure val_ret val_draw val_ask)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {I : SessionId G} {T : Table G} {x : Vault G} {σ : Place.Half G} {e : ℕ}

structure Live (e : ℕ) (I : SessionId G) (σ : Place.Half G) : Prop where
  look : (σ.2.firsts.lookup e).map (·.1) = some I
  batch : Batch I.1
  last : (σ.2.firsts.filter (·.2.1 = I)).getLast?.map (·.1) = some e
  each : ∀ y ∈ σ.2.firsts, y.2.1 = I → y.2.2.apart = [] ∧ ∃ a ∈ σ.1.1.1.runs[y.1]?, a.wait.isSome ∧ a.transcript.past.length = 1
theorem reset_get (c : ℕ) : (reset I T σ).1.1.1.runs[c]? = (σ.1.1.1.runs[c]?).map (spin σ.2.firsts I T c) := remap_get c
theorem reset_run {c : ℕ} {P : PrepRun G → Prop} (hP : ∀ a nm, P (renamed a nm) ↔ P a) :
    (∃ a ∈ (reset I T σ).1.1.1.runs[c]?, P a) ↔ ∃ a ∈ σ.1.1.1.runs[c]?, P a := by
  rw [reset_get]; rcases σ.1.1.1.runs[c]? with _ | a
  · simp
  · obtain ⟨nm, u⟩ := spin_mild (I := I) (T := T) σ.2.firsts c a; simp [u, hP]
theorem live_reset {J} : Live e J (reset I T σ) ↔ Live e J σ :=
  ⟨fun h => ⟨h.1, h.2, h.3, fun y m u => ⟨(h.4 y m u).1, (reset_run fun _ _ => Iff.rfl).1 (h.4 y m u).2⟩⟩,
    fun h => ⟨h.1, h.2, h.3, fun y m u => ⟨(h.4 y m u).1, (reset_run fun _ _ => Iff.rfl).2 (h.4 y m u).2⟩⟩⟩
theorem Inv.reset (i : Inv σ) : Inv (Total.reset I T σ) := by
  refine ⟨fun a m => ?_, fun y m => ⟨(i.ent y m).1, (reset_run fun _ _ => Iff.rfl).2 (i.ent y m).2⟩, i.once, i.keyed, fun J hJ => .trans ?_ (i.tabs J hJ)⟩
  · obtain ⟨c, m₁⟩ := List.mem_iff_getElem?.1 m
    rw [reset_get, Option.map_eq_some_iff] at m₁; obtain ⟨b, m₂, rfl⟩ := m₁
    obtain ⟨nm, u⟩ := spin_mild (I := I) (T := T) σ.2.firsts c b
    rw [u]; exact i.born b (List.mem_of_getElem? m₂)
  · show ((putT I T σ.1.2.2).lookup J).isSome ↔ _
    by_cases u : J = I
    · subst u
      rcases v : σ.1.2.2.lookup J with _ | w
      exacts [by rw [putT_none v, v], by rw [putT_eq (by rw [v]; rfl)]; simp]
    · rw [putT_ne u]
theorem mem_of_look {F : Firsts G} (h : (F.lookup e).map (·.1) = some I) : ∃ y ∈ F, y.1 = e ∧ y.2.1 = I := by
  obtain ⟨v, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h'
  exact ⟨(e, v), by simp, rfl, rfl⟩
variable {r : x.Reply × Place.Half G}
theorem firsts_cases (i : Inv σ) (A : After σ x r) (n : ¬ r.2.2.misstep) : r.2.2.firsts = σ.2.firsts ∧ (∀ e l c, ¬ First x e l c) ∨
    ∃ e' l c, First x e' l c ∧ (∀ y ∈ σ.2.firsts, y.1 ≠ e') ∧ r.2.2.firsts = (e', ridOf l.task c, l) :: σ.2.firsts := by
  rcases note_firsts σ.2 σ.1.1 σ.1.2.1 x r.1 with ⟨e, l, c, f, F⟩ | ⟨nf, F⟩ <;> rw [← A.watch] at F
  exacts [.inr ⟨e, l, c, f, i.new f (A.steps n).2, F⟩, .inl ⟨F, nf⟩]
theorem look_keeps (i : Inv σ) (A : After σ x r) (n : ¬ r.2.2.misstep) (h : ∃ y ∈ σ.2.firsts, y.1 = e) :
    r.2.2.firsts.lookup e = σ.2.firsts.lookup e ∧ σ.2.firsts ⊆ r.2.2.firsts := by
  rcases firsts_cases i A n with ⟨F, -⟩ | ⟨e', l, c, -, new, F⟩ <;> rw [F]
  · exact ⟨rfl, fun _ m => m⟩
  · obtain ⟨y, m, rfl⟩ := h
    exact ⟨by rw [List.lookup_cons, beq_false_of_ne (new y m)], List.subset_cons_self ..⟩
theorem live_back (i : Inv σ) (A : After σ x r) (n : ¬ r.2.2.misstep) (h : ∃ y ∈ σ.2.firsts, y.1 = e) (L : Live e I r.2) : Live e I σ := by
  obtain ⟨k1, k2⟩ := look_keeps i A n h
  have lk := k1 ▸ L.look
  refine ⟨lk, L.batch, ?_, fun y m u => ⟨(L.each y (k2 m) u).1, ?_⟩⟩
  · have := L.last
    rcases firsts_cases i A n with ⟨F, -⟩ | ⟨e', l, c, -, -, F⟩ <;> rw [F] at this
    · exact this
    · obtain ⟨y, m, -, u⟩ := mem_of_look lk
      rw [List.filter_cons] at this; split_ifs at this
      · rwa [List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.2 ⟨m, by simpa using u⟩))] at this
      · exact this
  · obtain ⟨-, a', ha', w, l⟩ := L.each y (k2 m) u
    obtain ⟨-, a, ha, -, l₀⟩ := i.ent y m; obtain ⟨b, hb, -, -, v⟩ := A.moves.1 _ a ha
    cases ha'.symm.trans hb
    rcases v with rfl | v | v
    exacts [⟨_, ha, w, l⟩, by simp [v.1] at w, by omega]
theorem not_live (i : Inv σ) (A : After σ x r) (n : ¬ r.2.2.misstep) (L : Live e I σ) {l e'}
    (hx : x = .abort l ∨ ∃ c p, x = .step l c p) (h : l.runBelow = .inl e') (s : sel σ.2.firsts I e' ≠ none) (J) : ¬ Live e J r.2 := fun L' => by
  obtain ⟨y₀, m₀, u₀, -⟩ := mem_of_look L.look
  obtain ⟨k1, k2⟩ := look_keeps i A n ⟨y₀, m₀, u₀⟩
  obtain rfl : J = I := Option.some.inj ((k1 ▸ L'.look).symm.trans L.look)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (congrArg (Option.map _)) s)
  have m := List.mem_of_find?_eq_some hy; have u := List.find?_some hy; simp only [decide_eq_true_eq] at u
  obtain ⟨-, a, ha, -, l₀⟩ := L.each y m u.2; obtain ⟨-, a', ha', w, l₁⟩ := L'.each y (k2 m) u.2
  rw [u.1] at ha ha'
  rcases hx with rfl | ⟨c, p, rfl⟩
  · simp [A.stop l e' rfl h a' ha'] at w
  · rcases (A.step l c p e' rfl h a ha a' ha').1 with v | v
    exacts [by simp [v] at w, by omega]

theorem secs_law {β : Type} {P : β → Prop} {q : MoulinHelped.Low G β} (h : Step.Secs P q) (s : HiddenStore G) : ∃ ν : PMF (β × HiddenStore G),
    (∀ y ∈ ν.support, P y.1) ∧ ∀ z T H, rr k g x q (z, s, T) H = avg ν fun y => H (y.1, z, y.2, T) := by
  induction q generalizing s with
  | ret b => exact ⟨.pure (b, s), fun y m => by rw [(PMF.mem_support_pure_iff ..).1 m]; exact h, fun _ _ _ => by rw [avg_pure]; exact rr_pure ..⟩
  | draw p f ih =>
    choose ν a b using fun v => ih v (h v) s
    refine ⟨p.bind ν, fun y m => ?_, fun z T H => ?_⟩
    · obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact a v y m
    · rw [avg_bind', ← funext fun v => b v z T H]; exact avg_bind' ..
  | ask y f ih =>
    rcases y with y | y
    · exact h.elim
    choose ν a b using fun v s => ih v (h v) s
    refine ⟨(fixed (gc g) (s.answer k y)).bind fun w => ν w.1 w.2, fun y m => ?_, fun z T H => ?_⟩
    · obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact a _ _ y m
    · exact ((rr_bind k g x (safely y) f _ H).trans (rr_safely ..)).trans (by simp only [avg_bind', b])
abbrev second (t : Task G) (i : Party G) : Outgoing G (PartyState G) := Find.dealSent t i
def once' (z : GameState G) (e : ℕ) (a : PrepRun G) (c : Broadcast G) (nm : Named G) (b : Message G)
    (K : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)) : GameState G :=
  ({ z.1 with runs := z.1.runs.set e { a with transcript := ⟨a.transcript.task, [c]⟩, wait := some K, own := (⟨nm, a.own.1.received, ∅⟩, a.own.2)
                                              log := (second a.transcript.task a.party, b) :: a.log } }, z.2)
def holds (z : GameState G) (a : PrepRun G) (c : Broadcast G) (nm : Named G) : PartyState G :=
  z.1.own { a with transcript := ⟨a.transcript.task, [c]⟩, own := (⟨nm, a.own.1.received, ∅⟩, a.own.2) }
theorem heed_first {z : GameState G} {a c p} (B : Born z) (ha : z.1.runs[e]? = some a) (w : a.wait.isSome) (n : a.transcript.past = []) :
    ∃ K, ∀ nm d v F, heed g z e c p nm d v F =
      F (.sent ((second a.transcript.task a.party).body (holds z a c nm)), once' z e a c nm ((second a.transcript.task a.party).body (holds z a c nm)) K) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 w
  obtain ⟨h1, h2⟩ := (B a (List.mem_of_getElem? ha)).2 n f hf
  obtain ⟨K, hK⟩ : ∃ K, ∀ l, f c l = .send (second a.transcript.task a.party) K := by
    obtain rfl := Option.some.inj h2
    unfold second Find.dealSent
    by_cases u : a.transcript.task.slots = 0
    · simp only [u, ne_eq, not_true, if_false, if_true]; exact ⟨_, fun _ => rfl⟩
    · simp only [u, ne_eq, not_false_eq_true, if_false, if_true]; exact ⟨_, fun _ => rfl⟩
  obtain ⟨w₀, s⟩ := z
  refine ⟨K, fun nm d v F => ?_⟩
  have hy : a.heard c { p with named := nm } = some (.inr (.send (second a.transcript.task a.party) K)) := by
    simp only [Run.heard, Run.take, hf, h1, Option.bind_eq_bind, Option.bind_some, hK]; simp; rfl
  rw [heed, Step.bare_go ha hy]
  simp only [Step.settled, settle_fly, Step.moved, n, List.length_nil, Task.hands_zero, World.flown,
    show (second a.transcript.task a.party).echo = ∅ by unfold second Find.dealSent; split_ifs <;> rfl, notMem_empty, if_false]
  exact avg_pure ..
end MoulinHelped.ByteBlame.Finding.Total
