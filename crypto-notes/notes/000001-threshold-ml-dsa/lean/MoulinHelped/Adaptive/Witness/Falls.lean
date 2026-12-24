import MoulinHelped.Adaptive.Witness.Base
/-! # Falls: the bound, what they show, and the verdict on signed messages -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {α : Type}

theorem corrupt_at (F : Finset (Party G)) : @Setup.corrupt (Bad.of F) G = F := by
  ext j
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => (Fin.ext e : i = j) ▸ hi, fun h => ⟨j, h, rfl⟩⟩
@[simp] theorem without_falls (z : Stand G) (j : Party G) : (z.without j).falls = z.falls ++ [j] := rfl
@[simp] theorem without_fallen (z : Stand G) (j : Party G) : (z.without j).fallen = insert j z.fallen := by
  ext i; simp [Stand.fallen]
@[simp] theorem without_stored (z : Stand G) (j : Party G) : (z.without j).s.stored = z.s.stored := rfl
@[simp] theorem without_opened (z : Stand G) (j : Party G) : (z.without j).opened = z.opened := rfl
theorem bears_mono {F F' : Finset (Party G)} (h : G.Bears F') (e : F ⊆ F') : G.Bears F :=
  fun ρ => (card_le_card (inter_subset_inter_left e)).trans (h ρ)

/-- The state after the parties of l have fallen in turn. -/
def afterAll (z : Stand G) (l : List (Party G)) : Stand G := l.foldl Stand.without z
/-- What these falls show. -/
def showsAll : Stand G → List (Party G) → List (Option (Shown G))
  | _, [] => []
  | z, j :: l => some (z.history j) :: showsAll (z.without j) l
theorem afterAll_falls : ∀ (l : List (Party G)) (z : Stand G), (afterAll z l).falls = z.falls ++ l
  | [], z => (List.append_nil _).symm
  | j :: l, z => (afterAll_falls l (z.without j)).trans (by simp)
theorem afterAll_stored : ∀ (l : List (Party G)) (z : Stand G), (afterAll z l).s.stored = z.s.stored
  | [], _ => rfl
  | j :: l, z => afterAll_stored l (z.without j)
theorem afterAll_init (l : List (Party G)) : afterAll .init l = { Stand.init with falls := l } := by
  have h : ∀ (l l₀ : List (Party G)), afterAll { Stand.init with falls := l₀ } l = { Stand.init with falls := l₀ ++ l } := fun l => by
    induction l with
    | nil => intro l₀; rw [List.append_nil]; rfl
    | cons j l ih => intro l₀; exact (ih (l₀ ++ [j])).trans (by rw [List.append_assoc]; rfl)
  exact h l []
theorem fallAll_cons (j : Party G) (l : List (Party G)) :
    fallAll (j :: l) = .ask (.fall j) fun r => fallAll l >>= fun rs => pure (r :: rs) := by
  rw [fallAll, List.mapM_cons]; rfl
theorem fallAll_append (l l' : List (Party G)) : fallAll (l ++ l') = fallAll l >>= fun r => fallAll l' >>= fun r' => pure (r ++ r') := by
  simp only [fallAll, List.mapM_append]
/-- A host that lets each party of l fall. -/
theorem serve_fallAll (h : (x : Act G) → Stand G → X (x.Reply × Stand G)) : ∀ (l : List (Party G)) (z : Stand G),
    (∀ l₁ j l₂, l = l₁ ++ j :: l₂ → h (.fall j) (afterAll z l₁) = pure (some ((afterAll z l₁).history j), (afterAll z l₁).without j)) →
    (fallAll l).serve h z = pure (showsAll z l, afterAll z l)
  | [], _, _ => rfl
  | j :: l, z, hh => by
    rw [fallAll_cons, Prog.serve, show h (.fall j) z = _ from hh [] j l rfl]
    show (fallAll l >>= _).serve h (z.without j) = _
    rw [Up.serve_bind, serve_fallAll h l (z.without j) fun l₁ i l₂ e => hh (j :: l₁) i l₂ (by rw [e]; rfl)]
    rfl
theorem may_of {z : Stand G} {l l₁ l₂ : List (Party G)} {j : Party G} (hn : (z.falls ++ l).Nodup) (hb : G.Bears (z.falls ++ l).toFinset)
    (e : l = l₁ ++ j :: l₂) : (afterAll z l₁).May j := by
  subst e
  refine ⟨fun h => ?_, bears_mono hb fun i hi => ?_⟩
  · rw [Stand.fallen, afterAll_falls, List.mem_toFinset] at h
    rw [← List.append_assoc] at hn
    exact (List.nodup_append.1 hn).2.2 j h j List.mem_cons_self rfl
  · simp only [Stand.fallen, afterAll_falls, mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons] at hi ⊢
    tauto
theorem answer_fall {z : Stand G} {j : Party G} (h : z.May j) : z.answer (.fall j) = pure (some (z.history j), z.without j) :=
  congrArg pure (if_pos h)
theorem serve_falls {z : Stand G} {l : List (Party G)} (hn : (z.falls ++ l).Nodup) (hb : G.Bears (z.falls ++ l).toFinset) :
    (fallAll l).serve Stand.answer z = pure (showsAll z l, afterAll z l) :=
  serve_fallAll _ l z fun _ _ _ e => answer_fall (may_of hn hb e)
/-- Falls at the start leave the empty state with these falls. -/
theorem serve_falls_init {l : List (Party G)} (hn : l.Nodup) (hb : G.Bears l.toFinset) :
    (fallAll l).serve Stand.answer .init = pure (showsAll .init l, { Stand.init with falls := l }) := by
  rw [← afterAll_init]; exact serve_falls hn hb
theorem Path.fall {g : Tables} {z : Stand G} {j : Party G} (h : z.May j) : Path g z [.fall j] (z.without j) :=
  .cons _ z (some (z.history j)) _ _ _ (by rw [answer_fall h]; exact (PMF.mem_support_pure_iff _ _).2 rfl) (.nil _)
theorem path_falls {g : Tables} : ∀ {l : List (Party G)} {z : Stand G}, (z.falls ++ l).Nodup → G.Bears (z.falls ++ l).toFinset →
    Path g z (l.map .fall) (afterAll z l)
  | [], _, _, _ => .nil _
  | j :: l, z, hn, hb => (Path.fall (may_of (l₁ := []) hn hb rfl)).append
      (path_falls (z := z.without j) (by simpa using hn) (by simpa using hb))
theorem path_falls_init {g : Tables} {l : List (Party G)} (hn : l.Nodup) (hb : G.Bears l.toFinset) :
    Path g .init (l.map .fall) { Stand.init with falls := l } := by
  rw [← afterAll_init]; exact path_falls hn hb

theorem large_members : large.members 0 = univ := by ext; simp [Setup.members, large]
theorem large_f (ρ : ℕ) : large.f ρ = 63 := rfl
theorem large_fit : large.Fit := by
  refine ⟨fun j => ⟨by simp [large], by have := j.2; simp only [large] at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_, ?_⟩⟩
  · rw [corrupt_at]; simp
  · by_cases h : ρ = 0
    · subst h; exact .inr ⟨by simp [large], by rw [large_members, card_univ, Fintype.card_fin]; simp [Setup.minBatch, large], rfl⟩
    · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
theorem large_bears {F : Finset (Party large)} (h : #F ≤ 63) : large.Bears F := fun _ => (card_le_card inter_subset_right).trans (h.trans (large_f _).ge)

theorem min_insert_other {s F : Finset (Party G)} {j : Party G} (hj : (s \ F).min ≠ some j) : (s \ insert j F).min = (s \ F).min := by
  rw [sdiff_insert]
  by_cases m : j ∈ s \ F
  · obtain ⟨k, hk⟩ := min_of_mem m
    have ne : k ≠ j := fun e => hj (e ▸ hk)
    exact le_antisymm (hk ▸ min_le (mem_erase.2 ⟨ne, mem_of_min hk⟩)) (min_mono (erase_subset _ _))
  · rw [erase_eq_of_notMem m]
/-- The fall of a party that does not lead the task leaves its leader. -/
theorem leader_insert {F : Finset (Party G)} {t : Task G} {j : Party G} (hj : ¬ @Task.IsLeader (Bad.of F) G t j) (i : Party G) :
    @Task.IsLeader (Bad.of (insert j F)) G t i ↔ @Task.IsLeader (Bad.of F) G t i := by
  simp only [Task.IsLeader, corrupt_at] at hj ⊢
  rw [min_insert_other hj]
/-- The same for the least signer. -/
theorem spender_insert {F : Finset (Party G)} {t : Task G} {j : Party G} (hj : ¬ @Task.IsSpender (Bad.of F) G t j) (i : Party G) :
    @Task.IsSpender (Bad.of (insert j F)) G t i ↔ @Task.IsSpender (Bad.of F) G t i := by
  simp only [Task.IsSpender, corrupt_at] at hj ⊢
  rw [min_insert_other hj]
/-- The caps read the tasks, parties and openings alone. -/
theorem cappedAt_congr {z z' : Stand G} {F : Finset (Party G)} (ho : z'.opened = z.opened)
    (hr : z'.w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)) (h : CappedAt z F) : CappedAt z' F := by
  unfold CappedAt at h ⊢
  rw [ho]
  refine ⟨fun t => le_of_eq_of_le ?_ (h.1 t), h.2⟩
  have e := congrArg (List.countP fun y : Party G × Task G => decide (@Task.IsLeader (Bad.of F) G y.2 y.1 ∧ y.2.cap.1 = t.cap.1)) hr
  rwa [List.countP_map, List.countP_map] at e
theorem capped_congr {z z' : Stand G} (hf : z'.fallen = z.fallen) (ho : z'.opened = z.opened)
    (hr : z'.w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)) (h : z.Capped) : z'.Capped :=
  capped_iff_at.2 fun D hD => cappedAt_congr ho hr (capped_iff_at.1 h D (hf ▸ hD))
theorem without_runs (z : Stand G) (j : Party G) :
    (z.without j).w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task) := by
  simp only [Stand.without, List.map_map]; rfl
theorem afterAll_runs : ∀ (l : List (Party G)) (z : Stand G),
    (afterAll z l).w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)
  | [], _ => rfl
  | j :: l, z => (afterAll_runs l (z.without j)).trans (without_runs z j)
theorem afterAll_opened : ∀ (l : List (Party G)) (z : Stand G), (afterAll z l).opened = z.opened
  | [], _ => rfl
  | j :: l, z => afterAll_opened l (z.without j)
/-- After a fall the caps are read at each set within the larger set of fallen parties. -/
theorem capped_without {z : Stand G} {j : Party G} : (z.without j).Capped ↔ ∀ D ⊆ insert j z.fallen, CappedAt z D := by
  have e {F} : CappedAt (z.without j) F ↔ CappedAt z F := ⟨cappedAt_congr (z := z.without j) rfl (without_runs z j).symm, cappedAt_congr rfl (without_runs z j)⟩
  simp only [capped_iff_at, e, without_fallen]
theorem cappedAt_insert {z : Stand G} {j : Party G} {D} (hw : ∀ a ∈ z.w.runs, ¬ @Task.IsLeader (Bad.of D) G a.transcript.task j)
    (ho : ∀ y ∈ z.opened, ¬ @Task.IsSpender (Bad.of D) G y.2.1 j) (h : CappedAt z D) : CappedAt z (insert j D) := by
  refine ⟨fun t => le_of_eq_of_le (List.countP_congr fun a ha => ?_) (h.1 t), le_of_eq_of_le ?_ h.2⟩
  · simp only [decide_eq_true_eq, leader_insert (hw a ha)]
  · congr 2
    exact List.filter_congr fun y hy => by simp only [spender_insert (ho y hy)]
/-- The caps hold after the fall of a party that leads no run and no opening. -/
theorem capped_fall {z : Stand G} {j : Party G} (hw : ∀ a ∈ z.w.runs, ¬ @Task.IsLeader (Bad.of z.fallen) G a.transcript.task j)
    (ho : ∀ y ∈ z.opened, ¬ @Task.IsSpender (Bad.of z.fallen) G y.2.1 j) (h : z.Capped) : (z.without j).Capped := by
  refine capped_without.2 fun D hD => ?_
  by_cases u : D ⊆ z.fallen
  · exact capped_iff_at.1 h D u
  have hj : j ∉ z.fallen := fun m => u (by rwa [insert_eq_of_mem m] at hD)
  have sub : D.erase j ⊆ z.fallen := subset_insert_iff.1 hD
  rw [← insert_erase (show j ∈ D by by_contra m; exact u (by rwa [erase_eq_of_notMem m] at sub))]
  refine cappedAt_insert (fun a m e => hw a m ?_) (fun y m e => ho y m ?_) (capped_iff_at.1 h _ sub) <;>
    simp only [Task.IsLeader, Task.IsSpender, corrupt_at] at e ⊢ <;> exact min_outside sub hj e

theorem move_falls {g : Tables} {z : Stand G} {x : Move G} {r y} (h : (r, y) ∈ (fixed g (z.answer (.move x))).support) : y.falls = z.falls := by
  have key {β : Type} {p : X β} {f : β → x.Reply × Stand G} (hf : ∀ b, (f b).2.falls = z.falls)
      (h : (r, y) ∈ (fixed g (f <$> p)).support) : y.falls = z.falls := by
    rw [Up.fixed_map, PMF.mem_support_map_iff] at h
    obtain ⟨b, -, e⟩ := h
    exact (congrArg (·.2.falls) e).symm.trans (hf b)
  cases x with
  | online x => cases x <;> exact key (fun _ => rfl) h
  | _ => exact key (fun _ => rfl) h
theorem Path.bears {g : Tables} {z z' : Stand G} {xs} (h : Path g z xs z') (hz : G.Bears z.fallen) : G.Bears z'.fallen := by
  induction h with
  | nil => exact hz
  | cons x z r y xs _ hx _ ih =>
    refine ih ?_
    cases x with
    | move x => rw [Stand.fallen, move_falls hx]; exact hz
    | fall j =>
      have e := (PMF.mem_support_pure_iff _ _).1 hx
      split_ifs at e with m
      · rw [(Prod.mk.inj e).2, without_fallen]; exact m.2
      · rw [(Prod.mk.inj e).2]; exact hz
theorem showsAll_some : ∀ (l : List (Party G)) (z : Stand G), (showsAll z l).map (·.isSome) = List.replicate l.length true
  | [], _ => rfl
  | j :: l, z => congrArg (true :: ·) (showsAll_some l (z.without j))
theorem refused {z : Stand G} {j : Party G} (hj : j ∉ z.fallen) (h : #(G.members (G.committee j) ∩ z.fallen) = G.f (G.committee j)) :
    z.answer (.fall j) = pure (none, z) := by
  refine congrArg pure (if_neg fun m => ?_)
  have := m.2 (G.committee j)
  rw [inter_insert_of_mem (by simp [Setup.members]), card_insert_of_notMem (fun e => hj (mem_inter.1 e).2)] at this
  omega
/-- All falls of l pass, and the fall of j after them is refused. -/
theorem serve_refused {z : Stand G} {l : List (Party G)} {j : Party G} (hn : (z.falls ++ (l ++ [j])).Nodup) (hb : G.Bears (z.falls ++ l).toFinset)
    (h : #(G.members (G.committee j) ∩ (z.falls ++ l).toFinset) = G.f (G.committee j)) :
    (fallAll (l ++ [j])).serve Stand.answer z = pure (showsAll z l ++ [none], afterAll z l) := by
  rw [← List.append_assoc] at hn
  have e : (afterAll z l).fallen = (z.falls ++ l).toFinset := by rw [Stand.fallen, afterAll_falls]
  rw [fallAll_append, Up.serve_bind, serve_falls (List.nodup_append.1 hn).1 hb, pure_bind, Up.serve_bind, fallAll_cons, Prog.serve,
    refused (by rw [e, List.mem_toFinset]; exact fun m => (List.nodup_append.1 hn).2.2 j m j List.mem_cons_self rfl) (by rw [e, h])]
  rfl
theorem falls_bounded : FallsBounded := by
  refine ⟨fun G z j hb hj => ⟨fun h => ⟨answer_fall ⟨hj, fun ρ => ?_⟩, without_fallen z j⟩, refused hj⟩,
    fun G g xs z h => h.bears fun ρ => by simp [Stand.fallen, Stand.init], large_fit, fun l hn hl => ?_⟩
  · by_cases e : G.committee j = ρ
    · subst e
      rw [inter_insert_of_mem (by simp [Setup.members])]
      exact (card_insert_le _ _).trans h
    · rw [inter_insert_of_notMem (by simpa [Setup.members] using e)]; exact hb ρ
  · obtain ⟨l, j, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at hl)
    have hl' : l.length = 63 := by simpa using hl
    have hc : #l.toFinset = 63 := (List.toFinset_card_of_nodup (List.nodup_append.1 hn).1).trans hl'
    refine ⟨_, _, serve_refused (z := .init) hn (large_bears hc.le) ?_, by rw [List.map_append, showsAll_some, hl']; rfl, ?_⟩
    · rw [show large.committee j = 0 from rfl, large_members, univ_inter, large_f]; exact hc
    · rw [afterAll_falls, List.take_left' hl']; rfl

theorem shows_any (G : Setup) (z : Stand G) (j : Party G) : (∀ key v, (key, v) ∈ (z.history j).stored ↔ (j, key, v) ∈ z.s.stored) ∧
    ∀ a ∈ z.s.runs, a.party = j → a.own ∈ (z.history j).online := by
  refine ⟨fun key v => ?_, fun a ha e => List.mem_map_of_mem (List.mem_filter.2 ⟨ha, by simpa using e⟩)⟩
  simp only [Stand.history, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩ => h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩

attribute [local irreducible] verify digest in
theorem signed_is_no_win : SignedIsNoWin := by
  intro G z g no y hy
  refine ⟨fun d m mu σ hs hd => ⟨?_, fun m' hm => ?_⟩, fun hf onMu o ho => ?_⟩
  · unfold Stand.wins
    split_ifs
    · simp only [adversaryWins, hy, Option.elim_some, Up.fixed_bind, Up.fixed_pure]
      have e (ok : Prop) (u : Bytes) : decide (ok ∧ ∀ y' ∈ z.s.sessions, y'.1 = y.2.1.keyNo → @State.Signed (Bad.of z.fallen) G z.s y'.2.1 →
          if false = true then y'.2.2.2 ≠ u else y'.2.2.1 ≠ m) = false := decide_eq_false fun h =>
        h.2 _ hs rfl (fun i hi => (hd i (mem_sdiff.1 hi).1).resolve_left (by simpa only [corrupt_at] using (mem_sdiff.1 hi).2)) rfl
      simp only [e, PMF.bind_const]
    · rfl
  · unfold Stand.wins
    split_ifs
    · simp only [adversaryWins, hy, Option.elim_some, Up.fixed_bind, Up.fixed_pure, Up.fixed_call, PMF.pure_bind, hm]
      have e (ok : Prop) : decide (ok ∧ ∀ y' ∈ z.s.sessions, y'.1 = y.2.1.keyNo → @State.Signed (Bad.of z.fallen) G z.s y'.2.1 →
          y'.2.2.2 ≠ mu) = false := decide_eq_false fun h =>
        h.2 _ hs rfl (fun i hi => (hd i (mem_sdiff.1 hi).1).resolve_left (by simpa only [corrupt_at] using (mem_sdiff.1 hi).2)) rfl
      simp only [if_true, e, PMF.bind_const]
    · rfl
  · unfold Stand.wins
    rw [if_neg fun c => c.2 y (by rw [ho]; exact hy) hf]; rfl
end MoulinHelped.Adaptive.Witness
