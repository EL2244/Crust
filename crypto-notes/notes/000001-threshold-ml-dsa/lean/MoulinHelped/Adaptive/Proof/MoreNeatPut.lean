import MoulinHelped.Adaptive.Proof.MoreNeatBase
/-! # The shape of the state after the commit point: one run changes, or one is added -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}
attribute [local instance] noBad

/-- Run a has made the step of party i on d. -/
def By (a : OnlineRun G) (C : Crowd G) (i : Party G) (d : Transcript G) : Prop := a.party = i ∧ a.own.1 = C.no ∧
  C.Short a.transcript ∧ d.Pre a.transcript ∧ 3 ≤ C.at d ∧ C.at d - 3 < a.log.length
/-- Run a₁ continues run a. -/
structure After (C : Crowd G) (a a₁ : OnlineRun G) : Prop where
  party : a₁.party = a.party
  own : a₁.own = a.own
  pre : a.transcript.Pre a₁.transcript
  wave : C.Wave a₁.transcript → C.Wave a.transcript
  log : a.log <:+ a₁.log
  load : Loaded a → Loaded a₁
/-- Runs go on, new runs belong to parties and sessions that have runs, and a batch that is ready stays ready. -/
structure Flows (s s₁ : State G) : Prop where
  stay : ∀ a ∈ s.runs, ∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ a.transcript.Pre b.transcript ∧ a.log <:+ b.log
  among : ∀ b ∈ s₁.runs, ∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1
  marks : s.fast.marks <:+ s₁.fast.marks
  ready : ∀ a ∈ s.runs, Loaded a → ∃ b ∈ s₁.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ Loaded b
/-- The run signs, or it is alone, or it takes up no attempt that it has spent. -/
def Spares (C : Crowd G) (s : State G) (c : ℕ) (a a₁ : OnlineRun G) : Prop := C.Wave a₁.transcript ∨
  (∀ (k : ℕ) y, s.runs[k]? = some y → k ≠ c → y.party = a.party → y.own.1 ≠ a.own.1) ∨ ∀ ts, Spent a ts → Spent a₁ ts
theorem Flows.of_eq (e : s₁.runs = s.runs) (m : s.fast.marks <:+ s₁.fast.marks) : Flows s s₁ :=
  ⟨fun a ha => ⟨a, e ▸ ha, rfl, rfl, .refl _, List.suffix_rfl⟩, fun a ha => ⟨a, e ▸ ha, rfl, rfl⟩, m, fun a ha q => ⟨a, e ▸ ha, rfl, rfl, q⟩⟩
theorem Flows.trans {s₂ : State G} (h : Flows s s₁) (h' : Flows s₁ s₂) : Flows s s₂ := by
  refine ⟨fun a ha => ?_, fun b hb => ?_, h.marks.trans h'.marks, fun a ha q => ?_⟩
  · obtain ⟨b, hb, e1, e2, e3, e4⟩ := h.stay a ha
    obtain ⟨x, hx, f1, f2, f3, f4⟩ := h'.stay b hb
    exact ⟨x, hx, f1.trans e1, f2.trans e2, e3.trans f3, e4.trans f4⟩
  · obtain ⟨a, ha, e1, e2⟩ := h'.among b hb
    obtain ⟨x, hx, f1, f2⟩ := h.among a ha
    exact ⟨x, hx, f1.trans e1, f2.trans e2⟩
  · obtain ⟨b, hb, e1, e2, e3⟩ := h.ready a ha q
    obtain ⟨x, hx, f1, f2, f3⟩ := h'.ready b hb e3
    exact ⟨x, hx, f1.trans e1, f2.trans e2, f3⟩
theorem After.by (af : After C a a₁) (h : By a C' i d) : By a₁ C' i d :=
  ⟨af.party.trans h.1, af.own ▸ h.2.1, short_of_pre h.2.2.1 af.pre, h.2.2.2.1.trans af.pre, h.2.2.2.2.1, h.2.2.2.2.2.trans_le af.log.length_le⟩
theorem After.ts (af : After C a a₁) (w : C.Wave a₁.transcript) : C.ts a₁.transcript = C.ts a.transcript := (Crowd.ts_pre af.pre (af.wave w).2).symm
theorem mem_set_of {α : Type} {m : List α} {x y v : α} (h : m[c]? = some x) (hy : y ∈ m) : y = x ∨ y ∈ m.set c v := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
  by_cases e : c = k
  · subst e; exact .inl (Option.some.inj (hk.symm.trans h))
  · exact .inr (List.mem_of_getElem? ((List.getElem?_set_ne e).trans hk))
theorem set_get {α : Type} {m : List α} {x v : α} (h : m[c]? = some x) : (m.set c v)[c]? = some v :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
theorem set_same {α : Type} {m : List α} {x : α} (h : m[c]? = some x) : m.set c x = m := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self lt
theorem filterMap_set {α β : Type} {m : List α} {x v : α} {f : α → Option β} (h : m[c]? = some x) (e : f v = f x) :
    (m.set c v).filterMap f = m.filterMap f := by
  induction m generalizing c with
  | nil => rfl
  | cons y m ih =>
    cases c with
    | zero => cases h; simp only [List.set_cons_zero, List.filterMap_cons, e]
    | succ c => simp only [List.set_cons_succ, List.filterMap_cons, ih h]
section
variable (ha : s.runs[c]? = some a) (runs : s₁.runs = s.runs.set c a₁) (af : After C a a₁)
include ha runs af
theorem stepped_set : Stepped s₁ C' i d ↔ Stepped s C' i d ∨ By a₁ C' i d := by
  have get : a₁ ∈ s₁.runs := runs ▸ List.mem_of_getElem? (set_get ha)
  refine ⟨fun ⟨b, hb, q⟩ => ?_, fun q => q.elim (fun ⟨b, hb, q⟩ => ?_) fun q => ⟨a₁, get, q⟩⟩
  · exact (List.mem_or_eq_of_mem_set (runs ▸ hb)).imp (fun m => ⟨b, m, q⟩) fun e : b = a₁ => e ▸ q
  · rcases mem_set_of (v := a₁) ha hb with rfl | m
    exacts [⟨a₁, get, af.by q⟩, ⟨b, runs ▸ m, q⟩]
theorem flows_set (m : s.fast.marks <:+ s₁.fast.marks) : Flows s s₁ := by
  have get : a₁ ∈ s₁.runs := runs ▸ List.mem_of_getElem? (set_get ha)
  refine ⟨fun b hb => ?_, fun b hb => ?_, m, fun b hb q => ?_⟩
  · rcases mem_set_of (v := a₁) ha hb with rfl | m
    exacts [⟨a₁, get, af.party, by rw [af.own], af.pre, af.log⟩, ⟨b, runs ▸ m, rfl, rfl, .refl _, List.suffix_rfl⟩]
  · rcases List.mem_or_eq_of_mem_set (runs ▸ hb) with m | rfl
    exacts [⟨b, m, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, af.party.symm, by rw [af.own]⟩]
  · rcases mem_set_of (v := a₁) ha hb with rfl | m
    exacts [⟨a₁, get, af.party, by rw [af.own], af.load q⟩, ⟨b, runs ▸ m, rfl, rfl, q⟩]
theorem Shape.put (h : Shape g F cs s L op) (hC : cs[a.own.1]? = some C) (S : Seated g F C a₁) (sp : Spares C s c a a₁)
    (tags : ∀ x ∈ s₁.tags, x ∈ s.tags ∨ x.1 = a.party ∧ x.2.1 = a₁.transcript ∧ ¬ C.Short a₁.transcript)
    (waits : ∀ c' k, (c', k) ∈ s₁.fast.waits → (c', k) ∈ s.fast.waits ∧ c' ≠ c ∨ c' = c ∧ a₁.party ∉ F ∧ C.Short a₁.transcript ∧
      a₁.log.length = C.at a₁.transcript - 2 ∧ (flowAt g C a₁.party a₁.transcript).head g = .send (said g C a₁.party a₁.transcript) k)
    (marked : ∀ C ∈ cs, ∀ i d, Stepped s₁ C i d → C.at d < 6 → s₁.Marked i d) (once : (s₁.fast.marks.map (·.1)).Nodup)
    (marks : ∀ i d, s₁.Marked i d → ∃ C ∈ cs, Stepped s₁ C i d)
    (links : (L₁.map (·.1)).Nodup ∧ (∀ d, d ∈ L₁.map (·.1) ↔ ∃ C ∈ cs, ∃ i, Stepped s₁ C i d) ∧
      ∀ k d, (L₁.map (·.1))[k]? = some d → ∀ C ∈ cs, C.Under d → 3 < C.at d → pred d ∈ (L₁.map (·.1)).take k) :
    Shape g F cs s₁ L₁ op := by
  have hC₁ : cs[a₁.own.1]? = some C := af.own ▸ hC
  have get : s₁.runs[c]? = some a₁ := runs ▸ set_get ha
  have other {k : ℕ} (ne : k ≠ c) : s₁.runs[k]? = s.runs[k]? := runs ▸ List.getElem?_set_ne (Ne.symm ne)
  refine ⟨h.index, h.alone, fun b hb => ?_, fun k k' x y hx hy ne => ?_, fun x hx => ?_, fun c' k hk => ?_, marked, once, marks, links, ?_⟩
  · rcases List.mem_or_eq_of_mem_set (runs ▸ hb) with m | rfl
    exacts [h.runs b m, ⟨C, hC₁, S⟩]
  · by_cases e : k = c
    · subst e
      cases get.symm.trans hx
      intro e1 e2
      obtain ⟨o, r⟩ := h.apart k k' a y ha (other ne.symm ▸ hy) ne (af.party ▸ e1) (af.own ▸ e2)
      refine ⟨af.own ▸ o, fun C' hC' => ?_⟩
      cases hC₁.symm.trans hC'
      obtain ⟨r1, r2⟩ := r C hC
      refine ⟨fun n => (r1 fun w => n (w.of_pre af.pre)).imp_right ?_, fun w w' => af.ts w ▸ r2 (af.wave w) w'⟩
      exact sp.elim (absurd · n) fun sp => sp.elim (fun lone => absurd (af.own ▸ e2.symm) (lone k' y (other ne.symm ▸ hy) ne.symm (af.party ▸ e1.symm))) (· _)
    by_cases e' : k' = c
    · subst e'
      cases get.symm.trans hy
      intro e1 e2
      obtain ⟨o, r⟩ := h.apart k k' x a (other e ▸ hx) ha ne (af.party ▸ e1) (af.own ▸ e2)
      refine ⟨af.own ▸ o, fun C' hC' => ?_⟩
      cases hC₁.symm.trans (e2 ▸ hC')
      obtain ⟨r1, r2⟩ := r C hC'
      exact ⟨fun n => ⟨(r1 n).1.of_pre af.pre, af.ts ((r1 n).1.of_pre af.pre) ▸ (r1 n).2⟩, fun w w' => af.ts w' ▸ r2 w (af.wave w')⟩
    · exact h.apart k k' x y (other e ▸ hx) (other e' ▸ hy) ne
  · rcases tags x hx with m | ⟨e1, e2, n⟩
    · obtain ⟨b, hb, C', hC', e, had, rest⟩ := h.tags x m
      rcases mem_set_of (v := a₁) ha hb with rfl | m
      · cases hC.symm.trans hC'
        exact ⟨a₁, List.mem_of_getElem? get, C, hC₁, af.party.trans e,
          ⟨(had.pre.trans af.pre).1, (had.pre.trans af.pre).2, fun w => had.2.2 (af.wave w)⟩, rest⟩
      · exact ⟨b, runs ▸ m, C', hC', e, had, rest⟩
    · exact ⟨a₁, List.mem_of_getElem? get, C, hC₁, af.party.trans e1.symm, e2 ▸ ⟨le_rfl, (Transcript.Pre.refl _).2, id⟩, e2 ▸ S.under.1, e2 ▸ n⟩
  · rcases waits c' k hk with ⟨m, ne⟩ | ⟨rfl, q⟩
    · rw [other ne]; exact h.waits c' k m
    · exact ⟨a₁, get, C, hC₁, q⟩
  · rw [runs, filterMap_set ha, ← h.opened]
    simp only [opening, hC, hC₁, Option.bind_some, af.party, ← af.pre.t]
    by_cases w : C.Wave a₁.transcript
    · rw [if_pos w, if_pos (af.wave w), af.ts w]
    · rw [if_neg w, if_neg fun w' => w (w'.of_pre af.pre)]
/-- The run makes no new step of four rounds. -/
theorem Shape.put_calm (h : Shape g F cs s L op) (hC : cs[a.own.1]? = some C) (S : Seated g F C a₁) (sp : Spares C s c a a₁)
    (tags : ∀ x ∈ s₁.tags, x ∈ s.tags ∨ x.1 = a.party ∧ x.2.1 = a₁.transcript ∧ ¬ C.Short a₁.transcript)
    (waits : ∀ c' k, (c', k) ∈ s₁.fast.waits → (c', k) ∈ s.fast.waits ∧ c' ≠ c) (marks : s₁.fast.marks = s.fast.marks)
    (calm : ∀ i d, By a₁ C i d → By a C i d) : Shape g F cs s₁ L op := by
  have same (C') (hC' : C' ∈ cs) (i d) : Stepped s₁ C' i d ↔ Stepped s C' i d := by
    rw [stepped_set ha runs af, or_iff_left_iff_imp]
    intro q
    have : cs[a.own.1]? = some C' := by rw [← af.own, q.2.1]; exact h.crowd hC'
    cases hC.symm.trans this
    exact ⟨a, List.mem_of_getElem? ha, calm i d q⟩
  have m (i d) : s₁.Marked i d ↔ s.Marked i d := by unfold State.Marked; rw [marks]
  refine h.put ha runs af hC S sp tags (fun c' k hk => .inl (waits c' k hk)) (fun C' hC' i d st lt => (m i d).2 (h.marked C' hC' i d ((same C' hC' i d).1 st) lt))
    (marks ▸ h.once) (fun i d q => ?_) ⟨h.links.1, fun d => (h.links.2.1 d).trans ?_, h.links.2.2⟩
  · obtain ⟨C', hC', st⟩ := h.marks i d ((m i d).1 q)
    exact ⟨C', hC', (same C' hC' i d).2 st⟩
  · exact exists_congr fun C' => and_congr_right fun hC' => exists_congr fun i => (same C' hC' i d).symm
/-- The run does not sign in four rounds. -/
theorem Shape.put_long (h : Shape g F cs s L op) (hC : cs[a.own.1]? = some C) (S : Seated g F C a₁) (sp : Spares C s c a a₁)
    (long : ¬ C.Short a₁.transcript) (tags : ∀ x ∈ s₁.tags, x ∈ s.tags ∨ x.1 = a.party ∧ x.2.1 = a₁.transcript) (side : s₁.fast = s.fast) :
    Shape g F cs s₁ L op := by
  refine h.put_calm ha runs af hC S sp (fun x hx => (tags x hx).imp_right fun q => ⟨q.1, q.2, long⟩) (fun c' k hk => ⟨side ▸ hk, ?_⟩) (by rw [side])
    fun i d q => absurd q.2.2.1 long
  rintro rfl
  obtain ⟨b, hb, C', hC', -, sh, -⟩ := h.waits c' k (side ▸ hk)
  cases ha.symm.trans hb
  cases hC.symm.trans hC'
  exact long (short_of_pre sh af.pre)
end
/-- A run is added. -/
theorem Shape.add (h : Shape g F cs s L op) (runs : s₁.runs = s.runs ++ [b]) (hC : cs[b.own.1]? = some C) (S : Seated g F C b) (log : b.log = [])
    (apart : ∀ a ∈ s.runs, Apart cs a b ∧ Apart cs b a) (tags : s₁.tags = s.tags) (side : s₁.fast = s.fast) :
    Shape g F cs s₁ L (op ++ (opening cs b).toList) := by
  have up {x} (m : x ∈ s.runs) : x ∈ s₁.runs := runs ▸ List.mem_append_left _ m
  have same (C' i d) : Stepped s₁ C' i d ↔ Stepped s C' i d := by
    refine ⟨fun ⟨x, hx, q⟩ => ?_, fun ⟨x, hx, q⟩ => ⟨x, up hx, q⟩⟩
    rcases List.mem_append.1 (runs ▸ hx) with m | m
    · exact ⟨x, m, q⟩
    · rw [List.mem_singleton.1 m, log] at q; exact absurd q.2.2.2.2.2 (Nat.not_lt_zero _)
  have m (i d) : s₁.Marked i d ↔ s.Marked i d := by unfold State.Marked; rw [side]
  have get {k x} (e : s₁.runs[k]? = some x) : s.runs[k]? = some x ∨ k = s.runs.length ∧ x = b := by
    rw [runs] at e
    rcases Nat.lt_or_ge k s.runs.length with lt | ge
    · exact .inl (List.getElem?_append_left lt ▸ e)
    · rw [List.getElem?_append_right ge, List.getElem?_singleton] at e
      split_ifs at e with q
      exact .inr ⟨by omega, (Option.some.inj e).symm⟩
  refine ⟨h.index, h.alone, fun x hx => ?_, fun k k' x y hx hy ne => ?_, fun x hx => ?_, fun c' k hk => ?_, by simpa only [same, m] using h.marked,
    side ▸ h.once, by simpa only [same, m] using h.marks, by simpa only [same] using h.links, ?_⟩
  · rcases List.mem_append.1 (runs ▸ hx) with q | q
    exacts [h.runs x q, List.mem_singleton.1 q ▸ ⟨C, hC, S⟩]
  · rcases get hx with q | ⟨rfl, rfl⟩ <;> rcases get hy with q' | ⟨rfl, rfl⟩
    exacts [h.apart k k' x y q q' ne, (apart x (List.mem_of_getElem? q)).1, (apart y (List.mem_of_getElem? q')).2, absurd rfl ne]
  · obtain ⟨a, ha, q⟩ := h.tags x (tags ▸ hx)
    exact ⟨a, up ha, q⟩
  · obtain ⟨a, ha, q⟩ := h.waits c' k (side ▸ hk)
    exact ⟨a, by rw [Option.mem_def, runs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, q⟩
  · rw [runs, List.filterMap_append, ← h.opened]
    cases e : opening cs b <;> simp [e]
/-- Points move. -/
theorem Shape.push (h : Shape g F cs s L op) (φ : ℕ → Party G → OutputShares → OutputShares)
    (runs : s₁.runs = s.runs.map fun b => { b with own := (b.own.1, φ b.own.1 b.party b.own.2) }) (tags : s₁.tags = s.tags) (side : s₁.fast = s.fast) :
    Shape g F cs s₁ L op ∧ Flows s s₁ := by
  have same (C' i d) : Stepped s₁ C' i d ↔ Stepped s C' i d := by
    simp only [Stepped, runs, List.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, q⟩ => ⟨x, hx, q⟩, fun ⟨x, hx, q⟩ => ⟨_, ⟨x, hx, rfl⟩, q⟩⟩
  have m (i d) : s₁.Marked i d ↔ s.Marked i d := by unfold State.Marked; rw [side]
  have up {x} (hx : x ∈ s.runs) : { x with own := (x.own.1, φ x.own.1 x.party x.own.2) } ∈ s₁.runs := by rw [runs]; exact List.mem_map_of_mem hx
  refine ⟨⟨h.index, h.alone, fun x hx => ?_, fun k k' x y hx hy ne => ?_, fun x hx => ?_, fun c' k hk => ?_, by simpa only [same, m] using h.marked,
    side ▸ h.once, by simpa only [same, m] using h.marks, by simpa only [same] using h.links, ?_⟩, fun x hx => ?_, fun x hx => ?_, by rw [side],
    fun x hx q => ⟨_, up hx, rfl, rfl, q⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (runs ▸ hx)
    obtain ⟨C, hC, S⟩ := h.runs a ha
    exact ⟨C, hC, S.under, S.gone, S.load, S.plain, S.kept, S.short⟩
  · rw [runs, List.getElem?_map, Option.map_eq_some_iff] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    intro e e'
    obtain ⟨o, r⟩ := h.apart k k' x y hx hy ne e e'
    dsimp only at e e' ⊢
    exact ⟨by rw [e, e', o], r⟩
  · obtain ⟨a, ha, q⟩ := h.tags x (tags ▸ hx)
    exact ⟨_, up ha, q⟩
  · obtain ⟨a, ha, q⟩ := h.waits c' k (side ▸ hk)
    exact ⟨{ a with own := (a.own.1, φ a.own.1 a.party a.own.2) }, by rw [Option.mem_def, runs, List.getElem?_map, ha]; rfl, q⟩
  · rw [runs, List.filterMap_map, h.opened]; rfl
  · exact ⟨_, up hx, rfl, rfl, .refl _, List.suffix_rfl⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (runs ▸ hx)
    exact ⟨a, ha, rfl, rfl⟩
theorem Shape.same (h : Shape g F cs s L op) (runs : s₁.runs = s.runs) (tags : s₁.tags = s.tags) (side : s₁.fast = s.fast) : Shape g F cs s₁ L op :=
  (h.push (fun _ _ o => o) (by rw [runs]; exact (List.map_id' _).symm) tags side).1
end MoulinHelped.Adaptive.More
