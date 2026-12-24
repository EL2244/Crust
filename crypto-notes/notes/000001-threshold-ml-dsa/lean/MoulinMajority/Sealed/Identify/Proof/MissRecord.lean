import MoulinMajority.Sealed.Identify.Proof.MissPlan
/-! # The record of replies follows the runs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} {L L' : Rec G} {w w' : World G}

theorem Tracks.same (h : Tracks L w) (e : w'.runs = w.runs) : Tracks L w' := by unfold Tracks at h ⊢; rwa [e]
theorem Tracks.set (h : Tracks L w) {c a b} (ha : w.runs[c]? = some a) (e : w'.runs = w.runs.set c b) (tk : b.transcript.task = a.transcript.task)
    (ts : L'.tasks = L.tasks) (off : ∀ c' ≠ c, L'.sent c' = L.sent c' ∧ L'.got c' = L.got c')
    (own : b.log.reverse.tail.map (·.2) <+: L'.sent c ∧ (b.wait.isSome → b.log ≠ [] ∧ b.log.reverse.tail.map (·.2) = L'.sent c) ∧ Heard (L'.got c) b) : Tracks L' w' := by
  obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 ha
  refine ⟨?_, fun c' l => ?_, fun c' a' u => ?_⟩
  · rw [ts, h.1, e, List.map_set, tk, ← ea, ← List.getElem_map (f := fun x : PrepRun G => x.transcript.task) (h := by simpa using lt), List.set_getElem_self]
  · rw [e, List.length_set] at l
    rw [(off c' (by omega)).1, (off c' (by omega)).2]; exact h.2.1 c' l
  · rw [e] at u
    by_cases q : c' = c
    · subst q
      rw [List.getElem?_set_self lt] at u
      cases u; exact own
    · rw [List.getElem?_set_ne (Ne.symm q)] at u
      rw [(off c' q).1, (off c' q).2]; exact h.2.2 c' a' u
def words : Response G → List (Message G) | .sent b => [b] | _ => []
theorem note_reply (L : Rec G) (c r p) (y : Response G) : (L.note (.reply c r p) y).tasks = L.tasks ∧
    (∀ c' ≠ c, (L.note (.reply c r p) y).sent c' = L.sent c' ∧ (L.note (.reply c r p) y).got c' = L.got c') ∧
    (L.note (.reply c r p) y).sent c = L.sent c ++ words y ∧ (L.note (.reply c r p) y).got c = L.got c ++ (words y).map fun _ => (r, p.received) := by
  cases y with
  | sent b => exact ⟨rfl, fun c' n => by simp [Rec.note, Rec.sent, Rec.got, List.filter_append, n.symm], by simp [Rec.note, Rec.sent, List.filter_append, words],
      by simp [Rec.note, Rec.got, List.filter_append, words]⟩
  | _ => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, by simp [Rec.note, words], by simp [Rec.note, words]⟩
theorem Heard.stop {l l' : List (Given' G)} {a b : PrepRun G} (h : Heard l a) (tk : b.transcript.task = a.transcript.task) (lg : b.log = a.log) (wt : b.wait = none)
    (past : b.transcript.past.reverse.take (a.log.length - 1) = a.transcript.past.reverse.take (a.log.length - 1))
    (own : a.transcript.task.slots ≠ 0 → 6 ≤ a.log.length - 1 → ∀ j x, x < Packed.place a.transcript.task true 7 → b.own.1.received true j x = a.own.1.received true j x) :
    Heard (l ++ l') b := by
  obtain ⟨h₁, h₂, -, h₄⟩ := h
  unfold Heard
  simp only [tk, lg, wt, past, List.length_append, List.map_append]
  refine ⟨by omega, by rw [List.take_append_of_le_length (by simpa using h₁), h₂], nofun, fun k six j x lo hi => ?_⟩
  rw [own k six j x hi, h₄ k six j x lo hi, List.getD_append _ _ _ _ (by omega)]
theorem Heard.took {l : List (Given' G)} {a : PrepRun G} (h : Heard l a) (wt : a.wait.isSome) (r p v) :
    (heard a r p v).transcript.past.reverse.take (a.log.length - 1) = a.transcript.past.reverse.take (a.log.length - 1) ∧
    (a.transcript.task.slots ≠ 0 → 6 ≤ a.log.length - 1 → ∀ j x, x < Packed.place a.transcript.task true 7 →
      (heard a r p v).own.1.received true j x = a.own.1.received true j x) := by
  have n := (h.2.2.1 wt).2
  refine ⟨?_, fun k six j x hi => Packed.hands_keep k (.inl (hi.trans_le (Packed.place_le_of (by omega)))) ..⟩
  show (r :: a.transcript.past).reverse.take _ = _
  rw [List.reverse_cons, List.take_append_of_le_length (by simp [n])]
theorem Heard.next {l : List (Given' G)} {a : PrepRun G} (h : Heard l a) (wt : a.wait.isSome) (ne : a.log ≠ []) (r p v k y) :
    Heard (l ++ [(r, p.received)]) { heard a r p v with wait := k, log := y :: a.log } := by
  obtain ⟨n₁, n₂⟩ := h.2.2.1 wt
  have pos := List.length_pos_iff.2 ne
  have e : l.map (·.1) = a.transcript.past.reverse := by
    have := h.2.1
    rwa [List.take_of_length_le (by simp [n₁]), List.take_of_length_le (by simp [n₂])] at this
  refine ⟨by simp; omega, ?_, fun _ => ⟨by simp; omega, by simp [heard]; omega⟩, fun kk six j x lo hi => ?_⟩
  · show _ = (r :: a.transcript.past).reverse.take _
    rw [List.map_append, e, List.reverse_cons]; rfl
  · replace six : 6 ≤ a.log.length := six
    rcases Nat.lt_or_ge (a.log.length - 1) 6 with lt | ge
    · have five : a.transcript.past.length = 5 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), show 5 - l.length = 0 by omega]
      show a.transcript.task.receives a.transcript.past.length a.own.1.received p.received true j x = _
      rw [five, Task.receives, if_neg (show ¬ a.transcript.task.slots = 0 from kk)]
      exact if_pos ⟨lo, hi⟩
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ((h.took wt r p v).2 kk ge j x hi).trans (h.2.2.2 kk ge j x lo hi)
/-- A reply that ends the wait of run c. -/
theorem Tracks.ended (h : Tracks L w) {c r p a b} (y : Response G) (ha : w.runs[c]? = some a) (e : w'.runs = w.runs.set c b)
    (tk : b.transcript.task = a.transcript.task) (lg : b.log = a.log) (wt : b.wait = none)
    (same : b.transcript.past.reverse.take (a.log.length - 1) = a.transcript.past.reverse.take (a.log.length - 1) ∧
      (a.transcript.task.slots ≠ 0 → 6 ≤ a.log.length - 1 → ∀ j x, x < Packed.place a.transcript.task true 7 → b.own.1.received true j x = a.own.1.received true j x)) :
    Tracks (L.note (.reply c r p) y) w' := by
  obtain ⟨n₁, n₂, n₃, n₄⟩ := note_reply L c r p y
  refine h.set ha e tk n₁ n₂ ⟨?_, fun u => (by rw [wt] at u; cases u), n₄ ▸ (h.2.2 c a ha).2.2.stop tk lg wt same.1 same.2⟩
  rw [n₃, lg]; exact (h.2.2 c a ha).1.trans (List.prefix_append ..)
variable {U : Above G} {μ : Mode G (Laws U)}
theorem rest_runs {s : U.σ} {x : Move G} {w₁ : World G} {a κ f} : ∀ r ∈ (MoveOutcome.rest w μ s (.pass (x := x) w₁ a κ f)).support, r.2.1.runs = w₁.runs := by
  intro r hr
  simp only [MoveOutcome.rest] at hr
  cases hI : a.transcript.sid with
  | none => rw [hI] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | some I =>
    rw [hI] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    split_ifs at h1
    · cases (PMF.mem_support_pure_iff ..).1 h1; rfl
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1; rfl
theorem tracks_step (plain : μ.Plain) (x : Move G) {s : U.σ} (h : Tracks L w) : ∀ r ∈ (step Task.plan μ x (w, s)).support, Tracks (L.note x r.1) r.2.1 := by
  intro r hr
  rw [(parts G).1 U μ x w s plain] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases x with
  | online z =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h
  | look => cases (PMF.mem_support_pure_iff ..).1 hy; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | start j t =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    split_ifs at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨by simp [Rec.note, World.begun, h.1], fun c l => h.2.1 c (by simp [World.begun] at l; omega), fun c a u => ?_⟩
      change (w.runs ++ [_])[c]? = some a at u
      rcases Nat.lt_or_ge c w.runs.length with l | l
      · rw [List.getElem?_append_left l] at u; exact h.2.2 c a u
      · rw [List.getElem?_append_right l, List.getElem?_singleton] at u
        split_ifs at u
        cases u
        rw [show (Rec.note (.start j t) (.sent {}) L).sent c = L.sent c from rfl, show (Rec.note (.start j t) (.sent {}) L).got c = L.got c from rfl, (h.2.1 c l).1, (h.2.1 c l).2]
        exact ⟨List.prefix_rfl, fun _ => ⟨nofun, rfl⟩, le_rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ six => absurd six (by simp)⟩
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | abort c =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    cases hc : w.runs[c]? with
    | none => rw [hc] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | some a =>
      rw [hc] at hr; cases (PMF.mem_support_pure_iff ..).1 hr
      exact h.set hc rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) ⟨(h.2.2 c a hc).1, nofun,
        List.append_nil (L.got c) ▸ (h.2.2 c a hc).2.2.stop rfl rfl rfl rfl fun _ _ _ _ _ => rfl⟩
  | reply c r' p =>
    simp only [World.ahead] at hy
    split at hy
    · rename_i a k ha hk
      have land (w₁ : World G) (e : w₁.runs = w.runs) (v) : ∀ r ∈ (MoveOutcome.rest w μ s (w₁.land c r' p (heard a r' p v) k)).support,
          Tracks (L.note (.reply c r' p) r.1) r.2.1 := by
        intro r hr
        cases k with
        | send s' k =>
          cases (PMF.mem_support_pure_iff ..).1 hr
          obtain ⟨n₁, n₂, n₃, n₄⟩ := note_reply L c r' p (.sent (s'.body (w₁.own (heard a r' p v))))
          obtain ⟨ne, eq⟩ := (h.2.2 c a ha).2.1 (hears_wait ha hk)
          have q : ((s', s'.body (w₁.own (heard a r' p v))) :: a.log).reverse.tail.map (·.2) =
              (L.note (.reply c r' p) (.sent (s'.body (w₁.own (heard a r' p v))))).sent c := by
            rw [n₃, ← eq, List.reverse_cons, List.tail_append_of_ne_nil (by simpa using ne), List.map_append]; rfl
          exact h.set ha (b := { heard a r' p v with wait := some k, log := (s', s'.body (w₁.own (heard a r' p v))) :: a.log }) (by rw [← e]; rfl) rfl n₁ n₂
            ⟨q ▸ List.prefix_rfl, fun _ => ⟨nofun, q⟩, n₄ ▸ (h.2.2 c a ha).2.2.next (hears_wait ha hk) ne ..⟩
        | done κ => exact h.ended r.1 ha (b := { heard a r' p v with result := some κ }) ((rest_runs r hr).trans (by rw [← e])) rfl rfl rfl ((h.2.2 c a ha).2.2.took (hears_wait ha hk) r' p v)
        | fail => cases (PMF.mem_support_pure_iff ..).1 hr; exact h.ended _ ha (b := heard a r' p v) (by rw [← e]) rfl rfl rfl ((h.2.2 c a ha).2.2.took (hears_wait ha hk) r' p v)
        | ask x _ => exact x.elim
      obtain ⟨w₁, h₁, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      split_ifs at hy <;>
      · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
        exact land w₁ (draw_keeps h₁).1 v r hr
    · rename_i a x ha _
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact h.ended x ha rfl rfl rfl rfl ⟨rfl, fun _ _ _ _ _ => rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hr
      exact h
theorem records : Records := fun G α U μ J F F' p s plain steady start => by
  have first : Tracks ({} : Rec G) World.empty := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩
  have walk (R : ℝ≥0∞ → ℝ≥0∞ → Prop) (mean : ∀ {β : Type} (q : PMF β) (f f' : β → ℝ≥0∞), (∀ b ∈ q.support, R (f b) (f' b)) → R (avg q f) (avg q f'))
      (last : ∀ a L z, J z → Tracks L z.1 → R (F a z) (F' (a, L) z)) :
      ∀ L z, J z → Tracks L z.1 → R (val (step Task.plan μ) F p z) (val (step Task.plan μ) F' (recorded p L) z) := by
    induction p with
    | ret a => intro L z j t; rw [show recorded (.ret a) L = .ret (a, L) from rfl, val_ret, val_ret]; exact last a L z j t
    | draw q k ih =>
      intro L z j t
      rw [show recorded (.draw q k) L = .draw q fun b => recorded (k b) L from rfl, val_draw, val_draw]
      exact mean _ _ _ fun b _ => ih b L z j t
    | ask x k ih =>
      intro L z j t
      rw [show recorded (.ask x k) L = .ask x fun y => recorded (k y) (L.note x y) from rfl, val_ask, val_ask]
      exact mean _ _ _ fun r hr => ih r.1 _ r.2 (steady x z j r hr) (tracks_step plain x t r hr)
  exact ⟨fun h => walk (· ≤ ·) (fun _ _ _ u => avg_le_avg u) h _ _ start first, fun h => walk (· ≥ ·) (fun _ _ _ u => avg_le_avg u) h _ _ start first⟩
end MoulinMajority.Sealed.Identify.Miss
