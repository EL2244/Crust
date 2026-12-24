import MoulinTables.Proof.Two.RuledHosts

/-! # Two rounds: from the true vault to the vault with its record, and on to the signer of `Common/KeyOnly` -/
noncomputable section
namespace MoulinTables.Two.Ruled
open Common Common.KeyOnly Function Classical
open MoulinTables.Ruled (withHash look lookUp_eq look_mem Reads early_one early_all fill laidOn fill_mem pending guess_le fixed_open)
open scoped ENNReal
variable {p : Profile} {α : Type} {g : Bytes → Out} {key : Key} {N : Counts}

/-- The vault with its table held apart. -/
def apart (key : Key) (x : Ask p) (s : Vault p × MoulinTables.Ruled.Shifts' p.toProfile) : PMF (x.Reply × Vault p × MoulinTables.Ruled.Shifts' p.toProfile) :=
  (Vault.answer key x { s.1 with shifts := s.2 }).map fun r => (r.1, { r.2 with shifts := fun _ => none }, r.2.shifts)
theorem reads_apart : Reads (withHash g (apart (p := p) key)) := by
  rintro (x | x) V
  · exact .inl ⟨.pure (g x, V), fun T => by rw [withHash, PMF.pure_map]⟩
  by_cases h : ∃ κ l i, x = .plus κ l i
  · obtain ⟨κ, l, i, rfl⟩ := h
    refine .inr ⟨(κ, l, i), fun y => (y, { V with shifts := fun _ => none }), fun T => ?_⟩
    simp only [withHash, apart, Vault.answer, lookUp_eq, PMF.monad_map_eq_map, PMF.map_comp, comp_def]
  · refine .inl ⟨(apart key x (V, fun _ => none)).map fun r => (r.1, r.2.1), fun T => ?_⟩
    cases x
    case plus => exact (h ⟨_, _, _, rfl⟩).elim
    all_goals simp only [withHash, apart, Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map]
theorem vault_early (φ : α → ℝ≥0∞) (c : Code p α) (V : Vault p) (κ l) (xs : List Position) :
    mean (lawWith (withHash g (Vault.answer key)) c V) (φ ·.1) = mean (fill g key.pub V.shifts κ l xs 0) fun o =>
      mean (lawWith (withHash g (Vault.answer key)) c { V with shifts := laidOn V.shifts κ l 0 o }) (φ ·.1) := by
  have e (T) : mean (lawWith (withHash g (Vault.answer key)) c { V with shifts := T }) (φ ·.1) =
      mean (lawWith (withHash g (apart key)) c (V, T)) (φ ·.1) := by
    have := lawWith_abs (h := withHash g (apart key)) (h' := withHash g (Vault.answer key))
      (fun s : Vault p × MoulinTables.Ruled.Shifts' p.toProfile => ({ s.1 with shifts := s.2 } : Vault p)) (by
        rintro (x | x) s
        · rw [withHash, withHash, PMF.pure_map]
        · rw [withHash, withHash, apart, PMF.map_comp]; exact PMF.map_id _) c (V, T)
    exact (congrArg (mean · fun r => φ r.1) this).symm.trans (mean_map ..)
  refine (e V.shifts).trans ?_
  simp only [e]
  exact (early_all g key.pub reads_apart φ κ l c V xs 0 V.shifts)

theorem answer_plain {x : Ask p} (h : Plain x) (u : St p) (m) : Vault.answer key x { u.vault with shifts := u.seen.shifts, coins := m } =
    (u.other key x).map fun r => (r.1, { r.2.vault with shifts := r.2.seen.shifts, coins := m }) := by
  cases x
  case coin | complete => exact h.elim
  case plus κ l i =>
    simp only [St.other, plainAnswer, Vault.answer, lookUp_eq, PMF.monad_map_eq_map, PMF.map_comp, comp_def]; rfl
  all_goals simp only [St.other, plainAnswer, Vault.answer, bind, pure, PMF.monad_map_eq_map, PMF.map_bind, PMF.pure_map]; rfl
theorem other_gives {x : Ask p} (h : Plain x) {u : St p} {r} (hr : r ∈ (u.other key x).support) : Gives u.seen g key.pub x r.1 [] := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  cases x
  case coin | complete => exact h.elim
  case key =>
    rw [(PMF.mem_support_pure_iff ..).1 hz]
    show _ = none ∨ _ = some _
    dsimp only; split_ifs <;> simp
  case plus κ l i =>
    simp only [Vault.answer, lookUp_eq, PMF.monad_map_eq_map, PMF.map_comp, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact look_mem hw
  all_goals trivial

/-- Code that keeps the rules runs beside the true vault as beside the vault with its record, which is never lost. -/
theorem real_le (φ : α → ℝ≥0∞) (c : Code p α) (u : St p) (m) (n : ℕ) (keep : Keeps N.tries g key.pub c u.seen) (hc : Law.Calls (!Sum.isLeft ·) c n)
    (room : u.seen.calls + 2 * n < N.calls) (alive : ¬ u.lost) :
    mean (lawWith (withHash g (Vault.answer key)) c { u.vault with shifts := u.seen.shifts, coins := m }) (φ ·.1) ≤
      mean (lawWith (withHash g (eager g key N)) c (u, m)) fun r => if r.2.1.lost then 0 else φ r.1 := by
  induction c generalizing u m n with
  | ret a => simp only [lawWith, mean_pure, if_neg alive, le_refl]
  | draw q k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b u m n (keep b) (hc b hb) room alive
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with x | x
    · simp only [withHash, mean_pure]; exact ih _ u m n keep (hc.2 _) room alive
    have one : 1 ≤ n := hc.1
    have go : u.Goes N x := ⟨alive, keep.1, by omega⟩
    have more (s : Seen₂ p) (r o) (e : s = noteBoth u.seen x r o) : s.calls + 2 * (n - 1) < N.calls := by
      have := (calls_noteBoth u.seen x r o).2; rw [e]; omega
    by_cases pl : Plain x
    · rw [withHash, withHash, eager_plain pl go, answer_plain pl, mean_map, mean_map]
      refine mean_mono _ fun r hr => ?_
      obtain ⟨a, -, b, -⟩ := other_mem pl hr
      exact ih r.1 r.2 m _ (a ▸ keep.2 r.1 [] (other_gives pl hr)) (hc.2 _) (more _ _ _ a) (b ▸ alive)
    · cases x
      case coin j =>
        rw [withHash, withHash, eager_coin go, mean_map]
        simp only [Vault.answer, bind, pure, mean_bind, mean_pure]
        exact mean_mono _ fun κ _ => ih () (u.made j) _ _ (keep.2 () [] trivial) (hc.2 _) (more _ () [] rfl) alive
      case complete l =>
        rw [withHash, withHash, eager_complete go, St.closing, mean_map, mean_map]
        simp only [Vault.answer, pure, mean_pure]
        rw [vault_early φ _ _ (m l.coin) l l.positions]
        refine mean_mono _ fun o ho => le_trans (le_of_eq ?_) (ih _ (u.done l (m l.coin) o) m _ (keep.2 _ o ?_) (hc.2 _) (more _ (m l.coin) o rfl) alive)
        · have : (u.done l (m l.coin) o).seen.shifts = laidOn u.seen.shifts (m l.coin) l 0 o := funext fun z => by
            simp only [laidOn, Nat.zero_le, and_true, Nat.sub_zero]; rfl
          rw [this]; rfl
        · simpa only [Gives, zero_add] using fill_mem g key.pub _ _ o ho
      all_goals exact (pl trivial).elim

/-- The signer of `Common/KeyOnly` in its game, under the function `g`. -/
def signer (g : Bytes → Out) (key : Key) (N : Counts) (x : Ask p) (s : Option (Seen₂ p × Vault p) × List Bytes) :
    PMF (x.Reply × Option (Seen₂ p × Vault p) × List Bytes) := fixed (V := fun _ => Out) g (hostAll (ruled p N) N.caps key (.inr x) s)
theorem marks_stay (x : Bytes ⊕ Ask p) (s : St p × (Name → Toss)) (h : s.1.lost ∨ s.1.hit) :
    ∀ r ∈ (withHash g (eager g key N) x s).support, r.2.1.lost ∨ r.2.1.hit := by
  intro r hr
  rcases x with x | x
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  by_cases go : s.1.Goes N x
  · by_cases pl : Plain x
    · rw [withHash, eager_plain pl go] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨-, -, a, b, -⟩ := other_mem pl hy
      rwa [a, b]
    · cases x
      case coin => rw [withHash, eager_coin go] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
      case complete =>
        rw [withHash, eager_complete go] at hr
        obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        exact h.imp_right .inl
      all_goals exact (pl trivial).elim
  · rw [withHash, eager_no go] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl trivial
theorem signer_other (good : GoodKey key) {x : Ask p} (h : ∀ l, x ≠ .complete l) {s : Seen₂ p × Vault p} (go : Admits s.1 N x) (log) :
    signer g key N x (some s, log) = (plainAnswer key x s).map fun r => (r.1, some r.2, log) := by
  have e : ruledStep N key x (some s) = (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s) := by
    unfold ruledStep; dsimp only; rw [if_pos ⟨good, go⟩]; cases x <;> first | exact (h _ rfl).elim | rfl
  show fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (ruledStep N key x (some s)) log) = _
  simp only [e, serve_map, serve_sample, Functor.map_map, fixed_map, fixed_sample]
theorem plain_coins {x : Ask p} (h : Plain x) (u : St p) (m) : plainAnswer key x (u.seen, { u.vault with coins := m }) =
    (u.other key x).map fun r => (r.1, r.2.seen, { r.2.vault with coins := m }) := by
  cases x
  case coin | complete => exact h.elim
  all_goals simp only [St.other, plainAnswer, Vault.answer, bind, pure, PMF.monad_map_eq_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, comp_def]

/-- Until a coin is guessed, the vault with its record is this signer. -/
theorem eager_le (good : GoodKey key) (ψ : α → Seen₂ p → List Bytes → ℝ≥0∞) (c : Code p α) (u : St p) (m) (alive : ¬ (u.lost ∨ u.hit))
    (room : u.log.length ≤ 16 * u.seen.calls) :
    mean (lawWith (withHash g (eager g key N)) c (u, m)) (fun r => if r.2.1.lost ∨ r.2.1.hit then 0 else ψ r.1 r.2.1.seen r.2.1.log) ≤
      mean (lawWith (withHash g (signer g key N)) c (some (u.seen, { u.vault with coins := m }), u.log))
        fun r => r.2.1.elim 0 fun t => ψ r.1 t.1 r.2.2 := by
  have stop (c : Code p α) (s : St p × (Name → Toss)) (h : s.1.lost ∨ s.1.hit) : mean (lawWith (withHash g (eager g key N)) c s)
      (fun r => if r.2.1.lost ∨ r.2.1.hit then 0 else ψ r.1 r.2.1.seen r.2.1.log) = 0 :=
    le_zero_iff.1 (mean_le _ fun r hr => (if_pos (lawWith_inv (Inv := fun s => s.1.lost ∨ s.1.hit) marks_stay c h r hr)).le)
  induction c generalizing u m with
  | ret a => simp only [lawWith, mean_pure, if_neg alive, Option.elim_some, le_refl]
  | draw q k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b u m alive room
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with x | x
    · simp only [withHash, mean_pure]; exact ih _ u m alive room
    by_cases go : u.Goes N x
    swap
    · rw [withHash, eager_no go, mean_pure, stop _ _ (.inl trivial)]; exact zero_le
    by_cases pl : Plain x
    · rw [withHash, withHash, eager_plain pl go, signer_other good (by rintro l rfl; exact pl) go.2, plain_coins pl, mean_map, mean_map, mean_map]
      refine mean_mono _ fun r hr => ?_
      obtain ⟨a, -, b, b', d, -⟩ := other_mem pl hr
      exact d ▸ ih r.1 r.2 m (by rwa [b, b']) (by
        rw [d, a]; exact room.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (calls_noteBoth u.seen x r.1 []).1)))
    · cases x
      case coin j =>
        rw [withHash, withHash, eager_coin go, signer_other good (by rintro l ⟨⟩) go.2, mean_map, mean_map]
        simp only [plainAnswer, Vault.answer, bind, pure, PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure]
        exact mean_mono _ fun κ _ => ih () (u.made j) _ alive (by show _ ≤ 16 * (u.seen.calls + 1); exact room.trans (by omega))
      case complete l =>
        rw [withHash, withHash, eager_complete go, St.closing, mean_map, mean_map]
        by_cases hit : u.seen.Guessed (m l.coin) l
        · exact (mean_le _ fun o _ => (stop _ (u.done l (m l.coin) o, m) (.inr (Or.inr hit))).le).trans zero_le
        have len := go.2.1.2.2.1
        have e : signer g key N (.complete l) (some (u.seen, { u.vault with coins := m }), u.log) =
            (fill g key.pub u.seen.shifts (m l.coin) l l.positions 0).map fun o => (m l.coin,
              some (u.seen.note (.complete l) (m l.coin) o, { u.vault with coins := m }), List.replicate l.positions.length l.msg ++ u.log) := by
          show fixed (V := fun _ => Out) g (_ <$> Prog.serve _ (ruledStep N key (.complete l) (some _)) u.log) = _
          unfold ruledStep; dsimp only
          have o : fixed (V := fun _ => Out) g ((openSteps key.1.2 l l.positions).serve (answerAll N.caps key.pub.pk) u.log) = _ :=
            fixed_open g key.pub N.caps rfl (κ := m l.coin) (T := u.seen.shifts) l.positions 0 u.log
              (fun j => by_contra fun e => hit ⟨j, e⟩) (by have := go.2.2; show _ ≤ 16 * N.calls; omega)
          rw [if_pos ⟨good, go.2⟩, if_neg hit, serve_map, fixed_map, fixed_map, o, PMF.map_comp, PMF.map_comp]
          rfl
        rw [e, mean_map]
        exact mean_mono _ fun o _ => ih _ (u.done l (m l.coin) o) m (fun e => alive (e.imp_right (·.resolve_right hit))) (by
          show (_ ++ u.log).length ≤ 16 * (u.seen.calls + 1); rw [List.length_append, List.length_replicate]; omega)
      all_goals exact (pl trivial).elim

end MoulinTables.Two.Ruled
