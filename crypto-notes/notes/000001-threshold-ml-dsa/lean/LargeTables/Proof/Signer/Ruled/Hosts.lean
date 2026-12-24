import LargeTables.Proof.Signer.Ruled.Table
import MoulinCores.Proof.Redraw

/-! # The vault with its record under a fixed hash, and the chance that a coin is guessed -/
noncomputable section
namespace LargeTables.Signer.Ruled
open Common Common.KeyOnly Function Classical MoulinTables
open MoulinCores (Chal OneCell lawWith_late)
open scoped ENNReal
variable {p : Profile} {α : Type} (g : Bytes → Out) (key : Key) (N : Counts)

variable (p) in
/-- The record, the vault, two marks, the messages of opened attempts and the calls of `H₊`. The vault holds the coins that have shown. -/
structure St where
  seen : Seen₁ p := {}
  vault : Vault p := {}
  (lost hit : Prop := False)
  log : List Bytes := []
  asked : List (Guess p) := []
namespace St
variable (u : St p)
def made (n : Name) : St p := { u with seen := u.seen.note (.coin n) (), vault := { u.vault with shifts := u.seen.shifts } }
def done (l : Listing p) (κ : p.Toss) (o : MoulinTables.Drawn) : St p := { u with
  seen := u.seen.note (.complete l) κ o, vault := { u.vault with coins := update u.vault.coins l.coin κ }
  hit := u.hit ∨ u.seen.Guessed κ l, log := List.replicate l.positions.length l.msg ++ u.log }
def point : Ask p → List (Guess p) | .plus κ l _ => [(κ, l)] | _ => []
/-- The calls that read no coin. -/
def other (x : Ask p) : PMF (x.Reply × St p) :=
  (plainAnswer key x (u.seen, u.vault)).map fun r => (r.1, { u with seen := r.2.1, vault := r.2.2, asked := point x ++ u.asked })
def closing (l : Listing p) (κ : p.Toss) : PMF (St p) := (fill g key.pub u.seen.shifts κ l l.positions 0).map (u.done l κ)
def Goes (x : Ask p) : Prop := ¬ u.lost ∧ u.seen.Allows N x.use
end St
/-- Coins are drawn when they are made. -/
def eager (x : Ask p) (s : St p × (Name → p.Toss)) : PMF (x.Reply × St p × (Name → p.Toss)) :=
  if s.1.Goes N x then match x with
    | .coin n => (unif p.Toss).map fun κ => ((), s.1.made n, update s.2 n κ)
    | .complete l => (s.1.closing g key l (s.2 l.coin)).map fun u => (s.2 l.coin, u, s.2)
    | x => (s.1.other key x).map fun r => (r.1, r.2, s.2)
  else .pure (x.refuse, { s.1 with lost := True }, s.2)
/-- Coins are drawn when they show. -/
def lazy' (x : Ask p) (u : St p) : PMF (x.Reply × St p) :=
  if u.Goes N x then match x with
    | .coin n => .pure ((), u.made n)
    | .complete l => (unif p.Toss).bind fun κ => (u.closing g key l κ).map (κ, ·)
    | x => u.other key x
  else .pure (x.refuse, { u with lost := True })

/-- A call that is neither a new coin nor a complete list. -/
def Plain : Ask p → Prop | .coin _ | .complete _ => False | _ => True
variable {g key N}
theorem eager_plain {x : Ask p} (h : Plain x) {s} (go : s.1.Goes N x) : eager g key N x s = (s.1.other key x).map fun r => (r.1, r.2, s.2) := by
  unfold eager; rw [if_pos go]; cases x <;> first | exact h.elim | rfl
theorem lazy_plain {x : Ask p} (h : Plain x) {u} (go : u.Goes N x) : lazy' g key N x u = u.other key x := by
  unfold lazy'; rw [if_pos go]; cases x <;> first | exact h.elim | rfl
theorem eager_no {x : Ask p} {s} (go : ¬ s.1.Goes N x) : eager g key N x s = .pure (x.refuse, { s.1 with lost := True }, s.2) := by
  unfold eager; exact if_neg go
theorem lazy_no {x : Ask p} {u} (go : ¬ u.Goes N x) : lazy' g key N x u = .pure (x.refuse, { u with lost := True }) := by
  unfold lazy'; exact if_neg go
theorem eager_coin {n} {s : St p × (Name → p.Toss)} (go : s.1.Goes N (.coin n)) :
    eager g key N (.coin n) s = (unif p.Toss).map fun κ => ((), s.1.made n, update s.2 n κ) := if_pos go
theorem lazy_coin {n} {u : St p} (go : u.Goes N (.coin n)) : lazy' g key N (.coin n) u = .pure ((), u.made n) := if_pos go
theorem eager_complete {l} {s : St p × (Name → p.Toss)} (go : s.1.Goes N (.complete l)) :
    eager g key N (.complete l) s = (s.1.closing g key l (s.2 l.coin)).map fun u => (s.2 l.coin, u, s.2) := if_pos go
theorem lazy_complete {l} {u : St p} (go : u.Goes N (.complete l)) :
    lazy' g key N (.complete l) u = (unif p.Toss).bind fun κ => (u.closing g key l κ).map (κ, ·) := if_pos go
/-- What such a call changes. -/
theorem other_mem {x : Ask p} (h : Plain x) {u : St p} {r} (hr : r ∈ (u.other key x).support) :
    r.2.seen = u.seen.note x.use (x.up r.1) ∧ r.2.vault.coins = u.vault.coins ∧ r.2.lost = u.lost ∧ r.2.hit = u.hit ∧ r.2.log = u.log ∧
      r.2.asked = St.point x ++ u.asked := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  show z.2.coins = _
  cases x <;> simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.monad_map_eq_map,
    PMF.mem_support_map_iff] at hz
  case coin | complete => exact h.elim
  case key | number | verdict => rw [hz]
  case nonce => obtain ⟨_, -, _, -, rfl⟩ := hz; rfl
  case kit => obtain ⟨_, -, rfl⟩ := hz; rfl
  case commit => obtain ⟨_, -, rfl⟩ := hz; rfl
  case plus => obtain ⟨_, -, rfl⟩ := hz; rfl
theorem note_plain {x : Ask p} (h : Plain x) (s : Seen₁ p) (r) : (s.note x.use r).coins = s.coins ∧
    (∀ n, (s.note x.use r).lists n = none ↔ s.lists n = none) ∧ ∀ z, (s.note x.use r).shifts z ≠ none → (z.1, z.2.1) ∈ St.point x ∨ s.shifts z ≠ none := by
  cases x
  case coin | complete => exact h.elim
  case plus κ l i =>
    refine ⟨rfl, fun _ => .rfl, fun z e => ?_⟩
    by_cases n : z = (κ, l, i)
    · exact .inl (by simp [St.point, n])
    · exact .inr fun e' => e ((update_of_ne n ..).trans e')
  case verdict =>
    refine ⟨rfl, fun n => ?_, fun _ => .inr⟩
    simp only [Seen.note, Ask.use, Seen.after]
    split_ifs <;> simp
  all_goals exact ⟨rfl, fun _ => .rfl, fun _ => .inr⟩

/-- A complete list has a coin that was made, and `H₊` holds values at other lists only where it was called. -/
def Tidy (u : St p) : Prop := (∀ n, u.seen.lists n ≠ none → n ∈ u.seen.coins) ∧
  ∀ z : Point p, u.seen.lists z.2.1.coin = none → u.seen.shifts z ≠ none → (z.1, z.2.1) ∈ u.asked
theorem done_lists (u : St p) (l κ o n) : (u.done l κ o).seen.lists n = none ↔ n ≠ l.coin ∧ u.seen.lists n = none := by
  show update u.seen.lists l.coin _ n = none ↔ _
  rw [update_apply]; split_ifs with e <;> simp [e]
theorem tidy_lazy (x : Bytes ⊕ Ask p) (u : St p) (h : Tidy u) : ∀ r ∈ (withHash g (lazy' g key N) x u).support, Tidy r.2 := by
  intro r hr
  rcases x with x | x
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
  by_cases go : u.Goes N x
  · by_cases pl : Plain x
    · obtain ⟨a, -, -, -, -, b⟩ := other_mem (key := key) (u := u) pl (by rwa [withHash, lazy_plain pl go] at hr)
      obtain ⟨c, d, e⟩ := note_plain pl u.seen (x.up r.1)
      refine ⟨fun n t => ?_, fun z t t' => ?_⟩
      · rw [a] at t ⊢; rw [c]; exact h.1 n fun e => t ((d n).2 e)
      · rw [a] at t t'; rw [b, List.mem_append]; exact (e z t').imp_right (h.2 z ((d _).1 t))
    · cases x
      case coin n => rw [withHash, lazy_coin go] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨fun m t => .inr (h.1 m t), h.2⟩
      case complete l =>
        rw [withHash, lazy_complete go] at hr
        obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        refine ⟨fun n t => ?_, fun z t t' => ?_⟩
        · by_cases e : n = l.coin
          · exact e ▸ go.2.1.1
          · exact h.1 n fun e' => t ((done_lists ..).2 ⟨e, e'⟩)
        · obtain ⟨a, b⟩ := (done_lists ..).1 t
          exact h.2 z b fun e => t' ((if_neg fun e' => a (by rw [e'.2])).trans e)
      all_goals exact (pl trivial).elim
  · rw [withHash, lazy_no go] at hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h

/-- The coin that is made and has not shown is uniform. -/
def post (u : St p) (n : Name) : PMF p.Toss := if n ∈ u.seen.coins ∧ u.seen.lists n = none then unif p.Toss else .pure (u.vault.coins n)
theorem one_cell (x : Bytes ⊕ Ask p) (u : St p) (h : Tidy u) :
    ∃ a f, OneCell (withHash g (lazy' g key N)) (withHash g (eager g key N)) id post x u a f := by
  rcases x with x | x
  · exact ⟨0, _, .idle 0 (fun m => by rw [withHash, withHash, PMF.pure_map]) fun r hr b => by rw [(PMF.mem_support_pure_iff ..).1 hr]⟩
  by_cases go : u.Goes N x
  · by_cases pl : Plain x
    · refine ⟨0, _, .idle 0 (fun m => by rw [withHash, withHash, lazy_plain pl go, eager_plain pl go]; rfl) fun r hr b => ?_⟩
      obtain ⟨a, b', -⟩ := other_mem (key := key) (u := u) pl (by rwa [withHash, lazy_plain pl go] at hr)
      obtain ⟨c, d, -⟩ := note_plain pl u.seen (x.up r.1)
      simp only [post, a, b', c, d]
    · cases x
      case coin n =>
        have new : u.seen.lists n = none := by_contra fun e => go.2.1 (h.1 n e)
        refine ⟨n, fun _ => (unif p.Toss).map fun κ => ((), u.made n, κ), fun m => ?_, ?_, fun r hr b hb => ?_⟩
        · rw [withHash, eager_coin go, PMF.map_comp]; simp only [comp_def, id]; congr!
        · rw [PMF.bind_const, withHash, lazy_coin go, PMF.pure_bind, post, if_pos ⟨.inl rfl, new⟩]; rfl
        · rw [withHash, lazy_coin go] at hr
          rw [(PMF.mem_support_pure_iff ..).1 hr]
          exact if_congr (and_congr_left' ⟨fun e => e.resolve_left hb, .inr⟩) rfl rfl
      case complete l =>
        refine ⟨l.coin, fun κ => (u.closing g key l κ).map fun u => (κ, u, κ), fun m => ?_, ?_, fun r hr b hb => ?_⟩
        · rw [withHash, eager_complete go, PMF.map_comp]; simp [comp_def]
        · rw [withHash, lazy_complete go, post, if_pos ⟨go.2.1.1, go.2.1.2.1⟩, PMF.bind_bind]
          refine congrArg _ (funext fun κ => ?_)
          simp only [St.closing, PMF.map_comp, PMF.bind_map, comp_def]
          refine congrArg _ (funext fun o => ?_)
          rw [post, if_neg fun e => ((done_lists ..).1 e.2).1 rfl, PMF.pure_map]
          simp [St.done]
        · rw [withHash, lazy_complete go] at hr
          obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
          obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
          exact if_congr (and_congr_right' (by simp [done_lists, hb])) rfl (congrArg _ (update_of_ne hb ..))
      all_goals exact (pl trivial).elim
  · refine ⟨0, _, .idle 0 (fun m => ?_) fun r hr b => ?_⟩
    · rw [withHash, withHash, lazy_no go, eager_no go, PMF.pure_map]; rfl
    · rw [withHash, lazy_no go] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]; rfl

/-- The mark of a guess, and the risk of the pairs at lists that are not complete, with the further pairs e. -/
def risk (e : List (Guess p)) (u : St p) : ℝ≥0∞ := ind u.hit + pending (u.seen.lists · ≠ none) (e ++ u.asked) / Fintype.card p.Toss
/-- A call of H₊ names one of the pairs e. -/
def On (e : List (Guess p)) : Bytes ⊕ Ask p → Prop | .inr (.plus κ l _) => (κ, l) ∈ e | _ => True
theorem risk_step (e : List (Guess p)) (x : Bytes ⊕ Ask p) (hx : On e x) (u : St p) (h : Tidy u) :
    mean (withHash g (lazy' g key N) x u) (fun r => risk e r.2) ≤ risk e u := by
  rcases x with x | x
  · exact (mean_pure ..).le
  by_cases go : u.Goes N x
  · by_cases pl : Plain x
    · refine mean_le _ fun r hr => ?_
      obtain ⟨a, -, -, b, -, c⟩ := other_mem (key := key) (u := u) pl (by rwa [withHash, lazy_plain pl go] at hr)
      obtain ⟨-, d, -⟩ := note_plain pl u.seen (x.up r.1)
      have le : pending (r.2.seen.lists · ≠ none) (e ++ r.2.asked) ≤ pending (u.seen.lists · ≠ none) (e ++ u.asked) := by
        have same : pending (r.2.seen.lists · ≠ none) = pending (p := p) (u.seen.lists · ≠ none) := congrArg _ (funext fun n => by rw [a, ne_eq, d])
        rw [same, c]
        refine pending_mono fun z hz => ?_
        simp only [List.mem_append] at hz ⊢
        rcases hz with hz | hz | hz
        · exact .inl hz
        · cases x <;> simp only [St.point, List.not_mem_nil, List.mem_singleton] at hz
          exact .inl (hz ▸ hx)
        · exact .inr hz
      simp only [risk, b]
      gcongr
    · cases x
      case coin n => rw [withHash, lazy_coin go]; exact (mean_pure ..).le
      case complete l =>
        rw [withHash, lazy_complete go]
        have := guess_le u.seen.shifts (e ++ u.asked) l (done := (u.seen.lists · ≠ none)) (done' := fun n => ¬ (n ≠ l.coin ∧ u.seen.lists n = none))
          (not_not.2 go.2.1.2.1) (fun n e f => e.elim (· f.2) f.1) fun κ i t => List.mem_append_right _ (h.2 (κ, l, i) go.2.1.2.1 t)
        simp only [mean_bind, mean_map, St.closing, risk, ne_eq, done_lists]
        refine le_trans ?_ (add_le_add_right this _)
        rw [← add_assoc, ← mean_const (unif p.Toss) (ind u.hit), ← mean_add, ← mean_add_const]
        refine mean_mono _ fun κ _ => mean_le _ fun o _ => add_le_add_left (ind_or_le ..) _
      all_goals exact (pl trivial).elim
  · rw [withHash, lazy_no go, mean_pure]; exact le_rfl
/-- Code whose calls of H₊ name only the pairs e raises the risk by these pairs at most. -/
theorem risk_run (e : List (Guess p)) {c : Code p α} (hc : Only (On e) c) (u : St p) (h : Tidy u) :
    mean (lawWith (withHash g (lazy' g key N)) c u) (fun r => risk [] r.2) ≤ risk [] u + e.length * (1 / Fintype.card p.Toss) := by
  have run : mean (lawWith (withHash g (lazy' g key N)) c u) (fun r => risk e r.2) ≤ risk e u := by
    induction c generalizing u with
    | ret a => exact (mean_pure _ _).le
    | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hc b hb) u h)
    | ask x k ih =>
      exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hc.2 _) r.2 (tidy_lazy x u h r hr)).trans (risk_step e x hc.1 u h))
  refine le_trans (mean_mono _ fun r _ => ?_) (run.trans ?_)
  · simp only [risk]
    gcongr
    exact pending_mono fun z hz => List.mem_append_right _ hz
  · simp only [risk, List.nil_append, add_assoc, mul_one_div, ← ENNReal.add_div]
    gcongr
    exact_mod_cast pending_append ..

/-- **A coin is guessed with a chance of at most one over the number of its values for each marked call,** if each call makes code that names one pair at
most, and none if it is not marked. -/
theorem hit_le {X σ : Type} {Y : X → Type} (host : (x : X) → σ → Code p (Y x × σ)) (o : X → Bool)
    (one : ∀ x s, ∃ e : List (Guess p), e.length ≤ (o x).toNat ∧ Only (On e) (host x s)) {A : Prog X Y α} {n : ℕ} (hc : Law.Calls o A n) (s : σ) :
    mean (lawWith (withHash g (eager g key N)) (A.serve host s) ({}, default)) (fun r => ind r.2.1.hit) ≤ n * (1 / Fintype.card p.Toss) := by
  have start : Tidy ({} : St p) := ⟨fun _ e => (e rfl).elim, fun _ _ e => (e rfl).elim⟩
  have e := lawWith_late (pr := id) (post := post) Tidy tidy_lazy (one_cell (g := g) (key := key) (N := N)) (A.serve host s) {} (.pure default) start fun a => by
    rw [post, if_neg fun e => e.1]; exact MoulinCores.redraw_pure a default
  rw [PMF.pure_bind] at e
  calc _ = mean (lawWith (withHash g (lazy' g key N)) (A.serve host s) {}) fun r => ind r.2.hit := by
        have := congrArg (mean · fun r : (α × σ) × St p => ind r.2.hit) e
        simpa only [mean_map, id] using this
    _ ≤ mean (lawWith (withHash g (lazy' g key N)) (A.serve host s) {}) fun r => risk [] r.2 := mean_mono _ fun _ _ => le_self_add
    _ = mean (lawWith (under (withHash g (lazy' g key N)) host) A (s, {})) fun r => risk [] r.2.2 := mean_lawWith_serve ..
    _ ≤ _ := (mean_lawWith_le_calls (h := under (withHash g (lazy' g key N)) host) (δ := 1 / Fintype.card p.Toss) (s := (s, {})) (Ψ := fun z : σ × St p => risk [] z.2) (Inv := fun _ z => Tidy z.2)
        (fun x z _ _ h r hr => by
          obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact lawWith_inv tidy_lazy _ h y hy)
        (fun x z _ _ h => by
          obtain ⟨e, le, only⟩ := one x z.1
          rw [under, mean_map]
          refine (risk_run e only z.2 h).trans ?_
          gcongr) hc hc start).trans_eq (by simp [risk, pending, ind])

end LargeTables.Signer.Ruled
