import Ml87.Glaze.Joined.Proof.Engine.Sitting
-- A copy of `Glaze.Joined.Proof.Engine.Real` at the constants of ML-DSA-87.
/-! # The engine with shares kept back is the real engine below the late session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Mode World Crs Moves Outputs honest)
open MoulinUnaided.Engine (honestPart)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {μ : Mode (bare (setup Γ C))} {L L' : Type}

theorem acted_lift {pass} {x : Act (setup Γ C)} (h : ∀ c, x ≠ .pass c) (w) (l : L) :
    acted (rules r) s μ pass x w l = (acted (rules r) s μ (fun _ _ u => .pure (none, u)) x w ()).map fun y => (y.1, y.2.1, l) := by
  cases x with
  | start => simp only [acted]; split; exacts [by simp only [PMF.map_bind, PMF.map_comp]; rfl, sure_map rfl]
  | reply => simp only [acted, PMF.map_comp]; rfl
  | coin => simp only [acted, PMF.pure_map]; split_ifs <;> rfl
  | pass c => exact absurd rfl (h c)
  | look => exact sure_map rfl
/-- Two games with one engine below, and related states above it. -/
theorem carried_tied (hμ : Plain μ) {pass pass' seated seated'} {I : Desk Γ C → World (setup Γ C) → L → L' → Prop}
    (move : ∀ z z' w w' l l', I z w l l' → (∀ fed p tab, Seated r s z fed w p tab → Seated r s z' fed w' p tab) → z'.task = z.task → z'.seat = z.seat → I z' w' l l')
    (gate : ∀ z w l l' c a, I z w l l' → Gate w c a → Tied (fun u u' => u.1 = u'.1 ∧ I z w u.2 u'.2) (pass w a l) (pass' w a l'))
    (seat : ∀ z w l l' id c a, I z w l l' → w.runs[c]? = some a → Seats z id c a → I (z.sit id c a) w (seated (id, a.party, c, a.dg.1) w l) (seated' (id, a.party, c, a.dg.1) w l'))
    (x : Net Γ C) {z w l l'} (h : I z w l l') : Tied (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ I a.2.1 a.2.2.1 a.2.2.2 b.2.2.2)
      (carried r s μ pass seated x z w l) (carried r s μ pass' seated' x z w l') := by
  cases x with
  | crs => exact .pure ⟨rfl, rfl, rfl, h⟩
  | start j S n =>
    simp only [carried]
    rw [acted_lift (fun _ e => by cases e), acted_lift (l := l') (fun _ e => by cases e), PMF.map_comp, PMF.map_comp]
    exact .both _ fun y hy => ⟨rfl, rfl, rfl, move _ _ _ _ _ _ h (fun _ _ _ q => q.moves hμ (moves_acted hy) (fun _ _ e => by cases e; rfl) nofun) rfl rfl⟩
  | coin e d =>
    simp only [carried]
    rw [acted_lift (fun _ e => by cases e), acted_lift (l := l') (fun _ e => by cases e), PMF.map_comp, PMF.map_comp]
    exact .both _ fun y hy => ⟨rfl, rfl, rfl, move _ _ _ _ _ _ h (fun _ _ _ q => q.moves hμ (moves_acted hy) nofun nofun) rfl rfl⟩
  | pass c =>
    simp only [carried, acted]
    rcases w.runs[c]? with _ | a
    · exact .map (.pure ⟨rfl, rfl, rfl, h⟩)
    simp only [Option.elim_some]
    split
    swap; · exact .map (.pure ⟨rfl, rfl, rfl, h⟩)
    next g =>
    refine .map (.map ((gate _ _ _ _ c a h g).mono fun u _ u' _ t => ⟨t.1, rfl, by rw [t.1], ?_⟩))
    dsimp only; split
    · exact move _ _ _ _ _ _ t.2 (fun _ _ _ q => q.moves (μ := μ) hμ (.pass (v := ()) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) nofun nofun) rfl rfl
    · exact t.2
  | reply c x held =>
    simp only [carried]
    rcases ha : w.runs[c]? with _ | a
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    simp only [Option.elim_some]
    split
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    next out =>
    refine .both _ fun y hy => ⟨rfl, rfl, rfl, move _ _ _ _ _ _ h (fun _ _ _ q => ?_) (by unfold Desk.note; split <;> rfl) (by unfold Desk.note; split <;> rfl)⟩
    obtain ⟨hm, alive⟩ := moves_replied (ρ := rules r) (s := s) hy
    refine (q.moves hμ hm nofun fun c' a' t ha' => by cases t; cases ha.symm.trans ha'; exact out).note fun ⟨u, p⟩ => ?_
    obtain ⟨_, b, ha', hb, dg, alive⟩ := alive u
    cases ha.symm.trans ha'
    refine ⟨b, hb, by rw [dg, past_cons, p]; rfl, alive, fun y e => ?_⟩
    obtain ⟨_, _, -, ha', -, sat⟩ := q.seat y c e
    cases ha.symm.trans ha'
    have := sat.listed; omega
  | seat id c =>
    simp only [carried]
    rcases ha : w.runs[c]? with _ | a
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    simp only [Option.elim_some]
    split
    · next st => exact .pure ⟨rfl, rfl, rfl, seat _ _ _ _ _ _ _ h ha st⟩
    · exact .pure ⟨rfl, rfl, rfl, h⟩

theorem lodge_code {id v p} {l : Pools Γ} (u) (e : l id = some p) :
    lodge (code (id, v)) u l = if p.shares = none then (u v).map fun x => update l id (some { p with shares := some x }) else pure l := by
  simp only [lodge, decode_code, e, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some]

/-! ## The memos -/
def memoAt (p : Late Γ) (y : Sid × Party Γ.ρ) (n : ℕ) (u : ℕ → Quartet) : Memo Γ :=
  ⟨if y.2 ∈ p.taken then some (p.order.quartets, u) else none, y.2 ∈ p.sealed, (p.opened y.2).map (·.2), p.vouched y.2 ≠ none, (spoken p y.1 y.2).drop n⟩
def saidAt (p : Late Γ) (y : Sid × Party Γ.ρ) (n : ℕ) : Option (List (Run Γ)) := if y.2 ∈ p.taken then some ((spoken p y.1 y.2).take n) else none
def memoOf (l : Pools Γ) (fed : Feeds Γ) (tab : Table Γ) (y : Sid × Party Γ.ρ) : Memo Γ := (l y.1).elim {} fun p => memoAt p y (fed y).1 (tab y).1
def saidOf (l : Pools Γ) (fed : Feeds Γ) : Spoken Γ := fun y => (l y.1).bind fun p => saidAt p y (fed y).1
variable (r s) in
structure Stored (z : Desk Γ C) (fed : Feeds Γ) (w : World (setup Γ C)) (l : Pools Γ) (tab : Table Γ) (st : List (Outputs (setup Γ C))) : Prop where
  seated : Seated r s z fed w l tab
  shares : ∀ id, ∀ p ∈ l id, ∀ u ∈ p.shares, ∃ v, (∃ e ∈ st, e.told = code (id, v)) ∧ ∀ i ∈ p.set \ C, p.vouched i = some v ∧ (fed (id, i)).1 = 3 ∧ u i = (tab (id, i)).1
  store : ∀ e ∈ st, ∃ id v, e.told = code (α := Sid × Transcript Γ) (id, v) ∧ ∃ p ∈ l id, p.shares ≠ none
variable {z : Desk Γ C} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ} {st : List (Outputs (setup Γ C))} {id : Sid} {i : Party Γ.ρ} {p : Late Γ}
theorem Seated.admitted (h : Seated r s z fed w l tab) (e : l id = some p) : (i ∈ p.admitted ↔ z.seat (id, i) ≠ none) ∧ (i ∈ p.admitted → i ∈ p.set \ C) := by
  rcases t : z.task id with _ | t'
  · rw [h.idle id t] at e; cases e
  obtain ⟨_, e', u₁, -, -, -, -, u⟩ := h.pools id t' t
  cases e.symm.trans e'
  refine ⟨u i, fun q => ?_⟩
  obtain ⟨c, q⟩ := Option.ne_none_iff_exists'.1 ((u i).1 q)
  obtain ⟨_, a, -, ha, tk, sat⟩ := h.seat _ c q
  cases t.symm.trans tk
  exact u₁ ▸ (show a.party = i from sat.party) ▸ h.world.member (List.mem_of_getElem? ha)
theorem Tidy.silent (h : Tidy p) (q : i ∉ p.taken) (id) : OnEngine.spoken p id i = [] ∧ i ∉ p.sealed ∧ p.opened i = none ∧ p.vouched i = none := by
  have n : i ∉ p.sealed := fun u => q (h.sealed u)
  rcases h.spoken id i with u | ⟨x, u, -⟩
  · exact ⟨u.1, n, u.2.2⟩
  · exact absurd ((h.lines i).1 (by rw [u]; nofun)) n
theorem memoAt_silent (h : Tidy p) {y : Sid × Party Γ.ρ} (q : y.2 ∉ p.taken) (n u) : memoAt p y n u = {} := by
  obtain ⟨a, b, c, d⟩ := h.silent q y.1
  simp [memoAt, *]
/-- A change of the record that keeps what member `y.2` said. -/
theorem at_congr {p' : Late Γ} {y : Sid × Party Γ.ρ} (a : y.2 ∈ p'.taken ↔ y.2 ∈ p.taken) (b : y.2 ∈ p'.sealed ↔ y.2 ∈ p.sealed) (c : p'.order = p.order) (d : p'.lines y.2 = p.lines y.2)
    (e : p'.opened y.2 = p.opened y.2) (f : p'.vouched y.2 = p.vouched y.2) (n u) : memoAt p' y n u = memoAt p y n u ∧ saidAt p' y n = saidAt p y n := by
  simp only [memoAt, saidAt, spoken, *, and_self]
theorem of_update {p' : Late Γ} {fed' : Feeds Γ} {tab' : Table Γ} (hn : ∀ y : Sid × Party Γ.ρ, y.1 ≠ id → fed' y = fed y ∧ tab' y = tab y) {m : Sid × Party Γ.ρ → Memo Γ} {sp : Spoken Γ}
    (hm : ∀ y : Sid × Party Γ.ρ, y.1 ≠ id → m y = memoOf l fed tab y ∧ sp y = saidOf l fed y)
    (h : ∀ j, m (id, j) = memoAt p' (id, j) (fed' (id, j)).1 (tab' (id, j)).1 ∧ sp (id, j) = saidAt p' (id, j) (fed' (id, j)).1) :
    sp = saidOf (update l id (some p')) fed' ∧ m = memoOf (update l id (some p')) fed' tab' := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩ <;> by_cases e : y.1 = id
  · obtain ⟨_, j⟩ := y; subst e; simp only [saidOf, update_self, Option.bind_some, (h j).2]
  · simp only [saidOf, update_of_ne e, (hm y e).2, (hn y e).1]
  · obtain ⟨_, j⟩ := y; subst e; simp only [memoOf, update_self, Option.elim_some, (h j).1]
  · simp only [memoOf, update_of_ne e, (hm y e).1, (hn y e).1, (hn y e).2]
theorem Stored.update (h : Stored r s z fed w l tab st) {z' fed' w' tab' p'} (e : l id = some p ∨ l id = none ∧ p'.shares = none) (sh : p'.shares = p.shares) (set : p'.set = p.set)
    (vo : ∀ i, ∀ x ∈ p.vouched i, p'.vouched i = some x) (keep : ∀ y, (fed y).1 = 3 → (fed' y).1 = 3 ∧ tab' y = tab y)
    (q : Seated r s z' fed' w' (update l id (some p')) tab') : Stored r s z' fed' w' (update l id (some p')) tab' st := by
  refine ⟨q, fun id' p₁ e₁ u hu => ?_, fun x hx => ?_⟩
  · by_cases n : id' = id
    · subst n
      obtain rfl : p' = p₁ := by simpa using e₁
      obtain e | ⟨-, e⟩ := e
      swap; · rw [e] at hu; cases hu
      obtain ⟨v, a, b⟩ := h.shares _ p e u (sh ▸ hu)
      exact ⟨v, a, fun i hi => let ⟨b₁, b₂, b₃⟩ := b i (set ▸ hi); ⟨vo _ _ b₁, (keep _ b₂).1, (keep _ b₂).2 ▸ b₃⟩⟩
    · obtain ⟨v, a, b⟩ := h.shares _ p₁ ((update_of_ne n ..).symm.trans e₁) u hu
      exact ⟨v, a, fun i hi => let ⟨b₁, b₂, b₃⟩ := b i hi; ⟨b₁, (keep _ b₂).1, (keep _ b₂).2 ▸ b₃⟩⟩
  · obtain ⟨id', v, a, p₁, e₁, b⟩ := h.store x hx
    refine ⟨id', v, a, ?_⟩
    by_cases n : id' = id
    · subst n
      obtain e | ⟨e, -⟩ := e <;> rw [e] at e₁ <;> cases e₁
      exact ⟨_, update_self .., sh ▸ b⟩
    · exact ⟨p₁, (update_of_ne n ..).trans e₁, b⟩

/-! ## The pass and the seat -/
theorem follows_shares (e : l id = some p) (u) : Follows l (update l id (some { p with shares := u })) := by
  have := Follows.update (l := l) (id := id) (f := fun p => { p with shares := u }) fun p t => ⟨⟨t.1, t.2, t.3, t.4, t.5⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩
  rwa [e] at this
theorem stored_gate {c a} (h : Stored r s z fed w l tab st) (g : Gate w c a) : Tied (fun u u' => u.1 = u'.1 ∧ Stored r s z fed w u'.2.2 tab u.2 ∧ saidOf l fed = saidOf u'.2.2 fed ∧
    memoOf l fed tab = memoOf u'.2.2 fed tab) (stored r s w a st) (entered r s w a ((), l)) := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 g.2.2.1
  obtain ⟨id, p, v, -, -, tk, e, -, -, -, -, -, out, -⟩ := h.seated.ended g.1 hk
  obtain ⟨_, e', set, -⟩ := h.seated.pools id _ tk
  cases e.symm.trans e'
  simp only [stored, entered, World.entry, hk, out, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, honestPart, lodge_code _ e]
  have more {x} (hx : x ∈ st) {y} : x ∈ st ++ [y] := List.mem_append_left _ hx
  split
  · next none =>
    simp only [pure, PMF.pure_map]
    refine .pure ⟨rfl, ⟨h.seated.follows (follows_shares e _), fun id' p₁ e₁ u hu => ?_, fun x hx => ?_⟩, of_update (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) fun j => ?_⟩
    · by_cases n : id' = id
      · subst n
        dsimp only at e₁
        rw [update_self] at e₁
        cases e₁
        cases hu
        refine ⟨v, ⟨_, List.mem_append_right _ (.head _), rfl⟩, fun i hi => ?_⟩
        obtain ⟨-, a₁, a₂, a₃⟩ := h.seated.gate g hk out e (set ▸ hi)
        exact ⟨a₁, a₂, by beta_reduce; rw [a₃, if_pos (set ▸ hi)]; rfl⟩
      · obtain ⟨v, ⟨x, hx, a⟩, b⟩ := h.shares _ p₁ ((update_of_ne n ..).symm.trans e₁) u hu
        exact ⟨v, ⟨x, more hx, a⟩, b⟩
    · obtain hx | hx := List.mem_append.1 hx
      · obtain ⟨id', v', a, p₁, e₁, b⟩ := h.store x hx
        have n : id' ≠ id := by rintro rfl; cases e.symm.trans e₁; exact b none
        exact ⟨id', v', a, p₁, (update_of_ne n ..).trans e₁, b⟩
      · exact ⟨id, v, by rw [List.mem_singleton.1 hx], _, update_self .., nofun⟩
    · simp only [memoOf, saidOf, e, Option.elim_some, Option.bind_some]; exact ⟨rfl, rfl⟩
  · next some =>
    simp only [pure, PMF.pure_map]
    refine .pure ⟨rfl, ⟨h.seated, fun id' p₁ e₁ u hu => ?_, fun x hx => ?_⟩, rfl, rfl⟩
    · obtain ⟨v, ⟨x, hx, a⟩, b⟩ := h.shares _ p₁ e₁ u hu
      exact ⟨v, ⟨x, more hx, a⟩, b⟩
    · obtain hx | hx := List.mem_append.1 hx
      exacts [h.store x hx, ⟨id, v, by rw [List.mem_singleton.1 hx], p, e, some⟩]
theorem stored_sit (ok : Γ.OnLines) {c a} (h : Stored r s z fed w l tab st) (ha : w.runs[c]? = some a) (q : Seats z id c a) : let y : Seat Γ C := (id, a.party, c, a.dg.1)
    let tab' := update tab (id, a.party) (shares a, truth r s a)
    Stored r s (z.sit id c a) fed w (enrol y l) tab' st ∧ saidOf l fed = saidOf (enrol y l) fed ∧ memoOf l fed tab = memoOf (enrol y l) fed tab' := by
  intro y tab'
  have sat := h.seated.sit ok ha q
  obtain ⟨p, _, e, rfl, old, -, -, -, tidy, ad⟩ := h.seated.enrol ok ha q
  have un : a.party ∉ p.taken := fun u => (ad _).1 (tidy.taken u) q.2.1
  rw [e] at sat ⊢
  refine ⟨h.update (old.imp_right fun o => ⟨o.1, by rw [o.2]⟩) rfl rfl (fun _ _ h => h) (fun y n => ⟨n, update_of_ne ?_ ..⟩) sat,
    of_update (fun y n => ⟨rfl, ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) fun j => ?_⟩
  · rintro rfl; rw [h.seated.free _ q.2.1] at n; cases n
  · exact update_of_ne (by rintro rfl; exact n rfl) ..
  · have c (u) := at_congr (p := p) (p' := { p with admitted := p.admitted ∪ {a.party} }) (y := (id, j)) .rfl .rfl rfl rfl rfl rfl (fed (id, j)).1 u
    rw [(c _).1, (c 0).2]
    obtain o | ⟨o, o'⟩ := old
    · simp only [memoOf, saidOf, o, Option.elim_some, Option.bind_some, and_true]
      by_cases n : j = a.party
      · subst n; rw [memoAt_silent tidy un, memoAt_silent tidy un]
      · rw [show tab' (id, j) = tab (id, j) from update_of_ne (by simpa using n) ..]
    · have un : j ∉ p.taken := by rw [o']; exact notMem_empty _
      simp only [memoOf, saidOf, o, Option.elim_none, Option.bind_none, memoAt_silent (y := (id, j)) tidy un, saidAt, if_neg un, and_self]

end Glaze.Game.Joined.OnEngine
