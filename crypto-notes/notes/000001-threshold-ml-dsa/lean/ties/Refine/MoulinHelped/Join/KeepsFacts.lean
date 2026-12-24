import Refine.MoulinHelped.Join.KeepsStop
open MoulinHelped
/-! # What a reply does, read on the session's step -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {k : Kit G} {X : Tables}
  {M n : ℕ} {w : World G} {t : Count × List (Seen G)}
  {s : OnState G} {ch : Pick} {u : Fin 2 → Fin 64 → Fin 256}

/-- Each halt of the step meets S. -/
def Halts {α : Type} (X : Tables) (S : Halt → Prop) (p : Prg α) : Prop := ∀ L e L', next X p.run L = .done (.error e) L' → S e
section
variable {α β : Type} {S : Halt → Prop}
theorem halts_pure (a : α) : Halts X S (pure a) := fun _ _ _ h => nomatch h
theorem halts_query (q : Query) : Halts X S (query q) := fun _ _ _ h => by cases q <;> cases h
theorem halts_need (p : Prop) [Decidable p] {e} (h : S e) : Halts X S (need p e) := fun L _ _ u => by
  rw [(endsP_need p e L).2] at u; split at u <;> cases u; exact h
theorem halts_bind {x : Prg α} {g : α → Prg β} (hx : Halts X S x) (hg : ∀ a, Halts X S (g a)) : Halts X S (x >>= g) := fun L e L' u => by
  rw [next_prg_bind] at u
  rcases v : next X x.run L with ⟨e' | a, L₁⟩ | _ <;> rw [v] at u
  · cases u; exact hx _ _ _ v
  · exact hg a _ _ _ u
  · cases u
theorem halts_map {x : Prg α} (g : α → β) (hx : Halts X S x) : Halts X S (g <$> x) := by
  rw [map_eq_pure_bind]; exact halts_bind hx fun _ => halts_pure _
theorem halts_seq {x : Prg (α → β)} {y : Prg α} (hx : Halts X S x) (hy : Halts X S y) : Halts X S (x <*> y) := by
  rw [seq_eq_bind_map]; exact halts_bind hx fun _ => halts_map _ hy
theorem halts_mapM {g : α → Prg β} (hg : ∀ a, Halts X S (g a)) : ∀ l : List α, Halts X S (l.mapM g)
  | [] => halts_pure _
  | a :: l => by rw [List.mapM_cons]; exact halts_bind (hg a) fun _ => halts_bind (halts_mapM hg l) fun _ => halts_pure _
theorem halts_each : ∀ (n : ℕ) (g : Fin n → Prg α), (∀ i, Halts X S (g i)) → Halts X S (each n g)
  | 0, _, _ => halts_pure _
  | n + 1, _, h => halts_bind (h 0) fun _ => halts_bind (halts_each n _ fun i => h i.succ) fun _ => halts_pure _
theorem halts_arc (H : Here G) (o i j) : Halts X S (H.arc o i j) := by
  unfold Here.arc
  refine halts_bind (halts_mapM (fun u => halts_seq (halts_map _ ?_) ?_) _) fun _ => halts_pure _ <;> dsimp only <;> split_ifs <;>
    first | exact halts_pure _ | exact halts_map _ (halts_query _) | (split; exacts [halts_map _ (halts_query _), halts_pure _])
end
/-- Past its tests a reply halts only on a ciphertext of a wrong form. -/
theorem tail_halts (K : Kem) (y : Landing G) (H : Here G) : Halts X (· = .malformed) ((Here.takeTail K y).run H) := by
  unfold Here.takeTail
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift, LawfulMonad.bind_assoc, StateT.run_set, StateT.run_pure]
  refine halts_bind ?_ fun _ => halts_bind ?_ fun _ => halts_bind ?_ fun _ => halts_bind ?_ fun _ => halts_pure _ <;> split_ifs <;>
    try exact halts_pure _
  · unfold Here.keyed
    dsimp only
    split <;> exact halts_bind (by first | exact halts_pure _ | exact halts_map _ (halts_query _)) fun _ =>
      halts_bind (halts_mapM (fun ⟨⟨_, _⟩, _⟩ => halts_bind (halts_need _ rfl) fun _ => halts_bind (halts_query _) fun _ =>
        halts_bind (halts_query _) fun _ => halts_bind (halts_query _) fun _ => halts_pure _) _) fun _ =>
      halts_bind (halts_mapM (fun _ => halts_map _ (halts_query _)) _) fun _ => halts_pure _
  · exact halts_mapM (fun _ => halts_seq (halts_map _ (halts_arc _ _ _ _)) (halts_arc _ _ _ _)) _
  · exact halts_mapM (fun ⟨_, _⟩ => halts_map _ (halts_each _ _ fun _ => halts_query _)) _
  · exact halts_bind (halts_query _) fun _ => halts_map _ (halts_each _ _ fun _ => halts_query _)
/-- A false tag ends key generation and resharing in silence, and other sessions with a complaint. -/
theorem take0_kinds {β : Type} (K : Kem) (H : Here G) (c q : Bytes) {g : Broadcast G × (Party G → MoulinMajority.Vals) → Run G β}
    (hg : ∀ y (H' : Here G) L, H'.l.task = H.l.task → ∀ e L', next X (Run.prog (g y) H') L = .done (.error e) L' → ∃ w, e = .failed w) {L e L'}
    (h : next X (Run.prog (Here.take0 K c q >>= g) H) L = .done (.error e) L') :
    Mute e ∨ (∃ w, e = .failed w) ∨ e = .falseTag ∧ H.l.task.attempts = 0 ∨ e = .blame ∧ H.l.task.attempts ≠ 0 := by
  obtain ⟨e₀, L₀, u, -, took⟩ := Filing.take0_leads (X := X) K (H := H) c q L
  rw [next_run_bind, u] at h
  rcases e₀ with e₀ | ⟨y, H'⟩
  swap
  · exact .inr (.inl (hg y H' L₀ (took y H' rfl).t e L' h))
  cases h
  unfold Here.take0 at u
  rw [next_run_bind, takeHead_eq] at u
  rcases tests_cases X H c q with ⟨e', m, v⟩ | ⟨x, bad, -, v⟩ <;> rw [v] at u
  · cases u; exact .inl m
  rw [(headRest_ends X c H x bad L).2] at u
  by_cases h1 : headT2 X c H x
  · rw [headOut_t2 X c H x bad L h1] at u; cases u; exact .inr (.inl ⟨_, rfl⟩)
  rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
  · rw [headOut_ok X c H x bad L h1 hm] at u; exact .inl (.inl (tail_halts K _ _ _ _ _ u))
  rw [headOut_t4 X c H x bad L j h1 hm] at u
  split_ifs at u with v <;> cases u
  exacts [.inr (.inr (.inl ⟨rfl, v⟩)), .inr (.inr (.inr ⟨rfl, v⟩))]

/-- What the relay shows of the game's answer m. -/
def relayShows (r : Seen G) (served : Bool) (m : Option Bytes) : Option Bytes :=
  if Keying r.task ∧ m.any (·.length = 1) then none else if ¬ served ∧ ¬ m.any (·.length = 1) then m.map fun _ => [] else m
def servedBy (X : Tables) (r : Seen G) (id y : Bytes) : Bool := let attempts := ((part r.task 2).headD 0).val
  let audits := if part r.task 1 = [4] then max 4 (attempts / 4) else attempts
  if r.replies = 2 ∧ ¬ r.online ∧ ¬ Keying r.task then
    decide (Served (X.call (.g (label "audit") (encode [id, (unframe y).1.drop ((unframe y).1.length - 64)]))) audits (attempts + audits) 0) else true
def idBy (X : Tables) (r : Seen G) (y : Bytes) : Bytes := r.id.getD (List.ofFn (X.call (.hash (sessionInput r.task y))))
def seenBy (X : Tables) (r : Seen G) (y : Bytes) (m : Option Bytes) : Seen G := let served := servedBy X r (idBy X r y) y
  if (relayShows r served m).isSome then { r with replies := r.replies + 1, id := idBy X r y, dropped := !served } else r
theorem real_fn (g : Fun) (f : Feed) : realAt k X ch (.fn g) s f = (X.call g, s, f) := by unfold realAt; rw [wire_fn]; rfl
theorem relay_reply {c : ℕ} {y : Bytes} {r : Seen G} (hr : t.2[c]? = some r) (h : y.length < 2 ^ 60 ∧ ¬ r.dropped) (f : Feed) :
    relayAt k X ch (.reply c y) t s f = if r.id = none ∧ ∃ e' ∈ t.2, e'.party = r.party ∧ e'.id = some (idBy X r y) then
      ((none, t.1, t.2.set c { r with dropped := true }), s, f) else
      let g := wireAt k X ch (.reply c (unframe y).1 (unframe y).2) (hedged s 3).1.1 ((hedged s 3).1.2.2, (hedged s 3).2) f
      ((relayShows r (servedBy X r (idBy X r y) y) g.1, t.1,
        if r.online then r.answered c (unframe y).1 g.1 t.2 else t.2.set c (seenBy X r y g.1)), joined g.2.1, g.2.2) := by
  obtain ⟨a, b⟩ := t
  unfold relayAt
  simp only [relayed] at hr ⊢
  simp only [hr, if_pos h]
  have e1 : runC ch (realAt k X ch) (r.id.elim (List.ofFn <$> call (ByteMove.fn (G := G) (.hash (sessionInput r.task y)))) pure) s f = (idBy X r y, s, f) := by
    unfold idBy
    cases r.id
    · show (let z := realAt k X ch (.fn (.hash (sessionInput r.task y))) s f; (List.ofFn z.1, z.2)) = _
      rw [real_fn]; rfl
    · rfl
  rw [Msg.runC_bind, e1]
  dsimp only
  split
  · rfl
  rw [Msg.runC_bind]
  have e3 : runC ch (realAt k X ch) (if r.replies = 2 ∧ ¬ r.online ∧ ¬ Keying r.task then
      (fun a => decide (Served a (if part r.task 1 = [4] then max 4 (((part r.task 2).headD 0).val / 4) else ((part r.task 2).headD 0).val)
        (((part r.task 2).headD 0).val + if part r.task 1 = [4] then max 4 (((part r.task 2).headD 0).val / 4) else ((part r.task 2).headD 0).val) 0)) <$>
        (call (ByteMove.fn (.g (label "audit") (encode [idBy X r y, (unframe y).1.drop ((unframe y).1.length - 64)]))) : Prog (ByteMove G) ByteMove.Reply MoulinHelped.Stream)
      else pure true) s f = (servedBy X r (idBy X r y) y, s, f) := by
    unfold servedBy
    dsimp only
    split
    · show (let z := realAt k X ch (.fn (.g _ _)) s f; (_, z.2)) = _
      rw [real_fn]
    · rfl
  rw [e3]
  show (let g := realAt k X ch (.reply c (unframe y).1 (unframe y).2) (hedged s 3) f; let o := relayShows r (servedBy X r (idBy X r y) y) g.1
    ((o, a, if r.online then r.answered c (unframe y).1 g.1 b else if o.isSome then b.set c { r with replies := r.replies + 1, id := idBy X r y, dropped := !servedBy X r (idBy X r y) y } else b), g.2)) = _
  unfold realAt seenBy
  dsimp only
  generalize relayShows r _ _ = o
  cases o
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, set_same hr]
  · rfl

theorem filter_place {α : Type} (p : α → Bool) : ∀ (l : List α) (i : ℕ) (y : α), l[i]? = some y → p y → (l.filter p)[(l.take i).countP p]? = some y
  | a :: l, 0, y, h, u => by cases h; simp [u]
  | a :: l, i + 1, y, h, u => by
    have := filter_place p l i y h u
    by_cases v : p a <;> simp [v, this]
/-- A joined link past its commit point, with the run at which it points. -/
theorem Joined.late {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {K c p} (h : Joined K ready s c p) {l i a} (hl : s.1.1.links[c]? = some l)
    (hi : l.runBelow = .inr i) (ha : s.1.2.2.2.runs[i]? = some a) (ht : l.task.attempts = 0) : 2 ≤ l.n ∧ ∃ keep, LateIs a p.H keep := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, u, -, -, v, -⟩, -⟩ | ⟨_, keep, _, _, ⟨_, _, _, _, _, u, -, -, v, z, y, m⟩, -⟩ | ⟨_, _, -, ⟨_, _, _, _, _, u, -, -, v, -⟩, -⟩ |
      ⟨rfl, _, -, _, _, _, _, u, -, -, v, -, -, -, -, q, -⟩ <;> cases hl.symm.trans u <;> cases hi.symm.trans v
  · cases ha.symm.trans z
    exact ⟨m.2.2.2.2.2.1, keep, y⟩
  · exact absurd ht q.2.2.2.2.1
theorem Joined.late' {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {K c p} (h : Joined K ready s c p) {l i} (hl : s.1.1.links[c]? = some l)
    (hi : l.runBelow = .inr i) : 2 ≤ l.n ∧ l.task.slots = 0 := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, u, -, -, v, -⟩, -⟩ | ⟨_, keep, _, _, ⟨_, _, _, _, _, u, hS, -, v, z, y, m⟩, -⟩ | ⟨_, _, -, ⟨_, _, _, _, _, u, -, -, v, -⟩, -⟩ |
      ⟨rfl, _, -, _, _, _, _, u, -, -, v, -, -, -, -, q, -⟩ <;> cases hl.symm.trans u <;> cases hi.symm.trans v
  exacts [⟨m.2.2.2.2.2.1, hS.t ▸ y.k0⟩, ⟨by omega, q.2.2.2.1⟩]
/-- A packed batch passes its commit point at reply 18, at a party that holds outputs. -/
theorem Joined.passes {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {K c p} (h : Joined K ready s c p) {l} (hl : s.1.1.links[c]? = some l)
    (hk : l.task.slots ≠ 0) (d : Passing s.1.2.2 l) : l.n = 17 ∧ ¬ l.party ∈ l.task.parties \ l.task.holders := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, u, -, -, v, a, -, b, -, -, -, m, -⟩, -⟩ | ⟨_, keep, _, _, ⟨_, _, _, _, _, u, hS, -, v, z, y, m⟩, -⟩ |
      ⟨_, _, -, ⟨_, _, _, _, _, u, -, -, v, a, -, b, -, -, -, m, -⟩, -⟩ | ⟨rfl, _, -, _, _, _, _, u, -, -, -, -, -, -, -, q, -⟩ <;> cases hl.symm.trans u
  rotate_right
  · exact absurd q.2.2.2.1 hk
  rotate_left
  · exact absurd (hS.t ▸ y.k0) hk
  all_goals
    obtain ⟨a', kf, r, lst, κ, q1, q2, q3⟩ := d _ v
    cases a.symm.trans q1; cases b.symm.trans q2
    have := (m r lst).2
    rw [q3] at this
    exact ⟨by have := this.2.2.2.1 hk; omega, this.2.2.1⟩
theorem Joined.party {δ : Type} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {K c p} (h : Joined K ready s c p) {l} (hl : s.1.1.links[c]? = some l)
    (hi : l.runBelow.isLeft) : l.attempts = 0 ∧ l.party ∈ l.task.partyList ++ l.task.receiverList := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, u, -, -, -, m⟩, -⟩ | ⟨_, keep, _, _, ⟨_, _, _, _, _, u, -, -, v, -⟩, -⟩ | ⟨_, _, -, ⟨_, _, _, _, _, u, -, -, -, m⟩, -⟩ |
      ⟨rfl, _, -, _, _, _, _, u, -, -, v, -⟩ <;> cases hl.symm.trans u
  rotate_right
  · rw [v] at hi; cases hi
  · exact ⟨m.2.2.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · rw [v] at hi; cases hi
  · exact ⟨m.2.2.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
theorem parties_nodup {t : MoulinHelped.Task G} (h : t.Ok) : (t.partyList ++ t.receiverList).Nodup := by
  refine List.nodup_append.2 ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb e => ?_⟩
  subst e
  have o := h.1 ((Finset.mem_sort _).1 ha)
  have nw := (Finset.mem_sort _).1 hb
  rcases t with _ | _ | ⟨S, key, ρ⟩ <;> try exact absurd nw (Finset.notMem_empty _)
  exact h.2.2.2.1 ((Finset.mem_filter.1 nw).2.symm.trans (Finset.mem_filter.1 o).2)
end Refine.Helped
