import KeyMoves.Proof.LeadPaths
import KeyMoves.Proof.SignerMovedProbe

/-! # The tests on working keys read only what acts and replies show -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k k' : ℕ → T.V} {s s' s₁ s₁' : State T} {tr tr' : List (State T)} {x : Act T} {p g : ℕ}

/-- What the tests on working keys read of a place. -/
structure Look (T : Sorts) where
  (seat : Option (Com T × ℕ)) (gen : Option (Genesis T)) (setups : T.Name → Option (Kind × Finset ℕ)) (works : T.Name → Option T.Name)
  (rows : ℕ → T.Name → Prop) (firsts : T.Name → Option ℕ)
def Setup.face (o : Option (Setup T)) : Option (Kind × Finset ℕ) := (o.filter (·.admitted)).map fun s => (s.kind, s.L)
def Local.look (y : Local T) (D : Design T) : Look T := ⟨y.seat, y.gen, Setup.face ∘ y.setups, Option.map (·.su) ∘ y.works,
  fun g su => D.H (.first g su) ∈ y.rows.map Prod.fst, Option.map (·.1) ∘ y.firsts⟩
theorem held_look (w : Working T) (j : ℕ) : w.Held D s g j ↔ ∃ p, w.K.line j = some (p, p) ∧ let y := (s.place p).look D
    y.seat = some (w.K, j) ∧ w.kind ≠ .pairs ∧ y.setups w.su = some (w.kind, w.L) ∧ ∃ G ∈ y.gen, G.key = g ∧
      (y.works w.kid = some w.su ∨ w.kid = G.kid ∧ w.kid = D.H (.first g w.su) ∧ y.rows g w.su) := by
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ <|
    exists_congr fun G => and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ <| and_congr_right fun _ => and_congr_right fun e => ?_
  · simp [Local.look, Setup.face, Option.filter_eq_some_iff, and_assoc]
  · simp [Local.look]
  · simp only [Local.look, ← e, List.lookup_isSome_iff, List.mem_map, beq_iff_eq]; simp only [eq_comm]
theorem test_look (e : ∀ p, (s.place p).look D = (s'.place p).look D) (w : Working T) (n : ℕ) : w.Test D s g n ↔ w.Test D s' g n := by
  rcases n with _ | _ | n <;> simp only [Working.Test, held_look, e]

/-- The acts that can change what the tests read. -/
def Act.turns : Act T → Bool
  | .enter .. | .bear .. | .keepFirst .. | .publish .. | .takeGenesis _ | .accept .. | .admit .. | .dropSetup .. | .holdBare .. | .holdPadded ..
  | .erase .. | .lose .. => true
  | _ => false
theorem Did.still (hH : Injective D.H) (d : Did D C k s x s₁) (hx : x.turns = false) :
    s₁.births = s.births ∧ s₁.gens = s.gens ∧ ∀ q, (s₁.place q).look D = (s.place q).look D := by
  cases d <;> first | exact ⟨rfl, rfl, fun _ => rfl⟩ | exact ⟨rfl, rfl, fun _ => put_keeps (·.look D) rfl⟩ | cases hx
  all_goals exact ⟨rfl, rfl, fun _ => put_keeps (·.look D) (by simp [Local.look, hH.eq_iff])⟩
theorem Trace.setup_named (hH : Injective D.H) (h : Trace D C k (s :: tr)) {K kind L heard list y}
    (e : (s.place p).setups (suOf D K kind L heard list) = some y) : y.kind = kind ∧ y.L = L := by
  obtain ⟨j, -, a⟩ := h.setup_held hH (.head _) e
  obtain ⟨q, n, r, list', a⟩ := h.took a
  obtain ⟨b, -, -, -, c⟩ := a.sets hH h rfl
  exact ⟨congrArg Setup.kind c, (congrArg Setup.L c).trans (congrArg Prod.fst b.sets)⟩

/-- Both states show the same logs, births and geneses, and the same to the tests. -/
structure Alike (D : Design T) (s s' : State T) : Prop where
  (logs : s.logs = s'.logs) (births : s.births = s'.births) (gens : s.gens = s'.gens) (look : ∀ p, (s.place p).look D = (s'.place p).look D)
theorem Alike.put (a : Alike D s s') {y y' : Local T} (e : y.look D = y'.look D) (q) : ((s.put p y).place q).look D = ((s'.put p y').place q).look D := by
  simp only [State.put_place]; split
  exacts [e, a.look q]
theorem Alike.step (hH : Injective D.H) (a : Alike D s s') (h : Trace D C k (s :: tr)) (h' : Trace D C k' (s' :: tr')) (d : Did D C k s x s₁)
    (d' : Did D C k' s' x s₁') (logs : s₁.logs = s₁'.logs) : Alike D s₁ s₁' := by
  cases hx : x.turns
  · obtain ⟨b₁, b₂, b₃⟩ := d.still hH hx
    obtain ⟨c₁, c₂, c₃⟩ := d'.still hH hx
    exact ⟨logs, by rw [b₁, c₁, a.births], by rw [b₂, c₂, a.gens], fun q => by rw [b₃, c₃, a.look]⟩
  have seat (p) : (s.place p).seat = (s'.place p).seat := congrArg Look.seat (a.look p)
  have gen (p) : (s.place p).gen = (s'.place p).gen := congrArg Look.gen (a.look p)
  have setups (p) : Setup.face ∘ (s.place p).setups = Setup.face ∘ (s'.place p).setups := congrArg Look.setups (a.look p)
  have works (p) : Option.map (·.su) ∘ (s.place p).works = Option.map (·.su) ∘ (s'.place p).works := congrArg Look.works (a.look p)
  have rows (p g su) : D.H (.first g su) ∈ (s.place p).rows.map Prod.fst ↔ D.H (.first g su) ∈ (s'.place p).rows.map Prod.fst :=
    (congrFun₂ (congrArg Look.rows (a.look p)) g su).to_iff
  have firsts (p) : Option.map (·.1) ∘ (s.place p).firsts = Option.map (·.1) ∘ (s'.place p).firsts := congrArg Look.firsts (a.look p)
  have put {p} {y y' : Local T} (e : y.look D = y'.look D) := a.put (p := p) e
  cases d with
  | bear => cases d'; exact ⟨logs, by simp only [a.births], a.gens, a.look⟩
  | publish => cases d'; exact ⟨logs, a.births, by simp only [a.gens], a.look⟩
  | enter => cases d'; exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, gen, setups, works, rows, firsts])⟩
  | erase => cases d'; exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, seat, gen])⟩
  | keepFirst _ e => cases d' with | keepFirst _ e' =>
    cases (a.births ▸ e).symm.trans e'
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, Option.map_some])⟩
  | genesisFirst e _ _ _ f =>
    cases d' with
    | genesisFirst e' => cases (a.gens ▸ e).symm.trans e'; exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, seat, setups, works, List.map])⟩
    | genesisLater e' _ _ _ f' => cases (a.gens ▸ e).symm.trans e'; exact (f' (by rw [← seat, f]; rfl)).elim
  | genesisLater e _ _ _ f =>
    cases d' with
    | genesisFirst e' _ _ _ f' => cases (a.gens ▸ e).symm.trans e'; exact (f (by rw [seat, f']; rfl)).elim
    | genesisLater e' => cases (a.gens ▸ e).symm.trans e'; exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, seat, setups, works, rows])⟩
  | accept => cases d' with | accept =>
    have := congrArg Logs.sigs logs
    simp only [State.sign_sigs, State.put_logs, a.logs, List.append_cancel_left_eq, List.map, List.cons.injEq, Prod.mk.injEq, hH.eq_iff,
      Word.claim.injEq] at this
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, this.1.2.2.2.2]; rfl)⟩
  | admit sits name e => cases d' with | admit sits' name' e' =>
    cases sits.seat.symm.trans ((seat _).trans sits'.seat)
    subst name name'
    obtain ⟨rfl, rfl⟩ := h.setup_named hH e
    obtain ⟨b, c⟩ := h'.setup_named hH e'
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, Setup.face, b, c]; rfl)⟩
  | dropSetup => cases d' with | dropSetup =>
    refine ⟨logs, a.births, a.gens, put ?_⟩
    simp only [Local.look, comp_update, seat, gen, setups, rows, firsts, Look.mk.injEq, true_and, and_true]
    funext kid
    have flip {su : T.Name} (o : Option (Work T)) : (o.filter (·.su ≠ su)).map (·.su) = (o.map (·.su)).filter (· ≠ su) := by
      cases o; exacts [rfl, apply_ite (Option.map Work.su) ..]
    exact (flip _).trans ((congrArg _ (congrFun (works _) kid)).trans (flip _).symm)
  | holdBare m _ _ _ name => cases d' with | holdBare m' _ _ _ name' =>
    cases m.seat.symm.trans ((seat _).trans m'.seat)
    cases m.gen.symm.trans ((gen _).trans m'.gen)
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, name, name'])⟩
  | holdPadded _ _ _ _ _ _ _ name => cases d' with | holdPadded _ _ _ _ _ _ _ name' =>
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, name, name'])⟩
  | lose => cases d' with | lose =>
    have names {R n : T.Name} (l : List (T.Name × Stored T)) : n ∈ (l.filter (·.1 ≠ R)).map Prod.fst ↔ n ∈ l.map Prod.fst ∧ n ≠ R := by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨y, ⟨a, b⟩, c⟩ => ⟨⟨y, a, c⟩, c ▸ b⟩, fun ⟨⟨y, a, c⟩, b⟩ => ⟨y, ⟨a, c ▸ b⟩, c⟩⟩
    exact ⟨logs, a.births, a.gens, put (by simp only [Local.look, comp_update, seat, gen, setups, works, rows, firsts, names])⟩
  | _ => cases hx

variable (D C) in
/-- These acts, the newest first, can have these replies and lead to this state. -/
inductive Seen : List (Act T × Reply T) → State T × (ℕ → T.V) → Prop
  | start : Seen [] ({}, 0)
  | step {l z x a z'} : Seen l z → TabCan (keyed (real D C) x z) (a, z') → Seen ((x, a) :: l) z'
theorem Seen.reached {l z} (h : Seen D C l z) : Reached D C z := by
  induction h with
  | start => exact ⟨[], .start⟩
  | step _ e ih => exact (ih.keyed e.leads).1
theorem Seen.alike (hH : Injective D.H) {l z z'} (h : Seen D C l z) (h' : Seen D C l z') : Alike D z.1 z'.1 := by
  induction h generalizing z' with
  | start => cases h'; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | step b e ih =>
    cases h' with | step b' e' =>
    obtain ⟨tr, c⟩ := b.reached
    obtain ⟨tr', c'⟩ := b'.reached
    rcases leads_keyed e.leads with ⟨f, -⟩ | ⟨o, f, -, m, n⟩ <;> rcases leads_keyed e'.leads with ⟨f', -⟩ | ⟨o', f', -, m', n'⟩
    · cases f; cases f'; exact ih b'
    · cases f; cases f'
    · cases f'; cases f
    · exact (ih b').step hH (c.rekey m) (c'.rekey m') (Can.did n.can) (Can.did n'.can) (Prod.mk.inj (Option.some.inj (f.symm.trans f'))).2
theorem Seen.test (hH : Injective D.H) {l z} (h : Seen D C l z) (w : Working T) (n : ℕ) : (∃ z', Seen D C l z' ∧ w.Test D z'.1 g n) ↔ w.Test D z.1 g n :=
  ⟨fun ⟨_, a, b⟩ => (test_look (a.alike hH h).look w n).1 b, fun b => ⟨z, h, b⟩⟩

end KeyMoves
