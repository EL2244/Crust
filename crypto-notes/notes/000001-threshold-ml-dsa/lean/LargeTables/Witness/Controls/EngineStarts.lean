import LargeTables.Witness.Controls.EngineWalk

/-! # Controls for the engine: the first two rounds with their states, and the run behind the simulator -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof
open scoped ENNReal
variable {G : Setting} [Unique G.H] [Unique G.Rg] {P : G.Program} {X : G.Profile}

/-- Both rounds, where the slices of round 2 read its message. The result is the note. -/
def opening (t₀ : G.Table) (ρ : G.Rg) (l : G.Stored ρ) (y : G.H → G.P ρ) (ask : G.Dg → G.Name) (sl : G.Sent → G.Pts) : Prog G.Call (Call.Ans G) G.Sent := do
  let m ← peek t₀ ρ l y default ask 0
  call (R := Call.Ans G) (Call.reply default 1 (.slices 0 (sl m.2)))
variable {t₀ : G.Table} {ρ : G.Rg} {l : G.Stored ρ} {y : G.H → G.P ρ} {ask : G.Dg → G.Name} {sl : G.Sent → G.Pts}
theorem opening_real (h : Short P) (hX : ∀ a, X (ask a) = some ⟨P, fun _ => a⟩) {given}
    (hg : ∀ ρ' x, P.given default (Store.put (fun _ _ => none) ρ l y) (fun _ _ _ => none) ρ' x = some (given ρ' x)) (t₁) :
    ∀ r ∈ (lawWith (host ∅ X) (opening t₀ ρ l y ask sl) ({ parties := { hid := t₁ } }, fun _ => none)).support, ∃ t rid note,
      let L := at' P rid 0 given 2 (fun ρ x => if P.slice x = 2 then sl (both P default t rid 0 given).2 ρ x else 0) [] rid note 0
      r.1 = L.message t default ∧ Here r.2.1 t L ∧ ∀ i g e, r.2.2 (Hash.chain i g e) = none := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  simp only [peek, lawWith_call_seq, host, under, engine, lawWith_pure, PMF.pure_map, PMF.pure_bind, Parties.fix, Option.isSome_some, notMem_empty,
    not_false_eq_true, and_self, if_true, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply, Option.getD_some, hX,
    Salts.draw, update_self, hg, implies_true, lawWith_call, Parties.begin, Parties.reply, Pi.zero_apply, zero_add, put_self, step_first h.depth.ge,
    PMF.mem_support_pure_iff, Option.map_some] at hx
  obtain ⟨a, -, b, hb, rfl⟩ := hx
  rw [lawWith_call] at hr
  have k {s : G.Real} {T e r} {L : G.Live} (hr : r ∈ (host ∅ X (.reply default 1 e) (s, T)).support) (hL : s.parties.runs default 1 = .live L) :=
    (host_reply (C' := ∅) (X := X) (s := (s, T)) hL e).imp fun _ e' => e' T ▸ hr
  obtain ⟨mem, hr⟩ := k (L := at' P b.1 0 given 1 0 [] b.1 0 0) hr (put_self ..)
  rw [take_two h, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨n, -, rfl⟩ := hr
  have af (L L' : G.Live) (t) (e : L'.taken = 2) : L.after t default (some L') = (L'.message t default, .live L') := if_neg (by omega)
  refine ⟨Table.mix ∅ ∅ t₁ t₀, b.1, n, ?_, ⟨(put_self ..).trans ?_, rfl⟩, fun i g e => (congrFun (mem_ro _ hb).1 _).trans (update_of_ne (by simp) ..)⟩
  · exact congrArg Prod.fst (af _ _ _ rfl)
  · exact congrArg Prod.snd (af _ _ _ rfl)

/-- The run of the simulator's holder is live in the state L, or it has stopped. -/
def There (s : G.Sim) (t : G.Table) (L : G.Live) : Prop := s.parties.runs default 1 = .live L ∧ s.parties.table ∅ ∅ L.prog = t
def Over (s : G.Sim) : Prop := ∃ L, s.parties.runs default 1 = .stopped L
theorem low_hashed {α : Type} (p : G.Code α) (F : G.Func) (T) :
    lawWith (low ∅ X) (hashed p) (F, T) = (lawWith (ro (Hash.law G)) p T).map fun r => (r.1, F, r.2) := by
  induction p generalizing T with
  | ret a => simp [hashed, Prog.via, lawWith, PMF.pure_map]
  | draw p k ih => simp only [hashed, Prog.via, lawWith, PMF.map_bind] at ih ⊢; simp only [ih]
  | ask x k ih =>
    simp only [hashed, Prog.via, lawWith, PMF.map_bind, call, Prog.bind, low, under, adversary, lawWith_map, PMF.map_comp, PMF.bind_map] at ih ⊢
    simp only [PMF.bind_pure, ← ih, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl
theorem high_step {β : Type} {s : G.Sim} {t : G.Table} {L : G.Live} (hL : There s t L) {e : G.Reply} {q : G.Code β} {g : β → Option G.Live}
    (hq : L.take t default e = g <$> q) (np : ∀ b L', g b = some L' → L'.prog = L.prog ∧ L'.taken ≠ L.levels + 4) (u) :
    ∀ r ∈ (high ∅ X (.reply default 1 e) (s, u)).support, (r.1 = .stop ∧ Over r.2.1 ∧ ∃ b, g b = none) ∨ ∃ b L', g b = some L' ∧ r.1 = L'.message t default ∧ There r.2.1 t L' := by
  intro r hr
  obtain ⟨F, T⟩ := u
  simp only [high, under, front, Parties.reply, hL.1, hL.2, Live.step, hq, lawWith_seq, low_hashed, lawWith_map, PMF.map_comp, PMF.bind_map,
    PMF.mem_support_map_iff, PMF.mem_support_bind_iff, comp_apply, put_self] at hr
  obtain ⟨a, ⟨b, -, ha⟩, rfl⟩ := hr
  rcases e₁ : g b.1 with _ | L'
  · simp only [e₁, mem_lawWith_pure] at ha; subst ha; exact .inl ⟨rfl, ⟨_, put_self ..⟩, _, e₁⟩
  · simp only [e₁, if_neg (np _ _ e₁).2, mem_lawWith_pure] at ha; subst ha
    exact .inr ⟨_, _, e₁, rfl, put_self .., (np _ _ e₁).1 ▸ hL.2⟩
theorem over_backs (n : ℕ) {s : G.Sim} (hs : Over s) (u) : ∀ r ∈ (lawWith (high ∅ X) (backs n .stop) (s, u)).support, r.1 = .stop := by
  induction n generalizing s u with
  | zero => intro r hr; rw [mem_lawWith_pure.1 hr]
  | succ n ih =>
    intro r hr
    obtain ⟨L, hL⟩ := hs
    obtain ⟨F, T⟩ := u
    have e : high ∅ X (.reply default 1 (back .stop)) (s, F, T) = .pure (.stop, s, F, T) := by
      simp only [high, under, front, Parties.reply, hL, lawWith_seq, low_hashed, lawWith_pure, PMF.pure_map, PMF.pure_bind]
    rw [backs, lawWith_call_seq, e, PMF.pure_bind] at hr
    exact ih ⟨L, hL⟩ _ r hr
theorem opening_ideal (h : Short P) (hX : ∀ a, X (ask a) = some ⟨P, fun _ => a⟩)
    (hg : ∀ ρ' x, (P.given default (Store.put (fun _ _ => none) ρ l y) (fun _ _ _ => none) ρ' x).isSome) (t₁) :
    ∀ r ∈ (lawWith (high ∅ X) (opening t₀ ρ l y ask sl) ({ parties := { hid := t₁ } }, {}, fun _ => none)).support, ∃ t rid note s,
      let L := at' P rid 0 0 2 s [] rid note 0; r.1 = L.message t default ∧ There r.2.1 t L := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  have held (F : G.Func) (hF : F.passed = fun _ _ => none) : F.held default = fun _ _ _ => none := by funext g; simp [Func.held, hF]
  have zero (s : G.Sim) (u : G.Store) : s.given ∅ P u default = 0 := by funext ρ x; simp [Sim.given, Ring.fill, lagrange, sum_disjSum]
  simp only [peek, lawWith_call_seq, high, low, under, front, user, adversary, lawWith_pure, PMF.pure_map, PMF.pure_bind, Parties.fix, notMem_empty,
    not_false_eq_true, and_self, if_true, if_false, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply,
    Option.getD_some, Option.getD_none, hX, Salts.draw, update_self, held, hg, implies_true, lawWith_call, lawWith_seq, Parties.begin, Parties.reply,
    Pi.zero_apply, zero_add, put_self, step_first h.depth.ge, PMF.mem_support_pure_iff, Option.map_some, zero, hashed, PMF.mem_support_map_iff] at hx
  obtain ⟨a, -, b, ⟨c, -, rfl⟩, e, hx, rfl⟩ := hx
  simp only [put_self, step_first h.depth.ge, map_pure, Prog.via, pure, Prog.bind, lawWith, PMF.pure_bind, PMF.mem_support_pure_iff, Functor.map, comp_apply,
    exists_eq_left] at hx
  obtain rfl := hx
  rw [lawWith_call] at hr
  rcases high_step (L := at' P c.1 0 0 1 0 [] c.1 0 0) ⟨put_self .., rfl⟩ (take_two h _ _ _ _ _)
    (by rintro n _ ⟨⟩; exact ⟨rfl, by simp [at', Live.levels, h.depth, h.height]⟩) _ r hr with ⟨-, -, _, ⟨⟩⟩ | ⟨n, _, ⟨⟩, e⟩
  exact ⟨_, _, n, _, e⟩

end LargeTables.Witness.Controls
