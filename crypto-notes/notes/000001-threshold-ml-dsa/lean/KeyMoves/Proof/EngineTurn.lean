import KeyMoves.Proof.EngineStep
import MoulinTables.Proof.Engine.Runs.ToRuns

/-! # A move of the preparers reads the points, the pads and the streams of the party that moves, and no others -/
noncomputable section
namespace KeyMoves.OnEngine.Team
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Keyed.Proof Common.Prog
open MoulinTables (Vault Book)
open MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Wire (Label Desk look)
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) {α : Type}

/-- The move is made by this party, or by none. -/
def By (o : Option t.p.Party) (x : t.Move) : Prop := (o = none ∧ ((∃ z, x = .hash z) ∨ ∃ z, x = .engine (.hash z))) ∨ ∃ no, t.gate x = some (o, no)
/-- All parties hold the points `y`. -/
def norm (y : t.p.Party → t.Share) (h : t.F.Home) : t.F.Home := { h with mine := fun i => { h.mine i with s₁ := (y i).s₁, gram := (y i).gram } }
abbrev Low := (t.G.Call ⊕ Bytes) ⊕ MoulinTables.Wire.Table t.F.R
abbrev Low.Ans : t.Low → Type := Two (Two (Call.Ans t.G) fun _ => Out) MoulinTables.Wire.Table.Val
variable {t} {o : Option t.p.Party} {x : t.Move}
theorem sender {y : MoulinTables.Call t.p} {no} (e : t.gate (.late y) = some (o, no)) (hy : Late y) (W : Desk t.F.R) (n B r) :
    ∀ m ∈ (W.note n B y r).2, o = some m.1 := by
  cases y <;> try exact hy.elim
  case list => cases r <;> [nofun; (rintro _ ⟨⟩; cases e; rfl)]
  case step => cases r <;> [nofun; (intro m a; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a; cases e; rfl)]
  all_goals nofun
theorem turn_norm (hx : t.By o x) {y h} (e : ∀ j ∈ o, (t.norm y h).mine j = h.mine j) (υ) :
    turn Q (t.F.mailPorts t.C t.C') key υ x (t.norm y h) = (fun r => (r.1, t.norm y r.2)) <$> turn Q (t.F.mailPorts t.C t.C') key 0 x h := by
  rcases hx with ⟨-, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ | ⟨no, hx⟩
  · simp only [turn, Functor.map_map]
  · simp only [turn, Functor.map_map]
  cases x <;> try cases hx
  case inr.draw.refl j =>
    simp only [turn]; rw [apply_ite (Functor.map _), Functor.map_map]
    exact ite_congr rfl (fun _ => rfl) fun _ => congrArg (· <$> _) (funext fun g => by cases g <;> rfl)
  case inr.start.refl j z =>
    simp only [turn]; rw [apply_ite (Functor.map _), Functor.map_map]
    exact ite_congr rfl (fun _ => congrArg (· <$> _) (funext fun g => by cases g <;> cases z <;> rfl)) fun _ => rfl
  case inr.collect.refl j n =>
    simp only [turn, show (t.norm y h).runs = h.runs from rfl, e j rfl]
    cases h.runs j n with
    | none => rfl
    | some r =>
      simp only [Option.elim, Functor.map_map]
      refine congrArg (· <$> _) (funext fun out => ?_)
      cases out with
      | none => rfl
      | some out =>
        refine Prod.ext rfl ?_
        simp only [norm]
        congr 1
        funext i
        by_cases c : i = j
        · subst c
          have := e i rfl
          simp only [update_self]
          rw [show (y i).s₁ = (h.mine i).s₁ from congrArg (·.s₁) this, show (y i).gram = (h.mine i).gram from congrArg (·.gram) this]; rfl
        · simp only [update_of_ne c]
  case inr.commit.refl j a =>
    simp only [turn, e j rfl]; rw [apply_ite (Functor.map _)]
    exact ite_congr rfl (fun _ => by simp only [map_bind, map_pure]; rfl) fun _ => rfl
  case inr.«show».refl j n i k =>
    simp only [turn, e j rfl, map_pure]
    rw [apply_ite (fun r : Prop × t.F.Home => (r.1, t.norm y r.2))]; rfl
  case inr.late.refl z =>
    simp only [turn]; rw [apply_ite (Functor.map _)]
    refine ite_congr rfl (fun c => ?_) fun _ => rfl
    rw [map_bind]
    refine congrArg _ (funext fun r => ?_)
    have := sender rfl c.1 h.desk (fun _ => {}) r.1.2 r.1.1
    simp only [show (t.norm y h).desk = h.desk from rfl]
    generalize h.desk.note (fun _ => {}) r.1.2 z r.1.1 = m at this
    obtain ⟨W, _ | ⟨j, l, cs⟩⟩ := m
    · rfl
    · simp only [e j (this _ rfl), Functor.map_map]; rfl
  case inr.engine z => simp only [turn, Functor.map_map]
/-- The calls of the engine that the party does not make. -/
def foreign (o : Option t.p.Party) : t.Low → Bool | .inl (.inl c) => ¬ Mover (G := t.G) o c | _ => false
def isPads : t.Low → Bool | .inr (.pads _) => true | _ => false
theorem covers_quiet {m : t.Low → Bool} (hm : ∀ z, m (.inr (.hash z)) = false) (a : Mine t.F.R) (j cs l) : (a.covers j cs l : t.F.Code _ (Call.Ans t.G) _).Calls m 0 := by
  have each0 {β : Type} {n} {f : Fin n → t.F.Code _ (Call.Ans t.G) β} (h : ∀ i, (f i).Calls m 0) : (each n f).Calls m 0 := by simpa using Calls.each h
  rcases l with _ | _ | v
  · trivial
  · trivial
  · exact Calls.bind_le (a := 0) (b := 0) (each0 fun i => Calls.ite (Calls.call_zero (hm _) 0).map trivial)
      (fun _ => Calls.bind_le (a := 0) (b := 0) (each0 fun i => Calls.ite (Calls.call_zero (hm _) 0) trivial) (fun _ => trivial) le_rfl) le_rfl
theorem serve_quiet' {m : t.Low → Bool} {Y σ : Type} {A : Y → Type} {k : (z : Y) → σ → Prog t.Low (Low.Ans t) (A z × σ)} (hk : ∀ z s, (k z s).Calls m 0)
    (p : Prog Y A α) (s) : (p.serve k s).Calls m 0 :=
  (Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun z s => by simpa using hk z s) (Calls.none _ 0) _).mono le_rfl
theorem turn_own (hx : t.By o x) (h) : (turn Q (t.F.mailPorts t.C t.C') key 0 x h).Calls (foreign o) 0 := by
  have port' {c : t.G.Call} (m : Mover (G := t.G) o c) : (port (F := t.F) (call (R := Call.Ans t.G) c)).Calls (foreign o) 0 :=
    Calls.call_zero (o := foreign o) (x := .inl (.inl c)) (by simp [foreign, m]) 0
  have send' (a : Mine t.F.R) (j cs M y l) : (a.send t.C j cs M y l : t.F.Code _ (Call.Ans t.G) _).Calls (foreign o) 0 :=
    Calls.bind_le (a := 0) (b := 0) (Calls.call_zero rfl 0) (fun _ => Calls.bind_le (a := 0) (b := 0) (covers_quiet (fun _ => rfl) ..) (fun _ => trivial) le_rfl) le_rfl
  rcases hx with ⟨-, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ | ⟨no, hx⟩
  · exact (Calls.call_zero rfl 0).map
  · exact (port' (c := .hash z) trivial).map
  cases x <;> try cases hx
  case inr.draw.refl j => exact Calls.ite trivial (port' (c := .draw j) rfl).map
  case inr.start.refl j z => exact Calls.ite (port' (c := .start j z ()) rfl).map trivial
  case inr.collect.refl j n =>
    simp only [turn]
    cases h.runs j n
    exacts [trivial, (port' (c := .result j n) rfl).map]
  case inr.commit.refl j a => exact Calls.ite (Calls.sample_bind fun _ => Calls.bind_le (a := 0) (b := 0) (send' ..) (fun _ => trivial) le_rfl) trivial
  case inr.«show».refl => trivial
  case inr.late.refl z =>
    refine Calls.ite (Calls.bind_le (a := 0) (b := 0) (serve_quiet' (by rintro (z | z) V; exacts [(Calls.call_zero rfl _).map, Calls.ite (Calls.sample _ _) trivial]) ..) (fun r => ?_) le_rfl) trivial
    dsimp only
    generalize (h.desk.note (fun _ => {}) r.1.2 z r.1.1).2 = m
    obtain _ | ⟨j, l, cs⟩ := m
    exacts [trivial, (send' ..).map]
  case inr.engine z => cases z <;> cases hx <;> exact (port' (by exact rfl)).map

/-! ## Under fixed oracles -/
variable (H : Bytes → Out) (ot : (z : MoulinTables.Wire.Table t.F.R) → z.Val)
/-- The engine, the hash, the pads and the other oracles below the preparers. -/
def under' (eng : (c : t.G.Call) → t.G.Real → PMF (Call.Ans t.G c × t.G.Real)) (pads : (l : Label t.p) → Sym2 t.p.Party → l.Msg t.F.R) :
    (c : t.Low) → t.G.Real → PMF (Low.Ans t c × t.G.Real)
  | .inl (.inl c), e => eng c e
  | .inl (.inr z), e => .pure (H z, e)
  | .inr (.pads l), e => .pure (pads l, e)
  | .inr z, e => .pure (ot z, e)
theorem law_quiet {eng a b} {p : Prog t.Low (Low.Ans t) α} (c : p.Calls isPads 0) (e) : lawWith (under' H ot eng a) p e = lawWith (under' H ot eng b) p e := by
  induction p generalizing e with
  | ret => rfl
  | draw l k ih => exact congrArg l.bind (funext fun v => ih v (c v) e)
  | ask z k ih =>
    have : under' H ot eng a z e = under' H ot eng b z e ∧ isPads z = false := by
      rcases z with (z | z) | z | z | z | z <;> first | exact ⟨rfl, rfl⟩ | exact absurd c.1 (by simp [isPads])
    simp only [lawWith, this.1]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [this.2] using c.2 r.1) r.2)
theorem turn_pads (hx : t.By o x) (h) {eng a b} (ab : ∀ j ∈ o, ∀ l i, i ∉ t.C → i ≠ j → a l s(j, i) = b l s(j, i)) (e) :
    lawWith (under' H ot eng a) (turn Q (t.F.mailPorts t.C t.C') key 0 x h) e = lawWith (under' H ot eng b) (turn Q (t.F.mailPorts t.C t.C') key 0 x h) e := by
  have send' (m : Mine t.F.R) (j) (hj : o = some j) (cs M y l e) : lawWith (under' H ot eng a) (m.send t.C j cs M y l) e = lawWith (under' H ot eng b) (m.send t.C j cs M y l) e := by
    simp only [Mine.send, look, lawWith_seq, lawWith_call, under', PMF.pure_bind]
    rw [law_quiet H ot (b := b) (covers_quiet (fun _ => rfl) ..)]
    have (O : Finset t.p.Party) : ∑ i ∈ (O \ t.C).erase j, signed j i (a l s(j, i)) = ∑ i ∈ (O \ t.C).erase j, signed j i (b l s(j, i)) :=
      sum_congr rfl fun i hi => by rw [ab j hj l i (mem_sdiff.1 (mem_of_mem_erase hi)).2 (ne_of_mem_erase hi)]
    simp only [this, lawWith_pure]
  have port' {β : Type} (c : t.G.Call) (f : _ → β) : (f <$> port (F := t.F) (call (R := Call.Ans t.G) c)).Calls isPads 0 :=
    (Calls.call_zero (o := isPads) (x := .inl (.inl c)) rfl 0).map
  rcases hx with ⟨-, ⟨z, rfl⟩ | ⟨z, rfl⟩⟩ | ⟨no, hx⟩
  · exact law_quiet H ot (Calls.call_zero rfl 0).map e
  · exact law_quiet H ot (port' _ _) e
  cases x <;> try cases hx
  case inr.draw.refl j => exact law_quiet H ot (Calls.ite (Calls.pure _ _) (port' _ _)) e
  case inr.start.refl j z => exact law_quiet H ot (Calls.ite (port' _ _) (Calls.pure _ _)) e
  case inr.collect.refl j n =>
    refine law_quiet H ot ?_ e
    simp only [turn]
    cases h.runs j n
    exacts [trivial, port' _ _]
  case inr.commit.refl j n =>
    simp only [turn]
    split_ifs <;> first | rfl | simp only [lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, send' _ j rfl, lawWith_pure]
  case inr.«show».refl => rfl
  case inr.late.refl z =>
    simp only [turn]
    split_ifs with c
    swap; · rfl
    rw [lawWith_seq, lawWith_seq, law_quiet H ot (b := b) (serve_quiet' (by rintro (z | z) V; exacts [(Calls.call_zero rfl _).map, Calls.ite (Calls.sample _ _) trivial]) ..)]
    refine congrArg _ (funext fun r => ?_)
    have := sender rfl c.1 h.desk (fun _ => {}) r.1.1.2 r.1.1.1
    generalize h.desk.note (fun _ => {}) r.1.1.2 z r.1.1.1 = m at this
    obtain ⟨W, _ | ⟨j, l, cs⟩⟩ := m
    · rfl
    · simp only [lawWith_map, send' _ j (this _ rfl)]
  case inr.engine z => exact law_quiet H ot (port' _ _) e

/-- The whole store, with the values `V` and the points `y`. -/
def whole (V : t.F.R.Slot × Frame.Entry → t.F.words.R) (y : t.p.Party → t.Share) : t.G.Store
  | .ring n, l => if n = 16 then some (V l, fun i => (y i).ring l) else none
  | .bit, l | .zero, l | .lane _, l | .wide, l | .key, l | .toss, l | .guard, l => l.elim
theorem whole_at (V : t.F.R.Slot × Frame.Entry → t.F.words.R) (y : t.p.Party → t.Share) (j) : (whole V y).at (some j) = (y j).store.at (some j) ∧ Marks (G := t.G) (whole V y) (y j).store := by
  refine ⟨funext fun k => funext fun l => ?_, fun k l => ?_⟩ <;> cases k <;> first | exact l.elim | skip
  all_goals simp only [Store.at, whole, Share.store]; split_ifs <;> rfl
/-- The memory in the game, and that of the system with tables. -/
def Served (y : t.p.Party → t.Share) (V : t.F.R.Slot × Frame.Entry → t.F.words.R) (hid : t.G.Table) (k : t.G.Program → t.G.Table) (s s' : t.F.Home × t.G.Real) : Prop :=
  s'.1 = t.norm y s.1 ∧ Dressed t.X.profile hid k (whole V y) s.2 s'.2
/-- The party that moves takes its points. -/
def taken (o : Option (t.p.Party × t.Share)) (s : t.F.Home × t.G.Real) : t.F.Home × t.G.Real :=
  (o.elim s.1 fun y => { s.1 with mine := update s.1.mine y.1 { s.1.mine y.1 with s₁ := y.2.s₁, gram := y.2.gram } }, o.elim s.2 fun y => { s.2 with store := y.2.store })
theorem turn_served (hX : t.X.profile.Shaped) (g : (z : t.G.Hash) → Hash.Ans _ z) (hx : t.By o x) {y V hid k s s'} (d : Served y V hid k s s') (ρ : t.G.Answers) {a b}
    (reads : ∀ j ∈ o, ∀ P u, Has j u.key → entries (hid.mix (k P)) u = ρ u) (ab : ∀ j ∈ o, ∀ l i, i ∉ t.C → i ≠ j → a l s(j, i) = b l s(j, i)) (υ) :
    let s₁ := taken (o.map fun j => (j, y j)) s
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Served y V hid k (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (under' H ot (fun c e => fixed g ((asks t.X.profile c e).via (give fun _ => ρ))) a) (turn Q (t.F.mailPorts t.C t.C') key 0 x s₁.1) s₁.2)
      (lawWith (under' H ot (fun c e => fixed g (engine t.X.profile c e)) b) (turn Q (t.F.mailPorts t.C t.C') key υ x s'.1) s'.2) := by
  intro s₁
  have n : t.norm y s₁.1 = t.norm y s.1 := by
    cases o with
    | none => rfl
    | some j =>
      simp only [s₁, taken, norm, Option.map, Option.elim]
      congr 1; funext i
      by_cases c : i = j
      · subst c; simp only [update_self]
      · simp only [update_of_ne c]
  have e (j) (hj : j ∈ o) : (t.norm y s₁.1).mine j = s₁.1.mine j ∧ s₁.2.store = (y j).store := by
    cases hj; simp only [s₁, taken, norm, Option.map, Option.elim, update_self, and_self]
  have d₁ : Dressed t.X.profile hid k (whole V y) s₁.2 s'.2 := by
    obtain ⟨-, i, c, d⟩ := d
    cases o
    exacts [⟨i, c, d⟩, ⟨⟨i.salt, i.runs, i.joined⟩, c, d⟩]
  rw [d.1, ← n, turn_norm Q key hx (fun j hj => (e j hj).1), lawWith_map, turn_pads Q key H ot hx _ ab, ← PMF.map_id (lawWith _ _ s₁.2)]
  refine Coupled.map ((sim_within (R := fun u u' => Dressed t.X.profile hid k (whole V y) u u' ∧ u.store = s₁.2.store) ?_ (turn_own Q key hx _) ⟨d₁, rfl⟩).mono
    (fun r r' c => ⟨by rw [id, c.1], by rw [id, c.1], c.2.1⟩) le_rfl le_rfl)
  rintro ((c | z) | z | z | z | z) u u' m r
  · exact (asks_engine hX g (o := o) (by simpa [foreign] using m) ρ r.1 (fun j hj => by rw [r.2, (e j hj).2]; exact whole_at V y j) reads).mono
      (fun _ _ c => ⟨c.1, c.2.1, c.2.2.trans r.2⟩) le_rfl le_rfl
  all_goals exact .pure ⟨rfl, r⟩

end KeyMoves.OnEngine.Team
