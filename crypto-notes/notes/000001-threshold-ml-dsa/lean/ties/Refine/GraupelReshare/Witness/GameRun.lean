import Refine.GraupelReshare.Witness.GameDeploy
import Refine.GraupelReshare.Witness.Run
import Refine.GraupelReshare.Proof.GameRel
import Refine.Graupel.Witness.Machine
/-! # Machines of the game move a key -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Witness (ok_of slice bytes_slice fits reading circuit_returns)
open Refine.Graupel.Witness.Machine (vector_of vector_slice)
open Deployment (some' Kept)
namespace Moving

/-! ## Steps of a machine -/
theorem some'_spec {α : Type} {P : α → Prop} (h : ∃ x, P x) : ∃ x, some' P = some x ∧ P x := ⟨_, dif_pos h, h.choose_spec⟩
variable {D : Deployment} {W : Tables} {s : Seat D.L} {r : ℕ} {seed : Seed} {m : D.Machine}
theorem after_of {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {y : α}
    (h : call = .ok (.Ok y)) : Deployment.after call f e = f y := by
  obtain ⟨z, e, hz⟩ := some'_spec (P := fun y => call = .ok (.Ok y)) ⟨y, h⟩
  rw [Deployment.after, e]
  exact congrArg f (core.result.Result.Ok.inj (GraupelFhe.ok_inj hz h))
theorem task_vector (named : D.L.Place → Digest) (q : Reshare.Request D.L) :
    ∃ v, Refine.Graupel.Deployment.vector (taskOf named q) = some v ∧ bytes v.deref.val = taskOf named q := by
  obtain ⟨v, hv, e⟩ := vector_of (y := taskOf named q) (by
    have := Refine.Graupel.Hash.numbers_le q.signers; simp only [taskOf, List.length_append, List.length_ofFn]; omega)
  exact ⟨v, hv, by rw [Rust.deref_val, e]⟩
theorem old_starts {c q k} {P : graupel_reshare.OldGreeted × alloc.vec.Vec U8 → Prop} (hc : D.request m.sign.table.pk c = some q)
    (hk : m.sign.share = some k) (ha : D.Apart m.ek) (hs : s.1 = q.old) (seats : ∀ p, ∃ x, Seats m.ek x p)
    (h : ∀ old new (x : Slice U8), Seats m.ek old q.old → Seats m.ek new q.new → bytes x.val = taskOf (D.names m.ek) q → ∃ y,
      @graupel_reshare.start_old (D.X W) k (arr 64#usize m.host) old new x (arr 48#usize seed) = .ok (.Ok y) ∧ P y) :
    ∃ y, P y ∧ D.step W s r (.inl c) seed m = ((some (bytes y.2.val), []), { m with runs := update m.runs r (.oldGreeted y.1) }) := by
  obtain ⟨old, e1, h1⟩ := some'_spec (seats q.old)
  obtain ⟨new, e2, h2⟩ := some'_spec (seats q.new)
  obtain ⟨v, e3, h3⟩ := task_vector (D.names m.ek) q
  obtain ⟨y, e, hy⟩ := h old new _ h1 h2 h3
  refine ⟨y, hy, ?_⟩
  simp only [Deployment.step, hc, Option.elim, Deployment.start, e1, e2, e3, hk, if_pos (And.intro ha hs), after_of e]
theorem standing_none (hk : m.sign.share = none) : m.standing = noNames := by
  simp only [Deployment.Machine.standing, hk]; rfl
theorem new_starts {c q} {P : graupel_reshare.NewGreeted × alloc.vec.Vec U8 → Prop} (hc : D.request m.sign.table.pk c = some q)
    (hk : m.sign.share = none) (ha : D.Apart m.ek) (hs : s.1 = q.new) (hn : s.2.val < D.L.n s.1) (seats : ∀ p, ∃ x, Seats m.ek x p)
    (hi : ∃ i, Names i s.2) (hg : ∃ k : graupel.key.GroupKey, dig k.handle = m.offered ∧ k.threshold.val = D.L.t q.old ∧
      k.parties.val = D.L.n q.old ∧ bytes k.public_key.val = m.sign.table.pk.encode ∧ k.table = (D.load m.sign.table).hash)
    (h : ∀ old new (x : Slice U8) i (k : graupel.key.GroupKey), Seats m.ek old q.old → Seats m.ek new q.new →
      bytes x.val = taskOf (D.names m.ek) q → Names i s.2 → (dig k.handle = m.offered ∧ k.threshold.val = D.L.t q.old ∧
      k.parties.val = D.L.n q.old ∧ bytes k.public_key.val = m.sign.table.pk.encode ∧ k.table = (D.load m.sign.table).hash) → ∃ y,
      @graupel_reshare.start_new (D.X W) _ (arr 64#usize m.host) (arr 32#usize m.hk) i noNames k (D.load m.sign.table) old new x
        (arr 48#usize seed) = .ok (.Ok y) ∧ P y) :
    ∃ y, P y ∧ D.step W s r (.inl c) seed m = ((some (bytes y.2.val), []), { m with runs := update m.runs r (.newGreeted y.1) }) := by
  obtain ⟨old, e1, h1⟩ := some'_spec (seats q.old)
  obtain ⟨new, e2, h2⟩ := some'_spec (seats q.new)
  obtain ⟨v, e3, h3⟩ := task_vector (D.names m.ek) q
  obtain ⟨k, e4, h4⟩ := some'_spec hg
  obtain ⟨i, e5, h5⟩ := some'_spec hi
  obtain ⟨y, e, hy⟩ := h old new _ i k h1 h2 h3 h5 h4
  refine ⟨y, hy, ?_⟩
  simp only [Deployment.step, hc, Option.elim, Deployment.start, e1, e2, e3, e4, e5, hk, if_pos (And.intro ha (And.intro hs hn)),
    standing_none hk, after_of e]
theorem takes (x : Slice U8) (hl : x.length ≤ 2 ^ 31) (hr : m.runs r ≠ .idle) :
    D.step W s r (.inr (.bytes (bytes x.val))) seed m = D.advance W r x m := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  unfold Deployment.step
  cases h : m.runs r <;> first | exact (hr h).elim | simp only [hv, Option.elim]
theorem offers (h : Digest) : D.step W s r (.inr (.offer h)) seed m = ((none, []), { m with offered := h }) := by
  unfold Deployment.step
  cases m.runs r <;> rfl
theorem commits {t k y} {x : Slice U8} (hr : m.sign.run r = .idle) (hk : m.sign.share = some k)
    (hx : bytes x.val = taskBytes m.sign.handle t) (hl : x.length ≤ 2 ^ 31)
    (e : @graupel.party.start (D.X W).toExt _ k (D.load m.sign.table) x (arr 48#usize seed) = .ok (.Ok y)) :
    (D.step W s r (.inl (.other (.inl (.inl t)))) seed m).1 = (some (bytes y.2.val), []) := by
  obtain ⟨v, hv, rfl⟩ := vector_slice x hl
  have e' : @graupel.party.start (D.X W).toExt _ k ((D.signer W m.ek s.1).load m.sign.table) v.deref (arr 48#usize seed) =
    .ok (.Ok y) := e
  simp only [Deployment.step, Deployment.request, Deployment.signed, Option.elim, Refine.Graupel.Deployment.step, hr, hk, ← hx, hv,
    Refine.Graupel.Witness.Machine.after_of e', List.filterMap_nil]
/-- Rounds 2 to 7 at a new party, and its first task. -/
theorem rounds {st s₂ s₄ s₅ s₆ z d t y} {x₂ x₄ x₅ x₆ x₇ x : Slice U8} (hr : m.runs 0 = .newGreeted st) (hk : m.sign.share = none)
    (l : ∀ v ∈ [x₂, x₄, x₅, x₆, x₇, x], v.length ≤ 2 ^ 31) (e2 : @graupel_reshare.NewGreeted.join (D.X W) st x₂ = .ok (.Ok s₂))
    (e4 : @graupel_reshare.NewJoined.add (D.X W) s₂.1 (D.load m.sign.table).ring x₄ = .ok (.Ok s₄))
    (e5 : @graupel_reshare.NewAdded.weigh (D.X W) s₄.1 x₅ = .ok (.Ok s₅))
    (e6 : @graupel_reshare.NewWeighed.list (D.X W) _ s₅.1 (D.load m.sign.table) x₆ = .ok (.Ok s₆))
    (e7 : @graupel_reshare.NewListed.store (D.X W) s₆.1 (D.load m.sign.table).ring noNames x₇ = .ok (.Ok z))
    (ed : @graupel.key.GroupKey.id (D.X W).toExt z.1.group = .ok d) (hx : bytes x.val = taskBytes (dig d) t)
    (e8 : @graupel.party.start (D.X W).toExt _ z.1 (D.load m.sign.table) x (arr 48#usize seed) = .ok (.Ok y)) :
    D.outputs W s seed [(0, .inr (.bytes (bytes x₂.val))), (0, .inr (.bytes (bytes x₄.val))), (0, .inr (.bytes (bytes x₅.val))),
      (0, .inr (.bytes (bytes x₆.val))), (0, .inr (.bytes (bytes x₇.val))), (1, .inl (.other (.inl (.inl t))))] m =
    [(some (bytes s₂.2.val), []), (some (bytes s₄.2.val), []), (some (bytes s₅.2.val), []), (some (bytes s₆.2.val), []),
      (some (bytes z.2.2.val.val), [.key m.sign.table.pk]), (some (bytes y.2.val), [])] := by
  have ed' : (core.result.Result.Ok (E := Unit) <$> @graupel.key.GroupKey.id (D.X W).toExt z.1.group) = .ok (.Ok d) := by
    rw [ed]; exact bind_tc_ok ..
  simp only [Deployment.outputs]
  rw [takes x₂ (l _ (by simp)) (by simp [hr])]
  simp only [Deployment.advance, hr, after_of e2]
  rw [takes x₄ (l _ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self, after_of e4]
  rw [takes x₅ (l _ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self, after_of e5]
  rw [takes x₆ (l _ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self, after_of e6]
  rw [takes x₇ (l _ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self]
  rw [standing_none (by exact hk)]
  simp only [after_of e7, after_of ed']
  rw [commits (k := z.1) (y := y) (x := x) (t := t) ?_ ?_ ?_ (l _ (by simp)) ?_]
  exacts [rfl, rfl, hx, e8]
theorem outputs_cons {x l o m'} (e : D.step W s r x seed m = (o, m')) :
    D.outputs W s seed ((r, x) :: l) m = o :: D.outputs W s seed l m' := by simp only [Deployment.outputs, e]
theorem brief {C : Setting} {c : Core C.E C.L} {x : Slice U8} {y : Msg Capsule} (h : C.Encodes c r (bytes x.val) y)
    (hy : ∀ p t, y ≠ .points p t) : x.length ≤ 2 ^ 31 := by
  obtain ⟨o, -, h⟩ := h
  rw [Slice.length, ← bytes_length]
  cases y with
  | greetings u caps => have := short u (by decide); have := short caps (by decide); rw [h.2.2, List.length_append]; omega
  | tags t => have := short t (by decide); rw [h.2]; omega
  | points p t => exact (hy p t rfl).elim
  | bytes b => have := short b (by decide); rw [h.2]; omega
  | lists l => have := Hash.listsBytes_le l; rw [h.2]; omega

/-! ## The deployment and its public values -/
abbrev dep : Deployment := deploymentOf Refine.Graupel.Witness.circuit (fun _ => ()) (circuit_returns reading)
def tb : Table := { table with A := Tables.signing weights (.expandA 0) }
def here : Setting := dep.setting weights (tb, keyOf) (fun s => ⟨Witness.seed s, rfl⟩) setting.apart
def order : Command dep.τ := .reshare ⟨tb.pk, Reshare.committee (L := line) 0⟩ (Reshare.committee (L := line) 1) (.inr ({0, 1}, id'))
theorem asks : dep.request tb.pk order = some request := if_pos ⟨rfl, rfl⟩
def core (s : Seat line) : Core dep.E line := cores (kem := dep.M.kem) dep.F keyOf tb 0 s
def first (s : Seat line) : dep.Machine := dep.machine (core s, store s, keyOf)
theorem pk_eq : table.pk.encode = tb.pk.encode := by simp only [PK.encode_form, Table.pk, tb]
theorem seated (p : line.Place) : ∃ x, Seats keyOf x p := ⟨_, seats p⟩
def dealt : Secrets := ⟨0, 2, 3, tb, dep.F.hash (.inl (.sharing tb.toPublished 2 3)), 0, 0⟩
def share₀ : graupel.key.KeyShare := dep.store (here.named 0) dealt
theorem tb_published : table.toPublished = tb.toPublished := by rw [tb]
theorem hash_run (x) : here.F.hash (.inr x) = runHash x := rfl
theorem hash_sign (x) : dep.F.hash (.inl x) = Refine.Graupel.Witness.hashOf Refine.Graupel.Witness.circuit (fun _ => ()) reading x := rfl
theorem name_eq : id' = dealt.handle := by
  rw [id', tb_published, dealt]
  exact (names_agree Refine.Graupel.Witness.circuit (fun _ => ()) _ 2 3 (by decide) (by decide)).symm.trans (hash_sign _).symm
set_option maxRecDepth 20000 in
theorem keeps₀ : here.Keeps (core (0, 0)) (store (0, 0)) share₀ ∧ share₀.group.threshold.val = 2 ∧ share₀.group.parties.val = 3 := by
  obtain ⟨⟨⟨a, b, -, d⟩, e, f, g, h, i, -⟩, -⟩ := dep.stored (here.named 0) 0 weights dealt rfl rfl (show 0 < 3 by decide)
    (show tb.A = Tables.signing weights (.expandA 0) by rw [tb]) (by rw [dealt]; rfl)
  have a : share₀.group.threshold.val = 2 := a
  have b : share₀.group.parties.val = 3 := b
  have e : share₀.party.val = 1 := e
  have g : share₀.pair_keys.val.val.length = 32 * 3 := g
  exact ⟨⟨_, rfl, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, ⟨_, f⟩, by rw [b]; exact g⟩, d, e, f,
    fun j hj => h j (show j.val < 3 by omega), i⟩, a, b⟩

variable (hP : Participants) (seed : Seed)
include hP
set_option maxRecDepth 20000 in
theorem old_moves : ∃ x₂ x₃ m₁ m₂ m₃, dep.outputs weights (0, 0) seed
    [(0, .inl order), (0, .inr (.bytes x₂)), (0, .inr (.bytes x₃))] (first (0, 0)) = [(some m₁, []), (some m₂, []), (some m₃, [])] := by
  obtain ⟨tid, nonce, e⟩ := greet_core (C := here) (core (0, 0)) (store (0, 0)) 0 request (oldNo 0) (fixed 48 (arr 48#usize seed).val)
  obtain ⟨s₁, ⟨g₁, g1⟩, e1⟩ := old_starts (D := dep) (W := weights) (s := (0, 0)) (r := 0) (seed := seed) (m := first (0, 0))
    (P := fun y => ∃ g, here.OldGreeted ((core (0, 0)).put 0 (.greeted ⟨request, oldNo 0, fixed 48 (arr 48#usize seed).val⟩ tid nonce)) g 0 y.1)
    (k := share₀) asks rfl setting.apart rfl seated fun old new x h1 h2 h3 => by
      obtain ⟨out, e1, h1⟩ := ok_of (((hP.1 here (core (0, 0)) (store (0, 0)) 0 rfl).1 rfl share₀ (arr 64#usize (Witness.seed (0, 0)))
        old new x (arr 48#usize seed) 1 _ keeps₀.1 rfl (bytes_arr 64#usize _) h1 h2).1 id' {0, 1} h3)
      rcases out with s₁ | k
      · have g1 := h1.2.2
        erw [e] at g1
        exact ⟨s₁, e1, _, g1⟩
      · exact (h1.2 ⟨⟨admitted.1, name_eq, keeps₀.2.1, keeps₀.2.2⟩, if_pos ⟨rfl, by decide, congrArg some name_eq.symm⟩,
          (dep.registered _ _).1, (dep.registered _ _).2.1, rfl⟩).elim
  obtain ⟨x₂, u, caps, t, rid, a₂, b⟩ := greeted_ok (C := here) (g := g₁)
    (put_runs (c := core (0, 0)) (r := 0) (.greeted ⟨request, oldNo 0, _⟩ tid nonce))
    (old_mem.2 (show (0 : Party) ∈ request.signers by decide))
  obtain ⟨s₂, g₂, e2, h2⟩ := advance_ok ((hP.1 here _ _ 0 rfl).2.2.1.1 _ x₂ g1) _ ⟨⟨_, _, rfl⟩, a₂⟩ b (by simp)
  obtain ⟨x₃, y, p, d, a₃, b⟩ := joined_ok (C := here) (g := g₂) (put_runs (r := 0) (.joined ⟨request, oldNo 0, _⟩ rid))
    (show (oldNo 0).val < 128 by decide)
  obtain ⟨m₃, -, e3, -⟩ := advance_ok ((hP.1 here _ g₂ 0 rfl).2.2.2.1 _ x₃ h2) _ ⟨⟨_, rfl⟩, a₃⟩ b (by simp)
  have e2 : @graupel_reshare.OldGreeted.join (dep.X weights) s₁.1 x₂ = .ok (.Ok s₂) := e2
  have e3 : @graupel_reshare.OldJoined.deal (dep.X weights) s₂.1 (dep.load (first (0, 0)).sign.table).ring x₃ = .ok (.Ok m₃) := e3
  refine ⟨bytes x₂.val, bytes x₃.val, bytes s₁.2.val, bytes s₂.2.val, bytes m₃.val, ?_⟩
  simp only [Deployment.outputs, e1]
  rw [takes x₂ (brief a₂ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self, after_of e2]
  rw [takes x₃ (brief a₃ (by simp)) (by simp)]
  simp only [Deployment.advance, update_self, after_of e3]
/-- The lists on the line through 0 and the own list pass, and the stored share starts a batch. -/
theorem stores (hS : Parties) {c : Core here.E here.L} {g s rid view p v st} (h : here.NewListed c g 0 st)
    (hr : c.runs 0 = .listed ⟨request, newNo 0, s⟩ rid view p v) (ht : c.table = tb) (hh : c.held = none) :
    ∃ (x : Slice U8), ∃ z d t y, ∃ x' : Slice U8, x.length ≤ 2 ^ 31 ∧
      @graupel_reshare.NewListed.store (dep.X weights) st (dep.load tb).ring noNames x = .ok (.Ok z) ∧
      @graupel.key.GroupKey.id (dep.X weights).toExt z.1.group = .ok d ∧ bytes x'.val = taskBytes (dig d) t ∧ x'.length ≤ 2 ^ 31 ∧
      @graupel.party.start (dep.X weights).toExt _ z.1 (dep.load tb) x' (arr 48#usize seed) = .ok (.Ok y) := by
  have role : ⟨request, newNo 0, s⟩ ∈ here.role c 0 := by unfold Setting.role; erw [hr]; rfl
  let l : ByParty Values := fun k => if k.val < 3 then some (point k • v) else none
  have en : here.Encodes c 0 (bytes (slice (listsBytes l) (fits ((Hash.listsBytes_le l).trans (by decide)))).val) (.lists l) :=
    ⟨_, role, on_ite _ _, bytes_slice ..⟩
  obtain ⟨t, c', e⟩ : ∃ t c', (here.run c g (advance c 0 (.lists l))).1 = (.stored t, c') := by
    unfold advance; simp only [hr]
    rw [if_pos ⟨on_ite _ _, (if_pos (by decide)).trans (by simp [point, Lead.party_new]), passes v, by rw [hh]; rfl⟩]
    simp only [run_bind, run_map, run_digest]
    exact ⟨_, _, rfl⟩
  obtain ⟨z, g', e, hz⟩ := advance_ok ((hP.1 here c g 0 ht).2.2.2.2.2.2.2 st _ _ _ h (stands_nil noNames_val hh) role)
    (.lists l) ⟨⟨_, rfl⟩, en⟩ e (by simp)
  obtain ⟨keeps, hT, hN, pk, tab, -, -, -, mark, -⟩ := hz
  obtain ⟨-, -, -, -, -, -, -, ⟨-, pk', tab'⟩, -⟩ := h
  obtain ⟨u, hu, ok, named, names, -⟩ := id keeps
  obtain ⟨d, ed, hd⟩ := ok_of (named_id_spec here _ _ named)
  have hN : z.1.group.parties.val = 3 := hN
  have hi : c'.seat.2.val < 3 := by have := ok.2.2.1; have : z.1.party.val = c'.seat.2.val + 1 := names; omega
  let S : Refine.Graupel.Setting := ⟨(dep.X weights).toExt, reading, Tables.signing weights, dep.F.base, dep.oracles _, dep.hashes _,
    dep.prfs _, ⟨c'.seat.2, 2, 3, tb, u.secrets.handle, u.secrets.share, g'.held⟩, ⟨le_rfl, show 2 ≤ 3 by decide, show 3 ≤ 128 by decide, hi⟩,
    (show tb.A = Tables.signing weights (.expandA 0) by rw [tb]), dep.I, dep.load tb, dep.law tb, dep.R, dep.reports _, [],
    dep.ring _, dep.signing _⟩
  have holds : S.HoldsShare z.1 := hP.2.2.2 here c' g' z.1 S keeps rfl
    (fun u' hu' => by obtain rfl := Option.mem_unique hu hu'; exact ⟨rfl, rfl⟩) rfl rfl hT hN (by rw [pk]; exact pk') (by rw [mark]; rfl)
  have all : ∀ j : Party, j ∈ ({0, 1, 2} : Finset Party) ↔ j.val < 3 := by decide
  obtain ⟨st', m', e', -⟩ := Refine.Graupel.Witness.start_ok S (Refine.Graupel.Witness.first S) 1 hS z.1 ⟨{0, 1, 2}, 0⟩
    (arr 48#usize seed) rfl rfl holds (tab.trans tab') ((all _).2 hi) (show 2 ≤ #({0, 1, 2} : Finset Party) by decide) fun j => (all j).1
  refine ⟨_, z, d, ⟨{0, 1, 2}, 0⟩, _, _, brief en (by simp), e, ed, by rw [hd]; exact bytes_slice .., ?_, e'⟩
  rw [Slice.length, ← bytes_length, bytes_slice]
  exact (Refine.Graupel.Hash.taskBytes_le _ _).trans (by decide)
set_option maxRecDepth 20000 in
theorem new_moves (hS : Parties) : ∃ h x₂ x₄ x₅ x₆ x₇ t m₁ m₂ m₄ m₅ m₆ m₇ m, dep.outputs weights (1, 0) seed
    [(0, .inr (.offer h)), (0, .inl order), (0, .inr (.bytes x₂)), (0, .inr (.bytes x₄)), (0, .inr (.bytes x₅)),
      (0, .inr (.bytes x₆)), (0, .inr (.bytes x₇)), (1, .inl (.other (.inl (.inl t))))] (first (1, 0)) =
    [(none, []), (some m₁, []), (some m₂, []), (some m₄, []), (some m₅, []), (some m₆, []), (some m₇, [.key tb.pk]), (some m, [])] := by
  obtain ⟨tid, nonce, e⟩ := greet_core (C := here) (core (1, 0)) (store (1, 0)) 0 request (newNo 0) (fixed 48 (arr 48#usize seed).val)
  obtain ⟨s₁, ⟨g₁, g1⟩, e1⟩ := new_starts (D := dep) (W := weights) (s := (1, 0)) (r := 0) (seed := seed)
    (m := { first (1, 0) with offered := 0 })
    (P := fun y => ∃ g, here.NewGreeted ((core (1, 0)).put 0 (.greeted ⟨request, newNo 0, fixed 48 (arr 48#usize seed).val⟩ tid nonce)) g 0 y.1)
    asks rfl setting.apart rfl (show 0 < 3 by decide) seated ⟨1#u8, rfl⟩ ⟨group, fixed_arr 64#usize _, rfl, rfl, pk_eq ▸ group_pk, rfl⟩
    fun old new x i k h1 h2 h3 hi ⟨k1, k2, k3, k4, k5⟩ => by
      have k1 : dig k.handle = 0 := k1
      have k2 : k.threshold.val = 2 := k2
      have k3 : k.parties.val = 3 := k3
      have named : Named here.X.toExt k id' := fun x hx =>
        spec_mono (here.key_id k x k4 k5 hx) fun d hd => hd.trans (by rw [k1, k2, k3, hash_run, id', tb_published]; rfl)
      obtain ⟨out, e1, h1⟩ := ok_of ((((hP.1 here (core (1, 0)) (store (1, 0)) 0 rfl).2.1 rfl (arr 64#usize (Witness.seed (1, 0)))
        (arr 32#usize 0) i noNames k old new x (arr 48#usize seed) 0 id' (bytes_arr 64#usize _) (bytes_arr 32#usize _) named k4
        (stands_nil noNames_val rfl) h1 h2).2 k5).1 id' {0, 1} hi h3)
      rcases out with s₁ | a
      · have g1 := h1.2.2.1
        erw [e] at g1
        exact ⟨s₁, e1, _, g1⟩
      · exact (h1.2 ⟨⟨admitted.1, rfl, k2, k3⟩, (if_neg fun c => absurd (congrArg Fin.val c.1) (show (1 : ℕ) ≠ 0 by decide)).trans
          (if_pos ⟨rfl, by decide, rfl⟩), rfl⟩).elim
  generalize fixed 48 (arr 48#usize seed).val = s at g1
  obtain ⟨x₂, u, caps, t, rid, a₂, b⟩ := greeted_ok (C := here) (g := g₁)
    (put_runs (c := core (1, 0)) (r := 0) (.greeted ⟨request, newNo 0, s⟩ tid nonce)) (new_mem.2 (show (0 : Party).val < 3 by decide))
  obtain ⟨s₂, g₂, e2, h2, -⟩ := advance_ok ((hP.1 here _ _ 0 rfl).2.2.1.2 _ x₂ g1) _ ⟨⟨_, _, rfl⟩, a₂⟩ b (by simp)
  obtain ⟨x₄, d₄, b, p, l₄, a₄, e⟩ := near_ok (C := here) (g := g₂) (put_runs (r := 0) (.joined ⟨request, newNo 0, s⟩ rid))
    (show 128 ≤ (newNo 0).val by decide) (show (newNo 0).party ∈ Reshare.low 2 by decide)
  obtain ⟨s₄, g₄, e4, h4, -⟩ := advance_ok ((hP.1 here _ g₂ 0 rfl).2.2.2.2.1 _ x₄ h2) _ ⟨⟨_, _, rfl⟩, a₄⟩ e (by simp)
  obtain ⟨x₅, l, t, view, w, a₅, e⟩ := added_ok (C := here) (g := g₄) (put_runs (r := 0) (.added ⟨request, newNo 0, s⟩ rid p b))
    (show (newNo 0).party.val < 3 by decide)
  obtain ⟨s₅, g₅, e5, h5, -⟩ := advance_ok ((hP.1 here _ g₄ 0 rfl).2.2.2.2.2.1 _ x₅ h4) _ ⟨⟨_, rfl⟩, a₅⟩ e (by simp)
  obtain ⟨x₆, y, v, a₆, e⟩ := weighed_ok (C := here) (g := g₅) (put_runs (r := 0) (.weighed ⟨request, newNo 0, s⟩ rid view p w))
    (show 128 ≤ (newNo 0).val by decide)
  obtain ⟨s₆, g₆, e6, h6, -⟩ := advance_ok (((hP.1 here _ g₅ 0 rfl).2.2.2.2.2.2.1 _ x₆).2 h5) _ ⟨⟨_, rfl⟩, a₆⟩ e (by simp)
  obtain ⟨x₇, z, d, t, y, x', l7, e7, ed, hx, lx, e8⟩ := stores hP seed hS h6 (put_runs _) rfl rfl
  refine ⟨0, bytes x₂.val, bytes x₄.val, bytes x₅.val, bytes x₆.val, bytes x₇.val, t, bytes s₁.2.val, bytes s₂.2.val,
    bytes s₄.2.val, bytes s₅.2.val, bytes s₆.2.val, bytes z.2.2.val, bytes y.2.val, ?_⟩
  rw [outputs_cons (offers 0), outputs_cons e1]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (rounds (st := s₁.1) (by simp only [update_self]) rfl ?_ e2 e4 e5 e6 e7 ed hx e8))
  simp only [List.forall_mem_cons]
  exact ⟨brief a₂ (by simp), l₄.trans (by decide), brief a₅ (by simp), brief a₆ (by simp), l7, lx, by simp⟩
end Moving
theorem moves (hP : Participants) (hS : Parties) : Moves :=
  ⟨Moving.dep, weights, keyOf, Moving.tb, 0, store, (0, 0), (1, 0), Moving.order, 0, standard _ _ _, Moving.old_moves hP 0,
    Moving.new_moves hP 0 hS⟩
end Refine.GraupelReshare.Witness
