import Refine.NunatakCores.Proof.Batch.Engine
import Refine.NunatakCores.Proof.Batch.Origins
import Refine.NunatakCores.Proof.Batch.Bits
import Refine.NunatakCores.Proof.Batch.Ring
import Refine.SeedEngine.Proof.Plan
/-! # Reads, gifts and loops -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open seed_engine (run.Run)

/-! ## The machine's steps, taken apart -/
theorem bind_ok {α β : Type} {m : Halts α} {f : α → Halts β} {b : β} : (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m <;> simp [Bind.bind, Except.bind]
theorem map_ok {α β : Type} {m : Halts α} {f : α → β} {b : β} : (f <$> m) = .ok b ↔ ∃ a, m = .ok a ∧ f a = b := by
  cases m <;> simp [Functor.map, Except.map]
theorem pure_ok {β : Type} {a b : β} : (pure a : Halts β) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem need_ok {p : Prop} {u : Unit} : need p = .ok u ↔ p := by unfold need; split <;> simp [*]
theorem draws_ok {α : Type} {o : Option α} {a : α} : Batch.draws o = .ok a ↔ o = some a := by cases o <;> simp [Batch.draws]
theorem each_zero {σ : Type} (x : σ) (f : σ → ℕ → Halts σ) : each 0 x f = .ok x := rfl
theorem each_succ {σ : Type} {n : ℕ} {x y : σ} {f : σ → ℕ → Halts σ} :
    each (n + 1) x f = .ok y ↔ ∃ a, each n x f = .ok a ∧ f a n = .ok y := by
  simp only [each, List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, bind_ok]
theorem each_le {σ : Type} {n k : ℕ} {x y : σ} {f : σ → ℕ → Halts σ} (h : each n x f = .ok y) (hk : k ≤ n) : ∃ a, each k x f = .ok a := by
  induction n generalizing y with
  | zero => exact ⟨x, by rw [Nat.le_zero.1 hk]; rfl⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with l | rfl
    · obtain ⟨a, e, -⟩ := each_succ.1 h
      exact ih e (by omega)
    · exact ⟨y, h⟩
/-- A property that each step keeps holds at the end. -/
theorem each_keeps {σ : Type} {n : ℕ} {x y : σ} {f : σ → ℕ → Halts σ} (I : σ → Prop) (h : each n x f = .ok y) (h0 : I x)
    (hs : ∀ a i a', i < n → I a → f a i = .ok a' → I a') : I y := by
  induction n generalizing y with
  | zero => cases h; exact h0
  | succ n ih =>
    obtain ⟨a, e, e'⟩ := each_succ.1 h
    exact hs a n y (by omega) (ih e fun a i a' hi => hs a i a' (by omega)) e'
/-- A loop on 0..b follows the steps of the machine, with R between its state and that of the machine before turn i. -/
theorem each_loop {σ τ β : Type} {x y : σ} {f : σ → ℕ → Halts σ} (body : Span × τ → Result (ControlFlow (Span × τ) β)) (R : ℕ → τ → σ → Prop)
    (post : β → Prop) (b : Usize) (s : τ) (h : each b.val x f = .ok y) (h0 : R 0 s x)
    (hs : ∀ (i : Usize) it it' s a a', i.val < b.val → nextOf it = ok (some i, it') → R i.val s a → f a i.val = .ok a' →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ R (i.val + 1) s' a' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R b.val s y → body (it, s) ⦃ r => ∃ z, r = .done z ∧ post z ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun i s => ∃ a, each i x f = .ok a ∧ R i s a) post _ b s (by simp) ⟨x, rfl, h0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨a, ea, ha⟩
    obtain ⟨a', ea'⟩ := each_le h (show i.val + 1 ≤ b.val by omega)
    obtain ⟨c, ec, ec'⟩ := each_succ.1 ea'
    obtain rfl : a = c := by rw [ea] at ec; exact Except.ok.inj ec
    exact spec_mono (hs i it it' s a a' hi e ha ec') fun r ⟨s', e1, e2⟩ => ⟨s', e1, a', ea', e2⟩
  · rintro it it' s e ⟨a, ea, ha⟩
    obtain rfl : a = y := by rw [ea] at h; exact Except.ok.inj h
    exact hd it it' s e ha
theorem mapM_ok {α β : Type} [Inhabited α] [Inhabited β] {f : α → Halts β} {l : List α} {r : List β} (h : l.mapM f = .ok r) :
    r.length = l.length ∧ ∀ i < l.length, f l[i]! = .ok r[i]! := by
  induction l generalizing r with
  | nil => cases h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, e, c, e', rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih e'
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using e
    | succ i => simpa using h2 i (by simpa using hi)

/-! ## Reads and gifts -/
/-- The state of the code holds x, under a plan that keeps the rules. -/
structure Live (r : run.Run) (x : Party) : Prop where
  W : Words64
  ok : RunOk x.plan
  runs : Runs r x
/-- What gifts leave alone. -/
def Still (x x' : Party) : Prop := x'.plan = x.plan ∧ x'.me = x.me ∧ x'.rid = x.rid ∧ x'.done = x.done ∧ x'.stage = x.stage
theorem Still.refl (x : Party) : Still x x := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Still.trans {x y z : Party} (a : Still x y) (b : Still y z) : Still x z :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩
variable {r : run.Run} {x x' : Party}
theorem enter_still {w b : ℕ} {l : List ℕ} (h : enter x w b l = .ok x') : Still x x' := by
  simp only [enter, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact .refl x
theorem reveal_still {w b : ℕ} {l : List ℕ} (h : reveal x w b l = .ok x') : Still x x' := by
  simp only [reveal, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact .refl x
theorem give_still {w c : ℕ} {ring v} (h : give x w ring c v = .ok x') : Still x x' := by
  simp only [give, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact .refl x
theorem hand_still {w c : ℕ} {ring v} (h : hand x w ring c v = .ok x') : Still x x' := by
  simp only [hand, bind_ok, pure_ok] at h; obtain ⟨_, _, rfl⟩ := h; exact .refl x
theorem form_still (x : Party) : Still x x.form := .refl x

theorem plan_spec (L : Live r x) : run.Run.impl.plan r ⦃ P => P = x.plan ⦄ := (tells L.W r x L.ok L.runs).2.1
theorem rid_spec (L : Live r x) : run.Run.impl.rid r ⦃ d => bytes d.val = x.rid ⦄ := (tells L.W r x L.ok L.runs).1
theorem done_spec (L : Live r x) : run.Run.impl.done r ⦃ d => d.val = x.done ⦄ := (tells L.W r x L.ok L.runs).2.2.1
theorem _root_.Refine.SeedEngine.Batch.IsVec.qs_length {m k c : ℕ} {ring d v} (h : IsVec m k ring c d v) (e : ring = .Residue) (t : v.There) :
    v.qs.length = c := by
  subst e
  cases d <;> cases v <;> simp_all [IsVec, Vec.There, Vec.qs]
  obtain ⟨a, -, b⟩ := h
  rw [← b, List.length_map, a]
theorem holdsBits_of {m c : ℕ} {w : List U64} {v : Vec} (h : Planes m 1 c w v.ks) : HoldsBits m w (digitsOf v) ∧ (digitsOf v).length = c := by
  have e : (digitsOf v).length = c := by rw [digitsOf, List.length_map, h.2.2]; simp
  exact ⟨⟨v.ks, e ▸ h, rfl⟩, e⟩
theorem points_spec (L : Live r x) (w : Usize) {c : ℕ} {v : List Fq} (h : points x w.val c = .ok v) :
    run.Run.residues r w ⦃ s => HoldsQ s.val v ∧ s.val.length = c ⦄ := by
  simp only [points, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 w).1 h1).2.2.1 fun s e => ?_
  have is := L.runs.store.points.2 w.val (L.runs.store.points.1 ▸ h1)
  have e := is.asQ h2 e
  have := is.qs_length h2 t
  rw [← e.2, List.length_map, h3] at this; exact ⟨e, this⟩
theorem planes_spec' (L : Live r x) (w : Usize) {c : ℕ} {v : List K} (h : planes x w.val c = .ok v) :
    run.Run.bits r w ⦃ s => Planes (Batch.deg x.plan) (Batch.deg x.plan) c s.val v ⦄ := by
  simp only [planes, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 w).1 h1).1 fun s e => ?_
  rwa [AsBits, if_pos ⟨h2, t⟩, h3] at e
theorem known_spec (L : Live r x) (w : Usize) {c : ℕ} {v : List ℕ} (h : known x w.val c = .ok v) :
    run.Run.known_bits r w ⦃ s => HoldsBits (Batch.deg x.plan) s.val v ∧ v.length = c ⦄ := by
  simp only [known, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 w).1 h1).2.1 fun s e => ?_
  rw [AsBits, if_pos ⟨h2, t⟩, h3] at e
  exact holdsBits_of e
theorem shown_bits_spec (L : Live r x) (u : Usize) {c : ℕ} {v : List ℕ} (h : shownBits x.plan x.mem.publics u.val c = .ok v) :
    run.Run.public_bits r u ⦃ s => HoldsBits (Batch.deg x.plan) s.val v ∧ v.length = c ⦄ := by
  simp only [shownBits, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 u).2.1 h1).1 fun s e => ?_
  rw [AsBits, if_pos ⟨h2, t⟩, h3.1] at e
  exact holdsBits_of e
theorem shown_q_spec (L : Live r x) (u : Usize) {c : ℕ} {v : List Fq} (h : shownQ x.plan x.mem.publics u.val c = .ok v) :
    run.Run.public_residues r u ⦃ s => HoldsQ s.val v ∧ s.val.length = c ⦄ := by
  simp only [shownQ, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 u).2.1 h1).2.1 fun s e => ?_
  have is := L.runs.store.publics.at h1 h3.2
  have e := is.asQ h2 e
  have := is.qs_length h2 t
  rw [← e.2, List.length_map, h3.1] at this; exact ⟨e, this⟩
/-- The words hold bit b of each number. -/
def BitOf (w : List U64) (b : ℕ) (l : List ℕ) : Prop := w.length = (l.length + 63) / 64 ∧ ∀ i, bit w i = (l[i]!).testBit b
theorem enter_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec U64) {b : ℕ} {l : List ℕ} (h : enter x w.val b l = .ok x') (hv : BitOf v.val b l) :
    run.Run.enter_bits r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [enter, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  refine spec_mono ((((gifts L.W r x L.ok L.runs w l.length).1 v).2.1 hv.1).2 m) fun r' h => ⟨L.W, L.ok, ?_⟩
  rwa [lanes_bitVec _ b _ _ hv.2] at h
theorem reveal_spec (L : Live r x) (u : Usize) (v : alloc.vec.Vec U64) {b : ℕ} {l : List ℕ} (h : reveal x u.val b l = .ok x') (hv : BitOf v.val b l) :
    run.Run.give_public r u v ⦃ r' => Live r' x' ⦄ := by
  simp only [reveal, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  refine spec_mono ((((gifts L.W r x L.ok L.runs u l.length).1 v).2.1 hv.1).1 m) fun r' h => ⟨L.W, L.ok, ?_⟩
  rwa [lanes_bitVec _ b _ _ hv.2] at h
theorem give_bits_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec U64) {y : List K} (h : give x w.val .Bit y.length (.k y) = .ok x')
    (hv : Planes (Batch.deg x.plan) (Batch.deg x.plan) y.length v.val y) : run.Run.give_bits r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [give, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  refine spec_mono (((gifts L.W r x L.ok L.runs w y.length).1 v).1 m hv.1) fun r' h => ⟨L.W, L.ok, ?_⟩
  rwa [show lanesOf _ _ y.length v.val = y from hv.2.2.symm] at h
theorem give_q_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec U32) {c : ℕ} {y : List Fq} (h : give x w.val .Residue c (.q y) = .ok x')
    (hv : HoldsQ v.val y) (hc : v.val.length = c) : run.Run.give_residues r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [give, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  exact spec_mono (((gifts L.W r x L.ok L.runs w c).2.1 v hc hv.1).1 m) fun r' h => ⟨L.W, L.ok, hv.2 ▸ h⟩
theorem hand_q_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec U32) {c : ℕ} {y : List Fq} (h : hand x w.val .Residue c (.q y) = .ok x')
    (hv : HoldsQ v.val y) (hc : v.val.length = c) : run.Run.hand_residues r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [hand, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  exact spec_mono (((gifts L.W r x L.ok L.runs w c).2.1 v hc hv.1).2.2 m) fun r' h => ⟨L.W, L.ok, hv.2 ▸ h⟩
theorem hand_k_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec seed_engine.k.K) {c : ℕ} (h : hand x w.val .K c (.k (elsK v.val)) = .ok x')
    (hc : v.val.length = c) : run.Run.hand_k r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [hand, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  exact spec_mono (((gifts L.W r x L.ok L.runs w c).2.2.2.2.1 v hc).2 m) fun r' h => ⟨L.W, L.ok, h⟩
theorem hand_f_spec (L : Live r x) (w : Usize) (v : alloc.vec.Vec seed_engine.fq.F) {c : ℕ} (h : hand x w.val .F c (.f (elsF v.val)) = .ok x')
    (hr : RedF v.val) (hc : v.val.length = c) : run.Run.hand_f r w v ⦃ r' => Live r' x' ⦄ := by
  simp only [hand, bind_ok, pure_ok, need_ok] at h
  obtain ⟨_, m, rfl⟩ := h
  exact spec_mono (((gifts L.W r x L.ok L.runs w c).2.2.2.2.2.1 v hc hr).2 m) fun r' h => ⟨L.W, L.ok, h⟩
theorem settle_spec (L : Live r x) (h : x.stage = .Ready) : run.Run.settle r ⦃ o r' => o = .Ok () ∧ Live r' x.form ⦄ := by
  refine spec_mono (finishes L.W r x L.ok L.runs).1 ?_
  rintro ⟨o, r'⟩ ⟨h1, h2⟩
  simp only [Party.settle, h, if_true, Party.ends] at h1 h2
  refine ⟨?_, L.W, L.ok, h2⟩
  cases o <;> simp_all [Matches]

/-! ## States of a batch -/
/-- What the steps between two rounds leave alone. -/
def Keeps (y y' : State) : Prop := y'.order = y.order ∧ y'.layout = y.layout ∧ Still y.x y'.x
theorem Keeps.refl (y : State) : Keeps y y := ⟨rfl, rfl, .refl _⟩
theorem Keeps.trans {x y z : State} (a : Keeps x y) (b : Keeps y z) : Keeps x z := ⟨b.1.trans a.1, b.2.1.trans a.2.1, a.2.2.trans b.2.2⟩
variable {sh : key.Share} {b : batch.Batch} {y : State}
theorem Prepares.live (W : Words64) (h : Prepares sh b y) : Live b.run y.x := ⟨W, h.run.2.1, h.run.1⟩
/-- Gifts keep the state of a batch. -/
theorem Prepares.with (h : Prepares sh b y) (L : Live r x) (s : Still y.x x) : Prepares sh { b with run := r } { y with x } :=
  ⟨⟨L.runs, L.ok, s.2.1.trans h.run.2.2⟩, ⟨h.layout.1, s.1 ▸ h.layout.2⟩, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks, h.joint,
    h.difference⟩
section
variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}
theorem _root_.Refine.NunatakCores.Lays.row (h : Lays p o A l P) : Row p := h.accepts.1.1
theorem _root_.Refine.NunatakCores.Lays.deg_eq (h : Lays p o A l P) : Batch.deg P = NunatakCores.deg p := by
  obtain ⟨a, -, b⟩ := h.accepts.1.2.1
  simp only [Batch.deg, degreeOf, NunatakCores.deg, a, b]
theorem _root_.Refine.NunatakCores.Lays.lower (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) : Lower P p o l.roles s (slot l s) := by
  have := h.slots.1
  rw [slot, getElem!_pos _ _ (by omega)]; exact (h.slots.2 s (by omega)).1
theorem _root_.Refine.NunatakCores.Lays.upper (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) :
    Upper P p o (knownAt P l) (tagsAt P l) s (slot l s) := by
  have := h.slots.1
  rw [slot, getElem!_pos _ _ (by omega)]; exact (h.slots.2 s (by omega)).2
/-- The origins of a side: their count, and the numbers of the new and of the carried items. -/
theorem _root_.Refine.NunatakCores.Lays.side (h : Lays p o A l P) {side : ℕ} (hs : side < 2) :
    originsOf (l.from.val.map (·.val)) side = sideOf o side ∧
    (sideOf o side).length = attempts o * (if side = 0 then 1 else p.stages.val) ∧ (sideOf o side).countP IsNew = tally o side false ∧
    tally o side false + tally o side true = (sideOf o side).length ∧ (∀ x, .New x ∈ sideOf o side → x.val < tally o side false) ∧
    ∀ x a, .Carried x a ∈ sideOf o side → x.val < tally o side true ∧ a.val < tally o 0 true + tally o 1 true := by
  have l := h.accepts.1.2.2.2.2
  have t := h.row.block_eq
  have c0 := side_count l hs false
  have c1 := side_count l hs true
  refine ⟨congrArg (originsOf · side) h.from, side_length l side, by simpa using c0, ?_, fun x m => ?_, fun x a m => ?_⟩
  · rw [← c0, ← c1, List.length_eq_countP_add_countP (p := fun x => decide (IsNew x = !false))]
    congr 1
    exact List.countP_congr fun x _ => by cases IsNew x <;> simp
  all_goals
    obtain ⟨k, hk, i, hi, e, e'⟩ := mem_sideOf hs m
    have := origin_lt l h.accepts.2.1 (by omega) hk hi
    rwa [← e', e] at this
theorem _root_.Refine.NunatakCores.Lays.from_length (h : Lays p o A l P) :
    l.from.val.length = attempts o ∧ 0 < attempts o ∧ attempts o ≤ 64 ∧ ∀ a ∈ l.from.val, a.val.length = 1 + p.stages.val := by
  have e := h.from
  refine ⟨by simpa [lists, origins, carries, attempts] using congrArg List.length e, h.accepts.1.2.2.1, h.accepts.2.1, fun a m => ?_⟩
  have : a.val ∈ origins o := e ▸ List.mem_map_of_mem m
  obtain ⟨k, hk, e'⟩ := List.mem_mapIdx.1 this
  rw [← e']
  simpa using carries_mem h.accepts.1.2.2.2.2 _ (List.getElem_mem hk)
theorem tagPanel_bit (p : Profile) (r : Roles) (v j : ℕ) :
    (tagPanel p r v).testBit j = true ↔ j ∈ panel r.signers.val r.preparers.val (2 * p.f.val + 1) v := by
  rw [tagPanel, setOf', ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
end
theorem Prepares.rank_lt (h : Prepares sh b y) {j : ℕ} (e : y.rank = some j) :
    j < T sh.group.profile ∧ signer y.layout.roles j = sh.me.val := by
  have L := h.layout.2
  have r := h.rank.2
  rw [e, rankOf] at r
  split at r
  · have m : sh.me.val ∈ listed y.order.signers.val := by
      have := h.run.2.1.plain.target_lt h.run.1.bounds.1
      have := h.run.2.1.plain.n_le
      exact List.mem_filter.2 ⟨List.mem_range.2 (by rw [← h.run.2.2]; omega), ‹_›⟩
    have lt := List.idxOf_lt_length_of_mem m
    cases r
    refine ⟨lt.trans_eq ((listed_length _).trans L.accepts.1.2.2.2.1.1), ?_⟩
    rw [signer, L.roles.2.1, getElem!_pos (listed y.order.signers.val) _ lt, List.getElem_idxOf]
  · cases r

end Refine.NunatakCores.Prep
