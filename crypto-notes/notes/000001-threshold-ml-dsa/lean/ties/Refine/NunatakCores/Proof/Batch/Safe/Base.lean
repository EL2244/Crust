import Refine.NunatakCores.Proof.Batch.Base
import Refine.NunatakCores.Statement.BatchSafe
import Refine.SeedEngine.Proof.Run.SafeReach
/-! # The invariants of a batch, and gifts that keep them -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe

/-! ## The engine -/
/-- What holds of the engine's state besides Good. -/
structure Extra (x : Party) : Prop where
  sorted : ∀ l ∈ x.waiting, l.Pairwise (· < ·)
  voids : ∀ p < x.plan.steps.val.length, (Batch.step x.plan p).round.val ≤ x.done → ∀ u ∈ (Batch.step x.plan p).voids, (x.mem.publics u.val).There
  loose : ∀ p < x.plan.steps.val.length, ∀ t, (Batch.step x.plan p).kind = .Loose t → t.val = x.me → (Batch.step x.plan p).round.val ≤ x.done →
    (x.mem.handed p).There
  final : x.stage = .Verdict ∨ x.stage = .Passed → x.done = rounds x.plan ∧ ∀ w < x.plan.own_wires.val, Free x.plan w →
    (node x.plan w).output = true → (node x.plan w).ready.val ≤ x.done → (x.mem.points w).There
/-- The lengths that the batch reads off vectors of residues, and the form of the weights. -/
structure Sized (x : Party) : Prop where
  values : ∀ w c, IsWire x.plan w .Residue c → (x.mem.values w).qs ≠ [] → (x.mem.values w).There ∧ (x.mem.values w).qs.length = c
  publics : ∀ u c, IsShown x.plan u .Residue c → (x.mem.publics u).There → (x.mem.publics u).qs.length = c
  weights : ∀ y ∈ x.link, ∀ i < y.weights.length, modOf x.plan i = 0 → y.weights[i]!.length = 9 ∧ ∀ b ∈ y.weights[i]!, b.length = tied x.plan i ∧ ∀ c ∈ b, c < q
/-- The engine's state between a reply and the next message. -/
structure Ok (x : Party) : Prop where
  W : Words64
  good : Good x
  extra : Extra x
  sized : Sized x
  ready : x.stage = .Ready
  prepares : x.Prepares
/-- A gift keeps the state in order, and loses nothing. -/
def Next (x x' : Party) : Prop := Ok x' ∧ Still x x' ∧ More x.mem x'.mem
variable {x x' : Party}
theorem Next.refl (h : Ok x) : Next x x := ⟨h, .refl x, .refl _⟩
theorem Next.trans {x y z : Party} (a : Next x y) (b : Next y z) : Next x z := ⟨b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
theorem Ok.plain (h : Ok x) : Plain x.plan := h.good.1.1.plain
theorem Ok.at (h : Ok x) : Batch.Proof.Safe.At x x.done := (ready_of h.good (r := x.done) ⟨.inl h.ready, le_rfl⟩).2
theorem Ok.until (h : Ok x) {r : ℕ} (hr : x.done ≤ r) : x.Until r := ⟨.inl h.ready, hr⟩
theorem sized_of {r : seed_engine.run.Run} (h : Plain x.plan) (R : Runs r x) : Sized x := by
  refine ⟨fun w c ⟨a, b, e⟩ n => ?_, fun u c ⟨a, b, e, k⟩ t => e ▸ (R.store.publics.at a k).qs_length b t, fun y hy i hi z => ?_⟩
  · have t : (x.mem.values w).There := fun e => n (by rw [e]; rfl)
    exact ⟨t, e ▸ (R.store.values.2 w (R.store.values.1 ▸ a)).qs_length b t⟩
  · have l := R.link.1
    rw [show x.link = some y from hy] at l
    obtain ⟨s, -, hs⟩ : ∃ s, r.link = some s ∧ IsLinked x.plan s y := by
      revert l; cases r.link <;> intro l <;> cases l; exact ⟨_, rfl, ‹_›⟩
    have := hs.2.2.1.2 i hi
    rwa [z] at this

/-- A change of memory that keeps the private replies, the values of residues and the public residues. -/
theorem Ok.grows (h : Ok x) {m : Mem} (g : Grows x.plan x.me x.done x.mem m)
    (hh : ∀ p < x.plan.steps.val.length, (Batch.step x.plan p).round.val ≤ x.done → m.handed p = x.mem.handed p)
    (hv : ∀ w, (node x.plan w).ring = .Residue → m.values w = x.mem.values w)
    (hp : ∀ u, (Batch.shown x.plan u).ring = .Residue → m.publics u = x.mem.publics u) : Next x { x with mem := m } :=
  ⟨⟨h.W, good_grows h.good (h.until le_rfl) g, ⟨h.extra.sorted, fun p a b u hu => g.publics _ (h.extra.voids p a b u hu),
    fun p a t b c d => (hh p a d).symm ▸ h.extra.loose p a t b c d, fun s => by rcases s with s | s <;> cases h.ready.symm.trans s⟩,
    ⟨fun w c i => (hv w i.2.1).symm ▸ h.sized.values w c i, fun u c i => (hp u i.2.1).symm ▸ h.sized.publics u c i, h.sized.weights⟩,
    h.ready, h.prepares⟩, .refl x, g.toMore⟩
theorem enter_fine (h : Ok x) {w b : ℕ} {l : List ℕ} (m : x.MayEnter w .Bit l.length) :
    Fine (enter x w b l) fun x' => Next x x' ∧ (x'.mem.values w).There :=
  .need m (.pure ⟨h.grows (grows_values (k_there _) (fun _ => isK_k _) m.2.1) (fun _ _ _ => rfl)
    (fun u e => Function.update_of_ne (by rintro rfl; cases m.1.2.1.symm.trans e) ..) fun _ _ => rfl, by simpa [Party.enter, bitVec] using k_there _⟩)
theorem reveal_fine (h : Ok x) {u b : ℕ} {l : List ℕ} (m : x.MayShow u l.length) :
    Fine (reveal x u b l) fun x' => Next x x' ∧ (x'.mem.publics u).There :=
  .need m (.pure ⟨h.grows (grows_publics (k_there _) fun _ => isK_k _) (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun a e => Function.update_of_ne (by rintro rfl; cases m.1.2.1.symm.trans e) .., by simpa [Party.show, bitVec] using k_there _⟩)
theorem give_fine (h : Ok x) {w c : ℕ} {ring v} (m : x.MayGive w ring c) (s : Shape ring v) : Fine (give x w ring c v) (Next x) :=
  .need m (.pure (h.grows (grows_points (by rintro ⟨_, _, e | e⟩ <;> rw [m.2.1] at e <;> cases e) s.there (fun r => (m.1.2.1.symm.trans r ▸ s).bit)
      fun _ => m.2.2.2)
    (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl))
theorem hand_fine (h : Ok x) {p c : ℕ} {ring v} (m : x.MayHand p ring c) : Fine (hand x p ring c v) (Next x) :=
  .need m (.pure (h.grows (grows_handed _) (fun a ha r => Function.update_of_ne (by
    rintro rfl
    have := (h.plain.steps a ha).2.2.2.1
    have := m.2.2.2.1.2
    omega) ..) (fun _ _ => rfl) fun _ _ => rfl))
theorem weigh_next (h : Ok x) {i : ℕ} {l : List (List ℕ)} (m : x.MayWeigh i l) : Next x (x.giveFactors i l) := by
  obtain ⟨M, wa, kn, L, K⟩ := h.at
  obtain ⟨l', hl, e⟩ := m.2.1
  refine ⟨⟨h.W, ⟨h.good.1, ?_⟩, ⟨h.extra.sorted, h.extra.voids, h.extra.loose, h.extra.final⟩,
    ⟨h.sized.values, h.sized.publics, fun y hy => ?_⟩, h.ready, h.prepares⟩, .refl x, .refl _⟩
  · rw [show (x.giveFactors _ _).stage = .Ready from h.ready]
    refine ⟨M, wa, kn, ⟨by simpa [Party.giveFactors] using L.there, fun y h => ?_, fun y h => ?_, fun y h => ?_, fun p y h => ?_,
      fun p y h l b c => ?_⟩, K⟩
    iterate 4
      obtain ⟨y', a, rfl⟩ := Option.map_eq_some_iff.1 h
      first | exact L.early y' a | exact L.weights y' a | exact L.before y' a | exact L.coin p y' a
    obtain rfl : l = l' := Option.mem_unique b hl
    have : l.after.val + 2 ≤ x.done := c
    omega
  · obtain ⟨y', a, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact h.sized.weights y' a

/-! ## Reads -/
theorem source_free (F : FlowOk x.plan) {w : Wire} {ring c f} (s : Source x.plan w ring c f) : Free x.plan w.val ∧ IsDrawn x.plan w.val := by
  obtain ⟨⟨i, -⟩, G, a, e, -, u, -⟩ := s
  refine ⟨⟨i.1, fun t ht => ⟨fun _ e' => ?_, fun b hb e' => ?_⟩, fun _ _ _ => .inl ⟨G, a, .inl e, u⟩⟩, G, a, .inl e⟩
  swap
  · obtain ⟨G', i', e1 | e1, e2⟩ := F.also.2 t ht b hb <;> rw [e', e] at e1 <;> cases e1
    rw [u] at e2; cases e2
  obtain ⟨p, hp, rfl⟩ := exists_step ht
  obtain ⟨b, hb, e'⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨G', i', e1 | e1, e2⟩ | ⟨⟨_, e1⟩, -⟩ := (F.masks p hp b hb).1 <;> rw [e', e] at e1 <;> cases e1
  rw [u] at e2; cases e2
theorem points_fine (h : Ok x) {w : Wire} {c f} (s : Source x.plan w .Residue c f) : Fine (points x w.val c) fun _ => True := by
  obtain ⟨fr, dr⟩ := source_free h.good.1.2.1 s
  have := rounds_lt h.W h.plain
  have := h.good.1.2.2.2
  have := read_other fr.1 (by rw [s.1.1.2.1]; simp)
  exact .need ⟨s.1.1, h.at.1.points h.prepares _ fr (.inr (.inr dr)) (by omega)⟩ (.pure trivial)
theorem word_small {j : ℕ} (h : j < 32) : (Build.word j).val = j := word_val' (by omega)
/-- The party knows its own sources of bits. -/
theorem own_source (h : Ok x) {w : Wire} {c : ℕ} (s : Source x.plan w .Bit c (own x.me)) :
    (x.mem.values w.val).There ∧ (x.done = 0 → (x.mem.points w.val).There) := by
  obtain ⟨fr, dr⟩ := source_free h.good.1.2.1 s
  have := me_lt h.good.1
  have := h.plain.n_le
  refine ⟨h.at.1.values _ fr (.inr (.inr dr)) ?_, fun e => h.at.1.points h.prepares _ fr (.inr (.inr dr)) (by omega)⟩
  rw [Knows, s.1.2.2, own, knowers, word_small (by omega)]; simp
theorem known_fine (h : Ok x) {w : Wire} {c : ℕ} (s : Source x.plan w .Bit c (own x.me)) : Fine (known x w.val c) fun _ => True :=
  .need ⟨s.1.1, (own_source h s).1⟩ (.pure trivial)
/-- The reply of an opened place, or of a place of residues, is there after its round. -/
theorem reply_there (h : Ok x) {u : Public} {p : ℕ} (hp : p < x.plan.steps.val.length) (hu : (Batch.step x.plan p).public = some u)
    (hr : (Batch.step x.plan p).round.val ≤ x.done) (s : (Batch.step x.plan p).kind = .Open ∨ (Batch.step x.plan p).ring = .Residue) : (x.mem.publics u.val).There := by
  refine h.at.1.publics p hp hr (fun c => ?_) u hu
  rcases s with s | s
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := h.plain.steps p hp
    rw [s] at S
    simp [S.1.1] at c
  · cases s.symm.trans c.1
theorem disclosed_there (h : Ok x) {u : Public} {ring c} (d : Disclosed x.plan u ring c) (hr : (Batch.shown x.plan u.val).ready.val ≤ x.done) :
    IsShown x.plan u.val ring c ∧ (x.mem.publics u.val).There :=
  let ⟨_, r, k, e⟩ := d
  ⟨r.1, reply_there h r.2.2.1 e (r.2.2.2 ▸ hr) (.inl k)⟩

/-! ## Loops -/
theorem each_fine {σ : Type} {n : ℕ} {a : σ} {f : σ → ℕ → Halts σ} (I : ℕ → σ → Prop) (h0 : I 0 a)
    (hs : ∀ i < n, ∀ b, I i b → Fine (f b i) (I (i + 1))) : Fine (each n a f) (I n) := by
  induction n with
  | zero => exact .pure h0
  | succ n ih =>
    have e : each (n + 1) a f = each n a f >>= fun b => f b n := by
      simp only [each, List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [e]
    exact (ih fun i hi => hs i (by omega)).bind (hs n (by omega))
theorem mapM_fine {α β : Type} {f : α → Halts β} {l : List α} (Q : β → Prop) (h : ∀ a ∈ l, Fine (f a) Q) :
    Fine (l.mapM f) fun r => r.length = l.length ∧ ∀ b ∈ r, Q b := by
  induction l with
  | nil => exact .pure (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun b hb => (ih fun c m => h c (List.mem_cons_of_mem _ m)).bind fun r hr => .pure ?_
    exact ⟨by simp [hr.1], fun c m => (List.mem_cons.1 m).elim (· ▸ hb) (hr.2 c)⟩
/-- The same for steps that may refuse. -/
def Sure {α : Type} (a : Work α) (Q : α → Prop) : Prop := Fine a fun e => ∀ r, e = .ok r → Q r
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem Sure.pure {a : α} (h : Q a) : Sure (pure a) Q := Fine.pure (a := Except.ok a) fun r e => by cases e; exact h
theorem Sure.bind {a : Work α} {f : α → Work β} (h : Sure a Q) (hf : ∀ r, Q r → Sure (f r) R) : Sure (a >>= f) R :=
  Fine.bind h fun e he => by
    cases e with
    | ok r => exact hf r (he r rfl)
    | error c => exact Fine.pure (a := Except.error c) fun r e => by cases e
theorem Sure.lift {a : Halts α} (h : Fine a Q) : Sure (liftM a) Q := Fine.map (h.mono fun r hr r' e => by cases e; exact hr)
theorem Sure.mono {a : Work α} {Q' : α → Prop} (h : Sure a Q) (i : ∀ r, Q r → Q' r) : Sure a Q' := Fine.mono h fun _ t r e => i r (t r e)
theorem Sure.answer {e : Except Abort α} (h : ∀ r, e = .ok r → Q r) : Sure (ExceptT.mk (Pure.pure e)) Q := Fine.pure h
end

/-! ## The batch -/
/-- Facts on the order of wires in the program of a batch. -/
structure Flow (l : Layout) (P : Plan) : Prop where
  late : knownAt P l < tagsAt P l
  kept : ∀ L ∈ l.slots.val, ∀ w ∈ L.w.val ++ (L.nonces.toList ++ L.blocks.toList).flatMap (·.kept.val), Free P w.val
  early : ∀ w < P.own_wires.val, ((node P w).op = .Given → (node P w).ring = .Bit → (node P w).ready.val = 0) ∧
    (∀ U, (node P w).op = .OfSet U → (node P w).ready.val = 0) ∧ ∀ a, (node P w).op = .Low a → (node P w).ready.val = 0
  shown : ∀ w < P.own_wires.val, ∀ u ∈ coefficients (node P w).op, ∃ L ∈ l.slots.val, u ∈ nats L.j.val
  source : ∀ w < P.own_wires.val, ∀ a ∈ operands (node P w).op, Free P a
/-- What holds at all times. -/
structure Fixed (sh : key.Share) (y : State) : Prop where
  share : FitShare sh
  lays : Lays sh.group.profile y.order y.layout.roles.preparers y.layout y.x.plan
  flow : Flow y.layout y.x.plan
  me : y.x.me = sh.me.val
  rank : ∀ j ∈ y.rank, j < T sh.group.profile ∧ signer y.layout.roles j = sh.me.val
  lengths : y.nonce.length = attempts y.order * 1280 ∧ y.core.length = attempts y.order * 1536 ∧ y.g.length = attempts y.order * 1280 ∧
    y.own.length = attempts y.order * 1280
/-- What holds between a reply and the next message. -/
def Mid (sh : key.Share) (y : State) : Prop := Fixed sh y ∧ Ok y.x
/-- A part of the work keeps Mid, the order, the layout and the rank, and loses nothing. -/
def Then (sh : key.Share) (y y' : State) : Prop := Mid sh y' ∧ Keeps y y' ∧ y'.rank = y.rank ∧ More y.x.mem y'.x.mem
theorem Then.refl {sh y} (h : Mid sh y) : Then sh y y := ⟨h, .refl y, rfl, .refl _⟩
theorem Then.trans {sh x y z} (a : Then sh x y) (b : Then sh y z) : Then sh x z :=
  ⟨b.1, a.2.1.trans b.2.1, b.2.2.1.trans a.2.2.1, a.2.2.2.trans b.2.2.2⟩
theorem Mid.next {sh y x} (h : Mid sh y) (n : Next y.x x) : Then sh y { y with x } :=
  ⟨⟨⟨h.1.share, n.2.1.1 ▸ h.1.lays, n.2.1.1 ▸ h.1.flow, n.2.1.2.1.trans h.1.me, h.1.rank, h.1.lengths⟩, n.1⟩, ⟨rfl, rfl, n.2.1⟩, rfl, n.2.2⟩
/-- The carried bits at Join, the masks of a signer, the joint part, and the digits of J'. -/
def Carries (p : Profile) (y : State) : Prop := ∀ s < p.slots.val, ∀ side < 2,
  (y.carried (s, side)).length = (givenIn (slot y.layout s) side).length ∧
    ∀ v ∈ y.carried (s, side), v.length = tally y.order side true * placesIn p side s
def Masked (y : State) : Prop := y.rank.isSome → y.mask.length = attempts y.order * 1280
def Lowered (y : State) : Prop := y.rank.isSome → y.low.length = attempts y.order * 1536
def Jointed (p : Profile) (y : State) : Prop := y.joint.length = if 1 < width p 1 then attempts y.order * 1280 else 0
def Celled (y : State) : Prop := y.difference.length = attempts y.order * 1536 ∧
  ∀ L ∈ y.layout.slots.val, ∀ u ∈ nats L.j.val, (y.x.mem.publics u).There

end Refine.NunatakCores.Prep.Sound
