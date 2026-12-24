import Refine.Yedoma.Proof.Code.BuildsFrame
import Refine.SeedEngine.Proof.Full.Calls
import Refine.SeedEngine.Proof.Program.Guards
/-! # The calls that send nothing -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Result Rust yedoma Classical Function Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire Public Line)
open Full (Firm Marks Adds lineWires has_iff prefix_get get_left mem_get spent)
open Full (Call May of_snoc)
open Full.Code (firstCalls_holds laterCalls_holds)
variable [X : seed_engine.Ext] {aes : Cipher} {c d : Program} {n : Net} {z k : ℕ} {α : Type}

omit X in
theorem made {fits : Prop} {f : Program → Result (α × Program)} {r} (hf : fits) (e : f c = ok r) : answers fits f c = some r := by
  simp [answers, hf, e]
omit X in
theorem changed {fits : Prop} {f : Program → Result Program} (hf : fits) (e : f c = ok d) : changes fits f c = some ((), d) := by
  simp [changes, hf, e]
omit X in
theorem sends_zero : n.sends 0 = n := by simp [Net.sends]
omit X in
theorem small {a : ℕ} (h : a < 2 ^ 32) : (word a).val = a := Build.word_val h
omit X in
theorem lane {a : ℕ} (h : a < lanes) : (word a).val = a := small (by unfold lanes at h; omega)
omit X in
theorem round {a : ℕ} (h : a < late) : (word a).val = a := small (by unfold late at h; omega)
omit X in
theorem room_le {r} (h : r = .Bit ∨ r = .Residue ∨ r = .Short) (a : ℕ) : Full.room r a ≤ span r a + 1 ∧ span r a ≤ a ∧ Build.room r a = Full.room r a := by
  rcases h with rfl | rfl | rfl <;> simp [Full.room, Build.room, span] <;> omega
omit X in
theorem served {r} (h : r = .Bit ∨ r = .Residue ∨ r = .Short) : Full.Served r := by
  rcases h with rfl | rfl | rfl <;> simp [Full.Served, PlainRing]
/-- A call other than output, named, check, grow, guard and seal. -/
def Usual (x : Call) : Prop := x ≠ .grow ∧ (∀ i π, x ≠ .named i π) ∧ (∀ r, x ≠ .check r) ∧ (∀ w, x ≠ .first (.output w)) ∧
  (∀ U b, x ≠ .first (.guard U b)) ∧ ∀ b, x ≠ .first (.seal b)
omit X in
theorem same_ahead (e : d.growth.ahead = c.growth.ahead) : c.growth.ahead.val.length ≤ d.growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
    let (a, b) := (c.growth.ahead.val[e]!, d.growth.ahead.val[e]!)
    b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear := by rw [e]; exact ⟨le_rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
omit X in
theorem Shows.usual (h : Shows c n z) {x : Call} (ok : x.Ok c) (hc : 2 ^ 28 + 2 ^ 26 + z + x.cost c < 2 ^ 31) (u : Usual x)
    (e1 : c.plan.ties.val <+: (x.next c).plan.ties.val)
    (e2 : c.growth.ahead.val.length ≤ (x.next c).growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
      let (a, b) := (c.growth.ahead.val[e]!, (x.next c).growth.ahead.val[e]!)
      b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear)
    (e3 : ∀ s ∈ (x.next c).plan.steps.val, s ∈ c.plan.steps.val ∨ ∀ a ∈ s.also.val, a.1.val < (x.next c).plan.nodes.val.length)
    (e4 : (x.next c).growth.nodes = c.growth.nodes) : Step c (x.next c) ∧ Still c (x.next c) :=
  step_of (h.firm.1.marks x (h.firm.1.fine ok) hc u.1 u.2.1 u.2.2.1)
    (h.firm.1.adds h.firm.2 x (h.firm.1.fine ok) u.1 u.2.2.2.1 u.2.2.1 u.2.2.2.2.1) e1 e2 e3 e4 h.spent.1
    h.firm.1.forced ((Says.mk rfl).call x ok u.2.2.2.2.1 u.2.2.2.2.2 u.1).word
omit X in
/-- A call that leaves ties, early places, places and lines. -/
theorem Shows.quiet (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k))
    (h2 : x.adds c ≤ 64 + k) (u : Usual x := by exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)
    (e : (x.next c).plan.ties = c.plan.ties ∧ (x.next c).growth.ahead = c.growth.ahead ∧ (x.next c).plan.steps = c.plan.steps ∧
      (x.next c).growth.nodes = c.growth.nodes ∧ (x.next c).plan.lines = c.plan.lines := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) :
    May c x ∧ Step c (x.next c) ∧ Shows (x.next c) n.tick (z + (64 + k)) := by
  obtain ⟨m, b, hc⟩ := h.may hz x ok h1 h2
  obtain ⟨s, t⟩ := h.usual ok hc u (e.1 ▸ List.prefix_rfl) (same_ahead e.2.1) (fun _ y => .inl (e.2.2.1 ▸ y)) e.2.2.2.1
  have := h.step s b (by rw [s.tiedAll h.firm.1 e.1]; exact h.ties.2.trans (by omega)) 0 (n.calls + 1) (.inl (Nat.zero_le _))
    (fun L y => .inl ⟨L, e.2.2.2.2 ▸ y, .refl _⟩) (.inl t)
  rw [sends_zero] at this
  exact ⟨m, s, this⟩
omit X in
/-- Such a call, which adds the wire Y. -/
theorem Shows.one (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k))
    (h2 : x.adds c ≤ 64 + k) {Y} {y : Node} (e0 : (x.next c).plan.nodes = Build.vec (c.plan.nodes.val ++ [Y]))
    (hy : Y.ring = y.ring ∧ Y.count.val = y.count ∧ Y.ready.val = y.ready ∧ (y.ring = .Bit ∨ y.ring = .Residue ∨ y.ring = .Short) ∧
      y.count < lanes ∧ y.output = false)
    (hc : match y.made with
      | .drawn => (∃ G a, Y.op = .Drawn G a ∧ G.val < (x.next c).plan.regions.val.length ∧ (region (x.next c).plan G.val).stream = .Source) ∧
          Y.known = y.known
      | .given => Y.op = .Given ∧ Y.known = 0#u32
      | .ofSet => (∃ U, Y.op = .OfSet U) ∧ Y.known = y.known
      | .formed => Local Y.op ∧ ∀ U, Y.op ≠ .OfSet U
      | _ => False)
    (u : Usual x := by exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)
    (e : (x.next c).plan.ties = c.plan.ties ∧ (x.next c).growth.ahead = c.growth.ahead ∧ (x.next c).plan.steps = c.plan.steps ∧
      (x.next c).growth.nodes = c.growth.nodes ∧ (x.next c).plan.lines = c.plan.lines := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (e' : (x.next c).plan.checks = c.plan.checks := by rfl) :
    May c x ∧ ∃ n', Shows (x.next c) n' (z + (64 + k)) ∧ n.Adds (word c.plan.nodes.val.length) y n' := by
  obtain ⟨m, s, t⟩ := h.quiet hz x ok h1 h2 u e
  have l := h.firm.1.lengths.1
  have := h.firm.2
  have w : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := small (by omega)
  replace e0 : (x.next c).plan.nodes.val = c.plan.nodes.val ++ [Y] := by rw [e0, Build.vec_val (by simp; omega)]
  have nd : node (x.next c).plan (word c.plan.nodes.val.length).val = Y := by unfold node; rw [w, e0, Build.getElem!_snoc]
  have lt : (word c.plan.nodes.val.length).val < (x.next c).plan.nodes.val.length := by rw [w, e0]; simp
  refine ⟨m, _, ?_, h.unused w.ge, rfl⟩
  rw [update_one]
  refine t.nodes [_] y (fun _ m => List.mem_singleton.1 m ▸ h.unused w.ge) (fun _ m => ?_) hy.2.2.2
  rw [List.mem_singleton.1 m, Comes, IsWire, nd]
  refine ⟨⟨lt, hy.1, hy.2.1⟩, hy.2.2.1, ?_, h.has s w.ge lt (fun _ y => .inl (e.2.2.1 ▸ y)) e', fun _ => ⟨fun _ => ?_, fun G a o => ?_⟩⟩
  · split <;> rename_i o <;> simp only [o] at hc <;> first | exact hc | exact ⟨hc.1.imp fun _ y => y.imp fun _ y => y.1, hc.2⟩
  · rw [e.2.2.2.1, w]; exact h.firm.1.grown.2.2.1
  · split at hc
    · obtain ⟨⟨G', a', e1, e2⟩, -⟩ := hc
      cases o.symm.trans e1; exact e2
    · simp [hc.1] at o
    · obtain ⟨⟨_, e1⟩, -⟩ := hc; simp [e1] at o
    · simp [o, Local] at hc
    · exact hc.elim
omit X in
/-- Such a call, which adds a public vector that the caller gives. -/
theorem Shows.gift (h : Shows c n z) (hz : z + (64 + 0) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + 0))
    (h2 : x.adds c ≤ 64 + 0) {ring a r} (ha : a < lanes) (hr : r < late) (e0 : x.next c = (Build.addShown ring (word a) (word r) true c).2) (u : Usual x) :
    May c x ∧ ∃ n', Shows (x.next c) n' (z + (64 + 0)) ∧ n.Shows (word c.plan.publics.val.length) ⟨ring, a, r, false, .free⟩ n' := by
  obtain ⟨m, s, t⟩ := h.quiet hz x ok h1 h2 u (by rw [e0]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have l := h.firm.1.lengths.2.1
  have := h.firm.2
  have w : (word c.plan.publics.val.length).val = c.plan.publics.val.length := small (by omega)
  have e1 : (x.next c).plan.publics.val = c.plan.publics.val ++ [⟨ring, word a, word r, true⟩] := by rw [e0]; exact Build.snoc_val _ (by omega)
  refine ⟨m, _, t.shown _ ⟨ring, a, r, false, .free⟩ ?_ (fun _ _ e => absurd e Bool.false_ne_true), by_contra fun y => ?_, rfl⟩
  · simp only [Batch.shown, w, e1, Build.getElem!_snoc]
    exact ⟨by simp, trivial, lane ha, ha, round hr, rfl, nofun⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 y
    have := (h.plan.1.shown _ y e).1; omega
omit X in
theorem Shows.knows (h : Shows c n z) (f) : Build.knows c f = n.knows f := by
  cases f <;> simp only [Build.knows, Net.knows, Build.holders, Net.holders, h.plan.1.fixed.1] <;> rfl
omit X in
theorem ready_two (a b : Wire) : n.ready [a, b] = max (n.ready [a]) (n.ready [b]) := by simp [Net.ready]

omit X in
/-- A call that changes the seals alone. -/
theorem Shows.sealed (h : Shows c n z) {S p m g b f} (bt : Full.Built (Batch.Build.need { c with plan.seals := S } p) (2 ^ 28 + 2 ^ 26 + m) ∧ m ≤ room)
    (hm : z ≤ m) (hg : (S.map fun S => (S.guards, S.lean)) = g) (hw : n.run → S.elim false (·.on) = b ∧ Forces { c.plan with seals := S } { n with forced := f }) :
    Shows (Batch.Build.need { c with plan.seals := S } p) { n.tick with guards := g, sealing := b, forced := f } m :=
  have q := h.plan.1
  ⟨bt, ⟨⟨q.1, q.2, q.3, q.4, hg⟩, h.plan.2⟩, ⟨h.ties.1, h.ties.2.trans hm⟩, h.early, ⟨h.checks.1, fun o => by_contra fun x => by
    have := ((Build.need_refused ..).1 (Bool.eq_false_iff.2 x)).1; simp [h.checks.2 o] at this⟩, h.last,
    fun o => h.sources ((Build.need_refused ..).1 o).1, h.spent, hw⟩
theorem guard_law (U b) : (sight aes).Makes n 0 (Build.guard U b) fun _ n' =>
    n' = { n.tick with guards := some (U, b), sealing := false, forced := [] } := fun c z h hz => by
  obtain ⟨-, built, -⟩ := Shows.may h hz (.first (.guard U b)) trivial (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
  exact ⟨_, _, _, changed trivial ((Batch.Build.guards_holds c).1 U b), Shows.sealed h built (by omega) rfl fun _ => ⟨rfl, fun _ e => absurd e List.not_mem_nil⟩, rfl⟩
theorem seal_law (b) (hr : n.run) (hg : n.guards ≠ none) : (sight aes).Makes n 0 (Build.seal b) fun _ n' =>
    n' = { n.tick with sealing := b } := fun c z h hz => by
  obtain ⟨-, built, -⟩ := Shows.may h hz (.first (.seal b)) trivial (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
  obtain ⟨S, e⟩ : ∃ S, c.plan.seals = some S := Option.ne_none_iff_exists'.1 fun e => hg (by rw [← h.plan.1.guards, e]; rfl)
  refine ⟨_, _, _, changed trivial ((Batch.Build.guards_holds c).2 b), Shows.sealed h built (by omega)
    ((Option.map_map ..).trans h.plan.1.guards) fun o => ⟨by rw [e]; rfl, fun u hu => ?_⟩, rfl⟩
  obtain ⟨T, hT, x⟩ := (h.sealing o).2 u hu
  exact ⟨_, Option.mem_map_of_mem _ hT, x⟩

variable (W : Words64)
include W
theorem turnTo_law (s) (hs : s < n.terms.slots.val) : (sight aes).Makes n 0 (Build.turnTo s) fun _ n' => n' = n.tick := fun c z h hz => by
  have := h.firm.1.slots_le.1
  rw [h.plan.1.fixed.1] at this
  obtain ⟨m, -, t⟩ := Shows.quiet h hz (.first (.turnTo (word s))) (by show _ < _; rw [small (by omega), h.plan.1.fixed.1]; exact hs)
    (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
  exact ⟨_, _, _, changed (by omega) ((firstCalls_holds W c).1 _ m), t, rfl⟩
theorem follow_law : (sight aes).Makes n 0 Build.follow fun _ n' => n' = n.tick := fun c z h hz =>
  ⟨_, _, _, changed trivial (laterCalls_holds W c).1,
    (Shows.quiet h hz .follow trivial (by show 1 ≤ _; omega) (by show 1 ≤ _; omega)).2.2, rfl⟩
theorem pack_law (b) : (sight aes).Makes n 0 (Build.pack b) fun _ n' => n' = n.tick := fun c z h hz =>
  ⟨_, _, _, changed trivial ((laterCalls_holds W c).2.1 b),
    (Shows.quiet h hz (.pack b) trivial (by show 1 ≤ _; omega) (by show 1 ≤ _; omega)).2.2, rfl⟩
theorem source_law (family ring a) (ha : a < lanes) (hr : ring = .Bit ∨ ring = .Residue ∨ ring = .Short) :
    (sight aes).Makes n (span ring a) (Build.source family ring a) fun w => n.Adds w ⟨ring, a, 0, .drawn, .free, n.knows family, false⟩ := fun c z h hz => by
  have r := room_le hr a
  have f := h.firm.1
  have := f.small; have := f.regions_le; have := Full.spot_le c .Source family ring 0#u32
  obtain ⟨-, f1, f2, -⟩ := f.found .Source family ring 0#u32
  have sp : Full.spot c .Source family ring 0#u32 < (Full.found c .Source family ring 0#u32).length ∧
      (Full.found c .Source family ring 0#u32)[Full.spot c .Source family ring 0#u32]!.stream = .Source := by
    unfold Full.found
    split
    · next o =>
      refine ⟨o, ?_⟩
      unfold Full.spot at o ⊢
      cases e : ((List.range c.plan.regions.val.length).filter fun i =>
        { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = Full.opens c .Source family ring 0#u32).getLast? with
      | none => rw [e] at o; exact absurd o (lt_irrefl _)
      | some i => exact congrArg (·.stream) (of_decide_eq_true (List.mem_filter.1 (List.mem_of_getLast? e)).2)
    · rw [show Full.spot c .Source family ring 0#u32 = c.plan.regions.val.length + 0 by omega, Full.get_right]
      exact ⟨by simp, rfl⟩
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.source family ring (word a))) (served hr)
    (by simp only [Call.cost, Build.Call.cost, lane ha]; unfold lanes at ha; omega) (by simp only [Call.adds, lane ha]; omega)
    (Y := ⟨ring, word a, 0#usize, Build.knows c family, false, Full.slotOf c ring, false,
      .Drawn (word (Full.spot c .Source family ring 0#u32 + 0)) (Full.found c .Source family ring 0#u32)[Full.spot c .Source family ring 0#u32]!.len⟩)
    (y := ⟨ring, a, 0, .drawn, .free, n.knows family, false⟩) rfl ⟨rfl, lane ha, rfl, hr, ha, rfl⟩ ⟨⟨_, _, rfl, by
      have v : (Call.next c (.first (.source family ring (word a)))).plan.regions.val = _ :=
        (congrArg (·.val) (Full.drawnIn_regions c .Source family ring (word a) 0#u32 false)).trans
          (Build.vec_val (by simp only [List.length_mapIdx]; rw [Full.listed_none] at f2; simp at f2; omega))
      rw [region, v, small (by omega), Nat.add_zero, List.length_mapIdx, Full.get_mapIdx _ sp.1]
      exact ⟨sp.1, by split <;> exact sp.2⟩⟩, h.knows family⟩
  exact ⟨_, _, n', made ha ((firstCalls_holds W c).2.2.1 _ _ _ m), t, a⟩
theorem given_law (ring a r) (ha : a < lanes) (h0 : r < late) (hr : ring = .Bit ∨ ring = .Residue ∨ ring = .Short) :
    (sight aes).Makes n 0 (Build.given ring a r) fun w => n.Adds w ⟨ring, a, r, .given, .free, 0#u32, false⟩ := fun c z h hz => by
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.given ring (word a) (word r) 0#u32)) (served hr)
    (by simp only [Call.cost, Build.Call.cost, lane ha, round h0]; unfold lanes late at *; omega) (by show 1 ≤ _; omega)
    (y := ⟨ring, a, r, .given, .free, 0#u32, false⟩) rfl ⟨rfl, lane ha, round h0, hr, ha, rfl⟩ ⟨rfl, rfl⟩
  exact ⟨_, _, n', made ⟨ha, h0⟩ ((firstCalls_holds W c).2.2.2.2.1 _ _ _ _ m), t, a⟩
theorem ofSet_law (U a r) (ha : a < lanes) (h0 : r < late) :
    (sight aes).Makes n 0 (Build.ofSet U a r) fun w => n.Adds w ⟨.Bit, a, r, .ofSet, .free, n.knows (.One U), false⟩ := fun c z h hz => by
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.ofSet U (word a) (word r))) trivial
    (by simp only [Call.cost, Build.Call.cost, lane ha, round h0]; unfold lanes late at *; omega) (by show 1 ≤ _; omega)
    (y := ⟨.Bit, a, r, .ofSet, .free, n.knows (.One U), false⟩) rfl ⟨rfl, lane ha, round h0, .inl rfl, ha, rfl⟩ ⟨⟨_, rfl⟩, h.knows (.One U)⟩
  exact ⟨_, _, n', made ⟨ha, h0⟩ ((firstCalls_holds W c).2.2.2.2.2.1 _ _ _ m), t, a⟩
theorem givenPublic_law (a r) (ha : a < lanes) (h0 : r < late) :
    (sight aes).Makes n 0 (Build.givenPublic a r) fun u => n.Shows u ⟨.Bit, a, r, false, .free⟩ := fun c z h hz => by
  obtain ⟨m, n', t, a⟩ := Shows.gift h hz (.first (.givenPublic (word a) (word r))) trivial
    (by simp only [Call.cost, Build.Call.cost, lane ha, round h0]; unfold lanes late at *; omega) (by show 1 ≤ _; omega) ha h0 rfl
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  exact ⟨_, _, n', made ⟨ha, h0⟩ ((firstCalls_holds W c).2.2.2.2.2.2.1 _ _ m), t, a⟩
theorem picks_law (a r) (ha : a < lanes) (h0 : r < late) :
    (sight aes).Makes n 0 (Build.picks a r) fun u => n.Shows u ⟨.Residue, a, r, false, .free⟩ := fun c z h hz => by
  obtain ⟨m, n', t, a⟩ := Shows.gift h hz (.picks (word a) (word r)) trivial
    (by simp only [Call.cost, lane ha, round h0]; unfold lanes late at *; omega) (by show 1 ≤ _; omega) ha h0 rfl ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  exact ⟨_, _, n', made ⟨ha, h0⟩ ((laterCalls_holds W c).2.2.1 _ _ m), t, a⟩
theorem xor_law (a b) (ha : n.Has a) (hb : n.Has b) : (sight aes).Makes n 0 (Build.xor a b) fun w =>
    n.Adds w ⟨.Bit, n.count a, n.ready [a, b], .formed, .sum [a, b], 0#u32, false⟩ := fun c z h hz => by
  obtain ⟨-, a2, a3, a4, -⟩ := Shows.wire h ha
  have b3 := (Shows.wire h hb).2.2.1
  have := Shows.ready_le h (l := [a, b]) (by simp [ha, hb])
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.xor a b)) ⟨h.plan.2 _ ha, h.plan.2 _ hb⟩ (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
    (y := ⟨.Bit, n.count a, n.ready [a, b], .formed, .sum [a, b], 0#u32, false⟩) rfl
    ⟨rfl, a2, by simp only [Build.wire, a3, b3, ← ready_two]; exact small (by omega), .inl rfl, a4, rfl⟩ ⟨trivial, nofun⟩
  exact ⟨_, _, n', made trivial ((firstCalls_holds W c).2.2.2.2.2.2.2.1 _ _ m), t, a⟩
theorem not_law (a) (ha : n.Has a) : (sight aes).Makes n 0 (Build.not a) fun w =>
    n.Adds w ⟨.Bit, n.count a, n.ready [a], .formed, .not a, 0#u32, false⟩ := fun c z h hz => by
  obtain ⟨-, a2, a3, a4, -⟩ := Shows.wire h ha
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.not a)) (h.plan.2 _ ha) (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
    (y := ⟨.Bit, n.count a, n.ready [a], .formed, .not a, 0#u32, false⟩) rfl ⟨rfl, a2, a3, .inl rfl, a4, rfl⟩ ⟨trivial, nofun⟩
  exact ⟨_, _, n', made trivial ((firstCalls_holds W c).2.2.2.2.2.2.2.2.1 _ m), t, a⟩
theorem and_law (a u x) (ha : n.Has a) (hu : n.shown u = some x) : (sight aes).Makes n 0 (Build.and a u) fun w =>
    n.Adds w ⟨.Bit, x.count, max (n.ready [a]) x.ready, .formed, .and a u, 0#u32, false⟩ := fun c z h hz => by
  have a3 := (Shows.wire h ha).2.2.1
  have := Shows.ready_le h (l := [a]) (by simp [ha])
  obtain ⟨u1, -, u3, u4, u5, -⟩ := h.plan.1.shown u x hu
  have := (h.firm.1.shown u1).2; have := h.firm.2
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.and a u)) ⟨h.plan.2 _ ha, u1⟩ (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
    (y := ⟨.Bit, x.count, max (n.ready [a]) x.ready, .formed, .and a u, 0#u32, false⟩) rfl
    ⟨rfl, u3, by simp only [Build.wire, a3, u5]; exact small (by omega), .inl rfl, u4, rfl⟩ ⟨trivial, nofun⟩
  exact ⟨_, _, n', made trivial ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.1 _ _ m), t, a⟩
theorem zeros_law (a) (ha : a < lanes) : (sight aes).Makes n 0 (Build.zeros a) fun w => n.Adds w ⟨.Bit, a, 0, .formed, .zero, 0#u32, false⟩ :=
  fun c z h hz => by
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.zeros (word a))) trivial
    (by simp only [Call.cost, Build.Call.cost, lane ha]; unfold lanes at *; omega) (by show 1 ≤ _; omega)
    (y := ⟨.Bit, a, 0, .formed, .zero, 0#u32, false⟩) rfl ⟨rfl, lane ha, rfl, .inl rfl, ha, rfl⟩ ⟨trivial, nofun⟩
  exact ⟨_, _, n', made ha ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m), t, a⟩
theorem concat_law (l : List (Run Wire)) (h1 : l.length < lanes) (h2 : (l.map (·.2.2)).sum < lanes) (h3 : ∀ x ∈ l, n.Has x.1 ∧ x.2.1 < lanes) :
    (sight aes).Makes n 0 (Build.concat l) fun w =>
      n.Adds w ⟨.Bit, (l.map (·.2.2)).sum, n.ready (l.map (·.1)), .formed, .concat l, 0#u32, false⟩ := fun c z h hz => by
  have b : ∀ x ∈ l, x.2.1 < lanes ∧ x.2.2 < lanes := fun x m =>
    ⟨(h3 x m).2, lt_of_le_of_lt (List.single_le_sum (by simp) _ (List.mem_map.2 ⟨x, m, rfl⟩)) h2⟩
  have v : (slice (l.map fun x => (x.1, word x.2.1, word x.2.2))).val = _ := slice_val (by simpa using h1.le.trans lanes_le)
  have s : ((l.map fun x => (x.1, word x.2.1, word x.2.2)).map (·.2.2.val)).sum = (l.map (·.2.2)).sum := by
    rw [List.map_map]; exact congrArg _ (List.map_congr_left fun x m => lane (b x m).2)
  have has : ∀ w ∈ l.map (·.1), n.Has w := fun w m => by obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; exact (h3 x m').1
  have r := Shows.most h has
  have := Shows.ready_le h has
  rw [List.map_map] at r
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.first (.concat (l.map fun x => (x.1, word x.2.1, word x.2.2))))
    (fun x m => by
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      exact ⟨h.plan.2 _ (h3 y m').1, by rw [lane (b y m').1]; exact (b y m').1.trans (by decide)⟩)
    (by simp only [Call.cost, Build.Call.cost, s, List.length_map]; unfold lanes at *; omega) (by show 1 ≤ _; omega)
    (y := ⟨.Bit, (l.map (·.2.2)).sum, n.ready (l.map (·.1)), .formed, .concat l, 0#u32, false⟩) rfl
    ⟨rfl, by simp only [s]; exact lane h2, by simp only [List.map_map]; exact (congrArg (fun a => (word a).val) r).trans (small (by omega)),
      .inl rfl, h2, rfl⟩ ⟨trivial, nofun⟩
  rw [← v] at m t
  exact ⟨_, _, n', made ⟨h1, b⟩ ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.1 _ m), t, a⟩
theorem pick_law (l u x) (h1 : l.length ≤ 16) (h2 : ∀ w ∈ l, n.Has w) (hu : n.shown u = some x) (h3 : x.ring = .Residue) (h4 : x.reply = false) :
    (sight aes).Makes n 0 (Build.pick l u) fun w => n.Adds w ⟨.Bit, x.count, max (n.ready l) x.ready, .formed, .pick l u, 0#u32, false⟩ :=
  fun c z h hz => by
  have v : (slice l).val = l := slice_val (by have := lanes_le; unfold lanes at this; omega)
  have r := Shows.most h h2
  have := Shows.ready_le h h2
  obtain ⟨u1, u2, u3, u4, u5, u6, -⟩ := h.plan.1.shown u x hu
  have := (h.firm.1.shown u1).2; have := h.firm.2
  have s := List.sum_le_card_nsmul (l.map fun w => (Build.wire c w).count.val) (2 ^ 24) fun a m => by
    obtain ⟨w, m', rfl⟩ := List.mem_map.1 m
    have := Shows.wire h (h2 w m')
    exact (this.2.1.trans_lt this.2.2.2.1).le
  obtain ⟨m, n', t, a⟩ := Shows.one h hz (.pick l u) ⟨fun w m => h.plan.2 _ (h2 w m), u1, by simpa [h4] using u6, u2.trans h3⟩
    (by simp only [Call.cost, List.length_map, smul_eq_mul] at *; omega) (by show 1 ≤ _; omega)
    (y := ⟨.Bit, x.count, max (n.ready l) x.ready, .formed, .pick l u, 0#u32, false⟩) rfl
    ⟨rfl, u3, by simp only [Build.wire, r, u5, max_comm]; exact small (by omega), .inl rfl, u4, rfl⟩ ⟨trivial, nofun⟩
  rw [← v] at m t
  exact ⟨_, _, n', made (by unfold lanes; omega) ((laterCalls_holds W c).2.2.2.1 _ _ m), t, a⟩

end Refine.Yedoma.Joined
