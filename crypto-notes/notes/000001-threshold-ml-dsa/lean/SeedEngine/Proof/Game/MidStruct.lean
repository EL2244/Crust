import SeedEngine.Proof.Game.MidSteps
import SeedEngine.Proof.Game.Errors
import SeedEngine.Proof.Game.PackTools
import SeedEngine.Proof.Game.ClashTools
/-! What the invariant gives: one view behind a digest, shared worlds, and whole views. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem upto_len_le (v : G.View) {r : ℕ} (hr : r ≤ v.len) : (v.upto r).len = r := by
  simp only [View.upto, View.len, List.length_take] at *; omega

theorem Inv.tidy (hs : Inv X M m Γ pend) : Tidy X m.2.2.tab := hs.base.fit.tidy hs.base.good

/-- The facts on a run, with the record and track of its name. -/
theorem Inv.runAt (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) : RunOk X m pend i n h B T := by
  obtain ⟨B', T', e, e', k⟩ := hs.run i n h hh
  obtain rfl := Option.some.inj (hB.symm.trans e)
  obtain rfl := Option.some.inj (hT.symm.trans e')
  exact k

theorem Inv.nameAt (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) (hT : m.1.tracks rid = some T) :
    NameOk X M m Γ rid B T := by
  obtain ⟨T', e, k⟩ := hs.name rid B hB
  obtain rfl := Option.some.inj (hT.symm.trans e)
  exact k

theorem RunOk.sent_le (k : RunOk X m pend i n h B T) : h.sent ≤ h.v.len + 1 := by
  have := k.count
  split_ifs at this
  · omega
  · omega

theorem RunOk.sent_pending (k : RunOk X m (some (i, n)) i n h B T) : h.sent = h.v.len := by
  have := k.count
  rw [if_pos rfl] at this
  exact this.1

/-- A label names its name, round and view. -/
theorem Inv.same_label (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hh' : Γ.hist j n' = some h') {r r' : ℕ}
    (hr : r ≤ h.v.len) (hr' : r' ≤ h'.v.len) (e : (h.v.upto r).now = (h'.v.upto r').now) :
    h.x = h'.x ∧ h.L.req = h'.L.req ∧ r = r' ∧ h.v.upto r = h'.v.upto r' := by
  obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
  obtain ⟨B', T', -, -, k'⟩ := hs.run j n' h' hh'
  obtain ⟨a, b, -, d⟩ := Leads.unique hs.tidy k.name.1 k'.name.1 k.name.2.1 k'.name.2.1 (k.leads.upto r) (k'.leads.upto r') e
  exact ⟨a, b, by rw [← upto_len_le h.v hr, d, upto_len_le h'.v hr'], d⟩

/-- Runs on one name have one request. -/
theorem Inv.same_req (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hh' : Γ.hist j n' = some h') (e : h.rid = h'.rid) :
    h.x = h'.x ∧ h.L.req = h'.L.req := by
  obtain ⟨B, T, a, b, k⟩ := hs.run i n h hh
  have k' := hs.runAt hh' (e ▸ a) (e ▸ b)
  exact ⟨k.record.1.symm.trans k'.record.1, k.record.2.1.symm.trans k'.record.2.1⟩

/-- A party runs a name once. -/
theorem Inv.same_run (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hh' : Γ.hist i n' = some h')
    (e : h.rid = h'.rid) : n = n' ∧ h = h' := by
  obtain rfl := hs.base.once i n n' h h' hh hh' (by rw [(hs.same_req hh hh' e).2])
  exact ⟨rfl, Option.some.inj (hh.symm.trans hh')⟩

/-- The program of a record meets the rules. -/
theorem Inv.good (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) :
    B.req.prog.Good (M B.req.prog) X := by
  obtain ⟨T, -, k⟩ := hs.name rid B hB
  exact (hX.good _ _ k.carries.parse).1

/-- A record has a run. -/
theorem NameOk.some_run {rid : G.Dg} (k : NameOk X M m Γ rid B T) : ∃ j n h, Γ.hist j n = some h ∧ h.rid = rid := by
  obtain ⟨j, x, e⟩ := k.one
  exact ⟨j, (k.started j).1.1 (by rw [e]; rfl)⟩

/-- Once the known streams are named, honest parties read the streams of the helper. -/
theorem Base.tbl_streams (hb : Base X m Γ) (hk : m.1.known.isSome) (u : G.Table) {P : G.Program} :
    (tbl m u P).src = m.2.1.F.streams P ∧ (tbl m u P).side = (m.2.1.streams P).2 := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  have e₁ := hb.known.1
  have e₂ := hb.known.2
  rw [e] at e₁ e₂
  constructor <;> funext rid
  · simp only [tbl, e, Table.mix, glue, Func.streams, e₁, Option.getD_some, Option.map_some, pick, if_true]
  · simp only [tbl, e, Table.mix, glue, Vault.streams, e₂, Option.getD_some, Option.map_some, pick, if_true]

/-- The known streams of the simulator are those of the helper, off `C⁺`. -/
theorem Base.table_streams (hb : Base X m Γ) (hk : m.1.known.isSome) (rid : G.Dg) {U : G.Sets} (hU : U ≠ G.plus)
    {P : G.Program} : (m.1.table P).src rid U = m.2.1.F.streams P rid U ∧ (m.1.table P).side rid U = (m.2.1.streams P).2 rid U := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  have e₁ := hb.known.1
  have e₂ := hb.known.2
  rw [e] at e₁ e₂
  constructor
  · simp only [Sim.table, e, Func.streams, e₁, Option.getD_some, Option.map_some, pick, if_neg hU]
  · simp only [Sim.table, e, Vault.streams, e₂, Option.getD_some, Option.map_some, pick, if_neg hU]

theorem Inv.known_of_record (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) : m.1.known.isSome := by
  obtain ⟨T, -, k⟩ := hs.name rid B hB
  obtain ⟨j, n, h, hh, -⟩ := k.some_run
  obtain ⟨B', T', -, -, k'⟩ := hs.run j n h hh
  exact k'.honest.2.1

/-- The lasting wires that a program needs are stored, with the values of its record. -/
theorem Inv.stored (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) {s : G.S} {l : G.Las s}
    (hl : B.req.prog.needs s l) : ∃ y, m.2.1.F.store s l = some (B.las s l, y) := by
  obtain ⟨T, hT, k⟩ := hs.name rid B hB
  obtain ⟨j, n, h, hh, rfl⟩ := k.some_run
  have k' := hs.runAt hh hB hT
  obtain ⟨y, e, -⟩ := k'.las s l (by unfold Past.P; rw [← k'.record.2.1]; exact hl)
  exact ⟨y, e⟩

theorem Inv.spread (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) : Spread B.req.prog (m.2.1.world rid B) (holder m rid B T) Set.univ ∧
      Lasts B.req.prog (m.2.1.world rid B) (holder m rid B T) Set.univ := by
  refine ⟨⟨(hs.nameAt hB hT).values, fun _ _ _ _ => ⟨rfl, rfl⟩, fun j _ s c hc => if_pos hc, fun s c a ha => ?_⟩, fun s l hl => ?_⟩
  · have := Points.shares_fill ((G.kind s).isSlot a.slot) Set.univ G.plus.1 (B.car s c) (T.car · s c)
    rw [G.plus.2] at this
    exact this.congr (fun j _ => by simp only [holder, ha, Option.map_some, Option.getD_some]) rfl
  · obtain ⟨y, e⟩ := hs.stored hB hl
    exact (hs.base.store s l _ y e).2.congr (fun j _ => by simp [holder, Store.at, e]) rfl

/-- An honest run in the protocol holds the world of its holder. -/
theorem Inv.live_holder (hs : Inv X M m Γ pend) (hh : Γ.hist j n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) (u : G.Table) :
    Sees B.req.prog j (h.L.world (tbl m u h.P)) (holder m h.rid B T j) ∧
    (h.L.world (tbl m u h.P)).car = (holder m h.rid B T j).car ∧
    ∀ s l, B.req.prog.needs s l → (h.L.world (tbl m u h.P)).las s l = (holder m h.rid B T j).las s l := by
  have k := hs.runAt hh hB hT
  obtain ⟨e₁, e₂⟩ := hs.base.tbl_streams k.honest.2.1 u (P := h.P)
  have eP : h.P = B.req.prog := by unfold Past.P; rw [k.record.2.1]
  rw [show m.2.1.F.streams h.P = m.2.1.F.streams B.req.prog by rw [eP]] at e₁
  rw [show m.2.1.streams h.P = m.2.1.streams B.req.prog by rw [eP]] at e₂
  refine ⟨⟨fun U _ => ⟨congrFun (congrFun e₁ _) U, congrFun (congrFun e₂ _) U⟩, fun s c hc => ?_⟩, ?_, fun s l hl => ?_⟩
  · obtain ⟨a, ha, -⟩ := reads_of_knows hc
    have := (k.car s c).2
    rw [eP, if_pos hc] at this
    refine this.trans ?_
    show _ = if j ∈ B.req.prog.knows s c then (B.req.prog.reads s c).map (fun _ => B.car s c) else none
    rw [if_pos hc, ha]; rfl
  · funext s c
    have := (k.car s c).1
    rw [eP] at this
    exact this
  · obtain ⟨y, e, e', -⟩ := k.las s l (eP ▸ hl)
    refine e'.trans ?_
    simp [holder, Store.at, e]

/-- The simulator holds the world of each member of `C⁺`. -/
theorem Inv.track_holder (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) (hj : j ∈ G.plus.1) (las : G.Lass) :
    Sees B.req.prog j (T.world (m.1.table B.req.prog) rid las j) (holder m rid B T j) ∧
    ∀ s c, (B.req.prog.reads s c).isSome → (T.world (m.1.table B.req.prog) rid las j).car s c = (holder m rid B T j).car s c := by
  have k := hs.nameAt hB hT
  refine ⟨⟨fun U hU => hs.base.table_streams (hs.known_of_record hB) rid (U := U) fun e => hU (e ▸ hj), fun s c hc => ?_⟩,
    fun s c hc => ?_⟩
  · show T.vals s c = if j ∈ B.req.prog.knows s c then _ else none
    rw [if_pos hc, k.track.2]
    exact if_pos ⟨j, hj, hc⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hc
    simp only [holder, ha, Option.map_some, Option.getD_some]
    exact (Points.fill_mem ((G.kind s).isSlot a.slot) (B.car s c) (T.car · s c) hj).symm

/-- The worlds of honest runs in the protocol and of `C⁺` in the simulator, as one family. -/
theorem Inv.spread_of (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) (u : G.Table) (D : G.H → G.World) (S : Set G.H)
    (hD : ∀ j ∈ S, (∃ n h, Γ.hist j n = some h ∧ h.rid = rid ∧ D j = h.L.world (tbl m u h.P)) ∨
      (j ∈ G.plus.1 ∧ ∃ las, D j = T.world (m.1.table B.req.prog) rid las j ∧
        ∀ s l, B.req.prog.needs s l → las s l = m.2.1.F.store.at (some j) s l)) :
    Spread B.req.prog (m.2.1.world rid B) D S ∧ Lasts B.req.prog (m.2.1.world rid B) D S := by
  obtain ⟨a, b⟩ := hs.spread ok hX hB hT
  refine ⟨(a.mono (Set.subset_univ S)).congr (fun j hj => ?_) fun j hj s c hc => ?_,
    fun s l hl => ((b s l hl).subset (Set.subset_univ S)).congr (fun j hj => ?_) rfl⟩
  · rcases hD j hj with ⟨n, h, hh, rfl, e⟩ | ⟨hp, las, e, -⟩ <;> rw [e]
    exacts [(hs.live_holder hh hB hT u).1, (hs.track_holder hB hT hp las).1]
  · rcases hD j hj with ⟨n, h, hh, rfl, e⟩ | ⟨hp, las, e, -⟩ <;> rw [e]
    exacts [by rw [(hs.live_holder hh hB hT u).2.1], (hs.track_holder hB hT hp las).2 s c hc]
  · rcases hD j hj with ⟨n, h, hh, rfl, e⟩ | ⟨hp, las, e, e'⟩ <;> simp only [e]
    exacts [((hs.live_holder hh hB hT u).2.2 s l hl).symm, (e' s l hl).symm]

theorem Inv.spread_plus (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) : Spread B.req.prog (m.2.1.world rid B) (T.world (m.1.table B.req.prog) rid 0) G.plus.1 :=
  ((hs.spread ok hX hB hT).1.mono (Set.subset_univ _)).congr (fun _ hj => (hs.track_holder hB hT hj 0).1)
    fun _ hj => (hs.track_holder hB hT hj 0).2

/-- A message in the log under a label of a run on this name comes from the run of its sender on this name. -/
theorem Inv.sent_run (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hh' : Γ.hist j n' = some h')
    (e : h'.rid = h.rid) {r : ℕ} (hr : r ≤ h'.v.len + 1) (hm : (m.1.sent r (h'.label r) i).isSome) :
    r ≤ h.sent ∧ h.v.upto (r - 1) = h'.v.upto (r - 1) := by
  obtain ⟨n₂, h₂, hh₂, -, -, le, -, g⟩ := (hs.sent _ _ _).1 hm
  obtain ⟨B, T, -, -, k⟩ := hs.run i n₂ h₂ hh₂
  have := k.sent_le
  obtain ⟨-, -, -, d⟩ := hs.same_label hX hh' hh₂ (r := r - 1) (r' := r - 1) (by omega) (by omega) g
  obtain ⟨-, rfl⟩ := hs.same_run hX hh hh₂ (e.symm.trans (congrArg View.rid d :))
  exact ⟨le, d.symm⟩

/-- A pending run has not sent its round, and a place of this round that it serves is not closed. -/
theorem Inv.open_place (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers)
    {y : G.Spot} (hy : h.P.when y = h.v.len + 1) (hi : h.P.owner y = some i ∨ i ∈ h.P.senders y) : ¬ Closed m Γ h.rid y := by
  rintro ⟨j, n', h', hh', e, -, -, le, c⟩
  obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
  obtain ⟨B', T', -, -, k'⟩ := hs.run j n' h' hh'
  have eP : h'.P = h.P := by unfold Past.P; rw [(hs.same_req hh' hh e).2]
  have hp := k.sent_pending
  have hl := k'.sent_le
  rcases c with c | ⟨-, d, c, -⟩
  · rw [eP] at c le
    rcases hi with hi | hi
    · obtain rfl := Option.some.inj (c.symm.trans hi)
      obtain ⟨-, rfl⟩ := hs.same_run hX hh' hh e
      omega
    · rw [senders_of_owner c] at hi
      exact notMem_empty _ hi
  · rw [eP] at d c le
    rcases hi with hi | hi
    · exact nomatch d.symm.trans hi
    · have := (hs.sent_run hX hh hh' e (by omega) (c i (mem_sdiff.2 ⟨hi, k.honest.1⟩))).1
      omega

/-- A place that the message of a pending run completes is not closed. -/
theorem Inv.open_ends (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hp : i ∈ h.P.preparers) {y : G.Spot} (hy : h.P.when y = h.v.len + 1)
    (he : h.P.Ends y i (m.1.sent (h.v.len + 1) h.v.now)) : ¬ Closed m Γ h.rid y := by
  rcases he with he | ⟨pk, count⟩
  · exact hs.open_place hX hh hp hy (.inr he.1)
  rintro ⟨j, n', h', hh', e, -, -, le, c⟩
  obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
  obtain ⟨B', T', -, -, k'⟩ := hs.run j n' h' hh'
  have eP : h'.P = h.P := by unfold Past.P; rw [(hs.same_req hh' hh e).2]
  have pend := k.sent_pending
  have hl := k'.sent_le
  have lab : h.label (h.v.len + 1) = h.v.now := by simp [Past.label, View.upto, View.len]
  rcases c with c | ⟨-, -, -, more⟩
  · rw [eP] at c
    exact Pack.not_bundled_of_owner c pk
  rw [eP] at more le
  have more := more pk
  rw [hy] at more le
  by_cases same : h'.label (h.v.len + 1) = h.v.now
  · rw [same] at more; omega
  have := Pack.one_label ok (Pack.spare_of_bundled (hX.good _ _ k.name.1).1.shape pk) (Pack.earlier_sub _)
    (Pack.earlier_sub (m.1.sent (h.v.len + 1) h.v.now)) (mem_sdiff.2 ⟨hp, k.honest.1⟩)
    (fun a => by have := (hs.sent_run hX hh hh' e (by omega) (Pack.mem_earlier.1 a).2).1; omega)
    (fun a => by have := (hs.sent_run hX hh hh rfl le_rfl (lab ▸ (Pack.mem_earlier.1 a).2)).1; omega)
    (disjoint_left.2 fun l a b => same ?_) more
  · exact this.ne count
  · obtain ⟨n₂, h₂, hh₂, -, -, le₂, -, g⟩ := (hs.sent _ _ _).1 (Pack.mem_earlier.1 b).2
    obtain ⟨B₂, T₂, -, -, k₂⟩ := hs.run l n₂ h₂ hh₂
    have := k₂.sent_le
    obtain ⟨-, -, -, d⟩ := hs.same_label hX hh hh₂ (r := h.v.len + 1 - 1) (r' := h.v.len + 1 - 1) (by omega) (by omega)
      (lab.trans g)
    have u := (hs.sent_run hX hh₂ hh' (e.trans (congrArg View.rid d :)) (by omega) (Pack.mem_earlier.1 a).2).2
    exact (congrArg View.now u).symm.trans g.symm

/-- No pass comes before a preparer has sent Verdict. -/
theorem Inv.not_first (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers) (lt : h.sent ≤ h.P.last)
    (hB : m.2.1.F.records h.rid = some B) : B.first = none := by
  obtain ⟨T, hT, -⟩ := hs.name _ B hB
  by_contra c
  have := (hs.runAt hh hB hT).first (Option.isSome_iff_ne_none.2 c) hp
  omega

theorem NameOk.no_spoil {rid : G.Dg} (k : NameOk X M m Γ rid B T) (hd : ¬ T.doomed) : T.spoil = none := by
  have := k.spoil
  cases e : T.spoil with
  | none => rfl
  | some W => rw [e] at this; exact absurd this.2.1 hd

theorem not_loose_of_formed {P : G.Program} {p : G.Place} (hf : P.Formed p) : ¬ P.Loose p := fun ⟨S, φ, w, e⟩ => by
  simp only [Program.Formed, e] at hf

/-- Before the doom of a program that is not sealed, the run of the functionality is the main view. -/
theorem Inv.run_main (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) (hd : ¬ T.doomed) (hS : ¬ B.req.prog.Sealed) (x : G.Priv) (p : G.Place)
    (hp : B.req.prog.round p ≤ B.stage) : B.run (m.2.1.F.streams B.req.prog rid) x p = B.req.prog.replies T.main.seen p := by
  have k := hs.nameAt hB hT
  obtain ⟨c₁, c₂, -, c₄⟩ := k.calm hd
  have key : ∀ r ≤ B.stage, ∀ p, B.req.prog.round p ≤ r →
      B.req.prog.run (B.hand (m.2.1.F.streams B.req.prog rid)) (B.privs x) B.named r p = B.req.prog.replies T.main.seen p := by
    intro r
    induction r with
    | zero => exact fun hr p hp => ((k.stage.2.2.2.1 p (.inr (.inl (by omega)))).symm.trans (c₂ p (by omega)))
    | succ r ih =>
      intro hr p hp
      simp only [Program.run]
      split_ifs with h1 h2
      · rw [truth_before (before_congr fun q hq => ih (by omega) q (by omega))]
        exact (k.truths (k.no_spoil hd) hS p _ x (c₄ hS p h2 (by omega)) (not_loose_of_formed h2)).2.symm
      · exact c₂ p (by omega)
      · exact ih (by omega) p (by omega)
  exact key _ le_rfl p hp

/-- The private values of an honest target do not read the default once all have joined. -/
theorem privs_eq (hJ : B.Joined) (hj : j ∈ B.req.prog.targets) (hc : j ∉ G.corrupt) (x x' : G.Priv) :
    B.privs x j = B.privs x' j := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (hJ j hj hc)
  simp only [Record.privs, e, Option.getD_some]

theorem known_pick (a : G.Stream) (t : G.Sets → G.Stream) : known (pick a t) = known t := by
  funext U
  unfold known pick
  split_ifs <;> rfl

/-- After a spoil, the drawn hand is tied to the values, and inputs of parties outside `C⁺` agree. -/
theorem Inv.spoil_tied (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) {W : G.Hand × (G.H → G.Priv)} (hW : T.spoil = some W) :
    TiedHand B.req.prog none W.1 (m.2.1.world rid B).toHand ∧ ∀ x p j a e, B.req.prog.role p = .input j a → j ∉ G.plus.1 →
      B.req.prog.truth W.1 W.2 e p = B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) e p := by
  have k := hs.nameAt hB hT
  have good := hs.good hX hB
  have sp := k.spoil
  rw [hW] at sp
  obtain ⟨-, -, hS, hJ, ⟨x', ex⟩, a, -, e, w⟩ := sp
  obtain ⟨w₁, w₂⟩ := w B hB
  have al : (M B.req.prog).Alike (m.2.1.world rid B).toHand W.1 := by
    rw [e]; exact ⟨(known_pick a _).symm, w₁.symm, rfl, rfl⟩
  have pc : ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
      (M B.req.prog).piece (m.2.1.world rid B).toHand.t p = (M B.req.prog).piece W.1.t p := by
    rw [e]; exact fun p a b => (w₂ p a b).symm
  refine ⟨(TiedHand.of_apart good.apart hS k.values al pc).symm, fun x p j a e hr hj => ?_⟩
  rw [input_of_apart good.apart hS k.values al pc hr, ex]
  have fit := (good.shape.places p).1
  simp only [Program.Fitted, hr] at fit
  simp only [Program.truth, hr, privs_eq hJ (good.shape.preparers.1 fit.2) (fun c => hj (ok.within c)) x' x]

/-- After a spoil, the drawn stream gives the values of all places but loose ones, of sums and of gaps. -/
theorem Inv.spoil_values (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B)
    (hT : m.1.tracks rid = some T) {W : G.Hand × (G.H → G.Priv)} (hW : T.spoil = some W) (x : G.Priv) (e : G.Replies) :
    (∀ p, B.req.prog.Formed p → B.req.prog.truth W.1 W.2 e p = B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) e p) ∧
    (∀ p, B.req.prog.summed W.1 e p = B.req.prog.summed (m.2.1.world rid B).toHand e p) ∧
    B.req.prog.gap W.1 e = B.req.prog.gap (m.2.1.world rid B).toHand e ∧
    B.req.prog.run W.1 W.2 T.named T.stage = B.run (m.2.1.F.streams B.req.prog rid) x := by
  obtain ⟨t, hi⟩ := hs.spoil_tied ok hX hB hT hW
  have k := hs.nameAt hB hT
  refine ⟨fun p hp => ?_, fun p => congrFun (t.summed e) p, t.gap e, ?_⟩
  · unfold Program.Formed at hp
    cases hr : B.req.prog.role p with
    | input j a => exact hi x p j a e hr (by simpa only [hr] using hp)
    | kept S φ => exact t.truth_checked (.inl ⟨S, φ, hr⟩) _ _ _
    | opened S φ how => exact t.truth_checked (.inr ⟨how, S, φ, hr⟩) _ _ _
    | _ => simp only [hr] at hp
  · rw [k.stage.1, k.stage.2.1]
    exact t.run (hi x) _ _

end SeedEngine.Proof.Game
