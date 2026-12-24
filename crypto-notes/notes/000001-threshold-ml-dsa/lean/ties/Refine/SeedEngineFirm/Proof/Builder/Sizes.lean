import Refine.SeedEngineFirm.Proof.Builder.Copies
import Refine.SeedEngineFirm.Proof.Builder.Tally
import Refine.SeedEngine.Proof.Full.Placed
import Refine.SeedEngine.Proof.Full.Rules.First
import Refine.SeedEngine.Proof.Full.AddsCalls
/-! # What each firm program keeps, refused or not -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Build (word vec snoc most need wire head bare told one addNode addShown addStep word_val vec_val snoc_val vec_nil most_le le_most)
open Full (Firm FormRing WireRing Held Formed Fine Laid Turned Starts lanesOf room dotCost lateAt word_le mem_get get_left sum_take sum_all
  mapM_keeps lineWires served_bit settle filed)
variable {c : Program} {n m : ℕ}

/-! ## The starts -/
theorem firm_among {t : keys.Terms} (ht : Valid t) (U : U32) (r : Bool) (hm : m < 2 ^ 31) : Firm (among t U r) m := by
  refine ⟨by omega, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  iterate 18 simp [among, Build.new, Full.filedTo]
  · rintro _ ⟨⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [among, Build.new]
  · simp [among, Build.new]
theorem firm_notes (h : Firm c 0) (l : List ℕ) (hl : l.length ≤ 32) :
    Firm (l.mapM (m := Build.Makes) (fun j => told (bare 1#usize (.Note (word j)) .Bit 512#usize (one (word j)))) c).2 (514 * l.length) :=
  mapM_keeps _ (fun k d => Firm d (514 * k)) l c h fun k hk d e => e.told (by omega) (by simp [bare]; omega)
    ⟨by simp [bare]; omega, by simp [bare], nofun, rfl⟩
theorem firm_batch {t : keys.Terms} (ht : Valid t) (U : U32) (h1 : 2 ^ 15 ≤ m) (hm : m < 2 ^ 31) : Firm (batch t U) m := by
  have l := Batch.Proof.listed_le U.val
  have := (firm_notes (firm_among ht U false (by norm_num)) _ l).mono (m := m) (by omega) (by omega)
  exact firm_onSame this _ (fun _ => rfl) fun F e => { this.extra F e with }
theorem firm_audit {t : keys.Terms} (ht : Valid t) (U : U32) (hm : m < 2 ^ 31) : Firm (audit t U) m :=
  firm_onSame (firm_among ht U true hm) _ (fun _ => rfl) fun F e => { (firm_among ht U true hm).extra F e with }

/-! ## Places -/
/-- The program and the round with which starred goes on. -/
abbrev under' (c : Program) (f : Form) (U : U32) : Program :=
  { need c (Build.Starred c f ∧ (f.star.isSome → Build.Panel c U True)) with packs := c.packs && decide (Spans c (head c f).slot) }
abbrev after' (c : Program) (f : Form) (after : Usize) : Usize :=
  word (max after.val (most ((starWires f).map fun w => (node c.plan w).ready.val)))
theorem starred_eq {α : Type} (f U after) (x : Usize → Build.Makes α) (c : Program) : starred f U after x c =
    ((x (after' c f after) (under' c f U)).1, { (x (after' c f after) (under' c f U)).2 with packs := c.packs }) := rfl
theorem firm_under (h : Firm c n) (f U) : Firm (under' c f U) n := (h.need _).packed _
theorem star_after (h : Firm c n) {f : Form} (hf : Formed c f) (after : Usize) : (after' c f after).val ≤ max after.val n :=
  (word_le _).trans (max_le_max le_rfl (most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf.stars w hw).2).2.2.1))
theorem firm_open (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form} (hf : Formed c f) (U : U32) (after : Usize)
    (hm : n + (f.products.val.length + 2) * ((head c f).count.val + 1) + 1 ≤ m) (hr : max n after.val + 1 ≤ m) (hz : n + lanesOf c f ≤ m) :
    Firm («open» f U after c).2 m :=
  ((firm_under h f U).openedStar hs hf.stars hf.2.1 (fun _ hw => (hf.wires hw).lt) U (after' c f after) 1 hm
    (by have := star_after h hf after; omega) hz).packed _
theorem firm_keepIn (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form} (hf : Formed c f) (U : U32) (after : Usize) (also : U32)
    (hr : max n after.val + 1 ≤ m) (hm : n + (f.products.val.length + 1) * ((head c f).count.val + 1) + 1 +
      ((listed also.val).length + 1) * (room (head c f).ring (head c f).count.val + 2) ≤ m) (hz : n + lanesOf c f ≤ m) :
    Firm (keepIn f U after also c).2 m :=
  ((firm_under h f U).keepIn hs hf U (after' c f after) also (by have := star_after h hf after; omega) hm hz).packed _
theorem keep_eq (f U after) (c : Program) : (keep f U after c).2 = (keepIn f U after 0#u32 c).2 := rfl
/-- keepUnder with the round and the switch of starred. -/
def underAt (f : Form) (U : U32) (w : Wire) (p : Prop) (after : Usize) (c : Program) : Program :=
  let s := Full.sends c .Kept f U after
  let a := Build.low w (need c p)
  let o := addNode ⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩ a.2
  Build.addLine s.ring s.count f (some o.1) none (some s.slot) 0 (told { s with mask := some a.1, out := some o.1, read := true } o.2).2
theorem keepUnder_eq (f U after w) (c : Program) : ∃ p, (keepUnder f U after w c).2 =
    { underAt f U w p (after' c f after) (under' c f U) with packs := c.packs } ∧ (p → let d := under' c f U
      let s := Full.sends d .Kept f U (after' c f after)
      Full.Shaped d f ∧ Full.Lies d s ∧ s.ring = .Bit ∧ d.slot = s.slot ∧ (wire d w).count = s.count ∧ ∃ r i, (wire d w).op = .Drawn r i) :=
  ⟨_, rfl, fun ⟨a, _, b, d, e, g, r, i, _, k, _⟩ => ⟨a, b, d, e, g, r, i, k⟩⟩
theorem firm_underAt (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form} (hf : Formed c f) (U : U32) {w : Wire} (hw : Held c w.val) (p : Prop)
    (after : Usize) (hr : max n after.val + 1 ≤ m) (hm : n + (f.products.val.length + 2) * ((head c f).count.val + 1) + 2 ≤ m)
    (hz : n + lanesOf c f ≤ m) : Firm (underAt f U w p after c) m := by
  have fw := fun w hw => (hf.wires (w := w) hw).lt
  have hh := h.head hf.2.1 fw
  have r := h.readyOf_le fw
  have e := h.sends_round fw .Kept U (after := after) (by omega)
  have e2 : (f.products.val.length + 2) * ((head c f).count.val + 1) =
    ((head c f).count.val + 1) * (f.products.val.length + 1) + ((head c f).count.val + 1) := by ring
  have := h.lengths; have s1 := h.sums.1; have s2 := h.sums.2.2.1; have s3 := h.stars
  have b := h.wire hw.lt
  have h1 : Firm (Build.low w (need c p)).2 (n + 1) := ((h.need p).need _).addNode (by omega) le_rfl ⟨served_bit.wire, b.2.1.trans (by omega),
    b.2.2.1.trans (by omega), by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot, nofun, by rintro _ ⟨⟩; exact ⟨rfl, hw.lt⟩⟩
  obtain ⟨y0, n1⟩ : ∃ y, (Build.low w (need c p)).2.plan.nodes.val = c.plan.nodes.val ++ [y] := ⟨_, snoc_val (v := c.plan.nodes) _ (by omega)⟩
  have v1 : (Build.low w (need c p)).1.val = c.plan.nodes.val.length := word_val (n := c.plan.nodes.val.length) (by omega)
  have same : (Build.low w (need c p)).2.plan.steps = c.plan.steps ∧ (Build.low w (need c p)).2.plan.lines = c.plan.lines ∧
    (Build.low w (need c p)).2.plan.publics = c.plan.publics := ⟨rfl, rfl, rfl⟩
  unfold underAt
  dsimp only
  generalize Build.low w (need c p) = a at *
  set s := Full.sends c .Kept f U after
  have h2 := h1.addNode (m := m) hs (by omega) (x := ⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩)
    ⟨hh.1, hh.2.1.trans (by omega), by show s.round.val ≤ m; omega, h.slot, nofun, nofun⟩
  have n2 (x) : (addNode x a.2).2.plan.nodes.val = c.plan.nodes.val ++ [y0, x] := by
    rw [show (addNode x a.2).2.plan.nodes.val = _ from snoc_val (v := a.2.plan.nodes) _ (by simp [n1]; omega), n1, List.append_assoc]; rfl
  have v2 (x) : (addNode x a.2).1.val = c.plan.nodes.val.length + 1 := by simpa [n1] using word_val (n := a.2.plan.nodes.val.length) (by simp [n1]; omega)
  have st (g : Form) (hg : ∀ w ∈ starWires g, true = true ∧ w < c.plan.nodes.val.length) (x) :
      ((starWires g).map fun w => (node (addNode x a.2).2.plan w).count.val).sum = lanesOf c g :=
    congrArg List.sum (List.map_congr_left fun w hw => by rw [node, n2, get_left _ (hg w hw).2]; rfl)
  have h3 := (h2.addShown' (by show a.2.plan.publics.val.length + 1 ≤ _; rw [same.2.2]; omega) s.ring (count := s.count) (ready := s.round) false
    ⟨hh.2.1.trans (by omega), by omega⟩).addStep' (s := { s with
      mask := some a.1, out := some (addNode ⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩ a.2).1, read := true
      «public» := some (word a.2.plan.publics.val.length) })
    (by show (a.2.plan.steps.val.map _).sum + (head c f).count.val + 1 ≤ _; rw [same.1]; omega)
    ⟨by show s.round.val ≤ m; omega, hh.2.2.2.1, fun _ _ => by show 0 < s.round.val; omega, by
      rintro _ ⟨⟩; show _ < (addNode _ a.2).2.plan.nodes.val.length; rw [n2, v1]; simp, by
      rintro _ ⟨⟩
      show _ < (snoc a.2.plan.publics _).val.length
      rw [snoc_val _ (by rw [same.2.2]; omega)]; simpa using Nat.lt_succ_of_le (word_le _)⟩
  refine h3.addStarred (L := ⟨s.ring, s.count, f, some _, none, some s.slot, Build.ruled 0, none, vec [], 0#usize⟩) ?_ ?_
    ⟨hh.1, fun x y => ⟨rfl, ?_⟩, fun _ => hf.2.1, fun x y => ?_, nofun, by rintro _ ⟨⟩; exact hh.2.2.2.1⟩
  · show (a.2.plan.lines.val.map _).sum + (((head c f).count.val + 1) * (f.products.val.length + 1) + 0) ≤ m
    rw [same.2.1]; omega
  · show (a.2.plan.lines.val.map (Full.starOf (addNode _ a.2).2.plan)).sum +
      ((starWires f).map fun w => (node (addNode _ a.2).2.plan w).count.val).sum ≤ m
    rw [same.2.1, st f hf.stars, List.map_congr_left (f := Full.starOf _) (g := Full.starOf c.plan) fun L hL => st L.form (h.lines L hL).2.1 _]
    omega
  · show _ < (addNode _ a.2).2.plan.nodes.val.length
    have := (hf.stars x y).2
    rw [n2]; simp; omega
  · show _ < (addNode _ a.2).2.plan.nodes.val.length
    rw [Full.line_wires _ _ _ _ _ _ _ [] (by simp)] at y
    simp only [nats, Option.toList, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_singleton, v2] at y
    rcases y with y | rfl
    · have := fw x y; rw [n2]; simp; omega
    · rw [n2]; simp
theorem late_eq (e after : Usize) (c : Program) : late e after c =
    lateAt e (word (max after.val ((step c.plan c.growth.ahead.val[e.val]!.place.val).round.val - 1)))
      (c.packs && decide (Spans c (wire c c.growth.ahead.val[e.val]!.inner.left.wire).slot)) c := by
  unfold late lateAt keepDot spanned
  dsimp only [Build.need, wire, Spans]
  rfl
theorem late_round (h : Firm c n) {e : Usize} (he : e.val < c.growth.ahead.val.length) (after : Usize) :
    (word (max after.val ((step c.plan c.growth.ahead.val[e.val]!.place.val).round.val - 1))).val ≤ max after.val n :=
  (word_le _).trans (max_le_max le_rfl ((Nat.sub_le ..).trans (h.early_round he)))
theorem opened_steps (h : Firm c n) (f U after rule) : (Full.opened f U after rule c).1.1.val = c.plan.steps.val.length ∧
    (Full.opened f U after rule c).2.plan.steps.val.length = c.plan.steps.val.length + 1 :=
  let y := (h.need _).publics_told (Full.sends c .Open f U after); ⟨y.2.2.2, y.2.2.1⟩
theorem lone_formed {w : Wire} (hw : Held c w.val) : Formed c (Full.lone (some w)) :=
  ⟨fun _ => rfl, by simp [Full.lone_wires, nats], by simpa [Build.reads_none (f := Full.lone (some w)) rfl, Full.lone_wires, nats] using hw⟩
theorem head_lone (c : Program) (w : Wire) : head c (Full.lone (some w)) = wire c w := by simp [head, Full.lone_wires, nats, wire]
theorem firm_bare (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {w : Wire} (hw : Held c w.val) (U : U32) (after : Usize)
    (hm : n + (2 * (node c.plan w.val).count.val + 3) ≤ m) (hr : max n after.val + 1 ≤ m) : Firm (bareOpen w U after c).2 m := by
  have f := lone_formed hw
  have a := (((h.need (c.plan.run ∧ (wire c w).ring = .Residue)).packed false).opened hs (f := Full.lone (some w)) rfl f.2.1
    (fun _ x => (f.wires x).lt) U after 1 (by rw [head_lone]; simp [Full.lone, wire]; omega) hr).packed c.packs
  refine firm_onSame a _ (fun _ => rfl) fun F e => { a.extra F e with lengths := ?_ }
  have := (h.extra F e).lengths
  have y := (a.extra F e).lengths
  exact ⟨y.1, by rw [snoc_val (v := F.bare) _ (by omega)]; simp; omega, y.2.2⟩
theorem firm_tieSum (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {side μ : Wire} {p : Place} (h1 : side.val < c.plan.nodes.val.length)
    (h2 : p.val < c.plan.steps.val.length) (hm : n + 1 ≤ m) : Firm (tieSum side p μ c).2 m := by
  have b := h.wire h1
  have l := h.lengths
  unfold tieSum Build.tie
  dsimp only
  generalize ((step c.plan p.val).kind = .Sum ∧ _) = q
  have a := (((h.mono (by omega) hs).need q).withTie (by show c.plan.ties.val.length + 1 ≤ _; omega) [side] (by simp)
    (by simpa [wire] using b.2.1.trans (by omega)) (by simpa using h1)).need ((wire c side).ring = .Residue ∧ (wire c side).slot.val = 0)
  refine firm_onSame a (fun F => { F with summed := snoc F.summed ⟨word c.plan.ties.val.length, p, μ⟩ }) (fun _ => rfl) fun F e => ?_
  have x := h.extra F e
  have y := a.extra F e
  have v (z) : (snoc F.summed z).val = F.summed.val ++ [z] := snoc_val _ (by have := x.lengths; omega)
  have t : (word c.plan.ties.val.length).val = _ := word_val (by omega)
  refine { y with lengths := ?_, summed := ⟨fun z hz => ?_, ?_⟩ }
  · have := x.lengths
    exact ⟨y.lengths.1, y.lengths.2.1, by rw [v]; simp; omega, y.lengths.2.2.2⟩
  · refine (List.mem_append.1 (v _ ▸ hz)).elim (y.summed.1 z) fun o => List.mem_singleton.1 o ▸ ⟨?_, h2⟩
    show (word c.plan.ties.val.length).val < (snoc c.plan.ties _).val.length
    rw [t, snoc_val _ (by omega)]; simp
  · simp only [v, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨x.summed.2, by simp, fun a ha b hb o => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    have := (x.summed.1 z hz).1
    rw [o, List.mem_singleton.1 hb] at this
    omega
theorem firm_append (h : Firm c n) (round bytes : Usize) (h1 : round.val ≤ n) (h2 : bytes.val ≤ n) : Firm (append round bytes c) n :=
  firm_onSame (h.need _) _ (fun _ => rfl) fun F e => let x := h.extra F e; { x with modes := ⟨x.modes.1, x.modes.2.1, h1, h2⟩ }
theorem tallies_tag (h : Firm c n) (rule : U64) : ∃ g : ℕ → firm.Tallied → U64,
    tallies (tag rule c).plan = (tallies c.plan).mapIdx fun i k => { k with rule := g i k } := by
  obtain ⟨F, e⟩ := firm_some h
  have := (h.extra F e).lengths; have := h.small
  refine ⟨fun i k => if c.growth.tallies.val ≤ i then k.rule ||| rule else k.rule, ?_⟩
  simp only [tallies, tag, onFirm, Full.tag, e, Option.map_some, Option.elim_some, Full.later_val _ _ F.tallies (by omega)]
  exact congrArg (List.mapIdx · _) (funext₂ fun i _ => by split <;> rfl)
theorem firm_tag (h : Firm c n) (rule : U64) : Firm (tag rule c) n := by
  obtain ⟨F, e⟩ := firm_some h
  obtain ⟨g, t⟩ := tallies_tag h rule
  have x := h.extra F e
  have a := h.tag rule
  have tF : tallies c.plan = F.tallies.val := by simp [tallies, e]
  exact { a with
    mode := (Option.isSome_map ..).trans h.mode
    rounds := ⟨a.rounds.1.trans (le_of_eq (congrArg (max _) (by
      show lastReveal c.plan = lastReveal _
      unfold lastReveal; rw [t]; exact congrArg most (Full.map_mapIdx _ _ _ (by intros; rfl)).symm))), a.rounds.2⟩
    extra := by
      rintro G o
      have tG : G.tallies.val = _ := (by simp [tallies, show (tag rule c).plan.firm = some G from o] : G.tallies.val = tallies (tag rule c).plan).trans t
      obtain rfl : _ = G := by simpa [tag, onFirm, Full.tag, e] using o
      have y := a.extra F e
      refine ⟨⟨by rw [tG, tF]; simpa using x.lengths.1, y.lengths.2.1, y.lengths.2.2.1, by rw [tG, List.length_mapIdx]; exact word_le _⟩, fun k hk => ?_,
        y.summed, y.modes⟩
      obtain ⟨i, j, hj, rfl⟩ := Full.of_mapIdx (tG ▸ hk)
      exact y.tallies j (tF ▸ hj) }

end Refine.SeedEngineFirm.Builder
