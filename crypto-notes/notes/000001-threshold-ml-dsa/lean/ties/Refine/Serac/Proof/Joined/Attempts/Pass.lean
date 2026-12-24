import Refine.Serac.Proof.Joined.Attempts.Work
/-! # The pass of attempts finds what it reads -/
noncomputable section
namespace Refine.Serac.Proof.Joined.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.NunatakCores (Ident lists keeps placesIn groupsIn block deg)
open Refine.Serac.Attempts Refine.Serac.Proof.Att
open Refine.SeedEngine.Batch (Party node step IsWire IsShown IsVec Vec listed Knows Plain rounds)
open Refine.SeedEngine.Batch.Proof.Safe Refine.NunatakCores.Prep.Sound
open Refine.NunatakCores (Deals Source signer family knowers dealers dealer lines)
open Refine.NunatakCores.Prep (rankOf toSlot fromSlot)
open nunatak_cores.layout (Slot)
open serac.attempts (Layout)
variable {aes : Cipher} {r : run.Run} {x z : Party} {sh : key.Share} {l : List Bool} {n τ last : ℕ} {S A : U32} {L : Layout} {y : State}

section
variable (h : Past r x) (B : Base sh y.carried n S A τ L last x)
include h B
theorem byPlaces_finds {count a total : ℕ} {wire : Slot → Wire} (k : ∀ s ∈ L.slots.val.zipIdx, wire s.1 ∈ lasting s.1 ∧
    NunatakCores.Output x.plan (wire s.1) (total * placesIn sh.group.profile.cores 1 s.2)) : Finds (byPlaces sh L count a total wire) r fun _ => True := by
  refine Finds.foldlM (fun _ => True) trivial fun all s ms _ => ?_
  obtain ⟨m, o⟩ := k s ms
  obtain ⟨d, f⟩ := h.extra.final (.inr h.passed)
  have sm := (B.at ms).2.1
  have th := f _ (B.lays.own.1 _ sm _ m) (free_of (B.lays.stands _ sm _ m)) o.2.1 (d ▸ o.2.2.trans (latest_le h.good.1.1.plain))
  refine (point_finds h.runs o.1).bind fun ⟨_, _⟩ ⟨e, i⟩ => ?_
  cases e
  rw [← B.deg]
  exact (planes_finds i th (wire_small h.good.1.1.plain o.1).2).bind fun _ e => .need e (.pure trivial)
omit B in
theorem mask_there {u ring c t U q} (g : NunatakCores.Loose x.plan u ring c t U q) (hr : ring ≠ .Bit) (ho : u.2.val < x.plan.own_wires.val) :
    (x.mem.points u.2.val).There := by
  have la := h.good.2
  rw [h.passed] at la
  obtain ⟨R, F, -⟩ := h.good.1
  obtain ⟨dr, one⟩ := F.masks _ g.1.1 u.2 g.2.1
  replace dr := dr.resolve_right fun ⟨⟨b, e⟩, _⟩ => by
    have := (R.plain.nodes _ g.2.2.1).2.2.2.2
    simp only [e] at this
    exact hr (g.2.2.2.1 ▸ this.1)
  refine la.points h.prepares _ ho ⟨g.2.2.1, fun s hs => ⟨fun out e => ?_, fun b hb e => ?_⟩, fun _ _ _ => .inr dr⟩
    (.inr (.inr (source_drawn dr))) (.inl (g.2.2.2.1 ▸ hr))
  swap
  · obtain ⟨q, hq, rfl⟩ := exists_step hs
    by_cases c : q = u.1.val
    · have := ((R.plain.steps q hq).2.2.2.2.2.2.2.2.2.2.2.1.2 b hb).1
      rw [c, g.1.2.1] at this; cases this
    · exact spent_apart F hq g.1.1 c (List.mem_append_right _ (List.mem_map_of_mem hb)) (List.mem_append_left _ (by simp [g.2.1])) e
  obtain ⟨q, hq, rfl⟩ := exists_step hs
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
  obtain rfl : a = u.2 := UScalar.eq_of_val_eq e
  obtain rfl := one q hq ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := R.plain.steps _ hq
  rw [g.1.2.1] at S
  simp [S.2.2.2.2.1] at out
omit h B in
theorem both_finds {m k c} {a b : store.Data × ℕ} {u v : Vec} (ea : a.2 = c) (eb : b.2 = c) (i : IsVec m k .F c a.1 u) (j : IsVec m k .K c b.1 v)
    (t : u.There) (t' : v.There) (big : c < 2 ^ 32) : Finds (Attempts.both c a b) r fun _ => True := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  cases ea; cases eb
  exact (overF_finds i t big).bind fun _ e => (overK_finds j t' big).bind fun _ e' => .need ⟨e, e'⟩ (.pure trivial)
theorem made_finds (s : Short x.plan x.mem.publics) (a : L.signers.val.testBit sh.me.val → y.y.length = n * 1280) :
    Finds (made sh L y) r fun _ => True := by
  have hp := h.good.1.1.plain
  have small := B.lays.shaped.2.2.2.2
  obtain ⟨p, q, u⟩ := B.lays.difference
  have d := (h.extra.final (.inr h.passed)).1
  have due {i} (hi : i < x.plan.steps.val.length) : (step x.plan i).round.val ≤ x.done := d ▸ (hp.steps i hi).2.2.2.2.1
  have la := h.good.2
  rw [h.passed] at la
  unfold made
  dsimp only
  rw [State.count, B.count]
  refine (Finds.mapM (S := fun _ _ => True) fun i mi => (Finds.mapM (S := fun _ _ => True) fun e he => byPlaces_finds h B fun t mt => ?_).bind
    fun _ _ => .pure trivial).bind fun _ _ => (Finds.mapM (S := fun _ _ => True) fun j mj => (Finds.mapM (S := fun _ _ => True) fun k _ => ?_).mono
      fun _ _ => trivial).bind fun _ _ => .pure trivial
  · obtain ⟨hs, -, lay, es⟩ := B.at mt
    have m := List.mem_filter.1 (List.fst_mem_of_mem_zipIdx mi)
    have pos : 0 < y.carried.count false := List.count_pos_iff.2 (by simpa [show i.1.1 = false by simpa using m.2] using List.fst_mem_of_mem_zipIdx m.1)
    obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (es ▸ (Shaped.slot B.lays.shaped.1 hs).2.2.1.2 pos)
    have K := (lay.blocks F eF).kept
    have mw : F.kept.val[e]! ∈ F.kept.val := bang_mem (by rw [K.1]; simpa using he)
    simp only [eF, Option.elim]
    exact ⟨by simp [lasting, eF, mw, -List.getElem!_eq_getElem?_getD], K.2 _ mw⟩
  have ej : rankOf L.signers.val sh.me.val = some j := by simpa using mj
  obtain ⟨jt, me⟩ := B.rank ej
  refine (Finds.mapM (S := fun _ _ => True) fun e he => byPlaces_finds h B fun t mt => ?_).bind fun _ _ => ?_
  · obtain ⟨hs, -, lay, es⟩ := B.at mt
    have mw : t.1.w.val[e]! ∈ t.1.w.val := bang_mem (by
      rw [show t.1.w.val.length = 4 from es ▸ (Shaped.slot B.lays.shaped.1 hs).2.2.2.2.2.2.2]; simpa using he)
    exact ⟨List.mem_append_left _ mw, (lay.w _ mw).1⟩
  refine (told_finds h.runs B.lays.voids.2.1).bind fun ⟨_, _⟩ ⟨e, i⟩ => ?_
  cases e
  refine (clear_finds i (h.extra.voids _ p.1 (due p.1) _ B.lays.voids.1) (shown_small hp B.lays.voids.2.1)).bind fun _ hl =>
    (reply_finds B h.runs hp s (la.publics _ p.1 (due p.1) (fun c => by cases p.2.2.1.symm.trans c.1) _ u)).bind fun _ _ =>
    (Finds.mapM (S := fun _ _ => True) fun t mt => ?_).bind fun _ _ => (Finds.mapM (S := fun _ _ => True) fun t mt => ?_).bind fun _ _ =>
      .need ⟨hl, a (by_contra fun g => by simp [rankOf, g] at ej)⟩ (.pure trivial)
  · obtain ⟨v, g1, g2⟩ := tag_at B mt
    exact (point_finds h.runs g1.2.2).bind fun _ i1 => (point_finds h.runs g2.2.2).bind fun _ i2 => both_finds i1.1 i2.1 i1.2 i2.2
      (mask_there h g1 (by simp) (B.lays.own.2 t mt).1) (mask_there h g2 (by simp) (B.lays.own.2 t mt).2) (by omega)
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_toList.1 mt)
    obtain ⟨⟨g1, -⟩, g2, -⟩ := B.lays.tags j lt
    have w : Batch.Build.word (listed S.val)[j]! = r.me := by rw [me, ← h.runs.fixed.2.1]; simp
    rw [w] at g1 g2
    refine (replied_finds h.runs g1.1 g1.2.1 (due g1.1)).bind fun _ i1 => (replied_finds h.runs g2.1 g2.2.1 (due g2.1)).bind fun _ i2 => ?_
    rw [g1.2.2.1, g1.2.2.2.1] at i1
    rw [g2.2.2.1, g2.2.2.2.1] at i2
    exact both_finds i1.1 i2.1 i1.2 i2.2 (h.extra.loose _ g1.1 _ g1.2.1 h.runs.fixed.2.1 (due g1.1))
      (h.extra.loose _ g2.1 _ g2.2.1 h.runs.fixed.2.1 (due g2.1)) (by omega)
end

end Refine.Serac.Proof.Joined.Att
