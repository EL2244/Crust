import Refine.SeedEngineFirm.Witness.Search.Step
import Refine.SeedEngineFirm.Witness.Plays.Whole
import Refine.SeedEngineFirm.Proof.HonestSearch
import Refine.SeedEngineFirm.Proof.Dispute
import Refine.SeedEngineFirm.Proof.Party
/-! # A party opens its batch after a failed tally and answers the first question -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Search
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Met.Plays Dispute Aeneas.Std.WP

theorem exists_views {l : List Bytes} (h : ∀ b ∈ l, b.length = 64) (n : l.length = 4) :
    ∃ s : Slice (Array U8 64#usize), s.val.map (bytes ·.val) = l := by
  have := @usize_big
  choose f hf using fun b : {b // b ∈ l} => Keys.exists_array 64#usize (h b.1 b.2)
  exact ⟨.from (l.attach.map f) (by simp; omega), by simp [Function.comp_def, hf]⟩
theorem degB : deg B = 4 := deg4
theorem five : B.publics.val.length = 5 := by simp [b1]
theorem linesAt : LinesAt B := by
  have p : placeOf B 0 = some 4 := by simp [placeOf, b1, b2, b7, Dispute.masked, noteStep, keptStep, List.range_succ, List.filter_cons]
  have l : ∀ q, lineOf B q = if q = 4 then some 0 else none := fun q => by
    simp only [lineOf, b7, List.range_one, List.filter_cons, p]
    split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · simp [b7, p, l, b2, keptStep, Build.Rowed, dealers, b1]
  · simp [b1, b2, l, noteStep, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
  · simp [b4, b7, T, Slots.order, vec_val, nats, word_val]
theorem searchesMet : SearchesMet := by
  refine ⟨?_, fun W => ?_⟩
  · obtain ⟨q, e⟩ := steps seen rfl ⟨[], [], []⟩ []
    exact ⟨viewIn (deadK 4) seen 0, y, _, _, _, 15, q, finishedB, rules _ rfl rfl (by simp [y, vec_val]), fun _ _ => nofun,
      degB ▸ tested seen rfl, rfl, rfl, full, fun _ _ => rfl, rfl, shows, fails, degB ▸ e⟩
  obtain ⟨k, c, kid, f, h, C, M⟩ := keys_exist
  have E := Keys.either_of f
  obtain ⟨X, A, L⟩ := Witness.aligned default
  obtain ⟨id, key, g, m, views, sent, pubs, log, cs, om, n, lv, hs, x⟩ := failing default E h C M
  obtain ⟨vs, hv⟩ := exists_views lv n
  set x0 := st k c id key g .Ready 3 m [] .Closed views sent [false] none [] with e0
  have e : x0.openBatch = (.ok (), { x0 with phase := .Dead, tally := none, works := [], key := Member.noKey, mem.values := fun _ => .none, asked := some 0 }) :=
    if_pos (by simp [x0, st, b1, Member.now])
  let d : Dying := ⟨x0.openBatch.2, k, bytes kid.val, vs, ⟨B, x0.openBatch.2.mem, id, Slots.view vs, fun _ _ => ([], 0), none⟩⟩
  have S : d.Searched := by
    simp only [Dying.Searched, d, e]
    exact ⟨rfl, by simp [x0, st, Member.now], by simp [x0, st, Party.On, h.on], b1.1 ▸ hs, fun u hu => om.2.2.1 u (five ▸ hu)⟩
  have n3 : 3 ≤ vs.val.length := by rw [← hv, List.length_map] at n; omega
  have R := rules d.b rfl rfl n3
  have O : Owed d := by
    refine ⟨?_, ?_, ⟨R.plan.2.2.2, nofun⟩, by simp [d, B, A6, vec_val], R.values, R.reads⟩ <;> simp only [d, e]
    · exact ⟨rfl, trivial, rfl, hv, fun _ _ => trivial, rfl⟩
    · rintro _ ⟨⟩; exact C
  have r1 : Member.Reached default d.x := .openBatch _ x.2.1
  have r2 : Member.Reached default { d.x with asked := some 0 } := by simpa only [d, e] using r1
  have g1 : GivenOnce default d.x := .openBatch _ x.2.2
  have g2 : GivenOnce default { d.x with asked := some 0 } := by simpa only [d, e] using g1
  have w1 : OwnWires d.b.P := by simp [d, OwnWires, Dispute.given, Dispute.masked, B, A6, vec_val]
  have w2 : OwnLate d.b.P := by simp [d, OwnLate, dealers, b1]
  have w3 : LinesAt d.b.P := linesAt
  have sk : Seeded d.k := ⟨Proof.keysServe_holds.1 k E, f.sets⟩
  have fl : Failed default d _ := ⟨x0, x.1, rfl, rfl, n.trans (by simp [x0, st, b1]), rfl, S⟩
  have ng : ∀ w < d.b.P.own_wires.val, (node d.b.P w).op ≠ .Given := by
    simp [d, B, A6, vec_val, word_val, node, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
  have nc {R T : Type} [CommRing R] (C : Dead R T) (n) : ¬ Carries C d.b n := fun ⟨_, _, _, _, c, _⟩ => nomatch c
  let J : firm.dispute.Held Unit := ⟨⟨fun _ _ _ => .fail .panic⟩, fun _ _ => .fail .panic, fun _ _ => .fail .panic⟩
  have io : IsOuter J.OuterInst () d.b := fun w _ hw _ c => (ng _ hw c).elim
  have F : FaithfulOn deadK default d (desk g none pubs views log cs (some false)) := by
    apply And.left
    apply Proof.faithfully_holds W X _ A L d _ Unit J.OuterInst () <;> assumption
  obtain ⟨ok, p⟩ := Proof.opened_holds W X _ A L d r2 E S O
  obtain ⟨-, ⟨r0, a0⟩, -⟩ := Proof.safeFirm_holds W X _ A L x0 x.2.1
  obtain ⟨⟨o, r⟩, -, eo, a, dead⟩ := spec_imp_exists (Proof.opening W r0 x0 firmB a0)
  obtain rfl : o = .Ok () := by rw [e] at eo; cases o; exacts [rfl, eo.elim]
  obtain ⟨s, es, cache, n1, n2, n3', n4⟩ := dead rfl
  have a' := a
  rw [e] at a'
  obtain ⟨u, eu, hu⟩ := spec_imp_exists ((Proof.responds_holds X _ A W).2.2 ⟨B, r.store, r.rid, vs, 0#u64⟩ d.b
    ⟨rfl, a'.fixed.2.2.2.1, fun _ _ => rfl, by simp only [d, e]; exact a'.store.publics⟩ R fun u hu => by
      simp only [d, e]; exact om.2.2.1 u (five ▸ hu)).1
  refine ⟨_, d, _, r, ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, ⟨0, 0, []⟩, _, J, (), ⟨X, A, L⟩, finishedB, w1, w2, w3, sk, fl, O,
    by simp only [d, e], r1, g1, ok, ⟨io, fun _ c => (nc _ _ c).elim, fun _ c => (nc _ _ c).elim, fun _ c => (nc _ _ c).elim, fun _ c => (nc _ _ c).elim⟩,
    a, ?_, p.1, p.2.1, p.2.2.1, p.2.2.2, ?_, b5.1, F 0 (by simp [d, b5]) (by simp only [d, b5]; rfl) _
      ⟨fun _ c => (nc _ _ c).elim, fun _ hw c => (ng _ hw c).elim, nofun⟩⟩
  · intro t ht
    obtain rfl := Option.some.inj (es.symm.trans ht)
    rw [a0.fixed.1, show x0.plan = d.b.P from rfl, eu] at cache
    obtain rfl : u = s.cache := by simpa using cache
    exact ⟨hu, by simp [Works, n1], by simp [Works, n2], by simp [Works, n3'], by simp [Works, n4]⟩
  · simp only [respond, d, e, b5]
    rfl

end Refine.SeedEngineFirm.Met.Search
