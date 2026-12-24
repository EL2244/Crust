import Coordinator.LDef
import Moulin.JFace
import Honest.BRead
import Honest.SSeal
/-! Records of replies, and what a step keeps. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {P : SP} {x y : Bytes} {f : File} {U : Setup}

theorem fo_empty : encR Hon.noPriv (fun _ => []) = List.replicate 24 0 := by
  have e : encE (fun _ => Vec.nil) = [0, 0] := by
    unfold encE; rw [List.filter_eq_nil_iff.2 fun _ _ => by simp [Vec.nil]]; rfl
  have t : encT (fun _ => []) = [0, 0] := by
    unfold encT; rw [List.filter_eq_nil_iff.2 fun _ _ => by simp]; rfl
  simp only [encR, Hon.noPriv, e, t]; rfl
theorem fo_some {p : Plan} {g : Got} (h : p.read y = some g) : p.Fits g ∧ p.wire g = y := by
  unfold Plan.read at h
  split at h
  · next z => cases h; exact choose_spec z
  · cases h
theorem fo_read {p q : Plan} {g : Got} {v : Common} {u rc : Bytes} (hs : Hon.Small p) (hr : p.read y = some g) (hv : ComOk v)
    (hy : y = encC v ++ u ++ rc) (hx : x = encC v ++ .replicate 24 0 ++ rc) (hl : rc.length = 64 * p.rc) (r : p.roots = false ∧ q.roots = false)
    (e : q.sum = p.sum ∧ q.word = p.word ∧ q.rc = p.rc ∧ q.gS = 0 ∧ q.gW = (0, 0) ∧ q.key = 0)
    (z : ∀ j, q.ent j = p.ent j ∧ q.plain j = (0, 0) ∧ q.kept j = (0, 0) ∧ q.sym j = (0, 0) ∧ ¬ q.tag j) :
    q.read x = some (⟨⟨g.1.x.com, Hon.noPriv⟩, fun _ => []⟩, [], g.2.2) := by
  obtain ⟨F, w⟩ := fo_some hr
  have ok := (Hon.fits_ok hs F).1
  obtain ⟨f1, -, f3, f4, f5, -, -, -, f9⟩ := F
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  unfold Plan.wire at w
  dsimp only at w
  rw [hy, r.1, if_neg Bool.false_ne_true, List.append_assoc, List.append_assoc, List.append_assoc] at w
  obtain ⟨a1, a2, a3, a4⟩ := encC_pre ok ⟨hv.1, hv.2.1, hv.2.2.1⟩ w
  rw [← List.append_assoc] at a4
  have a5 := (List.append_inj' a4 (by rw [length_flatY, f9, hl])).2
  have s : Hon.Small q := by
    obtain ⟨s1, s2, s3, -, -, -, s7⟩ := hs
    refine ⟨e1 ▸ s1, e1 ▸ s2, e2 ▸ s3, by rw [e4]; decide, by rw [e5]; decide, by rw [e5]; decide, fun j => ?_⟩
    obtain ⟨z1, z2, z3, z4, -⟩ := z j
    rw [z1, z2, z3, z4]; exact ⟨(s7 j).1, by decide, by decide, by decide⟩
  have k := Hon.read_wire (y := (⟨⟨g.1.x.com, Hon.noPriv⟩, fun _ => []⟩, [], g.2.2)) s ⟨e1 ▸ f1, fun c => (by rw [r.2] at c; cases c), e2 ▸ f3, f4, fun j => by
    obtain ⟨z1, z2, z3, z4, z5⟩ := z j
    rw [z1, z2, z3, z4, if_neg z5]
    exact ⟨(f5 j).1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, e4.symm, e5 ▸ ⟨rfl, rfl⟩, e6 ▸ ⟨rfl, nofun⟩, e3 ▸ f9⟩
  unfold Plan.wire at k
  dsimp only at k
  rw [r.2, if_neg Bool.false_ne_true, fo_empty, List.append_nil, a5, show encC g.1.x.com = encC v by unfold encC; rw [a1, a2, a3], ← hx] at k
  exact k
/-- What a step keeps. -/
def Frame (P Q : SP) : Prop := (Q.pk = P.pk ∧ Q.rk = P.rk ∧ Q.seeds = P.seeds ∧ Q.share = P.share) ∧ Q.t.join = P.t.join ∧ Q.t.dead = P.t.dead ∧
  (Q.ω = P.ω ∨ ∃ l, Q.ω = omOf l)
attribute [local irreducible] Par.step Par.emit form Spec.runChecks Spec.sealed in
theorem fo_run (u : Moulin.Up U P) {rid : Y} (hc : P.cs = none) (hb : P.hd.kind = .batch)
    (hn : ¬ (P.t.dead P.i = true ∨ (U.par P.hd).stop P.i ≤ (P.t.tr P.i).length)) (g : Got) :
    Stuck (run o U P rid g.1 g.2.1 g.2.2).2.1 ∨ Frame P (run o U P rid g.1 g.2.1 g.2.2).2.1 := by
  have om : ∀ th r w, Spec.newOm o P rid th r w = P.ω ∨ ∃ l, Spec.newOm o P rid th r w = omOf l := fun th r w => by
    unfold Spec.newOm
    repeat' split
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  unfold run
  dsimp only
  rw [if_neg hn]
  rcases receive_cases (o := o) (U := U) (P := P) g.1 g.2.1 g.2.2 _ with e | e <;> rw [e]
  · exact .inl (.inl rfl)
  dsimp only
  split
  · exact .inl (.inl rfl)
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 u.join
  rcases reply_cases (alone (U.par P.hd) P.i) _ _ hJ hn with ⟨a, ha, e⟩ | e <;> rw [e]
  · rcases ha with rfl | ⟨j, rfl⟩ <;> exact .inl (.inr ⟨hc, upd_at ..⟩)
  refine .inr ?_
  rcases emit_cases (alone (U.par P.hd) P.i) _ P.t J P.i _ with ⟨-, z, v, e⟩ | ⟨-, m, t, e⟩ <;> rw [e] <;> dsimp only
  · unfold Spec.passed
    dsimp only
    rw [hb]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, .inl rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, om ..⟩
theorem fo_judge (a : E2E.At) (tags : List PTag) (nm : Tn) (pre : Prop) (ok : Place → Bool) (e : Place → E2E.Vec) (len : Nat × Nat)
    (k : (Place → E2E.Vec) → Spec.Res) : (∃ j, onOk P (a.judge tags nm pre ok e len) k = refuse P j) ∨
      FitV a.f a.G e len ∧ onOk P (a.judge tags nm pre ok e len) k = k e := by
  unfold At.judge
  split
  · exact .inl ⟨none, rfl⟩
  · split
    · exact .inl ⟨some _, rfl⟩
    · split
      · next h => exact .inr ⟨h, rfl⟩
      · exact .inl ⟨none, rfl⟩
attribute [local irreducible] form valV readLong Par.cand Par.codes Spec.sealed in
theorem fo_batch {cs} (hl : ¬ (U.par P.hd).k + 9 ≤ cs.length) (g : Got) : let Q := (Spec.batch o U P cs g.1 g.2.1 g.2.2).2.1
    Stuck Q ∨ Frame P Q ∧ (cs.length ≠ (U.par P.hd).k + 7 →
      FitAll ptQ (P.at U).f (P.at U).G (fun j => (g.1.x.com.ents j).q) 0 (Share.groups (P.at U).f (1536 * P.hd.K))) := by
  unfold Spec.batch
  dsimp only
  rw [if_neg hl]
  rcases receive_cases (o := o) (U := U) (P := P) g.1 g.2.1 g.2.2 _ with e | e <;> rw [e]
  · exact .inl (.inl rfl)
  dsimp only
  by_cases c : cs.length = (U.par P.hd).k + 7
  · rw [if_pos c]
    rcases spread_cases (o := o) (U := U) (P := P) P.th .load P.sent g.1 _ with ⟨j, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact .inl (.inl rfl)
    · exact .inr ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, .inl rfl⟩, fun n => absurd c n⟩
  · rw [if_neg c]
    unfold Spec.echoIn At.echo
    split
    · exact .inl (.inl rfl)
    rcases fo_judge (P := P) (P.at U) [] .loaded _ _ _ _ _ with ⟨j, e⟩ | ⟨t, e⟩ <;> rw [e]
    · exact .inl (.inl rfl)
    · exact .inr ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, .inl rfl⟩, fun _ => t.2⟩
theorem fo_pos {α : Type} {l : List Place} (h : l.Nodup) (g : Nat → α) : l.map (fun j => g (l.idxOf j)) = tab l.length g :=
  List.ext_getElem (by simp [tab]) fun k a _ => by
    rw [List.length_map] at a
    simp only [tab, List.getElem_map, List.getElem_range, List.Nodup.idxOf_getElem h k a]
attribute [local irreducible] Par.send Par.newTags Par.out Par.conv Spec.fetch pairKey derive in
/-- The reply to round 1 of a batch. -/
theorem fo_first (hI : SInv U P) (hd : P.dead = false) (hr : P.rid = none) (hb : P.hd.kind = .batch) (msg : Bytes) :
    let r := call o U P .first y msg; let R := U.par P.hd; let m := R.places.length; let Q := r.2.1
    let ns := R.places.map fun j => yAt y (64 * R.places.idxOf j); let rid := pubH o (.rid P.hd P.name ns)
    r = refuse P ∨ y.length = 128 * m ∧ yAt y (64 * R.places.idxOf P.i) = P.nonce ∧ r.2.2 = none ∧ Q.rid = some rid ∧
      Q.th = pubH o (.first rid ns (tab m fun k => yAt y (64 * m + 64 * k))) ∧ Q.round = 2 ∧ Q.cs = none ∧ Q.dead = false ∧ Q.t.dead P.i = false ∧
      Q.pk = P.pk ∧ Q.ω = P.ω ∧ Q.share = P.share ∧ Q.rk.map (·.1) = partners R P.i ∧ (∀ z ∈ Q.seeds ++ Q.rk.map (·.2), ∃ k a, z = derive o k a ∧ a.len = 64) ∧
      Q.t.join P.i = some ⟨fun _ => true, fetch o R P.i rid P.pk Q.rk, P.share⟩ := by
  have ec : P.cts = [] := List.map_eq_nil_iff.1 (hI.keyed.trans (by unfold keyPlaces; rw [show (U.par P.hd).kind = .batch from hb]))
  unfold call
  dsimp only
  rw [if_neg (show ¬ P.dead = true by rw [hd]; decide), if_neg (show ¬ P.rid.isSome = true by rw [hr]; decide)]
  split
  · exact .inl rfl
  next l =>
  unfold Spec.first
  dsimp only
  split
  · exact .inl rfl
  next t =>
  rw [(hI.fresh hr).1, Par.step, if_pos ⟨hI.me.1, by simp [alone], rfl⟩, Par.emit]
  dsimp only
  rw [if_neg fun c => absurd c.1 (Nat.ne_of_lt (stop_pos _ P.i))]
  simp only [ec, List.length_nil, Nat.mul_zero, Nat.add_zero, List.map_nil, List.find?_nil, Option.map_none, Option.getD_none] at l t ⊢
  refine .inr ⟨not_not.1 l, (not_not.1 t).2.2, trivial, trivial, trivial, trivial, (hI.fresh hr).2.1, hd, rfl, trivial, trivial, trivial,
    by rw [List.map_map]; exact List.map_id _, fun z m => ?_, upd_at ..⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl, rfl⟩
  · rw [List.map_map] at m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl, rfl⟩
end Threshold.Moulin.Out.L
