import Moulin.JCallI
import SpongeJoin.JCallE
import SpongeJoin.JCallG
/-! What depends on ML-KEM or on the pad in Moulin/JCallI, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {L : Lim} {U : Setup} {E : Env} {Ω : Pt → Big} {t s : RWorld K} {b : BK} {h : Nat} {P : SP} {H : Hs} {e : Entry} {inp msg : Bytes}

theorem play_near {c : RCmd K} {r : Res} (n : Moulin.Near t s) (hG : Good Ω b)
    (hd : Does L Ω (rstep U L.cap E L.n false (s.wake c) c) b (Mv (opsOf Ω E) U (s.wake c) h P e inp msg) r) :
    ∃ t' b', Gives Ω (playR codec L U E (give [c]) s b) ((r.1, t'), b') ∧ Moves U E Ω t b h P e inp msg r t' b' := by
  obtain ⟨⟨a, t'⟩, b', h1, h2, h3, h4, h5⟩ := Yields.run hd hG
  dsimp only at h4 h5
  subst h4
  refine ⟨t', b', ?_, h5.movesK (n.trans (near_wake s c)) h2 h3⟩
  show Gives Ω (((rctrl U L.cap E L.n false s c).bind fun r => .ret (r.1, r.2)).via _ b) _
  rw [bind_ret]; exact h1
section
variable (d : P.dead = false) (hp : t.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hG : Good Ω b) (hA : Approved t P)
include hp hB hG hA
/-- One command, from the world in which it wakes the process. -/
theorem play_cmd {c : RCmd K} {r : Res} (hd : ∀ s, Moulin.Near t s → s.procs[h]? = some (lift P H) → Approved s P →
    Does L Ω (rstep U L.cap E L.n false s c) b (Mv (opsOf Ω E) U s h P e inp msg) r) :
    ∃ t' b', Gives Ω (playR codec L U E (give [c]) t b) ((r.1, t'), b') ∧ Moves U E Ω t b h P e inp msg r t' b' :=
  play_one hG (hd _ (near_wake t c) ((near_wake t c).same.1 ▸ hp) (hA.near (near_wake t c)))
include d
theorem box_close (inp msg : Bytes) : let r := match P.rid, P.cs with
      | some rid, none => if inp = [] then Spec.close (opsOf Ω E) U P rid else Spec.still P
      | _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .close inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .close inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  unfold cmds
  dsimp only
  by_cases z : inp = []
  · rw [if_pos z]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    cases r : P.rid <;> cases c : P.cs <;> have r' : (lift P H).rid = _ := r <;> have c' : (lift P H).cs = _ := c <;>
      simp only [rstep, p, d', r', c', if_pos z] <;> first | exact does_still p hB a | exact does_close p hB r a
  · rw [if_neg z]
    cases P.rid <;> cases P.cs <;> simp only [if_neg z] <;> exact play_none hG hp hB hA
attribute [local irreducible] inMask codesOf rbegin in
theorem box_begin (he : e = .begin ∨ e = .assist) (inp msg : Bytes) : let r := match P.rid, P.cs, P.hd.kh with
      | some _, some cs, some k => if inp.length % 2 = 0 ∧ msg ≠ [] then
          Spec.begin (opsOf Ω E) U P cs k (e = .begin) (inp.take 32) (codesOf (inp.drop 32)) msg else Spec.still P
      | _, _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h e inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P e inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  have n0 := play_none (L := L) (E := E) (e := e) (inp := inp) (msg := msg) hG hp hB hA
  rw [show cmds U (face P) P.p h e inp msg = if (inp.length % 2 = 0 ∧ msg ≠ []) ∧ msg.head? ≠ some 255 ∧ (e = .begin ↔ P.i ∈ inMask (inp.take 32) 16) then
    [.request h (inp.take 32) (codesOf (inp.drop 32)) msg] else [] by rcases he with rfl | rfl <;> rfl]
  dsimp only
  by_cases y : (inp.length % 2 = 0 ∧ msg ≠ []) ∧ msg.head? ≠ some 255 ∧ (e = .begin ↔ P.i ∈ inMask (inp.take 32) 16)
  · rw [if_pos y]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    cases r : P.rid <;> cases c : P.cs <;> cases k : P.hd.kh <;> have r' : (lift P H).rid = _ := r <;> have c' : (lift P H).cs = _ := c <;>
      have k' : (lift P H).hd.kh = _ := k <;> simp only [rstep, p, d', r', c', k', if_pos y.1] <;>
      first | exact does_still p hB a | exact does_begin p hB r he y.2.1 (decide_eq_true_iff.trans y.2.2) _ _
  · rw [if_neg y]
    have : ∀ cs k, (if inp.length % 2 = 0 ∧ msg ≠ [] then Spec.begin (opsOf Ω E) U P cs k (e = .begin) (inp.take 32) (codesOf (inp.drop 32)) msg
        else Spec.still P) = Spec.still P := fun _ _ => by
      split
      · next z => exact if_pos fun x => y ⟨z, x.1, decide_eq_true_iff.symm.trans x.2.1⟩
      · rfl
    cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> simp only [this] <;> exact n0
omit d in
theorem box_step (hI : SInv U P) (hS : ¬ Stuck P) (c2 : t.blocks + 8 ≤ 8 * L.n) (c3 : P.hd.kind = .keygen → P.cs = none → t.kgs.length < L.g)
    (inp msg : Bytes) : let r := match (stepPlan U P).bind (·.read inp) with
      | some y => Spec.reply (opsOf Ω E) U P y.1 y.2.1 y.2.2
      | none => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .step inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .step inp msg r t' b' := by
  have d' : (lift P H).dead = false := Bool.eq_false_iff.2 fun c => hS (.inl c)
  unfold cmds
  dsimp only
  rw [stepPlan_face hS]
  cases (stepPlan U P).bind (·.read inp) with
  | none => exact play_none hG hp hB hA
  | some y =>
    refine play_cmd hp hB hG hA fun s n p a => ?_
    unfold Spec.reply
    cases r : P.rid with
    | none => have r' : (lift P H).rid = _ := r; simp only [rstep, p, d', r']; exact does_still p hB a
    | some rid =>
      have r' : (lift P H).rid = _ := r
      cases c : P.cs with
      | none =>
        have c' : (lift P H).cs = _ := c
        simp only [rstep, p, d', r', c']
        exact does_run hI c p hB r (by decide) a (n.same.2.2.2.2.1 ▸ c2) (fun k => n.same.2.2.2.2.2 ▸ c3 k c) _ _ _
      | some cs =>
        have c' : (lift P H).cs = _ := c
        cases k : P.hd.kind <;> have k' : (lift P H).hd.kind = _ := k <;> simp only [rstep, p, d', r', c', k']
        · exact does_keygen hI k c hB r (by decide) a _ _ _
        · exact does_batch hI c p hB r (by decide) a _ _ _
        · obtain ⟨-, -, p2, -, -, p4⟩ := hI.post cs c
          exact does_last hB (by rw [r]; rfl) (by rcases p2 with x | ⟨x, -⟩; omega; rw [k] at x; cases x) a (p4 (.inl k)) _ _ _
end
section
variable (hI : SInv U P) (d : P.dead = false) (hp : t.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hG : Good Ω b)
  (hA : Approved t P)
include hI d hp hB hG hA
theorem box_handed (inp msg : Bytes) :
    let r := if inp.length = 64 * (peers U P.hd P.i P.round).length then
      Spec.handed (opsOf Ω E) U P fun j => cut inp (64 * (peers U P.hd P.i P.round).idxOf j) 64 else Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .handed inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .handed inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  unfold cmds
  dsimp only [face]
  by_cases z : inp.length = 64 * (peers U P.hd P.i P.round).length
  · rw [if_pos z, if_pos z]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    simp only [rstep, p, d', Bool.false_eq_true, if_false]
    exact does_handed hI p hB a _
  · rw [if_neg z, if_neg z]; exact play_none hG hp hB hA
theorem box_first (c1 : t.rids.length < L.n) (inp msg : Bytes) :
    let pl := (U.par P.hd).places; let n := pl.length; let c := P.cts.length
    let r := if P.rid.isSome then Spec.still P else if inp.length ≠ 128 * n + 1568 * c then refuse P else
      Ora.first (opsOf Ω E) U P (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1568 * (P.cts.map (·.1)).idxOf j) 1568)
        (tab n fun k => yAt inp (64 * n + 1568 * c + 64 * k))
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .first inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .first inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  unfold cmds
  dsimp only
  rw [show (face P).keyed.length = P.cts.length from List.length_map _]
  by_cases u : (face P).up = true
  · rw [if_pos u, if_pos (show P.rid.isSome = true from u)]; exact play_none hG hp hB hA
  rw [if_neg u, if_neg (show ¬ P.rid.isSome = true from u)]
  have r : P.rid = none := Option.not_isSome_iff_eq_none.1 u
  have r' : (lift P H).rid = none := r
  by_cases z : inp.length ≠ 128 * (U.par P.hd).places.length + 1568 * P.cts.length
  · rw [if_pos (by exact z), if_pos (by exact z)]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    simp only [rstep, p]
    exact does_refuse hB a none
  · rw [if_neg (by exact z), if_neg (by exact z)]
    have z' := Classical.not_not.1 z
    refine play_cmd hp hB hG hA fun s n p a => ?_
    simp only [rstep, p, d', r', Bool.false_eq_true, Option.isSome_none, or_self, if_false]
    exact does_first hI hB r a (n.same.2.2.2.1 ▸ c1) _ _ _ (map_idxOf (ok_nodup hI.ok) fun k => yAt inp (64 * k)) (by omega)
attribute [local irreducible] mates phasePlan Plan.read valsRead opening Spec.check Spec.online inPhase in
theorem box_phase (inp msg : Bytes) : let r := match P.rid, P.cs, P.hd.kh, phaseAt P (inp.headD 255) with
      | some rid, some cs, some k, some x => steps (opsOf Ω E) U P rid cs k x.1 x.2 (inp.getD 1 255) (inp.drop 2)
      | _, _, _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .phase inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .phase inp msg r t' b' := by
  have n0 := play_none (L := L) (E := E) (e := .phase) (inp := inp) (msg := msg) hG hp hB hA
  unfold cmds
  dsimp only
  rw [phaseAt_face]
  cases f : phaseAt P (inp.headD 255) with
  | none => cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> exact n0
  | some x =>
    obtain ⟨rid, cs, k, r, c, kh, g, ip⟩ := in_phase (h := h) hI d f
    have hr : P.rid.isSome := by rw [r]; rfl
    simp only [r, c, kh, Option.map_some]
    rw [cmds_face]
    generalize inp.getD 1 255 = n
    generalize inp.drop 2 = z
    unfold stepCmds steps
    dsimp only
    by_cases c0 : n = 0
    · rw [if_pos c0, if_pos c0]
      by_cases c1 : z.length = 64 * (mates U P.hd P.i).length
      · rw [if_pos c1, if_pos c1]
        refine play_cmd hp hB hG hA fun s _ p a => ?_
        simp only [rstep, ip s H _ p]
        exact does_opening p hB hr _ _
      · rw [if_neg c1, if_neg c1]; exact n0
    rw [if_neg c0, if_neg c0]
    by_cases c3 : n = 3
    · rw [if_pos c3, if_pos c3]
      cases hy : valsRead (11 * (mates U P.hd P.i).length) z.tail with
      | none => exact n0
      | some ys =>
        refine play_cmd hp hB hG hA fun s _ p a => ?_
        simp only [rstep, ip s H _ p]
        exact does_check p hB hr _ _ _ (length_read hy)
    rw [if_neg c3, if_neg c3]
    by_cases c4 : n ≠ x.1.r ∨ n = 2 ∧ 4 ^ (nonces x.1.I).length ≤ z.headD 255
    · rw [if_pos c4, if_pos c4]; exact n0
    rw [if_neg c4, if_neg c4]
    cases (phasePlan U P x.1).read (z.drop (n - 1)) with
    | none => exact n0
    | some y =>
      refine play_cmd hp hB hG hA fun s _ p a => ?_
      simp only [rstep, ip s H _ p]
      exact does_online hI p hB hr g _ _ _ _ _
attribute [local irreducible] valsRead inPhase rfree in
theorem box_free (inp msg : Bytes) : let r := match phaseAt P (inp.headD 255), valsRead 10 (inp.drop 3) with
      | some y, some x => if inp.getD 2 0 ≤ 1 then Spec.free (opsOf Ω E) P y.2 y.1 (inp.getD 1 0) (inp.getD 2 0 = 1) x else Spec.still P
      | _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .free inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .free inp msg r t' b' := by
  have n0 := play_none (L := L) (E := E) (e := .free) (inp := inp) (msg := msg) hG hp hB hA
  unfold cmds
  dsimp only
  rw [phaseAt_face]
  cases f : phaseAt P (inp.headD 255) with
  | none => exact n0
  | some y =>
    cases valsRead 10 (inp.drop 3) with
    | none => exact n0
    | some x =>
      obtain ⟨rid, cs, k, -, -, -, -, ip⟩ := in_phase (h := h) hI d f
      simp only [Option.map_some]
      by_cases c : inp.getD 2 0 ≤ 1 ∧ (2 * (nonces y.1.I).length ≤ inp.getD 1 0 ∨ y.1.r = 3)
      · rw [if_pos (by exact c), if_pos c.1]
        refine play_cmd hp hB hG hA fun s _ p a => ?_
        simp only [rstep, ip s H _ p]
        exact does_free p hB _ _ _ _ _
      · rw [if_neg (by exact c)]
        split
        · next z =>
          rw [show Spec.free (opsOf Ω E) P _ y.1 _ _ x = Spec.still P from
            (if_neg fun v => c ⟨z, .inl v⟩).trans (if_pos fun v => c ⟨z, .inr v⟩)]
          exact n0
        · exact n0
end
end Threshold.Moulin.Ora
