import Moulin.JCallE
import Moulin.JCallG
/-! The commands of each call. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {U : Setup} {E : Env} {Ω : Pt → Big} {t s : RWorld K} {b : BK} {h : Nat} {P : SP} {H : Hs} {e : Entry} {inp msg : Bytes}

theorem Near.refl (t : RWorld K) : Near t t := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, fun _ _ => Iff.rfl⟩
theorem play_near {c : RCmd K} {r : Res} (n : Near t s) (hG : Good Ω b)
    (hd : Does L Ω (rstep U L.cap E L.n false (s.wake c) c) b (Mv (opsOf Ω E) U (s.wake c) h P e inp msg) r) :
    ∃ t' b', Gives Ω (playR codec L U E (give [c]) s b) ((r.1, t'), b') ∧ Moves U E Ω t b h P e inp msg r t' b' := by
  obtain ⟨⟨a, t'⟩, b', h1, h2, h3, h4, h5⟩ := Yields.run hd hG
  dsimp only at h4 h5
  subst h4
  refine ⟨t', b', ?_, h5.moves (n.trans (near_wake s c)) h2 h3⟩
  show Gives Ω (((rctrl U L.cap E L.n false s c).bind fun r => .ret (r.1, r.2)).via _ b) _
  rw [bind_ret]; exact h1
def approved (t : RWorld K) (p : Party) (a : RAp) : RWorld K := { t with appr := (p, a) :: t.appr, log := .approved p a :: t.log }
theorem near_approve (t : RWorld K) (p : Party) (a : RAp) : Near t (approved t p a) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.subset_cons_self .., fun v hv => List.mem_cons.trans (or_iff_right (hv p a))⟩
theorem play_approve {p : Party} {nm : Y} {W : Option (List (Fin 128))} {c : RCmd K} (hm : ¬ msg.head? = some 255) :
    playR codec L U E (give [.approve p ⟨nm, msg, W⟩, c]) t b = playR codec L U E (give [c]) (approved t p ⟨nm, msg, W⟩) b := by
  show ((rstep U L.cap E L.n false t (.approve p ⟨nm, msg, W⟩)).bind _).via _ b = _
  rw [show rstep U L.cap E L.n false t (.approve p ⟨nm, msg, W⟩) = .ret (.quiet, approved t p ⟨nm, msg, W⟩) from
    if_neg fun c => c.elim hm fun d => nomatch d.1]
  rfl
/-- An input to process h. -/
def Aimed (h : Nat) : RCmd K → Prop
  | .first n .. | .reply n .. | .handed n _ | .fin n | .request n .. | .phase n .. | .free n .. => n = h
  | _ => False
theorem stuck_cmd (hI : SInv U P) (hS : Stuck P) (hp : s.procs[h]? = some (lift P H)) {c : RCmd K} (a : Aimed h c) :
    rstep U L.cap E L.n false s c = RO.still s := by
  cases d : P.dead with
  | true =>
    have d' : (lift P H).dead = true := d
    cases c <;> cases a <;> simp only [rstep, hp, d', true_or, if_true, Option.bind_some]
    generalize (lift P H).phases[(_ : Nat)]? = z
    cases z <;> simp only [Option.map, d', true_or, if_true]
  | false =>
    obtain ⟨c0, td⟩ := hS.resolve_left (by rw [d]; nofun)
    have d' : (lift P H).dead = false := d
    have c' : (lift P H).cs = none := c0
    cases r : P.rid with
    | none => rw [(hI.fresh r).1] at td; cases td
    | some rid =>
      have r' : (lift P H).rid = some rid := r
      cases c <;> cases a <;> simp only [rstep, hp, d', c', r', Option.isSome_some, or_true, if_true, Bool.false_eq_true, if_false]
      · exact if_pos (.inl td)
      · exact if_pos fun x => x.2.2.1 td
      · exact if_pos fun x => x.2.1 td
      · rw [Option.bind_some, show (lift P H).phases = [] from (hI.idle fun ⟨_, a, _⟩ => by rw [c0] at a; cases a).2]; rfl
theorem stepPlan_face (hS : ¬ Stuck P) : stepPlan U (face P).sp = stepPlan U P := by
  unfold stepPlan Face.sp face
  cases r : P.rid with
  | none => rfl
  | some rid =>
    cases c : P.cs with
    | none =>
      have td : ¬ P.t.dead P.i = true := fun x => hS (.inr ⟨c, x⟩)
      simp only [Option.isSome_some, if_true, Option.map_none, List.length_replicate, td, RunSt.init, Bool.false_eq_true]
    | some cs => simp only [Option.isSome_some, if_true, Option.map_some, List.length_replicate]; rfl
section
variable (d : P.dead = false) (hp : t.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hG : Good Ω b) (hA : Approved t P)
include hp hB hG hA
/-- One command, from the world in which it wakes the process. -/
theorem play_cmd {c : RCmd K} {r : Res} (hd : ∀ s, Near t s → s.procs[h]? = some (lift P H) → Approved s P →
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
theorem box_begin (inp msg : Bytes) : let r := match P.rid, P.cs, P.hd.kh, P.name with
      | some _, some cs, some k, some _ => if inp.length % 2 = 0 then Spec.begin (opsOf Ω E) U P cs k (codesOf inp) msg else Spec.still P
      | _, _, _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .begin inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .begin inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  have n0 := play_none (L := L) (E := E) (e := .begin) (inp := inp) (msg := msg) hG hp hB hA
  unfold cmds
  dsimp only [face]
  cases n : P.name with
  | none => cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> exact n0
  | some nm =>
    dsimp only
    by_cases y : inp.length % 2 = 0
    case neg => rw [if_pos (.inr y)]; cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> simp only [if_neg y] <;> exact n0
    simp only [if_pos y]
    by_cases z : msg.head? = some 255
    · rw [if_pos (.inl z)]
      have : ∀ cs k, Spec.begin (opsOf Ω E) U P cs k (codesOf inp) msg = Spec.still P := fun _ _ => if_pos fun x => x.1 z
      cases P.rid <;> cases P.cs <;> cases P.hd.kh <;> simp only [this] <;> exact n0
    rw [if_neg fun c => c.elim z fun c => c y, play_approve z]
    have m := (near_approve t P.p ⟨nm, msg, some P.hd.W⟩).trans (near_wake _ (.request h (codesOf inp) msg))
    have p : ((approved t P.p ⟨nm, msg, some P.hd.W⟩).wake (.request h (codesOf inp) msg)).procs[h]? = some (lift P H) := hp
    have n' : (lift P H).name = _ := n
    refine play_near (near_approve ..) hG ?_
    cases r : P.rid <;> cases c : P.cs <;> cases k : P.hd.kh <;> have r' : (lift P H).rid = _ := r <;> have c' : (lift P H).cs = _ := c <;>
      have k' : (lift P H).hd.kh = _ := k <;> simp only [rstep, p, d', r', c', k', n'] <;>
      first | exact does_still p hB (hA.near m) | exact does_begin p hB r (hA.near m) n List.mem_cons_self z _ _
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
    let r := if inp.length = 48 * (peers U P.hd P.i P.round).length then
      Spec.handed (opsOf Ω E) U P fun j => cut inp (48 * (peers U P.hd P.i P.round).idxOf j) 48 else Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .handed inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .handed inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  unfold cmds
  dsimp only [face]
  by_cases z : inp.length = 48 * (peers U P.hd P.i P.round).length
  · rw [if_pos z, if_pos z]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    simp only [rstep, p, d', Bool.false_eq_true, if_false]
    exact does_handed hI p hB a _
  · rw [if_neg z, if_neg z]; exact play_none hG hp hB hA
theorem box_first (c1 : t.rids.length < L.n) (inp msg : Bytes) :
    let pl := (U.par P.hd).places; let n := pl.length; let c := P.cts.length
    let r := if P.rid.isSome then Spec.still P else if inp.length ≠ 128 * n + 1088 * c then refuse P else
      Spec.first (opsOf Ω E) U P (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1088 * (P.cts.map (·.1)).idxOf j) 1088)
        (tab n fun k => yAt inp (64 * n + 1088 * c + 64 * k))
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
  by_cases z : inp.length ≠ 128 * (U.par P.hd).places.length + 1088 * P.cts.length
  · rw [if_pos (by exact z), if_pos (by exact z)]
    refine play_cmd hp hB hG hA fun s _ p a => ?_
    simp only [rstep, p]
    exact does_refuse hB a none
  · rw [if_neg (by exact z), if_neg (by exact z)]
    have z' := Classical.not_not.1 z
    refine play_cmd hp hB hG hA fun s n p a => ?_
    simp only [rstep, p, d', r', Bool.false_eq_true, Option.isSome_none, or_self, if_false]
    exact does_first hI hB r a (n.same.2.2.2.1 ▸ c1) _ _ _ (map_idxOf (ok_nodup hI.ok) fun k => yAt inp (64 * k)) (by omega)
theorem box_phase (inp msg : Bytes) : let r := match P.cs, P.hd.kh, P.name, P.phases[inp.headD 255]? with
      | some cs, some k, some _, some φ => if φ.over ∨ 3 ≤ φ.r then Spec.still P else match (phasePlan U P φ).read inp.tail with
        | some y => Spec.online (opsOf Ω E) U P cs k (inp.headD 255) φ y.1 y.2.1
        | none => Spec.still P
      | _, _, _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .phase inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .phase inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  have n0 := play_none (L := L) (E := E) (e := .phase) (inp := inp) (msg := msg) hG hp hB hA
  unfold cmds
  dsimp only
  rw [show (face P).sp.phases[inp.headD 255]? = _ from List.getElem?_map.trans (congrArg _ List.getElem?_map)]
  cases f : P.phases[inp.headD 255]? with
  | none => cases P.cs <;> cases P.hd.kh <;> cases P.name <;> exact n0
  | some φ =>
    have pl : ∀ ψ : RPhase, ψ.I = φ.I → ψ.r = φ.r → ψ.picks.length = φ.picks.length → phasePlan U (face P).sp ψ = phasePlan U P φ :=
      fun ψ e1 e2 e3 => by unfold phasePlan; rw [e2, e3]; rfl
    simp only [Option.map_some]
    rw [pl _ (by rfl) (by rfl) (by exact List.length_replicate)]
    by_cases o : φ.over = true ∨ 3 ≤ φ.r
    · cases P.cs <;> cases P.hd.kh <;> cases P.name <;> (try simp only [o, if_true]) <;> exact n0
    · have o1 : φ.over = false := Bool.eq_false_iff.2 fun c => o (.inl c)
      cases hy : (phasePlan U P φ).read inp.tail with
      | none => cases P.cs <;> cases P.hd.kh <;> cases P.name <;> (try simp only [o, hy, if_false]) <;> exact n0
      | some y =>
        have m := List.mem_of_getElem? f
        have r : P.rid.isSome := by
          cases r : P.rid with
          | some _ => rfl
          | none => rw [(hI.idle fun ⟨_, x, _⟩ => by rw [(hI.fresh r).2.1] at x; cases x).2] at m; cases m
        have f' : (lift P H).phases[inp.headD 255]? = _ := f
        rw [if_neg o]
        refine play_cmd hp hB hG hA fun s _ p a => ?_
        cases c : P.cs <;> cases k : P.hd.kh <;> cases n : P.name <;> have c' : (lift P H).cs = _ := c <;>
          have k' : (lift P H).hd.kh = _ := k <;> have n' : (lift P H).name = _ := n <;>
          simp only [rstep, p, d', c', k', n', f', o, hy, if_false] <;> (try rw [if_neg (by rw [o1]; nofun)]) <;>
          first | exact does_still p hB a | exact does_online hI hB r a n f (fun c => o (.inr c)) _ _ _ _
theorem box_free (inp msg : Bytes) : let r := match P.phases[inp.headD 255]?, keyRead (inp.drop 2) with
      | some φ, some x => if φ.over then Spec.still P else Spec.free P (inp.headD 255) φ (inp.getD 1 0) x
      | _, _ => Spec.still P
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .free inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .free inp msg r t' b' := by
  have d' : (lift P H).dead = false := d
  have n0 := play_none (L := L) (E := E) (e := .free) (inp := inp) (msg := msg) hG hp hB hA
  unfold cmds
  dsimp only
  rw [show (face P).sp.phases[inp.headD 255]? = _ from List.getElem?_map.trans (congrArg _ List.getElem?_map)]
  cases f : P.phases[inp.headD 255]? with
  | none => exact n0
  | some φ =>
    cases keyRead (inp.drop 2) with
    | none => exact n0
    | some x =>
      simp only [Option.map_some]
      by_cases c : ¬ φ.over = true ∧ (2 * (nonces φ.I).length ≤ inp.getD 1 0 ∨ φ.r = 3)
      · have f' : (lift P H).phases[inp.headD 255]? = _ := f
        rw [if_pos c, if_neg c.1]
        refine play_cmd hp hB hG hA fun s _ p a => ?_
        simp only [rstep, p, Option.bind_some, f', Option.map_some]
        rw [if_neg fun z => z.elim (by rw [d']; nofun) fun z => z.elim c.1 fun z => by
          have m := List.mem_of_getElem? f
          rw [(hI.idle fun ⟨_, x, _⟩ => by rw [show P.cs = none from z] at x; cases x).2] at m; cases m]
        exact does_free p hB a (List.mem_of_getElem? f) _ _
      · rw [if_neg c]
        split
        · exact n0
        · next z =>
          rw [show Spec.free P _ φ _ x = Spec.still P from
            (if_neg fun y => c ⟨z, .inl y⟩).trans (if_pos fun y => c ⟨z, .inr y⟩)]
          exact n0
end
end Threshold.Moulin
