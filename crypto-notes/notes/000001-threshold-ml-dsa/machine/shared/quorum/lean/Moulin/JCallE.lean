import Moulin.JCallD
import Moulin.JFaceD
/-! Online phases, the disclosure and handed tags. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP} {H : Hs} {s : RWorld K} {h : Nat} {e : Entry} {inp msg : Bytes}
  {rid : Y}

theorem noCoin_all : ∀ l, NoCoin (askAll l)
  | [] => trivial
  | _ :: l => fun _ => (noCoin_all l).bind fun _ => trivial
theorem noCoin_mu (k : Key) (M : Bytes) : NoCoin (muProg k M) := fun _ _ => trivial
theorem box_set (hB : Box U b (lift P H) P) (l : List RPhase) (u : List Nat := P.unused) :
    Box U b (lift { P with phases := l, unused := u } H) { P with phases := l, unused := u } :=
  hB.alike ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
theorem at_mates (ky : Keyed U b P H) {j : Place} (hj : j ∈ mates U P.hd P.i) : At b (H.pk j) (P.pk j) :=
  ky j (S_sub' _ (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)
theorem at_bound (ky : Keyed U b P H) {ms : Bytes} {j : Place} (hj : j ∈ RO.bound U P.hd P.i ms) : At b (H.pk j) (P.pk j) :=
  at_mates ky (List.mem_filter.1 hj).1
theorem v_out {G : List Place} (hk : ∀ j ∈ G, At b (H.pk j) (P.pk j)) (y : Y) :
    Val L Ω (vtags (lift P H) y true G) b (G.map fun j => (j, derive (opsOf Ω E) (P.pk j) (.vtag P.i j y none))) :=
  Yields.eachv G fun j hj _ g => (v_eval (E := E) ((hk j hj).ext g.ext) (.vtag P.i j y none)).mapv
theorem v_in {G : List Place} (hk : ∀ j ∈ G, At b (H.pk j) (P.pk j)) (y : Y) :
    Val L Ω (vtags (lift P H) y false G) b (G.map fun j => (j, derive (opsOf Ω E) (P.pk j) (.vtag j P.i y none))) :=
  Yields.eachv G fun j hj _ g => (v_eval (E := E) ((hk j hj).ext g.ext) (.vtag j P.i y none)).mapv
theorem y_sumKey {G : List Place} (hk : ∀ j ∈ G, At b (H.pk j) (P.pk j)) (y : Y) (w : Wt) :
    Yields L Ω (getH (.vkey y P.i w (G.map fun j => (j, H.pk j)))) b fun sk b' => At b' sk (sumKey (opsOf Ω E) P y w G) := by
  refine (y_vkey (E := E) y P.i w _).mono fun sk b2 _ a => ?_
  have e : (G.map fun j => (j, H.pk j)).map (fun x => derive (opsOf Ω E) (b.1.val x.2) (.vtag x.1 P.i y w)) =
      G.map fun j => derive (opsOf Ω E) (P.pk j) (.vtag j P.i y w) := by
    rw [List.map_map]; exact List.map_congr_left fun j hj => by simp only [Function.comp, (hk j hj).val]
  unfold sumKey; rw [← e]; exact a
theorem noCoin_map {α : Type} (l : List Bytes) (f : List Y → α) : NoCoin ((askAll l).map f) := (noCoin_all l).bind fun _ => trivial
theorem noCoin_shut (o key : Sec) (I : List Nat) : ∀ x, NoCoin (shut o key I x)
  | .encResp .. => by rw [shut, encRespProg]; exact noCoin_map ..
  | .part .. => by rw [shut, partProg]; exact noCoin_map ..
theorem filter_zip {α : Type} (l : List α) (g : α → Bool) : ((l.zip (l.map g)).filter (·.2)).map (·.1) = l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases c : g a <;> simp [List.filter_cons, c, ← ih]
attribute [local irreducible] mates RO.bound Wide maskOf in
theorem does_opening (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (φ : RPhase) (tags : Place → Bytes) :
    Does L Ω (runseal U s (lift P H) φ tags) b (Mv (opsOf Ω E) U s h P e inp msg) (opening (opsOf Ω E) U P φ tags) := by
  have ky := hB.keyed hr
  unfold runseal opening
  refine does_ite Iff.rfl (fun _ => does_still hp hB trivial) fun _ => does_bind (Yields.eachv
    (g := fun j => decide (tags j = derive (opsOf Ω E) (P.pk j) (.vtag j P.i φ.th1 none))) (mates U P.hd P.i) fun j hj _ g =>
      v_check (E := E) ((at_mates ky hj).ext g.ext) _ _ _) fun b1 g1 => ?_
  dsimp only
  rw [show (lift P H).hd = P.hd from rfl, show (lift P H).i = P.i from rfl, filter_zip]
  generalize (mates U P.hd P.i).filter _ = X
  by_cases w : Wide U P.hd P.i φ.ms X
  · rw [if_neg (not_not.2 w), if_pos w]
    refine (v_in (E := E) (fun j hj => at_bound (ky.grow g1) hj) φ.th1).map ?_
    rintro _ b2 g2 rfl
    exact ⟨by rw [List.map_map]; rfl, mv_same hp (hB.grow (g1.trans g2).ext) rfl⟩
  · rw [if_pos w, if_neg w]
    exact does_ret (mv_same hp (hB.grow g1.ext) rfl)
attribute [local irreducible] form picksOf evalH shut shuts Counted Par.opens Par.partySlot Par.kits valV withKits RO.tagsFor Spec.tagsFor
  RO.checks Spec.checks RO.sent in
theorem does_online (hI : SInv U P) (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid.isSome) {t : Nat}
    {φ : RPhase} (ht : P.phases[t]? = some φ) (cs : List Common) (k : Key) (x : RReply) (sum : Bytes) (lk : Nat) :
    Does L Ω (ronline U E s h (lift P H) cs k t φ x sum lk) b (Mv (opsOf Ω E) U s h P e inp msg)
      (Spec.online (opsOf Ω E) U P cs k t φ x sum lk) := by
  have ky := hB.keyed hr
  unfold ronline Spec.online
  dsimp only
  have lt : t < H.psk.length := by
    rw [← List.length_map b.1.val, show H.psk.map b.1.val = P.psk from hB.psk.1, hI.sums]; exact (List.getElem?_eq_some_iff.1 ht).1
  have a : At b (H.psk.getD t 0) (P.psk.getD t []) := by
    rw [← show H.psk.map b.1.val = P.psk from hB.psk.1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
    exact At.of_lt (hB.psk.2 _ (List.getElem_mem lt))
  refine does_ite Iff.rfl (fun _ => does_bind (v_sum a sum) fun b1 g1 => ?_) fun _ => does_ite Iff.rfl (fun _ =>
    does_bind (v_checks (E := E) ky φ.th (.gv φ.picks) (S_sub' _) _ _) fun b1 g1 =>
      does_ite Iff.rfl (fun _ => does_still hp (hB.grow g1.ext) trivial) fun _ => ?_) fun _ => does_still hp hB trivial
  · by_cases z : sum = P.psk.getD t []
    case neg =>
      rw [if_pos (fun c => z (of_decide_eq_true c)), if_pos fun c => z c.1]
      exact does_still hp (hB.grow g1.ext) trivial
    rw [if_neg (not_not.2 (decide_eq_true z))]
    refine does_bind (v_checks (E := E) (ky.grow g1) φ.th .wListed (S_sub' _) _ _) fun b2 g2 =>
      does_ite (not_congr ⟨fun c => ⟨z, c⟩, fun c => c.2⟩) (fun _ => does_still hp (hB.grow (g1.trans g2).ext) trivial) fun _ =>
      does_bind (v_liftB (E := E) (T := picksOf E (E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV (U.par P.hd).S x.x.com.ents (10, 0)).p φ.I)
        (by unfold picksOf; exact (noCoin_pickSeed ..).bind fun _ => trivial)) fun b3 g3 => ?_
    have g := (g1.trans g2).trans g3
    rw [show (opsOf Ω E).E = E from rfl]
    generalize evalH (opsOf Ω E).H (picksOf E (E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV (U.par P.hd).S x.x.com.ents (10, 0)).p φ.I) = o
    cases o with
    | none => exact does_ret (mv_same hp (hB.grow g.ext) rfl)
    | some l =>
      refine does_bind (v_hashP (E := E) _) fun b4 g4 => (v_tagsFor (E := E) (ky.grow (g.trans g4)) _ _ _).map ?_
      rintro _ b5 g5 rfl
      exact ⟨rfl, mv_put rfl rfl (box_set (hB.grow ((g.trans g4).trans g5).ext) _) trivial rfl⟩
  · refine (Yields.eachv (g := fun y => RO.sent lk y (evalH (opsOf Ω E).H (shut P.out P.share.sec φ.I y))) _ fun y _ _ _ =>
      (v_liftB (E := E) (noCoin_shut _ _ _ y)).mapv).map ?_
    rintro _ b2 g2 rfl
    exact ⟨rfl, mv_put rfl rfl (box_set (hB.grow (g1.trans g2).ext) _) trivial rfl⟩
attribute [local irreducible] mates TermOk ticketCall slot11 in
theorem does_check (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (rid : Y) (φ : RPhase) (j : Nat)
    {ys : List FP} (hy : ys.length = 11 * (mates U P.hd P.i).length) :
    Does L Ω (rcheck U s (lift P H) rid φ j ys) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.check (opsOf Ω E) U P rid φ j ys) := by
  have ky := hB.keyed hr
  unfold rcheck Spec.check
  refine does_ite (not_congr ⟨fun c => ⟨c.1, c.2.1⟩, fun c => ⟨c.1, c.2, hy⟩⟩) (fun _ => does_still hp hB trivial) fun _ => ?_
  refine (Yields.eachv (g := fun x : Place × Nat => if TermOk P.out (phNo φ.I) j x.1 (slot11 ys x.2) then List.replicate 32 0 else
    ((opsOf Ω E).ro (.key (P.pk x.1) (ticketCall rid P.i x.1 (phNo φ.I) j (slot11 ys x.2)))).take 32) (mates U P.hd P.i).zipIdx
    fun x hx b1 g1 => ?_).map ?_
  · by_cases c : TermOk P.out (phNo φ.I) j x.1 (slot11 ys x.2)
    · rw [if_pos (show TermOk (lift P H).out (phNo φ.I) j x.1 (slot11 ys x.2) from c)]
      exact .ret (if_pos c).symm
    · rw [if_neg (show ¬ TermOk (lift P H).out (phNo φ.I) j x.1 (slot11 ys x.2) from c)]
      exact (v_eval (E := E) ((at_mates ky (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))).ext g1.ext) _).map
        fun _ _ _ z => by rw [z]; exact (if_neg c).symm
  · rintro _ b2 g2 rfl
    exact ⟨by rw [List.flatMap_def], mv_same hp (hB.grow g2.ext) rfl⟩
attribute [local irreducible] shut evalH keyOf returns in
theorem does_free (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (t : Nat) (φ : RPhase) (g : Nat) (bit : Bool) (x : List FP) :
    Does L Ω (rfree s h (lift P H) t φ g bit x) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.free (opsOf Ω E) P t φ g bit x) := by
  unfold rfree Spec.free
  refine does_ite Iff.rfl (fun _ => does_quiet (P := P) (box_set hB _) trivial rfl) fun _ => does_ite Iff.rfl (fun _ => does_still hp hB trivial)
    fun _ => does_ite Iff.rfl (fun _ => ?_) fun _ => does_refuse hB trivial none
  refine (Yields.eachv (g := fun y => evalH (opsOf Ω E).H (shut P.out P.share.sec φ.I y)) _ fun y _ _ _ =>
    v_liftB (E := E) (noCoin_shut _ _ _ y)).map ?_
  rintro _ b2 g2 rfl
  exact ⟨by cases bit <;> rfl, mv_put rfl rfl (box_set (hB.grow g2.ext) _ _) trivial rfl⟩
attribute [local irreducible] form mates RO.bound Masks RO.tagsFor Spec.tagsFor sumKey plain evalH inMask codesOf in
theorem does_begin (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid = some rid) (he : e = .begin ∨ e = .assist)
    {own : Bool} (hm : msg.head? ≠ some 255) (ho : own = true ↔ P.i ∈ inMask (inp.take 32) 16) (cs : List Common) (k : Key) :
    Does L Ω (rbegin U E s h (lift P H) rid cs k (inp.take 32) (codesOf (inp.drop 32)) msg) b (Mv (opsOf Ω E) U s h P e inp msg)
      (Spec.begin (opsOf Ω E) U P cs k own (inp.take 32) (codesOf (inp.drop 32)) msg) := by
  have ky := hB.keyed (by rw [hr]; rfl)
  unfold rbegin Spec.begin
  refine does_ite (not_congr ⟨fun c => ⟨hm, ho, c⟩, fun c => c.2.2⟩) (fun _ => does_still hp hB trivial) fun _ =>
    does_bind (v_liftB (E := E) (noCoin_mu k msg)) fun b1 g1 => does_bind (v_hashP (E := E) _) fun b2 g2 =>
    does_bind (v_hashP (E := E) _) fun b3 g3 => ?_
  have g := (g1.trans g2).trans g3
  refine does_bind (v_tagsFor (E := E) (ky.grow g) _ _ _) fun b4 g4 =>
    does_bind (v_out (E := E) (fun j hj => at_mates (ky.grow (g.trans g4)) hj) _) fun b5 g5 => ?_
  have g' := (g.trans g4).trans g5
  refine (y_sumKey (E := E) (fun j hj => at_bound (ky.grow g') hj) _ none).bind fun sk b6 g6 a => (v_seal (E := E) a _ P.i none _ []).map ?_
  rintro _ b7 g7 rfl
  have B := hB.grow ((g'.trans g6).trans g7).ext
  have key : ∀ un ph y, At b7 sk y → Box U b7 (lift { P with unused := un, phases := ph, psk := P.psk ++ [y] } { H with psk := H.psk ++ [sk] })
      { P with unused := un, phases := ph, psk := P.psk ++ [y] } := fun un ph y z =>
    B.keep' (Q := { P with unused := un, phases := ph, psk := P.psk ++ [y] }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H.sk B.sk
      (H.psk ++ [sk]) ⟨by rw [List.map_append, show H.psk.map b7.1.val = P.psk from B.psk.1, List.map_singleton, z.val],
        fun x m => (List.mem_append.1 m).elim (B.psk.2 x) fun m => List.mem_singleton.1 m ▸ z.lt⟩
  refine ⟨rfl, ⟨_, rfl, key _ _ _ (a.ext g7.ext)⟩, ⟨rfl, List.Subset.refl _, trivial⟩, rfl, fun v _ => ?_,
    ⟨Nat.le_succ _, Nat.le_add_right .., Nat.le_add_right ..⟩, fun _ c => by rw [hr] at c; cases c⟩
  have nc : ¬ e = .close := by rcases he with rfl | rfl <;> nofun
  simp only [logOf, hr, if_neg nc, if_pos he, Option.getD_some, List.cons_append, List.mem_cons, List.mem_append, or_assoc]
  rfl
theorem does_close (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid = some rid) (hA : Approved s P) :
    Does L Ω (rfin U s h (lift P H) rid) b (Mv (opsOf Ω E) U s h P .close inp msg) (Spec.close (opsOf Ω E) U P rid) := by
  have k : ∀ j ∈ (U.par P.hd).places.filter (· ≠ P.i), At b (H.pk j) (P.pk j) := fun j hj =>
    hB.keyed (by rw [hr]; rfl) j (List.mem_filter.1 hj).1 (of_decide_eq_true (List.mem_filter.1 hj).2)
  refine does_ite Iff.rfl (fun _ => does_still hp hB hA) fun _ => does_bind (v_tagHashes (E := E) k rid true) fun b1 g1 => ?_
  have B := hB.grow g1.ext
  refine (y_wrap (E := E) (keys := P.seeds ++ P.rk.map (·.2)) (fun j hj => (k j hj).ext g1.ext) rid true _ (fun x hx => ?_) ?_ _).map
    fun r b2 g2 a => ⟨a.2, ⟨_, rfl, (B.grow g2.ext).alike (Q := { P with dead := true })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl⟩, ⟨rfl, List.Subset.refl _, hA⟩, rfl, fun v _ => ?_,
      ⟨Nat.le_succ _, Nat.le_add_right .., Nat.le_add_right ..⟩, fun _ c => by rw [hr] at c; cases c⟩
  · rcases List.mem_append.1 hx with a | a
    · exact B.seeds.2 x a
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
      exact B.rk.2 y hy
  · rw [List.map_append, ← B.seeds.1, ← B.rk.1, List.map_map, List.map_map]; rfl
  · simp only [logOf, hr, sealed, if_true, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false]
    rfl
theorem find_false {α : Type} (l : List α) (g : α → Bool) :
    ((l.zip (l.map g)).find? fun x => !x.2).map (·.1) = l.find? fun j => !g j := by
  induction l with
  | nil => rfl
  | cons a l ih => cases c : g a <;> simp [List.find?_cons, c, ← ih]
theorem does_handed (hI : SInv U P) (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hA : Approved s P)
    (tags : Place → Bytes) :
    Does L Ω (rhanded U s h (lift P H) tags) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.handed (opsOf Ω E) U P tags) := by
  refine does_ite Iff.rfl (fun _ => does_still hp hB hA) fun c => ?_
  have r : P.rid.isSome := by
    cases d : P.rid with
    | some _ => rfl
    | none => have := (hI.fresh d).2.2; have := (Classical.not_not.1 c).2.1; omega
  refine does_bind (Yields.eachv (g := fun j => decide (tags j = derive (opsOf Ω E) (P.pk j) (.vtag j P.i P.th false))) _ fun j hj _ g =>
    v_check (E := E) ((hB.keyed r j (peers_sub hj).1 (peers_sub hj).2).ext g.ext) _ _ _) fun b1 g1 => ?_
  have z := (find_false (peers U P.hd P.i P.round) fun j => tags j = derive (opsOf Ω E) (P.pk j) (.vtag j P.i P.th false)).trans
    (congrArg (List.find? · (peers U P.hd P.i P.round))
      (funext fun j => (decide_not (p := tags j = derive (opsOf Ω E) (P.pk j) (.vtag j P.i P.th false))).symm))
  exact Eq.mpr (congrArg (fun j => Does L Ω (rrefuse s h (lift P H) j) b1 (Mv (opsOf Ω E) U s h P e inp msg) (refuse P ((peers U P.hd P.i P.round).find?
    fun j => tags j ≠ derive (opsOf Ω E) (P.pk j) (.vtag j P.i P.th false)))) z) (does_refuse (hB.grow g1.ext) hA _)
end Threshold.Moulin
