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
theorem appr_set (hA : Approved s P) {t : Nat} {φ ψ : RPhase} (hφ : φ ∈ P.phases) (hM : ψ.M = φ.M) :
    Approved s { P with phases := P.phases.set t ψ } := fun x hx nm hn => by
  rcases List.mem_or_eq_of_mem_set hx with a | rfl
  · exact hA x a nm hn
  · rw [hM]; exact hA φ hφ nm hn
theorem does_phase_go (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (hA : Approved s P) {t : Nat} {φ : RPhase} (hφ : φ ∈ P.phases)
    (c : Common) (v : Vec) (l : List (Sig.NP Int)) (tn : Tn) (y : Place → Vec) :
    Does L Ω ((hashP (.view φ.th c)).bind fun th => (RO.tagsFor U (lift P H) th tn y).map fun tg =>
        ((.msg { ent := v } tg [], s.put h (lift { P with phases := P.phases.set t { φ with th := th, r := φ.r + 1, sent := v, picks := l } } H)) :
          RAns K × RWorld K)) b (Mv (opsOf Ω E) U s h P .phase inp msg)
      (.msg { ent := v } (Spec.tagsFor (opsOf Ω E) U P (pubH (opsOf Ω E) (.view φ.th c)) tn y) [],
        { P with phases := P.phases.set t { φ with th := pubH (opsOf Ω E) (.view φ.th c), r := φ.r + 1, sent := v, picks := l } }, none) := by
  refine does_bind (v_hashP (E := E) _) fun b1 g1 => (v_tagsFor (E := E) ((hB.keyed hr).grow g1) _ tn y).map ?_
  rintro _ b2 g2 rfl
  exact ⟨rfl, mv_put rfl rfl (box_set (hB.grow (g1.trans g2).ext) _) (appr_set hA hφ rfl) rfl⟩
theorem noCoin_encResp (x : List FP) (z : List Fq) : NoCoin (encRespProg x z) := by
  unfold encRespProg
  generalize tab 61 (encRespPt x) = l
  exact (noCoin_all l).bind fun _ => trivial
attribute [local irreducible] encRespProg in
theorem v_rlocks (I : List Nat) (l : List (Sig.NP Int × Nat)) : Val L Ω (rlocks (lift P H) I l) b (l.map fun y =>
    evalH (opsOf Ω E).H (encRespProg (keyOf P.out (phNo I) y.2) (zShare P.out P.share.sec ((nonces I).getD (y.2 / 2) 0) y.1))) :=
  Yields.eachv l fun z _ _ _ => v_liftB (E := E) (noCoin_encResp _ _)
attribute [local irreducible] form valV picksOf evalH encRespProg rlocks locked keyOf zShare lag in
theorem does_online (hI : SInv U P) (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (hA : Approved s P) {nm : Y} (hn : P.name = some nm) {t : Nat}
    {φ : RPhase} (ht : P.phases[t]? = some φ) (h3 : ¬ 3 ≤ φ.r) (cs : List Common) (k : Key) (x : RReply) (sum : Bytes) :
    Does L Ω (ronline U E s h (lift P H) cs k nm t φ x sum) b (Mv (opsOf Ω E) U s h P .phase inp msg)
      (Spec.online (opsOf Ω E) U P cs k t φ x sum) := by
  have hφ := List.mem_of_getElem? ht
  unfold ronline
  dsimp only
  rw [if_neg h3]
  refine does_bind (v_radmits (hA φ hφ nm hn)) fun b1 g1 => ?_
  have B := hB.grow g1.ext
  rw [if_neg (show ¬ ¬ true = true from fun c => c rfl)]
  refine does_ite Iff.rfl (fun _ => ?_) fun _ => does_echoIn B hr hA _ _ _ _ x fun y b2 g2 => ?_
  · have lt : t < H.psk.length := by
      rw [← List.length_map b1.1.val, show H.psk.map b1.1.val = P.psk from B.psk.1, hI.sums]; exact (List.getElem?_eq_some_iff.1 ht).1
    have a : At b1 (H.psk.getD t 0) (P.psk.getD t []) := by
      rw [← show H.psk.map b1.1.val = P.psk from B.psk.1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
      exact At.of_lt (B.psk.2 _ (List.getElem_mem lt))
    refine does_bind (v_sum a sum) fun b2 g2 => does_ite (not_congr decide_eq_true_iff) (fun _ => does_refuse (B.grow g2.ext) hA none) fun _ =>
      does_echoIn (B.grow g2.ext) hr hA _ _ _ _ x fun y b3 g3 =>
      does_bind (v_liftB (E := E) (T := picksOf E (E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV (P.at U).G y (10, 0)).p φ.I)
        (by unfold picksOf; exact (noCoin_pickSeed ..).bind fun _ => trivial)) fun b4 g4 => ?_
    have B4 := B.grow ((g2.trans g3).trans g4).ext
    rw [show (opsOf Ω E).E = E from rfl]
    generalize evalH (opsOf Ω E).H (picksOf E (E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV (P.at U).G y (10, 0)).p φ.I) = z
    cases z with
    | none => exact does_quiet (P := P) (box_set B4 _) (appr_set (ψ := { φ with over := true }) hA hφ rfl) rfl
    | some l => exact does_phase_go B4 hr hA hφ _ _ _ _ _
  · refine (v_rlocks (E := E) φ.I (locked (P.at U).f ((P.at U).G.idxOf P.i) (P.at U).G.length φ.I φ.picks)).map ?_
    rintro _ b3 g3 rfl
    exact ⟨rfl, mv_put rfl rfl (box_set (B.grow (g2.trans g3).ext) _) (appr_set (ψ := { φ with r := 3, sent := .nil }) hA hφ rfl) rfl⟩
theorem does_free (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hA : Approved s P) {t : Nat} {φ : RPhase} (hφ : φ ∈ P.phases)
    (j : Nat) (x : List FP) : Does L Ω (rfree s h (lift P H) t φ j x) b (Mv (opsOf Ω E) U s h P .free inp msg) (Spec.free P t φ j x) :=
  does_ite Iff.rfl (fun _ => does_quiet (P := P) (box_set hB _) (appr_set (ψ := { φ with over := true }) hA hφ rfl) rfl) fun _ => does_ite Iff.rfl (fun _ => does_still hp hB hA) fun _ =>
    does_ite Iff.rfl (fun _ => does_ret (mv_put rfl rfl (box_set hB _ _) (appr_set (ψ := { φ with over := true }) hA hφ rfl) rfl)) fun _ => does_refuse hB hA none
attribute [local irreducible] form in
theorem does_begin (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hr : P.rid = some rid) (hA : Approved s P) {nm : Y}
    (hn : P.name = some nm) (ha : (P.p, ⟨nm, msg, some P.hd.W⟩) ∈ s.appr) (hm : msg.head? ≠ some 255) (cs : List Common) (k : Key) :
    Does L Ω (rbegin U E s h (lift P H) rid cs k nm (codesOf inp) msg) b (Mv (opsOf Ω E) U s h P .begin inp msg)
      (Spec.begin (opsOf Ω E) U P cs k (codesOf inp) msg) := by
  have ky := hB.keyed (by rw [hr]; rfl)
  refine does_bind (v_radmits ha) fun b1 g1 => does_ite (not_congr ⟨fun c => ⟨hm, c.1, c.2.1, c.2.2.2⟩, fun c => ⟨c.2.1, c.2.2.1, rfl, c.2.2.2⟩⟩)
    (fun _ => does_still hp (hB.grow g1.ext) hA) fun _ => does_bind (v_liftB (E := E) (noCoin_mu k msg)) fun b2 g2 =>
    does_bind (v_hashP (E := E) _) fun b3 g3 => does_bind (v_hashP (E := E) _) fun b4 g4 =>
    does_bind (v_tagsFor (E := E) (ky.grow (((g1.trans g2).trans g3).trans g4)) _ _ _) fun b5 g5 => ?_
  have g := (((g1.trans g2).trans g3).trans g4).trans g5
  refine (y_wrap (E := E) (hs := []) (keys := []) (fun j hj => (ky.grow g) j (G_sub U P (List.mem_filter.1 hj).1)
    (of_decide_eq_true (List.mem_filter.1 hj).2)) _ none _ nofun rfl []).map ?_
  intro r b6 g6 a
  have B := hB.grow (g.trans g6).ext
  have key : ∀ un ph y, At b6 r.2.1 y → Box U b6 (lift { P with unused := un, phases := ph, psk := P.psk ++ [y] } { H with psk := H.psk ++ [r.2.1] })
      { P with unused := un, phases := ph, psk := P.psk ++ [y] } := fun un ph y z =>
    B.keep' (Q := { P with unused := un, phases := ph, psk := P.psk ++ [y] }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H.sk B.sk
      (H.psk ++ [r.2.1]) ⟨by rw [List.map_append, show H.psk.map b6.1.val = P.psk from B.psk.1, List.map_singleton, z.val],
        fun x m => (List.mem_append.1 m).elim (B.psk.2 x) fun m => List.mem_singleton.1 m ▸ z.lt⟩
  refine ⟨a.2, ⟨_, rfl, key _ _ _ a.1⟩,
    ⟨rfl, List.Subset.refl _, fun φ x n y => ?_⟩, rfl, fun v _ => ?_, ⟨Nat.le_succ _, Nat.le_add_right .., Nat.le_add_right ..⟩,
    fun _ c => by rw [hr] at c; cases c⟩
  · rcases List.mem_append.1 x with a | a
    · exact hA φ a n y
    · cases List.mem_singleton.1 a
      cases hn.symm.trans y
      exact ha
  · simp only [logOf, hr, sealed, if_neg hm, if_true, reduceCtorEq, if_false, Option.getD_some, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_append, or_assoc]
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
