import MoulinBinary.OutJoin
import Coordinator.JFin
import Coordinator.CCost
/-! The tests at the end, on the program and on the opened program. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
variable {ι α β τ : Type} {code : Entry → Lang.Proc} {W : Num → Com} {O : Oracle} {R : Coordinator} {ask : Lang.Proc} {x : Runner}
  {w : World Store}

/-- Both programs give one value. -/
def Equal (O : Oracle) (T T' : Orc α) : Prop := ∃ a, Gives O T a ∧ Gives O T' a
theorem Equal.bind {T T' : Orc α} {f f' : α → Orc β} (h : Equal O T T') (k : ∀ a, Equal O (f a) (f' a)) : Equal O (T.bind f) (T'.bind f') :=
  let ⟨a, x, y⟩ := h; let ⟨b, u, v⟩ := k a; ⟨b, x.bind u, y.bind v⟩
theorem Equal.map {T T' : Orc α} (h : Equal O T T') (f : α → β) : Equal O (T.map f) (T'.map f) := h.bind fun _ => ⟨_, rfl, rfl⟩
theorem Equal.mapM {f f' : α → Orc β} (h : ∀ a, Equal O (f a) (f' a)) : ∀ l : List α, Equal O (l.mapM f) (l.mapM f')
  | [] => ⟨[], rfl, rfl⟩
  | a :: l => by rw [mapM_cons', mapM_cons']; exact (h a).bind fun _ => (Equal.mapM h l).map _
theorem Equal.hash (d x n) : Equal O (hash d x n) (hash d x n) := ⟨_, Lang.hash_gives .., Lang.hash_gives ..⟩
theorem hear_equal (p : Id) (a : Bytes) : Equal O (hearAt code W w p a) (hearAt (fun e => opened (code e)) W w p a) := by
  unfold hearAt answerOn
  split
  · next x _ =>
    obtain ⟨e1, -, e3⟩ := same_end (marks_opened O (code .hear) [] [] a x.1 x.2 [])
    have g := (events_gives O (opened (code .hear)) [[], [], a, x.1, x.2, []]).map fun l => (heard l, (), decide (wrong l))
    rw [e1, e3] at g
    exact ⟨_, (events_gives O _ _).map _, g⟩
  · exact ⟨_, rfl, rfl⟩
attribute [local irreducible] Threshold.hash hearAt Fips.verify Docket.spot Fips.expandA
theorem shows_equal (d : Num) (st : Bytes) : Equal O (shows code W w d st) (shows (fun e => opened (code e)) W w d st) :=
  (Equal.hash ..).bind fun _ => (Equal.hash ..).bind fun _ => (Equal.hash ..).bind fun _ => (hear_equal ..).bind fun _ => ⟨_, rfl, rfl⟩
theorem rest_equal (c : Plaint) (s : Stage Unit) : Equal O (restJ code W c w s) (restJ (fun e => opened (code e)) W c w s) :=
  (shows_equal ..).bind fun _ => (hear_equal ..).bind fun _ => (Equal.hash ..).bind fun _ => (Equal.mapM (fun _ => hear_equal ..) _).map _
theorem rest_flag (c : Plaint) {s : Stage Unit} (f : s.flag = true) : Always O (·.1 = true) (restJ code W c w s) := by
  unfold restJ
  exact Always.bind (Always.triv.mono fun _ _ => Always.bind (Always.triv.mono fun _ _ => Always.bind (Always.triv.mono fun _ _ =>
    Always.map (Always.triv.mono fun _ _ => decide_eq_true (.inl f)))))
theorem Always.at {T : Orc α} {p : α → Prop} {a : α} (h : Always O p T) (g : Gives O T a) : p a := by
  induction T with
  | ret b => cases g; exact h
  | ask x f ih => exact ih _ h g
  | coin d f ih => exact g.elim
theorem amiss_flag (c : Docket) {s : Stage PartySlots} (f : s.flag = true) : 1 ≤ (Orc.under O (amiss W c w s)).E ind := by
  rw [amiss_eq]
  refine one_le (NoCoin.bind ?_ fun _ => trivial) (Always.map ((look_fst s).mono fun x e => decide_eq_true (.inl (e ▸ f))))
  unfold lookF
  have a : ∀ x, NoCoin (Fips.matA x) := fun x => by unfold Fips.matA; exact (expandA_noCoin _).bind fun _ => trivial
  exact (a _).bind fun _ => (hash_noCoin ..).bind fun _ _ =>
    (noCoin_mapM (spot_noCoin _ _) _).bind fun _ => (verify_noCoin ..).bind fun _ => trivial
theorem sit_apes {K : τ → Prop} {m m' d} (hR : Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) (hN : (W d).N ≤ 256)
    (h : ∀ z p a, ∃ r, Gives O (answerOn m' W w p a) r ∧ (K z → Upto (2 ^ 31) a → r.2.2 = true ∨ Gives O (answerOn m W w p a) r ∧ Upto (2 ^ 31) r.1))
    (s : Stage τ) (y : Move) : Goes O K s y.Brief (sit m R W w d x s y) (sit m' R W w d Lang.Proc.events s y) := by
  obtain ⟨v, t, g1, g2, g3⟩ := move_apes (J := K) (hon := fun k => Honest W (d, k))
    (sv := fun z k a => (answerOn m W w (d, k) a.tail).map fun r => (r.1, z, r.2.2 || a.head? ≠ some 13))
    (sv' := fun z k a => (answerOn m' W w (d, k) a.tail).map fun r => (r.1, z, r.2.2 || a.head? ≠ some 13)) hR hN
    (fun z k a => let ⟨_, u, v⟩ := h z (d, k) a.tail
      ⟨_, u.map _, fun j l => (v j l).imp (fun e => by simp only [e, Bool.true_or]) fun e => ⟨e.1.map _, j, e.2⟩⟩) s y
  exact ⟨v, _, g1.map _, fun e => by simp only [g2 e, Bool.true_or], fun j b =>
    (g3 j b).imp (fun e => by simp only [e, Bool.true_or]) fun e => ⟨e.1.map _, e.2⟩⟩
theorem misjudged_eq (m c P) : misjudged code m R W c w P x = ((startJ W c w).run R.open c.inp.nat c.file.nat [] [] x).bind fun r =>
    ((leadJ c P).via (sit m R W w c.d x) r.2).bind fun y => (restJ code W c w y.2).map (·.1) := by
  unfold misjudged restJ
  simp only [Orc.bind_eq, Orc.pure_eq, Prog.map, Orc.bind_bind, Orc.ret_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg _ (funext fun v => congrArg _ (funext fun a =>
    congrArg _ (funext fun dg => congrArg _ (funext fun no => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)))))))
theorem Equal.le {T T' : Orc Bool} (h : Equal O T T') : (Orc.under O T).E ind ≤ (Orc.under O T').E ind :=
  let ⟨_, u, v⟩ := h; by rw [gives_under u, gives_under v]
theorem Equal.one {T T' : Orc Bool} (h : Equal O T T') (k : Always O (· = true) T') : 1 ≤ (Orc.under O T').E ind :=
  let ⟨_, _, v⟩ := h; by rw [gives_under v, k.at v, ind_true]
theorem rest_one (c : Plaint) {s : Stage Unit} (f : s.flag = true) :
    1 ≤ (Orc.under O ((restJ (fun e => opened (code e)) W c w s).map (·.1))).E ind := ((rest_equal c s).map _).one (Always.map (rest_flag c f))
theorem run_equal (s : Stage τ) (p a b c d) : Equal O (s.run p a b c d) (s.run p a b c d) := ⟨_, (events_gives ..).map _, (events_gives ..).map _⟩
attribute [local irreducible] Stage.run shows
theorem plaint_equal (c i j l y) : Equal O (plaint code W c w i j l y) (plaint (fun e => opened (code e)) W c w i j l y) := (hear_equal ..).map _
attribute [local irreducible] plaint
theorem makes_equal (c s k i j) : Equal O (makes code ask W c w s k i j) (makes (fun e => opened (code e)) ask W c w s k i j) :=
  (run_equal ..).bind fun _ => (plaint_equal ..).bind fun _ => (hear_equal ..).bind fun _ => ⟨_, rfl, rfl⟩
theorem claims_equal (s L i k) : Equal O (claims ask s L i k) (claims ask s L i k) := (Equal.mapM (fun _ => run_equal ..) _).map _
attribute [local irreducible] makes claims
/-- The call for the claim, then the tests. -/
theorem lacking_cut (c r) : ∃ (a : Bytes) (K : (Entry → Lang.Proc) → Bytes × Stage PartySlots → Orc Bool), Upto (2 ^ 31) a ∧
    (∀ code y, lacking code ask W c w r y = (r.2.run ask a [] [] [] y).bind (K code)) ∧
    ∀ z, Equal O (K code z) (K (fun e => opened (code e)) z) ∧ (z.2.flag = true → Always O (· = true) (K (fun e => opened (code e)) z)) := by
  refine ⟨_, _, ?_, fun code y => by unfold lacking; rfl, fun z => ⟨?_, fun f => ?_⟩⟩
  · exact (Upto.cons (by omega) (Upto.cons (by omega) (Upto.cons (by omega) (Upto.nil (n := 0))))).mono (by decide)
  · exact (run_equal ..).bind fun _ => (plaint_equal ..).bind fun _ => (shows_equal ..).bind fun _ => (Equal.mapM (makes_equal _ _ _ _) _).bind fun _ =>
      (Equal.mapM (fun _ => claims_equal ..) _).bind fun _ => (Equal.mapM (claims_equal _ _ _) _).bind fun _ =>
      (Equal.mapM (claims_equal _ _ _) _).bind fun _ => ⟨_, rfl, rfl⟩
  · iterate 7 refine Always.bind (Always.triv.mono fun _ _ => ?_)
    exact decide_eq_true (.inl f)
theorem lacking_one (c) {r : List Nat × Stage PartySlots} (f : r.2.flag = true) :
    1 ≤ (Orc.under O (lacking (fun e => opened (code e)) ask W c w r)).E ind := by
  obtain ⟨a, K, -, e, k⟩ := lacking_cut (O := O) (code := code) (ask := ask) (W := W) (w := w) c r
  obtain ⟨y, z, f', g, -⟩ := run_apes O Lang.Proc.events r.2 ask a [] [] []
  rw [e, under_bind, gives_under g]
  exact (k _).1.one ((k _).2 (by simp only [f, Bool.true_or]))
theorem lacking_le (hx : Mimic O x ask) (c) {r : List Nat × Stage PartySlots} (h : Upto (2 ^ 31) r.2.phaseCoord.1 ∧ Upto (2 ^ 31) r.2.phaseCoord.2) :
    (Orc.under O (lacking code ask W c w r x)).E ind ≤ (Orc.under O (lacking (fun e => opened (code e)) ask W c w r)).E ind := by
  obtain ⟨a, K, u, e, k⟩ := lacking_cut (O := O) (code := code) (ask := ask) (W := W) (w := w) c r
  obtain ⟨y, z, f', g, t⟩ := run_apes O x r.2 ask a [] [] []
  rw [e (fun e => opened (code e)), under_bind, gives_under g]
  rcases t hx h u .nil .nil .nil with f | f
  · exact Rat.le_trans (le_one _) ((k _).1.one ((k _).2 f))
  · rw [e, under_bind, gives_under f.1]
    exact (k _).1.le
end Threshold.Moulin.Out
