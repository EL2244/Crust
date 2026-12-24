import Coordinator.JFin
import Coordinator.CCost
import Coordinator.PairStmt
import Moulin.Hits
/-! Controls: coordinators that stay silent, name an honest holder or end a phase with no outcome lose in the game of Finishes, judges that
stay silent or name an honest party in that of Judges, and an entry that claims on all pairs in that of Pairs. The losses are not compared with the bounds. -/
namespace Threshold.Moulin.Out.Control
open Skel hiding upd
open Skel.Dist Lang Orc Classical
open E2E (Y upd)

/-- An entry that replies with n bytes, 1 at the places a and b and else 0, and keeps its store. -/
def says (n a b : Nat) : Lang.Proc :=
  let p : Arr := ⟨"x", .u8, .pub, none, false⟩
  ⟨⟨"says", 0, [], [p, p, p, p, p, p], [⟨"r", .u8, .pub, some 8, false⟩]⟩,
    .seq (.put 6 (.lit a) (.lit 1)) (.seq (.put 6 (.lit b) (.lit 1)) (.reply ⟨6, .lit 0, .lit n⟩ ⟨6, .lit 0, .lit 0⟩)), .lit 0⟩
/-- A coordinator that sends no call, and whose report is that of next. -/
def idle (next : Lang.Proc) : Coordinator := ⟨says 0 0 0, says 0 0 0, next, says 0 0 0⟩
/-- p replies r on all inputs. -/
def Says (p : Lang.Proc) (r : Bytes) : Prop := ∀ {τ : Type} (s : Stage τ) (a b c d : Bytes), s.run p a b c d = .ret (r, s)
theorem says_of {n a b : Nat} {r : Bytes} (h : ∀ x y u v c d, (says n a b).events [x, y, u, v, c, d] = .ret
    ([[], [a], [], [], [b], [], [], [0], [], [n], [], [0], [], [0]].map .leak ++ [.reply r []])) : Says (says n a b) r := fun s _ _ _ _ => by
  rw [Stage.run, h]
  simp [Prog.map, Prog.bind, heard, replies, stored, wrong, orderly, Ev.isFault]
theorem quiet : Says (says 0 0 0) [] := says_of fun _ _ _ _ _ _ => by with_unfolding_all rfl
theorem quits : Says (says 3 2 2) [0, 0, 1] := says_of fun _ _ _ _ _ _ => by with_unfolding_all rfl
theorem blames : Says (says 5 2 4) [0, 0, 1, 0, 1] := says_of fun _ _ _ _ _ _ => by with_unfolding_all rfl
variable {τ : Type} {serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} {n : Nat} {hon : Nat → Prop} {p : Lang.Proc} {r : Bytes}
theorem upd_self (q : Nat → List Bytes) (k : Nat) : upd q k (q k ++ [([] : Bytes)].filter (· ≠ [])) = q := funext fun j => by
  unfold upd; split
  · next e => subst e; simp
  · rfl
/-- A wave of such a coordinator. -/
theorem wave (h : Says p r) (s : Stage τ) (x : Octets) : move (idle p) serve n hon s (.next x) =
    let good := s.good.filter fun k => x.nat.headD 0 = 1 → s.queue k = []
    let t := { s with told := r, good := good, full := s.full + if ∀ k ∈ good, s.queue k = [] then 1 else 0, lates := s.lates + if x.nat.headD 0 = 1 then 1 else 0 }
    .ret ((none, t), t) := by
  have f : ∀ (l : List Nat) (s : Stage τ), l.foldlM (fun s k => (s.run (idle p).call [k, x.nat.getD (k + 1) 0] [] [] []).map fun c =>
      { c.2 with queue := upd s.queue k (s.queue k ++ [c.1].filter (· ≠ [])), flag := c.2.flag || c.1.head? = some 7 }) s = .ret s := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro s
      rw [List.foldlM_cons, show (idle p).call = says 0 0 0 from rfl, quiet]
      simp only [Prog.map, Prog.bind, bind_eq, upd_self, List.head?_nil, reduceCtorEq, decide_false, Bool.or_false]
      exact ih s
  simp only [move]
  rw [show (idle p).next = p from rfl, h, ret_bind, f]
  rfl
variable {W : Num → Com} {c : Docket} {w : World Lang.Store} {m : Nat → Machine XQ Lang.Store}
/-- The stage at the start. -/
noncomputable def first (W : Num → Com) (c : Docket) (w : World Lang.Store) : Stage PartySlots := let n := min c.S.length 128
  ⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), c.partySlots w, fun k => if k < n then [7 :: c.req.nat] else [],
    (List.range n).filter fun k => Honest W (c.who k), w.flag, [], 0, 0⟩
attribute [local irreducible] Fips.verify Fips.expandA Threshold.hash Docket.spot List.replicate
theorem look_noCoin (s : Stage PartySlots) : NoCoin (lookF c w s) := by
  unfold lookF Fips.matA Prog.map
  exact ((expandA_noCoin _).bind fun _ => by trivial).bind fun _ => (hash_noCoin ..).bind fun _ _ =>
    (Orc.noCoin_mapM (fun _ => spot_noCoin ..) _).bind fun _ => (verify_noCoin ..).bind fun _ => by trivial
attribute [local irreducible] lookF
/-- If the player leads to a stage in which a claim fails, the phase is lost. -/
theorem lost {O : Oracle} {B : Player PartySlots} {l s}
    (g : Gives O (B.via (move (idle p) (c.serve m) (min c.S.length 128) (fun k => Honest W (c.who k)) · ·) (first W c w)) (l, s))
    (a : ¬ w.NoGood W) (b : c.Agreed W w) (k : ∀ A zs, Astray W c w s A zs) : Gives O (failed m (idle p) W c w B) true := by
  obtain ⟨v, e⟩ := (look_noCoin (c := c) (w := w) s).gives O
  have z : ∀ {T : Orc Seen}, Gives O T v → Always O (fun x => x.1 = s) T → v.1 = s := by
    intro T; clear e
    induction T with
    | ret a => exact fun g h => g ▸ h
    | ask x f ih => exact ih _
    | coin => exact nofun
  have y : badF W c w v = true := decide_eq_true (.inr (.inr ⟨a, b, z e (look_fst s) ▸ k _ _⟩))
  rw [failed_eq, ← y]
  refine Gives.map (Gives.bind (x := (l, s)) ?_ e) _
  rw [Docket.stage, Docket.opening, show (idle p).open = says 0 0 0 from rfl, quiet, ret_bind]
  exact g
/-- The left side of Finishes for an adversary with no move in the first stage. -/
theorem sure {code R B} (h : ∀ O, Gives O (failed (fun _ => codeMachine code) R W c (start _) B) true) :
    ((((Prog.ret c : Prog (Cmd XQ) Threshold.Ans Docket).via (step (codeMachine code) W) (start _)).bind fun s =>
      failed (fun _ => codeMachine code) R W s.1 s.2 B).run (lazy (MM.univ Y)) []).Pr (·.1) = 1 :=
  (lazy_eq_of_under E2E.PF.univ_ne _ (.ret true) [] ind ind fun O _ => (gives_under (h O) _).trans (under_ret ..).symm).trans
    (by simp only [Prog.run, E_pure, ind_true])
theorem first_eq : let s := first W c w; let n := min c.S.length 128
    s.side = c.partySlots w ∧ (∀ k, k < n → s.queue k = [7 :: c.req.nat]) ∧ s.good = (List.range n).filter (fun k => Honest W (c.who k)) ∧ s.lates = 0 :=
  ⟨rfl, fun _ h => if_pos h, rfl, rfl⟩
attribute [local irreducible] first failed move
theorem calm (hW : ∀ d, (W d).Fit) (h : ∀ P ∈ w.procs, P.said = [] ∧ P.calls = []) : ¬ w.NoGood W := fun z => by
  obtain ⟨P, p, P', p', -, -, -, e⟩ := (needs_honest W w hW).2 (fun P p => by rw [(h P p).1]; exact List.nil_prefix) z
  exact e ((h P p).2.trans (h P' p').2.symm)
/-- j deadlines. -/
def deadlines : Nat → Player τ | 0 => .ret [] | j + 1 => .ask (.next [1]) fun _ => deadlines j
theorem waits {O : Oracle} (h : Says p r) : ∀ j (s : Stage τ), ∃ t, Gives O ((deadlines (j + 1)).via (move (idle p) serve n hon · ·) s) ([], t) ∧
    t.told = r ∧ t.lates = s.lates + j + 1 ∧ (j = 0 → t.queue = s.queue ∧ t.good = s.good.filter (s.queue · = []))
  | 0, s => by
    rw [deadlines, Prog.via, wave h]
    exact ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, by simp [Octets.nat]⟩⟩
  | j + 1, s => by
    rw [deadlines, Prog.via, wave h]
    obtain ⟨t, a, b, d, -⟩ := waits h j _
    exact ⟨t, a, b, d.trans (by show s.lates + 1 + j + 1 = _; omega), nofun⟩
/-- The store z at position k answers the request with bytes. -/
def Answers (O : Oracle) (m : Nat → Machine XQ Lang.Store) (c : Docket) (k : Nat) (z : Lang.Store) : Prop :=
  ∃ l, Gives O ((m k).exec (if (c.who k).2 ∈ asked c.req.nat then .begin else .assist) z ⟨c.req.nat, c.M.nat, [], []⟩) l ∧ heard l ≠ []
theorem answer {O : Oracle} {B : Player PartySlots} : ∀ (L : List Nat) (s : Stage PartySlots), L.Nodup →
    (∀ k ∈ L, hon k ∧ s.queue k = [7 :: c.req.nat] ∧ ∃ z, s.side k = some z ∧ Answers O m c k z) →
    ∃ t : Stage PartySlots, (∀ y, Gives O (B.via (move (idle p) (c.serve m) n hon · ·) t) y →
      Gives O ((L.foldr (fun k B => .ask (.take k) fun _ => B) B : Player PartySlots).via (move (idle p) (c.serve m) n hon · ·) s) y) ∧
      t.good = s.good ∧ ∀ k, t.queue k = if k ∈ L then [] else s.queue k
  | [], s, _, _ => ⟨s, fun _ => id, rfl, fun _ => rfl⟩
  | k :: L, s, nd, h => by
    obtain ⟨a, b, z, e, l, g, ne⟩ := h k List.mem_cons_self
    have nd := List.nodup_cons.1 nd
    let u : Stage PartySlots := { s with side := upd s.side k (some ((stored l).getD z)), queue := upd s.queue k [], flag := s.flag || wrong l }
    have o : ∀ j ∈ L, ¬ j = k := fun j x y => nd.1 (y ▸ x)
    obtain ⟨t, t1, t2, t3⟩ := answer (B := B) L u nd.2 fun j x => by
      simpa only [u, upd, if_neg (o j x)] using h j (List.mem_cons_of_mem _ x)
    refine ⟨t, fun y x => Gives.bind (x := ((none, u), u)) ?_ (t1 y x), t2, fun j => ?_⟩
    · unfold move
      simp only [b, List.head?_cons, if_pos a, Docket.serve, e, show (idle p).take = says 0 0 0 from rfl]
      refine Gives.map (x := u) (Gives.bind (g.map _) ?_) _
      rw [quiet]
      simp [u, Gives, Prog.map, Prog.bind, ne]
      exact (List.filter_eq_self.2 fun _ _ => rfl).symm
    · rw [t3]
      by_cases x : j = k <;> simp [u, upd, x, nd.1]
/-- **A coordinator that ends the phase with no outcome loses** if the inputs are proper and the positions L, enough to bind the request, answer it. -/
theorem quitter_loses {O : Oracle} {L : List Nat} (a : ¬ w.NoGood W) (b : c.Agreed W w) (nd : L.Nodup) (wide : c.Wide W L)
    (h : ∀ k ∈ L, k < min c.S.length 128 ∧ Honest W (c.who k) ∧ ∃ z, c.partySlots w k = some z ∧ Answers O m c k z) :
    Gives O (failed m (idle (says 3 2 2)) W c w (L.foldr (fun k B => .ask (.take k) fun _ => B) (deadlines 1))) true := by
  obtain ⟨t, t1, t2, t3⟩ := answer (p := says 3 2 2) (n := min c.S.length 128) (hon := fun k => Honest W (c.who k)) (B := deadlines 1) L (first W c w) nd
    fun k x => ⟨(h k x).2.1, first_eq.2.1 k (h k x).1, first_eq.1 ▸ (h k x).2.2⟩
  obtain ⟨v, v1, v2, -, v3⟩ := waits (O := O) (serve := c.serve m) (n := min c.S.length 128) (hon := fun k => Honest W (c.who k)) quits 0 t
  obtain ⟨v3, v4⟩ := v3 rfl
  have sub : L ⊆ v.good := fun k x => by
    rw [v4, t2, first_eq.2.2.1]
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_range.2 (h k x).1, decide_eq_true (h k x).2.1⟩, decide_eq_true ((t3 k).trans (if_pos x))⟩
  have l := nd.length_le_of_subset sub
  have l' := List.Nodup.length_le_of_subset (nd.filter fun k => (c.who k).2 ∈ asked c.req.nat) (List.filter_subset _ sub)
  refine lost (t1 _ v1) a b fun _ _ => .inr (.inr (.inr (.inr ⟨fun k x => ?_, .inr (.inr ⟨?_, .inl ?_, fun x => x.1 ?_⟩)⟩)))
  · rw [v4] at x; rw [v3]; exact of_decide_eq_true (List.mem_filter.1 x).2
  · exact ⟨Nat.le_trans wide.1 l, by have := wide.2.1; omega, Nat.le_trans wide.2.2 l'⟩
  · rw [v2]; decide
  · rw [v2]; rfl

/-- 17 of 25 with f = 8 and overlap 17; the last four parties are corrupt. -/
def W25 : Num → Com := fun _ => ⟨17, 8, 25, 17, [21, 22, 23, 24]⟩
theorem fit25 (d : Num) : (W25 d).Fit := by unfold Com.Fit W25; decide
/-- A request on one nonce, bound to the first 21 of 25 holders, of which the first 17 approve. -/
def docket : Docket := ⟨0, List.range 25, [255, 255, 31] ++ .replicate 13 0 ++ [255, 255, 1] ++ .replicate 13 0 ++ [0, 0, 0, 4], [0],
  .replicate 2600 0 ++ [17, 200, 25, 17] ++ .replicate 8320 0 ++ (List.range 25).map (Fin.ofNat 256), fun _ => 0⟩
theorem docket_facts : docket.I = [0, 1024] ∧ docket.S = List.range 25 ∧ Terms.cut docket.seen.nat 2592 12 = head W25 0 ∧
    asked docket.req.nat = List.range 17 := by decide +kernel
theorem wide_21 : docket.Wide W25 (List.range 21) ∧ ¬ docket.Wide W25 (List.range 20) ∧ ¬ docket.Wide W25 (List.range' 1 21) := by
  simp only [Docket.Wide, Docket.who, docket_facts.2.1, docket_facts.2.2.2]; decide +kernel
theorem agreed_start : docket.Agreed W25 (start _) := ⟨docket_facts.2.2.1, fun k s h => by simp [Docket.partySlots, start] at h⟩
/-- The chance of a loss in Finishes, on the code, with no move in the first stage. -/
noncomputable def loss (code : Entry → Lang.Proc) (R : Coordinator) (B : Player PartySlots) : Rat :=
  ((((Prog.ret docket : Prog (Cmd XQ) Threshold.Ans Docket).via (step (codeMachine code) W25) (start _)).bind fun s =>
    failed (fun _ => codeMachine code) R W25 s.1 s.2 B).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- **A coordinator that never ends a phase loses after nine deadlines, and one that names an honest holder at once**, with chance 1, from
the start of the game, where there are no stores. -/
theorem silent_loses (code) : loss code (idle (says 0 0 0)) (deadlines 9) = 1 := sure fun O =>
  let ⟨_, a, b, d, _⟩ := waits (O := O) quiet 8 (first W25 docket (start _))
  lost a (calm fit25 nofun) agreed_start fun _ _ => .inr (.inr (.inr (.inl ⟨by rw [d, first_eq.2.2.2], fun x => x (by rw [b]; rfl)⟩)))
theorem blamer_loses (code) : loss code (idle (says 5 2 4)) (deadlines 1) = 1 := sure fun O =>
  let ⟨_, a, b, _⟩ := waits (O := O) blames 0 (first W25 docket (start _))
  lost a (calm fit25 nofun) agreed_start fun _ _ => .inl ⟨0, by decide, by
    rw [Docket.who, docket_facts.2.1]; exact ⟨by decide, by decide⟩, .inl (by rw [Stage.Names, b]; decide)⟩
/-- The premises of quitter_loses can hold at 17 of 25: toy holders with empty stores that answer each call with a byte. This world is not a play
of the game, and nothing is said of the true coordinator in it. -/
theorem quitter_loses_25 (O : Oracle) : Gives O (failed (fun _ => ⟨fun _ _ => ([], []), (·.1), fun _ _ _ => .ret [.reply [1] []]⟩) (idle (says 3 2 2)) W25 docket
    { start Lang.Store with procs := (List.range 25).map fun i => ⟨(0, i), ⟨.batch, 0, [], [], []⟩, [], [], ([], [])⟩ }
    ((List.range 21).foldr (fun k B => .ask (.take k) fun _ => B) (deadlines 1))) true := by
  refine quitter_loses (calm fit25 (by simp)) ⟨docket_facts.2.2.1, fun k s h u => ?_⟩ List.nodup_range wide_21.1 fun k x => ?_
  · obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨j, -, b⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 a).1
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? b)
    exact nomatch u.1
  · have x := List.mem_range.1 x
    have e : docket.who k = (0, k) := by rw [Docket.who, docket_facts.2.1]; exact Prod.ext rfl (by simp [show k < 25 by omega])
    refine ⟨by rw [docket_facts.2.1, List.length_range]; omega, by rw [e]; exact ⟨by show k < 25; omega, by simp [W25]; omega⟩, ([], []), ?_, _, rfl, by decide⟩
    rw [Docket.partySlots, e, show docket.hs = List.range 25 from rfl]
    simp [show k < 25 by omega]
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
/-- One wave of a judge that replies r and sends no call. -/
theorem sits (h : Says p r) {d : Num} : ∀ j (s : Stage Unit), ∃ t : Stage Unit,
    (deadlines (j + 1) : Player Unit).via (sit m (idle p) W w d Lang.Proc.events) s = .ret ([], t) ∧ t.told = r ∧ t.lates = s.lates + j + 1
  | 0, s => by
    rw [deadlines, Prog.via, sit, wave h]
    exact ⟨_, rfl, rfl, rfl⟩
  | j + 1, s => by
    rw [deadlines, Prog.via, sit, wave h]
    simp only [Prog.map, ret_bind]
    generalize e : Stage.mk .. = u
    obtain ⟨t, a, b, d⟩ := sits h j u
    exact ⟨t, a, b, d.trans (by rw [← e]; show s.lates + 1 + j + 1 = _; omega)⟩
/-- A claim of party 21 on party 22, and a stored share with the head of the committee. -/
def plaint : Plaint := ⟨0, 0, .replicate 8800 0 ++ [0, 0, 0, 0, 0, 0, 0, 0, 17, 200, 25, 17, 0], .replicate 65 0 ++ [21, 22], [], []⟩
theorem plaint_facts : plaint.file.length = 8813 ∧ Terms.cut plaint.file.nat 8800 12 = head W25 plaint.d := by decide +kernel
noncomputable def lossJ (code : Entry → Lang.Proc) (J : Coordinator) (B : Player Unit) : Rat :=
  ((((Prog.ret plaint : Prog (Cmd XQ) Threshold.Ans Plaint).via (step (codeMachine code) W25) (start _)).bind fun s =>
    misjudged code (fun _ => codeMachine code) J W25 s.1 s.2 B).run (lazy (MM.univ Y)) []).Pr (·.1)
theorem sureJ {code j} (h : Says p r) (k : ∀ s : Stage Unit, s.told = r → s.lates = j + 1 → ∀ v a n, LostJ W25 plaint (start _) s v a n) :
    lossJ code (idle p) (deadlines (j + 1)) = 1 := by
  obtain ⟨t, a, b, d⟩ := sits (m := fun _ => codeMachine code) (W := W25) (w := start _) (d := plaint.d) h j (startJ W25 plaint (start _))
  have g : ∀ O, Gives O (misjudged code (fun _ => codeMachine code) (idle p) W25 plaint (start _) (deadlines (j + 1))) true := fun O => by
    rw [coreJ_eq, coreJ, playJ, show (idle p).open = says 0 0 0 from rfl, quiet, ret_bind, show leadJ plaint (deadlines (j + 1)) = deadlines (j + 1) from rfl]
    dsimp only
    rw [a]
    refine Gives.map (x := (true, t.phaseCoord.1)) ?_ _
    obtain ⟨v, e⟩ := (show NoCoin (shows code W25 (start _) plaint.d plaint.st) from
      (hash_noCoin ..).bind fun _ => (hash_noCoin ..).bind fun _ => (hash_noCoin ..).bind fun _ => by trivial).gives O
    show Gives O (restJ code W25 plaint (start _) t) _
    unfold restJ
    refine Gives.bind e (Gives.bind (x := ([], (), false)) rfl (Gives.bind (hash_gives ..) ?_))
    have z := (gives_mapM (O := O) (f := fun l => hearAt code W25 (start _) (plaint.d, l) (plaint.ask W25 (stream O .cshake (plaint.rowd W25) 64) l))
      (g := fun _ => ([], (), false)) t.good fun _ _ => rfl).map fun no => (decide (LostJ W25 plaint (start _) t v [] (no.countP (·.1 = [0]))), t.phaseCoord.1)
    rwa [decide_eq_true (k t b (by rw [d]; show 0 + j + 1 = _; omega) ..)] at z
  exact (lazy_eq_of_under E2E.PF.univ_ne _ (.ret true) [] ind ind fun O _ => (gives_under (g O) _).trans (under_ret ..).symm).trans
    (by simp only [Prog.run, E_pure, ind_true])
theorem holds : Says (says 1 0 0) [1] := says_of fun _ _ _ _ _ _ => by with_unfolding_all rfl
/-- **A judge that never ends a dispute loses the game of Judges**: after two deadlines if it reports nothing, after four if it reports the
claim as made; and one that names an honest party loses at once. With chance 1, from the start of the game. -/
theorem silent_judge_loses (code) : lossJ code (idle (says 0 0 0)) (deadlines 2) = 1 ∧ lossJ code (idle (says 1 0 0)) (deadlines 4) = 1 :=
  ⟨sureJ quiet fun s a b _ _ _ => .inr (.inl ⟨by rw [a, b]; exact Nat.le_of_eq (if_pos fun x => x rfl), fun x => x (by rw [a]; rfl)⟩),
   sureJ holds fun s a b _ _ _ => .inr (.inl ⟨by rw [b]; split <;> (try split) <;> decide, fun x => x (by rw [a]; rfl)⟩)⟩
theorem blaming_judge_loses (code) : lossJ code (idle (says 5 2 4)) (deadlines 1) = 1 := sureJ blames fun s a _ _ _ _ =>
  .inr (.inr ⟨calm fit25 nofun, plaint_facts.1, plaint_facts.2, .inl ⟨0, ⟨by decide, by decide⟩, by rw [Stage.Names, a]; decide⟩⟩)
/-- **An entry that reports a claim for each pair loses the game of Pairs**, for each oracle, from the start of the game. -/
theorem claimer_loses (code) (O : Oracle) : Gives O ((docket.stage (fun _ => codeMachine code) (idle (says 0 0 0)) W25 (start _) (.ret [0, 1, 0])).bind
    (mispaired (says 3 2 2) W25 docket (start _) ·)) true := by
  rw [Docket.stage, Docket.opening, show (idle (says 0 0 0)).open = says 0 0 0 from rfl, quiet]
  show Gives O (mispaired _ _ _ _ _) _
  rw [mispaired, quits]
  refine (decide_eq_true (.inr ⟨calm fit25 nofun, agreed_start, nofun, by decide, ?_, ?_⟩)).symm <;> rw [Docket.who, docket_facts.2.1] <;>
    exact ⟨by decide, by decide⟩
end Threshold.Moulin.Out.Control
