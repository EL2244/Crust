import Graupel.Adaptive.Whole.Proof.GatesParts
import Graupel.Moves.Proof.GateLink
/-! # Across resharing: openers from a table and openers from the box on commitments: the parts of the two codes -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Entry
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide.Entry (S late_via)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {P : Setting E} {m m' : Memory E L} {s : Gate.State} {U : Given L} {α : Type}

abbrev RL (L : Line) := Two Gates.Call.Reply (Table'.Ans (L := L))
abbrev RR (L : Line) := Two Sealed (Table'.Ans (L := L))
abbrev j : Judge (RL L) (RR L) := simJudge HL HR
variable (P m s) in
/-- Equal results, and the relation stays. -/
abbrev St (p : Prog _ (RL L) α) (p' : Prog _ (RR L) α) : Prop := j.Still (fun _ => Link P m s) 0 p p'
theorem less : ∀ (k k' : ℕ) w, k ≤ k' → Link P m s w → Link P m s w := fun _ _ _ _ => id
theorem st_up (z) : St P m s (table (.top z)) (box (.ora (.inl z))) := still_read (readL _ (by nofun)) (readTop z) (open_plain (by nofun)) s
theorem st_seal (z) : St P m s (table (.seal z)) (box (.ora (.inr z))) := still_read (readL _ (by nofun)) (readSeal z) (open_plain (by nofun)) s
theorem st_coin (z) : St P m s (table (.coin z)) (table (.coin z)) := still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s
theorem st_deal (z) : St P m s (table (.deal z)) (table (.deal z)) := still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s
theorem st_look {z : Place L} (o : Open P m (.place z)) : St P m s (table (.place z)) (table (.place z)) :=
  still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) o s
theorem st_read (c j s' u x) (h : u ≠ .coinOpener ∧ u ≠ .wOpener) :
    St P m s (table (.place ⟨c, j, s', u, x⟩)) (table (.place ⟨c, j, s', u, x⟩)) :=
  st_look (open_plain fun _ e o => by cases e; exact o.elim h.1 h.2)
theorem st_nonce (u : At E L) (v) : St P m s (u.nonce P (fun z => table (.place z)) v) (u.nonce P (fun z => table (.place z)) v) :=
  (st_read _ _ _ .wideNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_read _ _ _ .narrowNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_value (y : Live E L) (v) : St P m s (y.value P (fun z => table (.place z)) v) (y.value P (fun z => table (.place z)) v) :=
  (st_read _ _ _ .valueNoise _ ⟨nofun, nofun⟩).map _
theorem st_lock (y : Live E L) (v v' l') : St P m s (y.lock P (fun z => table (.place z)) (fun z => table (.top z)) v v' l')
    (y.lock P (fun z => table (.place z)) (fun z => box (.ora (.inl z))) v v' l') :=
  Judge.Still.bind (c' := 0) (Judge.Still.multipliers less st_up _ _ _) fun _ => (st_read _ _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ _ .lockNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_response (y : Live E L) (v v' l') : St P m s (y.response P (fun z => table (.place z)) (fun z => table (.top z)) v v' l')
    (y.response P (fun z => table (.place z)) (fun z => box (.ora (.inl z))) v v' l') :=
  (st_nonce _ _).bind (c' := 0) fun _ => (st_read _ _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ _ .responseNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_up _).bind (c' := 0) fun _ => .pure less _
theorem st_given (c z) : St P m s (U.read c z) (U.read c z) :=
  Judge.Still.elim (still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s) fun _ => .pure less _
theorem st_pad (x i) : St P m s (U.pad P x i) (U.pad P x i) := by
  unfold Given.pad Up.among
  refine Judge.Still.map _ (Judge.Still.mono less (Judge.Still.each (c := 0) less fun k => ?_) (Nat.mul_zero _).le)
  exact (st_given _ _).ite (.pure less _)

/-! ## The gate -/
theorem j_gate (x : Gate.Call) {w} (l : Link P m s w) : j.J w (call (Sum.inl (Sum.inl x))) (Gate.lateHost (fun z => table (.gate z)) x s)
    fun a b w => a = b.1 ∧ Link P m b.2 w := by
  have h := Judge.Still.routed (j := simJudge HG HR) (T := Link P m s) (fun c => still_read (readG c) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s)
    (Gate.lateHost call x s) 0 w l
  rw [via_self, late_via] at h
  intro F F' le
  refine le_of_eq_of_le ?_ (h (fun a => F (a.1.1, a.2.1, a.1.2, a.2.2.2)) F' fun a b r => le _ b ⟨congrArg Prod.fst r.1, r.2.1, congrArg Prod.snd r.1, r.2.2.2⟩)
  rw [law_HG, lawWith_call, HL, joint, l.2.1, Gates.lateHost]
  simp only [Hops.Tool.Hyb.avg_map]
theorem j_enter (e v) {w} (l : Link P m s w) : j.J w ((fun _ => U) <$> call (Sum.inl (Sum.inr (e, v)))) (pure (entered s e v, U))
    fun a b w => a = b.2 ∧ Link P m b.1 w := by
  refine Sim.congr (Sim.pure (a := (U, w.1.1, entered s e v, w.1.2.2)) (b := ((entered s e v, U), w.2)) ⟨rfl, l.1, rfl, l.2.2⟩) ?_ rfl
  rw [lawWith_map, lawWith_call, HL, joint, l.2.1, Gates.lateHost, lawWith_pure, PMF.pure_map, PMF.pure_map]

/-! ## Commitments -/
theorem j_test (st c o) {w} (l : Link P m s w) : j.J w ((fun y => (if y.1 = c then some y.2 else none, U)) <$> table (.seal (st, o)))
    ((·, s, U) <$> box (.test st c o)) fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w := by
  have h := j.map (f := fun y => (if y.1 = c then some y.2 else none, U)) (f' := fun y => (Commit.passes (S := S) c y, s, U))
    (post := fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ Link P m s w) (st_seal (st, o) 0 w l) fun _ _ _ r => ⟨r.1 ▸ rfl, rfl, rfl, r.2⟩
  intro F F' le
  refine (h F F' le).trans_eq ?_
  rw [lawWith_map, lawWith_map, box_ora, box, lawWith_call, HR, joint, Commit.realHost, lawWith_map, lawWith_call]
  simp only [Hops.Tool.Hyb.avg_map]
/-- A read of a point that was read before. -/
theorem memo {w : WL L} {z : Place L} {v} (e : vL w (.place z) = some v) : lawWith HL (table (.place z)) w = .pure (v, w) := by
  obtain ⟨f, -, h⟩ := readL (.place z) nofun w; rw [e] at h; exact h
theorem law_opens {w : WR L} {h r} (e : w.2.1 h = .sealed r) :
    lawWith HR (box (.opens h)) w = .pure (some r, w.1, update w.2.1 h .opened, w.2.2) := by
  rw [box, lawWith_call, HR, joint, Commit.realHost, e, lawWith_pure, PMF.pure_map]; dsimp only; congr; exact Subsingleton.elim ..
/-- The left side reads the opener from its table, and the box shows it. -/
theorem j_opens {p : Prog _ (RL L) Opener} {z h w} (o : Owner P m z h) (n : m.opener h = none) (l : Link P m s w)
    (hp : ∀ r, seed (vL w.1) z = some r → lawWith HL p w.1 = .pure (r, w.1)) :
    j.J w ((·, U) <$> p) ((·.getD 0, s, U) <$> box (.opens h)) fun a b w => a.1 = b.1 ∧ a.2 = U ∧ b.2 = (s, U) ∧ w.1.2.1 = s ∧
      Core P { m with opener := update m.opener h (some a.1) } (vL w.1) (vR w.2) w.2.2.1 := by
  obtain ⟨r, a, b | b⟩ := l.2.2.held z h o
  swap; · exact nomatch n.symm.trans b.2
  refine Sim.congr (Sim.pure (a := ((r, U), w.1)) (b := ((r, s, U), w.2.1, update w.2.2.1 h .opened, w.2.2.2)) ⟨rfl, rfl, rfl, l.2.1, l.2.2.opens b.1⟩) ?_ ?_
  · rw [lawWith_map, hp r a, PMF.pure_map]
  · rw [lawWith_map, law_opens b.1, PMF.pure_map]; rfl
theorem law_lot {w : WR L} {h st v} (e : w.2.1 h = .new) (k : S.kind st = h.1) : lawWith HR (box (.lot h st v)) w = (unif Seed).bind fun r =>
    lawWith HR ((fun y => some (y.1, v.map (y.2 + ·))) <$> box (.ora (.inr (st, r)))) (w.1, update w.2.1 h (.sealed r), w.2.2) := by
  have o (r : Seed) := (lawWith_map (h := HR) (fun y : Commit.Value S => some (y.1, v.map (y.2 + ·))) (box (.ora (.inr (st, r))))
    (w.1, update w.2.1 h (.sealed r), w.2.2)).trans ((congrArg _ (box_ora ..)).trans (PMF.map_comp ..))
  refine Eq.trans ?_ (congrArg _ (funext o)).symm
  rw [box, lawWith_call, HR, joint, Commit.realHost, e]
  dsimp only
  rw [if_pos k, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_call_seq, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => (PMF.pure_map ..).trans ?_)
  simp only [comp]; congr; exact Subsingleton.elim ..
/-- The left side reads a new opener at the point z and commits, and the box commits. The memory after it depends on the
commitment. -/
theorem j_lot {z : Place L} {h : Handle} {st v w} (e : z.Ans → Opener) (law : z.law.map e = unif Seed)
    (sv : ∀ A r, seed (Falls.put A (.place z) r) z = some (e r)) (kind : S.kind st = h.1) (mem : Digest → Memory E L) (l : Link P m s w)
    (step : ∀ c, Step P m (mem c)) (new : ∀ c, Owner P (mem c) z h)
    (back : ∀ c p' h', Owner P (mem c) p' h' → Owner P m p' h' ∨ p' = z ∧ h' = h) (same : ∀ c, (mem c).opener = m.opener)
    (free : z.j ∉ (m.book z.c).marked) (n : ∀ h, ¬ Owner P m z h) (n' : ¬ m.Owns h) :
    j.J w (table (.place z) >>= fun o => table (.seal (st, e o))) (box (.lot h st v))
      fun a b w => b = some (a.1, v.map (a.2 + ·)) ∧ Link P (mem a.1) s w := by
  have un := l.2.2.unread z (new 0).opening free n
  have kn : w.2.2.1 h = .new := by_contra fun c => n' (l.2.2.fresh h c)
  obtain ⟨f, f1, f2⟩ := readL (.place z) nofun w.1
  rw [un] at f2
  refine Sim.congr (Rel := fun (a : Commit.Value S × WL L) (b : _ × WR L) => b.1 = some (a.1.1, v.map (a.1.2 + ·)) ∧ Link P (mem a.1.1) s (a.2, b.2)) ?_
    ((lawWith_seq ..).trans ((congrArg (PMF.bind · _) f2).trans (PMF.bind_map ..))) ((law_lot kn kind).trans (by rw [← law, PMF.bind_map]))
  refine Sim.draw _ fun r _ => ?_
  have := still_family 0 (P := fun _ => P) (m := mem) (readL (.seal (st, e r)) nofun) (readSeal _) (fun _ => open_plain (by nofun)) s 0
    (f r, w.2.1, update w.2.2.1 h (.sealed (e r)), w.2.2.2) fun c => ⟨l.1.step (step c), (f1 r).2.trans l.2.1, by
      dsimp only; rw [(f1 r).1]
      exact l.2.2.lot (l.1.grows (step c)) (new c) (back c) (same c) un kn
        (Option.not_isSome_iff_eq_none.1 fun o => n' (l.1.seals.owns h o)) (sv ..)⟩
  have t := j.map (f := id) (f' := fun y : Commit.Value S => some (y.1, v.map (y.2 + ·)))
    (post := fun a b w => b = some (a.1, v.map (a.2 + ·)) ∧ Link P (mem a.1) s w) this fun _ _ _ q => ⟨q.1 ▸ rfl, q.2 _⟩
  rw [id_map] at t; exact t
end Graupel.Reshare.Moves.Wide.Entry
