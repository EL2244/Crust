import Graupel.Adaptive.Whole.Proof.GatesLink
/-! # Openers from a table and openers from the box on commitments: the parts of the two codes -/
noncomputable section
namespace Graupel.Falls.Wide.Entry
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} {P : Setting E} {m m' : Memory E} {s : Gate.State} {α : Type}

abbrev RL := Two Gate.Call.Reply Table'.Ans
abbrev RR := Two Sealed Table'.Ans
abbrev j : Judge RL RR := simJudge HL HR
/-- The routines of the layer gated. -/
def tools : Tools RL Unit :=
  { up z := table (.top z), «seal» z := table (.seal z), toss z := table (.coin z)
    prf := fun | .pad i j k x => part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
    other k x := table (.prf k x), key _ := sample (unif Key), gate x _ := (·, ()) <$> call (Sum.inl x) }
variable (P m s) in
/-- Equal results, and the relation stays. -/
abbrev St (p : Prog _ RL α) (p' : Prog _ RR α) : Prop := j.Still (fun _ => Link P m s) 0 p p'
theorem less : ∀ (k k' : ℕ) w, k ≤ k' → Link P m s w → Link P m s w := fun _ _ _ _ => id
theorem st_up (z) : St P m s (table (.top z)) (box (.ora (.inl z))) := still_read (readL _ (by nofun)) (readTop z) (open_plain (by nofun)) s
theorem st_seal (z) : St P m s (table (.seal z)) (box (.ora (.inr z))) := still_read (readL _ (by nofun)) (readSeal z) (open_plain (by nofun)) s
theorem st_coin (z) : St P m s (table (.coin z)) (table (.coin z)) := still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s
theorem st_pad (z) : St P m s (table (.pad z)) (table (.pad z)) := still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s
theorem st_prf (k x) : St P m s (table (.prf k x)) (table (.prf k x)) := still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s
theorem st_look {z : Place} (o : Open P m (.place z)) : St P m s (tools.read z) (table (.place z)) :=
  still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) o s
theorem st_read (j s' u x) (h : u ≠ .coinOpener ∧ u ≠ .wOpener) : St P m s (tools.read ⟨j, s', u, x⟩) (table (.place ⟨j, s', u, x⟩)) :=
  st_look (open_plain fun _ e o => by cases e; exact o.elim h.1 h.2)
theorem st_nonce (u : At E) (v) : St P m s (u.nonce P tools.read v) (u.nonce P (fun z => table (.place z)) v) :=
  (st_read _ _ .wideNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_read _ _ .narrowNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_value (y : Live E) (v) : St P m s (y.value P tools.read v) (y.value P (fun z => table (.place z)) v) :=
  (st_read _ _ .valueNoise _ ⟨nofun, nofun⟩).map _
theorem st_lock (y : Live E) (v v' l') : St P m s (y.lock P tools.read tools.up v v' l')
    (y.lock P (fun z => table (.place z)) (fun z => box (.ora (.inl z))) v v' l') :=
  Judge.Still.bind (c' := 0) (Judge.Still.multipliers less st_up _ _ _) fun _ => (st_read _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ .lockNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_response (y : Live E) (v v' l') : St P m s (y.response P tools.read tools.up v v' l')
    (y.response P (fun z => table (.place z)) (fun z => box (.ora (.inl z))) v v' l') :=
  (st_nonce _ _).bind (c' := 0) fun _ => (st_read _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ .responseNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_up _).bind (c' := 0) fun _ => .pure less _

/-! ## Pads -/
theorem each_map {Q β γ : Type} {R : Q → Type} (f : β → γ) : ∀ {n : ℕ} (p : Fin n → Prog Q R β),
    each n (fun i => f <$> p i) = (f ∘ ·) <$> each n p
  | 0, _ => congrArg Prog.ret (funext fun i => i.elim0)
  | n + 1, p => by
    simp only [each, each_map f fun i : Fin n => p i.succ, bind_map_left]
    rw [_root_.map_bind]; simp only [_root_.map_bind, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem part_signed (k : Masked) (i : Party) (v : Party → Pads) :
    part k (∑ j, Up.signed i j (v j)) = ∑ j, if i < j then part k (v j) else -part k (v j) := by
  cases k <;> simp only [part, Prod.fst_sum, Prod.snd_sum, Up.signed, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_neg, Prod.snd_neg]
theorem pad_eq (k x) {S : Finset Party} {i} (h : i ∈ S) :
    tools.pad k x S i = part k <$> Up.among (fun z => table (R := Gate.Call.Reply) (.pad z)) (k, x) S i := by
  have e (j : Party) : (if j ∈ S.erase i then tools.prf (.pad (min i j) (max i j) k x) else pure 0) = part k <$>
      if i ∈ S ∧ j ∈ S.erase i then table (R := Gate.Call.Reply) (.pad ((k, x), min i j, max i j)) else pure 0 := by
    simp only [h, true_and]; split_ifs
    · rfl
    · cases k <;> rfl
  simp only [Tools.pad, e, each_map, Up.among, Functor.map_map, part_signed, comp]
theorem st_among (n S i) : St P m s (Up.among (fun z => table (.pad z)) n S i) (Up.among (fun z => table (.pad z)) n S i) := by
  unfold Up.among
  refine Judge.Still.map _ (Judge.Still.mono less (Judge.Still.each (c := 0) less fun k => ?_) (Nat.mul_zero _).le)
  exact (st_pad _).ite (.pure less _)
theorem j_pad (k x) {S : Finset Party} {i} (h : i ∈ S) {w} (l : Link P m s w) : j.J w (tools.pad k x S i)
    (Up.among (fun z => table (.pad z)) (k, x) S i) fun a b w => a = part k b ∧ Link P m s w := by
  rw [pad_eq k x h]
  simpa only [id_map] using j.map (f' := id) (st_among _ _ _ 0 w l) fun _ _ _ r => ⟨congrArg _ r.1, r.2⟩

/-! ## The gate -/
theorem late_via {Q : Type} {R : Q → Type} (r : Gate.Cell → Prog Q R Opener) (x t) : (Gate.lateHost call x t).via r = Gate.lateHost r x t := by
  have ask (s : Gate.State) (d i κ a) : (s.ask (V := fun _ => Opener) call d i κ a).via r = s.ask r d i κ a := by
    simp only [Gate.State.ask, via_ite, via_elim, Common.via_call, Common.via_pure]
  cases x <;> simp only [Gate.lateHost, Gate.State.send, Common.via_map, Common.via_bind, via_ite, Common.via_each, Common.via_sample,
    Common.via_pure, ask]
theorem j_gate (x : Gate.Call) {w} (l : Link P m s w) : j.J w (tools.gate x ()) (Gate.lateHost (fun z => table (.gate z)) x s)
    fun a b w => a.1 = b.1 ∧ Link P m b.2 w := by
  have h := Judge.Still.routed (j := simJudge HG HR) (T := Link P m s) (fun c => still_read (readG c) (readR _ (by nofun) (by nofun)) (open_plain (by nofun)) s)
    (Gate.lateHost call x s) 0 w l
  rw [via_self, late_via] at h
  intro F F' le
  refine le_of_eq_of_le ?_ (h (fun a => F ((a.1.1, ()), a.2.1, a.1.2, a.2.2.2)) F' fun a b r => le _ b ⟨congrArg Prod.fst r.1, r.2.1, congrArg Prod.snd r.1, r.2.2.2⟩)
  rw [law_HG, tools, lawWith_map, lawWith_call, HL, joint, l.2.1]
  simp only [Hops.Tool.Hyb.avg_map]

/-! ## Commitments -/
theorem j_test (st c o) {w} (l : Link P m s w) : j.J w ((fun y => (if y.1 = c then some y.2 else none, ())) <$> tools.seal (st, o))
    ((·, s) <$> box (.test st c o)) fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P m s w := by
  have h := j.map (f := fun y => (if y.1 = c then some y.2 else none, ())) (f' := fun y => (Commit.passes (S := S) c y, s))
    (post := fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P m s w) (st_seal (st, o) 0 w l) fun _ _ _ r => ⟨r.1 ▸ rfl, rfl, r.2⟩
  intro F F' le
  refine (h F F' le).trans_eq ?_
  rw [lawWith_map, lawWith_map, box_ora, box, lawWith_call, HR, joint, Commit.realHost, lawWith_map, lawWith_call]
  simp only [Hops.Tool.Hyb.avg_map]
/-- A read of a point that was read before. -/
theorem memo {w : WL} {z : Place} {v} (e : vL w (.place z) = some v) : lawWith HL (tools.read z) w = .pure (v, w) := by
  obtain ⟨f, -, h⟩ := readL (.place z) nofun w; rw [e] at h; exact h
theorem law_opens {w : WR} {h r} (e : w.2.1 h = .sealed r) :
    lawWith HR (box (.opens h)) w = .pure (some r, w.1, update w.2.1 h .opened, w.2.2) := by
  rw [box, lawWith_call, HR, joint, Commit.realHost, e, lawWith_pure, PMF.pure_map]; dsimp only; congr; exact Subsingleton.elim ..
/-- The left side reads the opener from its table, and the box shows it. -/
theorem j_opens {p : Prog _ RL Opener} {z h w} (o : Owner P m z h) (n : m.opener h = none) (l : Link P m s w)
    (hp : ∀ r, seed (vL w.1) z = some r → lawWith HL p w.1 = .pure (r, w.1)) :
    j.J w ((·, ()) <$> p) ((·.getD 0, s) <$> box (.opens h)) fun a b w => a.1 = b.1 ∧ b.2 = s ∧ w.1.2.1 = s ∧
      Core P { m with opener := update m.opener h (some a.1) } (vL w.1) (vR w.2) w.2.2.1 := by
  obtain ⟨r, a, b | b⟩ := l.2.2.held z h o
  swap; · exact nomatch n.symm.trans b.2
  refine Sim.congr (Sim.pure (a := ((r, ()), w.1)) (b := ((r, s), w.2.1, update w.2.2.1 h .opened, w.2.2.2)) ⟨rfl, rfl, l.2.1, l.2.2.opens b.1⟩) ?_ ?_
  · rw [lawWith_map, hp r a, PMF.pure_map]
  · rw [lawWith_map, law_opens b.1, PMF.pure_map]; rfl
theorem law_lot {w : WR} {h st v} (e : w.2.1 h = .new) (k : S.kind st = h.1) : lawWith HR (box (.lot h st v)) w = (unif Seed).bind fun r =>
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
theorem j_lot {z : Place} {h : Handle} {st v w} (e : z.Ans → Opener) (law : z.law.map e = unif Seed)
    (sv : ∀ A r, seed (put A (.place z) r) z = some (e r)) (kind : S.kind st = h.1) (mem : Digest → Memory E) (l : Link P m s w)
    (step : ∀ c, Step P m (mem c)) (new : ∀ c, Owner P (mem c) z h)
    (back : ∀ c p' h', Owner P (mem c) p' h' → Owner P m p' h' ∨ p' = z ∧ h' = h) (same : ∀ c, (mem c).opener = m.opener)
    (free : z.j ∉ m.book.marked) (n : ∀ h, ¬ Owner P m z h) (n' : ¬ m.Owns h) :
    j.J w (tools.read z >>= fun o => tools.seal (st, e o)) (box (.lot h st v))
      fun a b w => b = some (a.1, v.map (a.2 + ·)) ∧ Link P (mem a.1) s w := by
  have un := l.2.2.unread z (new 0).opening free n
  have kn : w.2.2.1 h = .new := by_contra fun c => n' (l.2.2.fresh h c)
  obtain ⟨f, f1, f2⟩ := readL (.place z) nofun w.1
  rw [un] at f2
  refine Sim.congr (Rel := fun (a : Commit.Value S × WL) (b : _ × WR) => b.1 = some (a.1.1, v.map (a.1.2 + ·)) ∧ Link P (mem a.1.1) s (a.2, b.2)) ?_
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
end Graupel.Falls.Wide.Entry
