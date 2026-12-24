import Graupel.Resets.Proof.GatesLink
/-! # Graupel under copies: openers from a table and from the box on commitments, in the parts of the two codes -/
noncomputable section
namespace Graupel.Resets.Wide.Entry
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq leaves_elim)
open Graupel.Falls.Wide.Entry (S WL WR HR HG vL vR RR reads_of readR box_ora readTop readSeal readG law_HG Opening seed seed_update
  law_opens law_lot law_each)
open Common hiding put put_self put_ne
open Classical Finset Function Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open scoped ENNReal
variable {E : Evaluator} {P : Setting E} {m m' : Memory E} {s : Gate.State} {α : Type}

abbrev RL := Two Shifted.Call.Reply Table'.Ans
abbrev j : Judge RL RR := simJudge HL HR
variable (P m s) in
/-- Equal results, and the relation stays. -/
abbrev St (p : Prog _ RL α) (p' : Prog _ RR α) : Prop := j.Still (fun _ => Link P m s) 0 p p'
theorem less : ∀ (k k' : ℕ) w, k ≤ k' → Link P m s w → Link P m s w := fun _ _ _ _ => id
theorem st_up (z) : St P m s (table (.top z)) (box (.ora (.inl z))) := still_read (readL _ (by nofun)) (readTop z) (by nofun) s
theorem st_seal (z) : St P m s (table (.seal z)) (box (.ora (.inr z))) := still_read (readL _ (by nofun)) (readSeal z) (by nofun) s
theorem st_coin (z) : St P m s (table (.coin z)) (table (.coin z)) :=
  still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (by nofun) s
theorem st_pad (z) : St P m s (table (.pad z)) (table (.pad z)) :=
  still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (by nofun) s
theorem st_read (j s' u x) (h : u ≠ .coinOpener ∧ u ≠ .wOpener) : St P m s (read ⟨j, s', u, x⟩) (read ⟨j, s', u, x⟩) :=
  still_read (readL _ (by nofun)) (readR _ (by nofun) (by nofun)) (fun _ e o => by cases e; exact o.elim h.1 h.2) s
theorem st_nonce (u : At E) (v) : St P m s (u.nonce P read v) (u.nonce P read v) :=
  (st_read _ _ .wideNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_read _ _ .narrowNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_value (y : Live E) (v) : St P m s (y.value P read v) (y.value P read v) := (st_read _ _ .valueNoise _ ⟨nofun, nofun⟩).map _
theorem st_lock (y : Live E) (v v' l') : St P m s (y.lock P read (fun z => table (.top z)) v v' l')
    (y.lock P read (fun z => box (.ora (.inl z))) v v' l') :=
  Judge.Still.bind (c' := 0) (Judge.Still.multipliers less st_up _ _ _) fun _ => (st_read _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ .lockNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => .pure less _
theorem st_response (y : Live E) (v v' l') : St P m s (y.response P read (fun z => table (.top z)) v v' l')
    (y.response P read (fun z => box (.ora (.inl z))) v v' l') :=
  (st_nonce _ _).bind (c' := 0) fun _ => (st_read _ _ .unlock _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ =>
    (st_read _ _ .responseNoise _ ⟨nofun, nofun⟩).bind (c' := 0) fun _ => (st_up _).bind (c' := 0) fun _ => .pure less _
theorem st_padOf (x i) : St P m s (padOf P x i) (padOf P x i) := still_padOf less P st_pad x i
variable (κ : Dealt)
theorem st_veiled (u) : St P m s (veiled P κ u) (veiled P κ u) := (st_nonce _ _).bind (c' := 0) fun _ => (st_padOf _ _).map _
theorem st_telling (y) : St P m s (telling P κ y) (telling P κ y) := (st_value _ _).bind (c' := 0) fun _ => (st_padOf _ _).map _
theorem st_closing (y v' l') : St P m s (closing P κ (fun z => table (.top z)) y v' l') (closing P κ (fun z => box (.ora (.inl z))) y v' l') :=
  (st_response _ _ _ _).bind (c' := 0) fun _ => (st_padOf _ _).bind (c' := 0) fun _ => (st_lock _ _ _ _).bind (c' := 0) fun _ =>
    (st_padOf _ _).bind (c' := 0) fun _ => .pure less _

/-! ## The gate -/
theorem late_via {Q : Type} {R : Q → Type} (r : Gate.Cell → Prog Q R Opener) (x t) :
    (Shifted.lateHost call x t).via r = Shifted.lateHost r x t := by
  have ask (s : Gate.State) (d i κ a) : (s.ask (V := fun _ => Opener) call d i κ a).via r = s.ask r d i κ a := by
    simp only [Gate.State.ask, via_ite, Falls.Wide.via_elim, Common.via_call, Common.via_pure]
  cases x <;> simp only [Shifted.lateHost, Gate.State.send, Common.via_map, Common.via_bind, via_ite, Common.via_each, Common.via_sample,
    Common.via_pure, ask]
theorem j_gate (x : Shifted.Call) {w} (l : Link P m s w) : j.J w (call (Sum.inl x)) (Shifted.lateHost (fun z => table (.gate z)) x s)
    fun (a : x.Reply) b w => a = b.1 ∧ Link P m b.2 w := by
  have h := Judge.Still.routed (j := simJudge HG HR) (T := Link P m s)
    (fun c => still_read (readG c) (readR _ (by nofun) (by nofun)) (by nofun) s) (Shifted.lateHost call x s) 0 w l
  rw [via_self, late_via] at h
  intro F F' le
  refine le_of_eq_of_le ?_ (h (fun a => F (a.1.1, a.2.1, a.1.2, a.2.2.2)) F' fun a b r =>
    le _ b ⟨congrArg Prod.fst r.1, r.2.1, congrArg Prod.snd r.1, r.2.2.2⟩)
  rw [law_HG, lawWith_call, HL, joint, l.2.1]
  simp only [Hops.Tool.Hyb.avg_map]
theorem st_ask (d i k a) : St P m s ((plain P κ).gate d i k a ()) ((sealing P κ).gate d i k a s) := fun _ _ l =>
  j.mapR (leaves_right (L := fun b => b.2 = s) (j_gate (.ask d i k a) l) (leaves_map _ fun _ => rfl)) fun _ _ _ e => ⟨e.2.1, e.1 ▸ e.2.2⟩
attribute [local irreducible] Common.each in
theorem st_alone (i W) : St P m s ((plain P κ).alone P m i W ()) ((sealing P κ).alone P m i W s) :=
  Judge.Still.each0 less fun _ => .ite ((st_ask κ _ _ _ _).map _) (.pure less _)

/-! ## Commitments -/
theorem j_test (st c o) {w} (l : Link P m s w) : j.J w ((plain P κ).test st c o ()) ((sealing P κ).test st c o s)
    fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P m s w := by
  have h := j.map (f := fun y => (if y.1 = c then some y.2 else none, ())) (f' := fun y => (Commit.passes (S := S) c y, s))
    (post := fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Link P m s w) (st_seal (st, o) 0 w l) fun _ _ _ r => ⟨r.1 ▸ rfl, rfl, r.2⟩
  intro F F' le
  refine (h F F' le).trans_eq ?_
  show _ = avg (lawWith HR ((·, s) <$> box (.test st c o)) w.2) F'
  rw [lawWith_map, lawWith_map, box_ora, box, lawWith_call, HR, joint, Commit.realHost, lawWith_map, lawWith_call]
  simp only [Hops.Tool.Hyb.avg_map]
/-- A read of a point that was read before. -/
theorem memo {w : WL} {z : Place} {v} (e : vL w (.place z) = some v) : lawWith HL (read z) w = .pure (v, w) := by
  obtain ⟨f, -, h⟩ := readL (.place z) nofun w; rw [e] at h; exact h
/-- The left side reads the opener from its table, and the box shows it. -/
theorem j_opens {p : Prog _ RL Opener} {z h w} (o : Owner P m z h) (n : m.opener h = none) (l : Link P m s w)
    (hp : ∀ r, seed (vL w.1) z = some r → lawWith HL p w.1 = .pure (r, w.1)) :
    j.J w ((·, ()) <$> p) ((·.getD 0, s) <$> box (.opens h)) fun a b w => a.1 = b.1 ∧ b.2 = s ∧ Shown P m h a.1 s w := by
  obtain ⟨r, a, b | b⟩ := l.2.2.held z h o
  swap; · exact nomatch n.symm.trans b.2
  refine Sim.congr (Sim.pure (a := ((r, ()), w.1)) (b := ((r, s), w.2.1, update w.2.2.1 h .opened, w.2.2.2))
    ⟨rfl, rfl, l.2.1, l.2.2.opens b.1⟩) ?_ ?_
  · rw [lawWith_map, hp r a, PMF.pure_map]
  · rw [lawWith_map, law_opens b.1, PMF.pure_map]; rfl
/-- The left side reads a new opener at the point z and commits, and the box commits. The memory after it depends on the
value that was read. -/
theorem j_lot {ι : Type} (i₀ : ι) {z : Place} {h : Handle} {st v w} (e : z.Ans → Opener) (law : z.law.map e = unif Seed)
    (sv : ∀ A r, seed (put A (.place z) r) z = some (e r)) (kind : S.kind st = h.1) (mem : ι → Memory E) (l : Link P m s w)
    (step : ∀ c, Step P m (mem c)) (new : ∀ c, Owner P (mem c) z h)
    (back : ∀ c p' h', Owner P (mem c) p' h' → Owner P m p' h' ∨ p' = z ∧ h' = h) (same : ∀ c, (mem c).opener = m.opener)
    (n : ∀ h, ¬ Owner P m z h) (n' : ¬ m.Owns h) :
    j.J w (read z >>= fun o => table (.seal (st, e o))) (box (.lot h st v))
      fun (a : Commit.Value S) b w => b = some (a.1, v.map (a.2 + ·)) ∧ ∀ c, Link P (mem c) s w := by
  have un := l.2.2.unread z (new i₀).opening n
  have kn : w.2.2.1 h = .new := by_contra fun c => n' (l.2.2.fresh h c)
  obtain ⟨f, f1, f2⟩ := readL (.place z) nofun w.1
  rw [un] at f2
  refine Sim.congr (Rel := fun (a : Commit.Value S × WL) (b : _ × WR) => b.1 = some (a.1.1, v.map (a.1.2 + ·)) ∧
      ∀ c, Link P (mem c) s (a.2, b.2)) ?_
    ((lawWith_seq ..).trans ((congrArg (PMF.bind · _) f2).trans (PMF.bind_map ..))) ((law_lot kn kind).trans (by rw [← law, PMF.bind_map]))
  refine Sim.draw _ fun r _ => ?_
  have := still_family i₀ (P := fun _ => P) (m := mem) (readL (.seal (st, e r)) nofun) (readSeal _) (by nofun) s 0
    (f r, w.2.1, update w.2.2.1 h (.sealed (e r)), w.2.2.2) fun c => ⟨l.1.step (step c), (f1 r).2.trans l.2.1, by
      dsimp only; rw [(f1 r).1]
      exact l.2.2.lot (l.1.grows (step c)) (new c) (back c) (same c) un kn
        (Option.not_isSome_iff_eq_none.1 fun o => n' (l.1.seals.owns h o)) (sv ..)⟩
  exact j.mapR (f := fun y : Commit.Value S => some (y.1, v.map (y.2 + ·)))
    (post := fun a b w => b = some (a.1, v.map (a.2 + ·)) ∧ ∀ c, Link P (mem c) s w) this fun _ _ _ q => ⟨q.1 ▸ rfl, q.2⟩
end Graupel.Resets.Wide.Entry
