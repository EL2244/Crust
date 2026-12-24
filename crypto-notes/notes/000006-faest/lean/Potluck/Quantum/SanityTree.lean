import Potluck.Quantum.SanityWin
import Potluck.Tight.Main
/-! The bounds need a term for the tree: a forger can search for the root behind the commitments of a presignature, and
forge only if there is one. It wins the game, and loses against the simulator of `pkAdv`. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {S S' : Sig} {m : Nat} {α σ : Type}

def comsOf (C : Ctx) (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (r : C.Key) : List (List C.Com) :=
  (C.leaves uh iv (C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r))).map (·.map (·.2))

open Classical in
/-- Forge only if the published commitments come from a root. -/
noncomputable def look (C : Ctx) (pk : PK C.P) (pub : C.Pub) : Prog C.O (Bits × Bits) :=
  (C.label pk).bind fun lbl => (C.hash .H4 (C.zH4 pub.ivpre lbl) 128).bind fun iv => (C.uhash iv).bind fun uh =>
    if ∃ r, comsOf C uh iv r = pub.coms then (keySearch C pk).bind fun s => .pure ([], s) else .pure ([], [])

noncomputable def rootSearch (C : Ctx) : C.QPreForger := ⟨2, fun pk => .query .pre fun pub => viaRegister (look C pk pub)⟩

def lblH (C : Ctx) (H : Fn C.P.M) (pk : PK C.P) : C.Mu := (H ⟨.Hlbl, toBits C.vid ++ toBits pk.x ++ toBits pk.y⟩).setWidth _
def ivH (C : Ctx) (H : Fn C.P.M) (pk : PK C.P) (ivpre : BitVec 128) : BitVec 128 := (H ⟨.H4, C.zH4 ivpre (lblH C H pk)⟩).setWidth _
def uhH (C : Ctx) (H : Fn C.P.M) (iv : BitVec 128) : BitVec (3 * C.P.lam) := if C.P.em then 0 else (H ⟨.H0, toBits iv⟩).setWidth _
theorem ev_uhash (C : Ctx) (H iv f) : (C.uhash iv).ev H f = f (uhH C H iv) := by unfold Ctx.uhash uhH; split <;> rfl
def Rooted (C : Ctx) (H : Fn C.P.M) (pk : PK C.P) (pub : C.Pub) : Prop :=
  ∃ r, comsOf C (uhH C H (ivH C H pk pub.ivpre)) (ivH C H pk pub.ivpre) r = pub.coms

open Classical in
theorem ev_look (C : Ctx) (H pk pub f) : (look C pk pub).ev H f =
    if Rooted C H pk pub then (keySearch C pk).ev H fun s => f ([], s) else f ([], []) := by
  simp only [look, Ctx.label, Prog.ev_bind, Ctx.ev_hash, ev_uhash]
  by_cases h : Rooted C H pk pub
  · rw [ite_eq_left h, ite_eq_left (by exact h)]; simp only [Prog.ev_bind, Prog.ev_pure]
  · rw [ite_eq_right h, ite_eq_right (by exact h)]; rfl

theorem fresh_rooted (C : Ctx) (H k pk) (F : C.Presig → Rat) (x) (h : ∀ p, Rooted C H pk p.pub → F p = x) :
    (C.freshPresig k pk).ev H F = x := by
  simp only [Ctx.freshPresig, Ctx.preSign, Ctx.label, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_bits, Ctx.ev_hash, ev_uhash, Prog.ev_pure]
  rw [← avg_const (α := C.Key) x]; refine avg_congr fun r => ?_
  rw [← avg_const (α := BitVec 128) x]; refine avg_congr fun ivpre => ?_
  refine (congrArg _ (funext fun com => (congrArg _ (funext fun hs => h _ ⟨r, rfl⟩)).trans (Prog.ev_const ..))).trans (Prog.ev_const ..)

theorem rootSearch_prob (C : Ctx) (strong) : probQROM (C.qPreGame strong (rootSearch C)) =
    probROM (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])) := prob_eq_classical fun H => by
  simp only [Ctx.qPreGame, rootSearch, QProg.run, runK_ofProg_bind, Prog.ev_bind (p := C.keyGen), QProg.simulate, QProg.bind_assoc, via_sim,
    via_then, Ctx.preOracles, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure]
  refine congrArg _ (funext fun kp => fresh_rooted C H _ _ _ _ fun p hp => ?_)
  rw [ev_look, ite_eq_left hp]
  simp only [isFresh_nil, Bool.and_true]

theorem look_count {C ε} (h : Fine C ε) (pk pub t) : (look C pk pub).AtMost (S := C.O) (hasTag t) (2 ^ 33) := by
  refine Prog.AtMost.mono (n := tg .Hlbl t + (tg .H4 t + (tg .H0 t + 2 ^ 32))) ?_ (by cases t <;> simp [tg])
  refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => ?_
  split
  · exact (keySearch_count h pk t).map _
  · trivial

theorem rootSearch_bounded {C ε} (h : Fine C ε) : C.QPreBounded (rootSearch C) (2 * C.P.M * 2 ^ 33) 0 1 := fun pk =>
  ⟨fun t => QProg.atMost_query.2 ⟨nofun, fun _ => via_count (look_count h pk _ t)⟩,
    QProg.atMost_query.2 ⟨nofun, fun _ => via_silent _⟩, QProg.atMost_query.2 ⟨fun _ => Nat.le_refl _, fun _ => via_silent _⟩⟩

theorem opened_rare (C : Ctx) (δ uh iv keys) (g : C.Key → List (List C.Com)) :
    avg (fun coms : Vector C.Com C.P.tau => ind (∃ r, g r = C.openedComs δ coms (C.leaves uh iv keys))) ≤ 2 ^ C.P.lam / 2 ^ (C.P.ncom * C.P.tau) := by
  have := avg_ind_le_length (p := fun coms : Vector C.Com C.P.tau => ∃ r, g r = C.openedComs δ coms (C.leaves uh iv keys))
    (Enum.elems.map fun r : C.Key => Vector.ofFn fun i : Fin C.P.tau => ((g r).getD i []).getD (C.idx δ i) 0) (by
      rintro coms ⟨r, e⟩
      refine List.mem_map.2 ⟨r, Enum.complete r, ?_⟩
      ext i hi
      have : C.idx δ i < C.P.N i := BitVec.isLt _
      simp [e, openedComs_leaves, this, Vector.getD])
  rw [List.length_map, card_vector, card_bitVec, ← Nat.pow_mul] at this
  have c : (Enum.elems : List C.Key).length = 2 ^ C.P.lam := card_bitVec _
  simpa [c] using this

/-- No classical call, and `P` at every leaf. -/
def Mute {d} (P : α → Prop) : QProg S m d α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Mute P (k i)
  | .query _ _ => False
  | .measure _ k => ∀ r, Mute P (k r)
  | .gate _ _ k | .qquery _ _ _ k => Mute P k

theorem askBits_mute {P : α → Prop} (q n) (k : Bits → QProg S m 2 α) (h : ∀ l, Mute P (k l)) : Mute P (askBits q n k) := by
  induction n generalizing k with
  | zero => exact h _
  | succ n ih => exact fun b => ih _ fun l => h _
theorem via_mute (p : Prog (RO m) α) : Mute (fun _ => True) (viaRegister (S := S) p) := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact askBits_mute _ _ _ fun l => ih _
theorem mute_ov {d P} {p : QProg S m d α} (h : Mute P p) (g : Prog.Handler S S' σ) (ov ov' s) (e : ov s = ov' s) :
    p.simulate g ov s = p.simulate g ov' s := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.simulate, fun i => ih i (h i)]
  | query q k ih => exact h.elim
  | gate U _ k ih => simp only [QProg.simulate, ih h]
  | measure b k ih => simp only [QProg.simulate, fun i => ih i (h i)]
  | qquery x put _ k ih => simp only [QProg.simulate, ih h, e]

theorem rootSearch_pk (C : Ctx) (hl : C.P.sigLen ≠ 0) (strong pk) :
    probQROM (pkAdv C strong (rootSearch C) 1 pk) ≤ 2 ^ C.P.lam / 2 ^ (C.P.ncom * C.P.tau) := by
  obtain ⟨L, _, _, a, _⟩ := exists_list (pkAdv C strong (rootSearch C) 1 pk) (pkAdv C strong (rootSearch C) 1 pk) 0
  rw [probQROM_eq a]; clear a
  refine Es_le fun H => ?_
  simp only [pkAdv, QProg.run, QProg.runK_unif, runK_ofProg_bind]
  refine avg_le fun s => Prog.ev_le _ _ fun a => Prog.ev_le _ _ fun b => ?_
  generalize (fun k' => _ : C.Key → Bool) = sel
  have key : ∀ (t : Single.Token C × C.QRec), (overwrite C (C.overrideCap sel { recs := [t.2] })
      (Quantum.play C strong (rootSearch C) pk [fixed C t.1])).run H (qinit _) b2r ≤ ind (Rooted C H pk t.1.1.pub) := fun t => by
    rw [Sim.run_overwrite]
    generalize hH : ovr (C.overrideCap sel { recs := [t.2] }) H = H'
    have same : ∀ tag inp, tag ≠ .H5 → H' ⟨tag, inp⟩ = H ⟨tag, inp⟩ := fun tag inp e => by
      simp [← hH, ovr, Ctx.overrideCap, Ctx.override, e]
    have R : Rooted C H' pk t.1.1.pub = Rooted C H pk t.1.1.pub := by
      simp only [Rooted, ivH, lblH, uhH, same _ _ (show Tag.H4 ≠ .H5 by decide), same _ _ (show Tag.H0 ≠ .H5 by decide),
        same _ _ (show Tag.Hlbl ≠ .H5 by decide)]
    by_cases h : Rooted C H pk t.1.1.pub
    · rw [ind_true h]; exact Rat.le_trans ((run_QF H' _ b2r_range).le _) (qnorm_init_le _)
    rw [ind_false h, ← R] at *
    have sim : ∀ (hd : Prog.Handler C.PreSig C.O (Live C)) (s : Live C) (p : Prog C.O (Bits × Bits)), s.prog = [] →
        (viaRegister (S := C.PreSig) p).simulate hd (fun s q => s.prog.lookup q) s = viaRegister (p.bind fun a => .pure (a, s)) := fun hd s p e => by
      rw [← via_sim hd]; exact mute_ov (via_mute p) _ _ _ _ (by rw [e]; rfl)
    simp only [Quantum.play, Quantum.online, rootSearch, QProg.simulate, Quantum.oracles, QProg.ofProg_pure, QProg.pure_bind, QProg.run]
    rw [sim _ _ _ rfl, via_then, bind_assoc', Prog.ev_bind, ev_look, ite_eq_right (by exact h)]
    have : Signature.parse C.P [] = none := Signature.parse_eq_none.2 (Ne.symm hl)
    simp [Quantum.wins, Ctx.verifyBits', this, b2r]
  show QProg.run H _ _ b2r ≤ _
  simp only [Quantum.simGame, vec, QProg.run, runK_ofProg_bind, Prog.ev_bind, Prog.ev_pure]
  refine Rat.le_trans (Prog.ev_mono _ _ fun t => key t) ?_
  simp only [simToken, bind_eq, pure_eq, lift_bind, lift_pure, Prog.ev_bind, Prog.ev_pure]
  refine Prog.ev_le _ _ fun ans => ?_
  have back : ∀ {β : Type} (p : Prog C.O β), (p.lift C.sprRO).lift C.sprAnswer = p := fun p =>
    (lift_lift (S := C.O) (S' := C.SprSig) _ _ p).trans ((congrArg (fun g => p.lift (S := C.O) g)
      (funext fun q => lift_ask (S := C.SprSig) C.sprAnswer (.ro q))).trans (lift_id p))
  simp only [back, Ctx.label, Ctx.ev_hash]
  refine Prog.ev_le _ _ fun o => ?_
  simp only [simDraft, bind_eq, pure_eq, Prog.ev_bind, Prog.ev_vec_bits (n := C.P.ncom)]
  refine Rat.le_trans (avg_mono fun coms => ?_) (opened_rare C (Single.openingOf C ans) (uhH C H (ivH C H pk o.1)) (ivH C H pk o.1)
    (C.openedKeys (ivH C H pk o.1) (Single.openingOf C ans) o.2) (comsOf C (uhH C H (ivH C H pk o.1)) (ivH C H pk o.1)))
  refine Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ =>
    Prog.ev_le _ _ fun _ => ?_
  simp only [Ctx.ev_hash, ev_uhash]
  exact Prog.ev_le _ _ fun _ => Prog.ev_le _ _ fun _ => Rat.le_refl

theorem mute_halt {C : Ctx} {d P} {p : QProg C.PreSig C.P.M d α} (h : Mute P p) (j n) : Mute (· = false) (haltAt C j p n) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h
theorem mute_sim {d} {p : QProg S m d Bool} (h : Mute (· = false) p) (g : Prog.Handler S S' σ) (ov s) :
    Mute (· = false) ((p.simulate g ov s).bind (.pure ·.1)) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h
theorem mute_probe {d} {p : QProg (RO m) m d Bool} (h : Mute (· = false) p) (B) : (probe B p).Always (· = false) := by
  induction p with
  | pure a => cases h; rfl
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact h.elim
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h
theorem always_lift {d P} {p : QProg S m d α} (h : p.Always P) (g : (q : S.Q) → Prog S' (S.R q)) : (p.lift g).Always P := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact Lift.always_after fun r => ih r (h r)
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h
theorem always_zero {d} {p : QProg (RO m) m d Bool} (h : p.Always (· = false)) : probQROM p = 0 := by
  have : ∀ H ψ, p.runK H ψ (fun a χ => b2r a * qnorm χ) = 0 := fun H ψ => by
    induction p generalizing ψ with
    | pure a => cases h; simp [b2r]
    | unif n k ih => simp only [QProg.runK_unif, fun i => ih i (h i), avg_const]
    | query q k ih => exact ih _ (h _) _
    | gate U _ k ih => exact ih h _
    | measure b k ih => simp only [QProg.runK_measure, fun i => ih i (h i), Rat.add_zero]
    | qquery x put _ k ih => exact ih h _
  exact (prob_eq_classical (q := .pure false) fun H => this H _).trans rfl

theorem rootSearch_prp (C : Ctx) : prpSum C (rootSearch C) 1 = 0 := by
  have z : ∀ w J, C.advQPRP (1 / 2 ^ 14) (prpAdv C (rootSearch C) 1 w 0 J) = 0 := fun w J => by
    have t : ∀ k pk x, (test C w (rootSearch C) 1 0 k pk x).Always (· = false) := fun k pk x => Lift.always_after fun ps => by
      obtain ⟨p, e⟩ := List.length_eq_one_iff.1 (Vector.length_toList (xs := ps))
      rw [e]
      exact mute_probe (mute_sim (mute_halt (via_mute _) _ _) _ _ _) _
    have u : (prpAdv C (rootSearch C) 1 w 0 J).Always (· = false) := by
      unfold Quantum.prpAdv
      exact Lift.always_after fun kp => Lift.always_after fun x => always_lift (S := C.O) (t _ _ _) _
    have r : C.qPrpReal (prpAdv C (rootSearch C) 1 w 0 J) = 0 := always_zero <| Lift.always_after fun k => always_lift u _
    have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 + 1 / 2 ^ 14 by decide +kernel) (show 0 ≤ C.qPrpIdeal (prpAdv C (rootSearch C) 1 w 0 J) from probQROM_nonneg _)
    simp only [Ctx.advQPRP, r]; grind
  simp only [prpSum, Final.sumTo_eq, List.range_one, lsum_cons, lsum_nil, z, Rat.add_zero, lsum_zero]

theorem treeNeeded : TreeNeeded := fun s T b hT he => by
  have h := fine s T b hT
  have w : 1 - (1 / 2) ^ 4096 ≤ probQROM ((faest s T b).qPreGame false (rootSearch _)) := by rw [rootSearch_prob]; exact keySearch_wins h
  have n : 44 * ((faest s T b).P.lam : Rat) * (2 ^ (faest s T b).P.lam / 2 ^ ((faest s T b).P.ncom * (faest s T b).P.tau) +
      stat (faest s T b) (2 * (faest s T b).P.M * 2 ^ 33) 1) + 9 / 10 < 1 - (1 / 2) ^ 4096 := by
    simp only [stat, show (faest s T b).P = s.params from rfl]; clear w h hT he T; cases s <;> decide +kernel
  have p := rootSearch_pk (faest s T b) (by show s.params.sigLen ≠ 0; cases s <;> decide) false
  refine ⟨_, _, rootSearch_bounded h, fun _ _ => via_unitary _, ?_⟩
  rw [rootSearch_prp]
  generalize faest s T b = C at *
  have k : keyTerms C false (rootSearch C) 1 ≤ 2 ^ C.P.lam / 2 ^ (C.P.ncom * C.P.tau) := by
    simp only [keyTerms, he, Ctx.advQPrg, Bool.false_eq_true, ite_false, Rat.add_zero]
    have a : probQROM ((QProg.ofProg C.keyGen).bind fun (_, pk) => pkAdv C false (rootSearch C) 1 pk) ≤ 2 ^ C.P.lam / 2 ^ (C.P.ncom * C.P.tau) := by
      rw [probQROM_keyGen]; exact expect_le _ fun kp => p _
    have c := Rat.le_trans (probQROM_nonneg _) a
    have d := Rat.mul_nonneg (show (0 : Rat) ≤ 1 + 1 / 2 ^ 10 by decide +kernel) (probQROM_nonneg ((QProg.ofProg (bits _)).bind fun x =>
      (QProg.ofProg (bits _)).bind fun y => pkAdv C false (rootSearch C) 1 ⟨x, y⟩))
    clear w n p h; grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right (c := stat C (2 * C.P.M * 2 ^ 33) 1).2 k)
    (Rat.mul_nonneg (show (0 : Rat) ≤ 44 by decide) (Rat.natCast_nonneg (a := C.P.lam)))
  clear k p h; grind

end Faest.Quantum.Sanity
