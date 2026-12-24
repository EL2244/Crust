import Rime.Turns.Proof.Numbers
import Rime.Turns.Witness.Statement
import Rime.Witness.Stock.Live
/-! # Rime in turns: the proofs of the witnesses -/
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Turns.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Live.Sign Rime.Bound Rime.Witness.Stock
open Rime.Masked (setting)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {quorum : Bool}
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
theorem unexcused (h : #W.C < T) (msg x) : ¬ (signer ρ W T form quorum).Released [] msg x := by
  cases quorum
  · rintro ⟨_, _, _, _, ⟨_, h⟩, _⟩; cases h
  · refine fun q : T ≤ _ => (h.trans_le (q.trans (card_le_card fun j hj => ?_))).false
    simpa [Approved] using hj
theorem live (h : ρ ∈ allowed) : ρ ∈ liveRows := h
set_option maxRecDepth 100000 in
theorem met : Met := fun ρ h l hl T a _ form quorum =>
  let ⟨y⟩ := cases ρ (live h) l hl
  ⟨M.Wd y.C y.h 99, y.card, ⟨by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num⟩,
    metBy (y := M.Y0 y) ((M.rowed_live ρ (live h)).fit ..) (signer ρ _ T form quorum) (unexcused (y.card.trans_lt (hl.trans_le a)))
      ⟨y.C', y.part⟩ y.honest y.sub⟩
open Rime.Bound.Idle in
theorem idle : Idle := fun ρ h l hl T _ _ form quorum => by
  obtain ⟨y⟩ := cases ρ (live h) l hl
  have f := (M.rowed_live ρ (live h)).fit y.C y.h
  let W : World ρ.n := { toyWorld ρ.n y.C y.h (fun _ _ _ _ => 0) with qG := 1, qRun := 5, qOff := 2 ^ 94, qC := 2 ^ 68, qS := 2 ^ 64 }
  let U : PieceSet (setting ρ W) := ⟨y.C', y.part⟩
  obtain ⟨i, e⟩ := lead_some (G := setting ρ W) f.one f.le U
  let o : Forgery (setting ρ W) := junk _ (0, [], [])
  refine ⟨W, y.card, ⟨le_rfl, le_rfl, le_rfl, by show 5 ≤ _; norm_num⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, U, i,
    ⟨y.honest, y.sub, e, by show 5 ≤ _; norm_num, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    fun _ => .ret o, fun _ => trivial, fun _ => trivial, fun strong => ?_⟩
  intro ε
  have box (j) : Only None Any (boxStage (T := T) (form := form) (quorum := quorum) U i 0 (fun _ => .ret o) j) :=
    run_quiet (P := Any) (Core.Many.toIdeal U) Any j ((only_sample _).bind fun _ _ => trivial) (fun j => run_quiet (P := Any) (Share.toSums U) Any j
      ((only_sample _).map fun _ _ => trivial) (fun j => run_quiet (down form U quorum) Any j (by cases quorum <;> trivial)
        (dealt_only U i 0 o) fun _ _ _ _ => by cases quorum <;> trivial) fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
  obtain ⟨m, s⟩ := hardBox (frame ρ W 480) (weakEnd form quorum) box
  have p0 : power ≠ 0 := by unfold power; norm_num
  have m' : mlweAdv ρ.dist.exact (mlweDistinguisher (T := T) (form := form) (quorum := quorum) U i 0 fun _ => .ret o) = 0 :=
    le_antisymm ((Rime.mlweAt_eq _ _).symm.trans_le m) (abs_nonneg _)
  have s' : stmsisAdv (selfTargetSolver (T := T) (form := form) (quorum := quorum) U i 0 fun _ => .ret o) = 0 :=
    le_antisymm ((selfTarget_eq _).symm.trans_le s) ENNReal.toReal_nonneg
  have en : endTerm (T := T) (form := form) (quorum := quorum) U i 0 (fun _ => .ret o) ε ≤ 0 :=
    (min_le_left _ _).trans (by rw [s', Real.zero_rpow p0])
  have g : 0 ≤ (if weakEnd form quorum then 1 else (flip ρ : ℝ) / 1000) := by split_ifs <;> positivity
  have k (j l) : ccaAdv W.kem (kemDistinguisher (T := T) (form := form) (quorum := quorum) U i 0 strong (fun _ => .ret o) j l) = 0 :=
    (cca_eq _ _).symm.trans ((Tool.Hyb.cca_late _ _ _ _ _).trans (kem_zero U i 0 o _ j l))
  have pr (κ) : prfAdv W.prf (prfDistinguisher (T := T) (form := form) (quorum := quorum) U i 0 strong (fun _ => .ret o) κ) = 0 :=
    (prf_eq _ _).symm.trans (prf_zero' U i 0 o _ κ)
  have id (l) : namedRndAdv W.identity (identityForger (T := T) (form := form) (quorum := quorum) (fun _ => .ret o) l) = 0 := host_zero o l
  have ms : msisAdv (msisSolver (T := T) (form := form) (quorum := quorum) U i 0 fun _ => .ret o) = 0 := (msis_eq _).symm.trans (msis_zero' U i 0 o)
  have e5 : ε ≤ 8 / 2 ^ 128 := by
    have t : (ρ.t : ℝ) ≤ 5 := by have := (allowed_sizes ρ h).1; exact_mod_cast (by omega : ρ.t ≤ 5)
    unfold ε unit; push_cast; linarith only [t]
  have q : ((W.qRun : ℕ) : ℝ) = 5 := by show ((5 : ℕ) : ℝ) = 5; norm_num
  have z := mul_nonpos_of_nonneg_of_nonpos g en
  rw [show W.qG = 1 from rfl, sum_range_one, runTerms, q]
  rw [sum_eq_zero fun j _ => sum_eq_zero fun l _ => k j l, sum_eq_zero fun l _ => id l]
  simp only [pr, m', ms, sum_const_zero, Real.zero_rpow p0, ite_self]
  linarith only [e5, z]

/-! ## Steps at a table -/
variable (v : Answers ρ W T) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room)
def under : Handler (Masked.signer ρ W) | .h x => v (.h (.base x)) | .f y => v (.f y) | .own u => v (.own u) | .pair j u => v (.pair j u)
theorem fixed_rime (x s) : fixed v (rime g a room x s) =
    (fixed (under v) (Masked.step g a room x s.base)).map fun r => (r.1, { s with base := r.2.1 }, r.2.2) := by
  rw [rime, Hop.fixed_map, Sign.fixed_via v (v := under v) fun x => by cases x <;> rfl]
theorem mem_rime {x s r} (h : r ∈ (fixed (under v) (Ctl.M.stepWith g a .all room x s.base)).support) :
    (r.1, { s with base := r.2.1 }, r.2.2) ∈ (fixed v (rime g a room x s)).support := by
  rw [fixed_rime]; rw [Ctl.same.2] at h; exact (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
def keyAt (j p : Fin ρ.n) (ap : Dig) : Key := B.take 32 (v (.pair j (.tag (4 + number (G := setting ρ W) p) ap)) : B 80)
def gateAt (S : Signers ρ T) (c : Masked.Session ρ W) : Gate ρ W T := ⟨g.gid, c.mu, c.ssid, a.i, S, c.S,
  fun p => if p.1 ∈ (S.1 \ c.S.1).erase a.i then keyAt v p p (v (.h (.approval g.gid c.mu))) else 0⟩
theorem ev_derived (S c) : Sign.ev v (derived g a S c) = gateAt v g a S c := by
  simp only [derived, Sign.ev_bind, Sign.ev_each, Sign.ev_pure, gateAt]
  congr 1; funext p; split_ifs <;> rfl
theorem xor_xor {n : ℕ} (x y : B n) : xor (xor x y) y = x := by funext i; exact Fin.ext (by simp [xor])
theorem xor_zero {n : ℕ} (x : B n) : xor x 0 = x := by funext i; exact Fin.ext (by simp [xor])
theorem val_opens (u salt) : (v (.h (.base (.commit g.gid a.i (Sign.M.val (under v) g a u salt).sd)))).1 = (Sign.M.val (under v) g a u salt).commit := by
  unfold Sign.M.val Masked.values
  rw [Sign.ev_bind, Sign.ev_bind, Sign.ev_bind, Sign.ev_bind, Sign.ev_pure]; rfl
theorem revealed {u Wk cms sum ctx M s r} (h : r ∈ (fixed (under v) (Masked.step g a room (.reveal u Wk cms sum ctx M) s)).support) {sd}
    (e : r.1 = some sd) : a.i ∈ Wk.1 ∧ (v (.h (.base (.commit g.gid a.i sd)))).1 = cms a.i ∧ ∃ k ct, k.1 = u ∧
      r.2.1.other = some (k, some ⟨Wk, Sign.ev (under v) (digest Masked.fips g.pk (format ctx M)), ct, cms, sum⟩) := by
  rw [Masked.step] at h
  split at h
  swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; cases e
  split_ifs at h with c
  swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; cases e
  rw [Hop.fixed_bind, fixed_noDraw _ (Sign.M.nd_values g a u _), PMF.pure_bind] at h
  dsimp only at h
  split_ifs at h with d
  swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; cases e
  rw [fixed_noDraw _ (by exact nd_bind (nd_digest (fun _ => nd_call _) _ _) fun _ => nd_bind (nd_call _) fun _ => trivial), PMF.mem_support_pure_iff] at h
  simp only [Sign.ev_bind, Sign.ev_pure] at h
  split_ifs at h
  swap; · subst h; cases e
  subst h; cases e
  refine ⟨c.2.1, Eq.trans ?_ d.symm, _, _, c.1, rfl⟩
  exact val_opens v g a u _
theorem opens : Opens := fun ρ W T form g a v room u S Wk cms sum ctx M s y s' n h => by
  rw [step] at h
  by_cases c : Wk.1 ⊆ S.1
  swap; · rw [if_neg c] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  rw [if_pos c, Hop.fixed_bind, fixed_rime, PMF.bind_map, PMF.mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  rcases e : r.1 with _ | sd
  · simp only [comp, e] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  obtain ⟨m, cm, k, ct, ku, o⟩ := revealed v g a room hr e
  simp only [comp, e, o] at h
  have keys (a' : Fin ρ.n → Share (setting ρ W)) (v' : Fin ρ.n → Answers ρ W T) (ak : Fin ρ.n → Fin ρ.n → Key)
      (H : ∀ p ∈ S.1 \ Wk.1, (a' p).i = p ∧ (∀ x, v' p (.h x) = v (.h x)) ∧ (∀ x, v' p (.f x) = v (.f x)) ∧ (∀ z, v' p (.pair a.i z) = v (.pair p z)) ∧
        ∃ room' t r, (some (ak p), r) ∈ (fixed (v' p) (step form g (a' p) room' (.approve Wk ctx M) t)).support) :
      (⟨g.gid, Sign.ev (under v) (digest Masked.fips g.pk (format ctx M)), ct, a.i, S, Wk, (ak · a.i)⟩ : Gate ρ W T) =
        gateAt v g a S ⟨Wk, Sign.ev (under v) (digest Masked.fips g.pk (format ctx M)), ct, cms, sum⟩ := by
    unfold gateAt; congr 1; funext p
    obtain ⟨e₁, e₂, e₃, e₄, room', t, r', hp⟩ := H p p.2
    have ne : p.1 ≠ a.i := fun q => (mem_sdiff.1 p.2).2 (q ▸ m)
    rw [if_pos (mem_erase.2 ⟨ne, p.2⟩)]
    rw [step] at hp
    split_ifs at hp
    swap; · cases (PMF.mem_support_pure_iff ..).1 hp
    rw [fixed_noDraw _ (by exact nd_bind (nd_digest (fun _ => nd_call _) _ _) fun _ => nd_bind (nd_call _) fun _ => nd_bind (nd_each _ _ fun _ => nd_ite _ (noDraw_key _ _ _) trivial) fun _ => trivial), PMF.mem_support_pure_iff] at hp
    simp only [Sign.ev_bind, Sign.ev_pure, Sign.ev_each, Prod.mk.injEq, Option.some.injEq] at hp
    have dg : Sign.ev (v' p) (digest fips g.pk (format ctx M)) = Sign.ev (under v) (digest Masked.fips g.pk (format ctx M)) := by
      unfold digest
      rw [Sign.ev_bind, Sign.ev_bind, Sign.ev_bind, Sign.ev_bind, Sign.ev_pure, Sign.ev_pure]
      exact congrArg _ ((e₃ _).trans (congrArg (fun x => v (.f (take 64 x ++ _))) (e₃ _)))
    rw [hp.1]; dsimp only; rw [if_pos m, dg, e₁]
    exact congrArg (B.take 32) ((e₄ _).trans (congrArg (fun x => (v (.pair p (.tag _ x)) : B 80)) (e₂ _)))
  cases form
  · rw [if_pos rfl, fixed_noDraw _ (by exact nd_bind (nd_bind (noDraw_derived _ _) fun _ => nd_call _) fun _ => trivial), PMF.mem_support_pure_iff] at h
    simp only [Sign.ev_bind, Sign.ev_pure, Prod.mk.injEq, Option.some.injEq] at h
    rw [ev_derived] at h
    obtain ⟨rfl, rfl, -⟩ := h
    refine ⟨k, _, o, nofun, fun a' v' ak H => ⟨fun _ => Eq.trans ?_ cm, fun _ _ => rfl⟩⟩
    congr 6
    rw [keys a' v' ak H]; exact xor_xor sd _
  · rw [if_neg (by decide)] at h
    obtain ⟨⟩ := (PMF.mem_support_pure_iff ..).1 h
    refine ⟨k, _, o, fun _ => by rw [xor_zero]; exact cm, fun a' v' ak H => ⟨nofun, fun room' sd' => ?_⟩⟩
    unfold step; dsimp only; rw [o]; dsimp only
    rw [if_pos ku, Hop.fixed_bind, fixed_noDraw _ (noDraw_derived _ _), PMF.pure_bind, ev_derived, ← keys a' v' ak H, if_pos (by intro _; rfl)]

/-! ## Runs in toy worlds -/
section
variable {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {Qs : ℕ}
def sess : (x : Point ρ W T) → x.Ans | .base x => M.sess x | .approval .. => 0 | .gate x => if x.keys = 0 then 1 else 0
theorem sess_support (x : Point ρ W T) : sess x ∈ x.law.support := by
  cases x; exacts [M.sess_support _, mem_unif _, mem_unif _]
def hand : Answers ρ W T | .h x => sess x | .f y => Sign.hash y | .own u => W.prf.use 0 u | .pair _ u => W.prf.use 0 u
theorem under_hand : under (hand : Answers ρ W T) = M.hand := by funext x; cases x <;> rfl
theorem mem_hand {g : Group (setting ρ W)} {a room x o used} {S : Option (Signers ρ T)} {y b n}
    (h : (y, b, n) ∈ (fixed M.hand (Ctl.M.stepWith g a .all room x o)).support) :
    (y, (⟨b, used, S⟩ : Link ρ W T), n) ∈ (fixed hand (rime g a room x ⟨o, used, S⟩)).support :=
  mem_rime hand g a room (s := ⟨o, used, S⟩) (r := (y, b, n)) (by rw [under_hand]; exact h)
theorem key_zero (j p ap) : keyAt (hand : Answers ρ (M.Wd C h Qs) T) j p ap = 0 := by
  funext i; simp [keyAt, hand, Prf.use, M.F, liftF, toyF, Block.cut, B.take, B.slice]
variable (g : Group (setting ρ (M.Wd C h Qs))) (a : Share (setting ρ (M.Wd C h Qs)))
theorem gate_zero (S : Signers ρ T) (c) : gateAt hand g a S c = ⟨g.gid, c.mu, c.ssid, a.i, S, c.S, 0⟩ := by
  unfold gateAt; congr 1; funext p; split_ifs; exacts [key_zero .., rfl]
def shown (form : Form) : Seed := if form = .gates then 1 else 0
theorem zero_xor {n : ℕ} (x : B n) : xor 0 x = x := by funext i; exact Fin.ext (by simp [xor])
theorem reveal_mem (u o used S₀) (S : Signers ρ T) (Wk) (sub : Wk.1 ⊆ S.1) (hi : a.i ∈ Wk.1) : let c := M.content M.hand g Wk 0 0 (msgOf false)
    (some (shown form), (⟨⟨o, some ((u, 0), some c)⟩, used, some S⟩ : Link ρ _ T), [.bind Wk c.ssid (format [] (msgOf false))]) ∈
      (fixed hand (step form g a free (.reveal u S Wk 0 0 [] (msgOf false)) ⟨⟨o, some ((u, 0), none)⟩, used, S₀⟩)).support := by
  intro c
  rw [step, if_pos sub]
  refine Sign.mem_bind (mem_hand (M.reveals M.hand g a .all free u 0 o none Wk 0 0 _ (fun _ => rfl) hi
    (fun _ => (M.val_cm ..).symm) fun _ _ => rfl)) (mem_ev ?_)
  cases form
  · simp only [if_true, Sign.ev_bind, Sign.ev_pure, M.val_sd, zero_xor]
    rw [ev_derived, gate_zero]; simp [H, hand, sess, shown]; exact ⟨rfl, rfl⟩
  · simp only [reduceCtorEq, if_false, Sign.ev_bind, Sign.ev_pure, M.val_sd, zero_xor, shown]; rfl
theorem sign_mem {u o used c sd ak r} {S : Signers ρ T} (k : form = .tags → ak = 0)
    (h : r ∈ (fixed hand (rime g a free (.sign u sd) ⟨⟨o, some ((u, 0), some c)⟩, used, some S⟩)).support) :
    r ∈ (fixed hand (step form g a free (.sign u sd ak) ⟨⟨o, some ((u, 0), some c)⟩, used, some S⟩)).support := by
  cases form
  · exact h
  · show r ∈ (fixed hand (ite _ _ _)).support
    rw [if_pos rfl]
    refine Sign.mem_bind (mem_ev (ev_derived ..)) ?_
    rw [gate_zero, k rfl, if_pos (by intro _; rfl)]; exact h
theorem commit_mem (row : M.Rowed ρ) : let u : Dig := M.hand (W := M.Wd C h Qs) (.h (.handle 0)); let x := M.val M.hand g a u 0
    (some (x.commit, fun k => (cellOf (Common.image g.A ((x.nonce k).getD 0))).wrap + x.pad k, u),
      (⟨⟨some u, some ((u, 0), none)⟩, true, none⟩ : Link ρ _ T), [.offer, .commit]) ∈
      (fixed hand (step form g a free (.commit u 0) ⟨⟨some u, none⟩, false, none⟩)).support := by
  intro u x
  rw [step, if_neg Bool.false_ne_true]
  have := mem_hand (T := T) (used := false) (S := none) (M.commits M.hand g a .all free ⟨rfl, rfl⟩ u 0 none 0 fun j => by rw [M.val_nonce g _ _ _ row.width]; rfl)
  rw [Hop.fixed_map, PMF.mem_support_map_iff]
  exact ⟨_, this, rfl⟩
theorem approve_mem (Wk : Workers ρ _) (hi : a.i ∉ Wk.1) (s) : (some 0, s, [approved (format [] (msgOf false))]) ∈
    (fixed (hand : Answers ρ _ T) (step form g a free (.approve Wk [] (msgOf false)) s)).support := by
  refine mem_ev ?_
  rw [step, if_pos ⟨hi, by decide⟩]
  simp only [Sign.ev_bind, Sign.ev_pure, Sign.ev_each]
  congr 2; funext j; split_ifs; exacts [key_zero .., rfl]
omit g a in
theorem session {g : Group (setting ρ (M.Wd C h Qs))} {a : Fin ρ.n → Share (setting ρ (M.Wd C h Qs))} (row : M.Rowed ρ) (S : Signers ρ T)
    (Wk : Workers ρ (M.Wd C h Qs)) (sub : Wk.1 ⊆ S.1) (ms ps : List (Fin ρ.n)) (nm : ms.Nodup) (np : ps.Nodup)
    (hm : ∀ i ∈ ms, (a i).i ∈ Wk.1 ∧ (a i).E = (fun _ => 0) ∧ i ∉ ps) (hp : ∀ i ∈ ps, (a i).i ∉ Wk.1) (m : Fin ρ.K) :
    ∃ l L u, Sign.Runs (T := signer ρ _ T form quorum) (step form) free hand g a (fun _ => ⟨⟨none, none⟩, false, none⟩) l L ∧
      (∀ z ∈ l, z.i ∈ ms ∨ z.i ∈ ps) ∧ l.length = 4 * ms.length + ps.length ∧ (∀ p ∈ ps, ∃ n, ⟨p, .approve Wk [] (msgOf false), some 0, n⟩ ∈ l) ∧
      ∀ j ∈ ms, (∃ r n, ⟨j, .commit u 0, some r, n⟩ ∈ l) ∧ (∃ n, ⟨j, .reveal u S Wk 0 0 [] (msgOf false), some (shown form), n⟩ ∈ l) ∧
        ∃ o n, ⟨j, .sign u 0 0, some o, n⟩ ∈ l ∧ (o m).isSome := by
  let Tn := signer ρ (M.Wd C h Qs) T form quorum
  let u : Dig := M.hand (W := M.Wd C h Qs) (.h (.handle 0))
  let x := M.content M.hand g Wk 0 0 (msgOf false)
  obtain ⟨L₁, r₁, e₁, -⟩ := Sign.Runs.phase (T := Tn) (st := step form) (ρ := free) (v := hand) (g := g) (a := a) ms nm
    (fun _ => ⟨⟨none, none⟩, false, none⟩) (fun _ => ⟨⟨some u, none⟩, false, none⟩) (fun _ => .offer) (fun _ => some u) (fun _ => [.offer])
    fun i _ => ⟨mem_hand (M.offers M.hand g (a i) .all free rfl none none 0), by simp⟩
  obtain ⟨L₂, r₂, e₂, -⟩ := Sign.Runs.phase (T := Tn) (st := step form) (ρ := free) (v := hand) (g := g) (a := a) ms nm
    L₁ (fun _ => ⟨⟨some u, some ((u, 0), none)⟩, true, none⟩) (fun _ => .commit u 0) (fun i => some _) (fun _ => [.offer, .commit]) fun i hi =>
      ⟨by rw [e₁ i hi]; exact commit_mem g (a i) row, by simp⟩
  obtain ⟨L₃, r₃, -, e₃⟩ := Sign.Runs.phase (T := Tn) (st := step form) (ρ := free) (v := hand) (g := g) (a := a) ps np
    L₂ L₂ (fun _ => .approve Wk [] (msgOf false)) (fun _ => some 0) _ fun i hi => ⟨approve_mem g _ Wk (hp i hi) _, by simp⟩
  obtain ⟨L₄, r₄, e₄, -⟩ := Sign.Runs.phase (T := Tn) (st := step form) (ρ := free) (v := hand) (g := g) (a := a) ms nm
    L₃ (fun _ => ⟨⟨some u, some ((u, 0), some x)⟩, true, some S⟩) (fun _ => .reveal u S Wk 0 0 [] (msgOf false)) (fun _ => some (shown form))
    (fun _ => [.bind Wk x.ssid (format [] (msgOf false))]) fun i hi => ⟨by
      rw [e₃ i (hm i hi).2.2, e₂ i hi]; exact reveal_mem g _ u _ true none S Wk sub (hm i hi).1, by simp⟩
  have s (i) (hi : i ∈ ms) := M.sign_ok .all g (a i) u 0 row.mem row.width (hm i hi).2.1 x false (ev_mu M.hand _ (fun _ => rfl) _ _) free (some u) 0
    (fun _ j => by simp only [M.pads]; split <;> simp [M.hand, M.sess, x, M.content]) m
  choose! r pts s using s
  obtain ⟨L₅, r₅, -, -⟩ := Sign.Runs.phase (T := Tn) (st := step form) (ρ := free) (v := hand) (g := g) (a := a) ms nm
    L₄ (fun _ => ⟨⟨some u, none⟩, true, some S⟩) (fun _ => .sign u 0 0) (fun i => some (r i)) (fun i => [.answer x.ssid (pts i)]) fun i hi => ⟨by
      rw [e₄ i hi]; exact sign_mem g _ (fun _ => rfl) (mem_hand (s i hi).1), by simp⟩
  refine ⟨_, L₅, u, r₁.append (r₂.append (r₃.append (r₄.append r₅))), fun z t => ?_, by simp only [List.length_append, List.length_map]; omega,
    fun p q => ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨p, q, rfl⟩)))⟩, fun j q =>
    ⟨⟨_, _, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨j, q, rfl⟩))⟩,
      ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨j, q, rfl⟩))))⟩,
      _, _, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨j, q, rfl⟩)))),
      (s j q).2.1⟩⟩
  simp only [List.mem_append, List.mem_map] at t
  rcases t with ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩ | ⟨i, q, rfl⟩
  exacts [.inl q, .inl q, .inr q, .inl q, .inl q]
end
section
variable {G : Setting} {S : Signer G} {k l e : Play (Call.Reply (T := S))}
theorem recovered_more {j : ℕ} {i} (h : (recovered (k ++ l))[j]? = some i) : (recovered (k ++ (l ++ e)))[j]? = some i := by
  rw [← List.append_assoc, show recovered (k ++ l ++ e) = recovered (k ++ l) ++ recovered e from List.filterMap_append,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem keyed_more (h : Keyed (k ++ l)) : Keyed (k ++ (l ++ e)) := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, fun i hi => ?_⟩
  obtain ⟨⟨n, rp, a, b⟩, c⟩ := h i hi
  rw [← List.append_assoc]
  refine ⟨⟨n, rp, ?_, List.mem_append_left _ b⟩, List.mem_append_left _ c⟩
  rw [show started (k ++ l ++ e) = started (k ++ l) ++ started e from List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
end
theorem honest_at {y : Toy} {i : Fin y.n} (h : ((List.finRange y.n).filter (· ∉ y.C))[i.val]? = some i) : (Live.honest y)[i.val]? = some i := by
  have e' : Live.honest y = (List.finRange y.n).filter (· ∉ y.C) := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  rw [e', h]
set_option synthInstance.maxSize 1024 in
theorem placed : ∀ ρ ∈ allowed, ∀ l < ρ.t, ∃ h : Fin ρ.n, h ∉ last ρ.n l ∧ #(last ρ.n l) = l ∧ (∀ T ≤ ρ.n, #(first ρ.n T) = T) ∧
    ∀ i ∉ last ρ.n l, ((List.finRange ρ.n).filter (· ∉ last ρ.n l))[i.val]? = some i := anyK (by decide +kernel) fun _ _ h => h
set_option maxRecDepth 100000 in
theorem runs : Runs := fun ρ hρ l hl T hT hN form quorum => by
  obtain ⟨h, hh, card, size, place⟩ := placed ρ hρ l hl
  have row := M.rowed_live ρ (live hρ)
  let C := last ρ.n l
  let y := rowToy ρ C h (M.F ρ)
  let Tn := signer ρ (M.Wd C h 99) T form quorum
  let S : Signers ρ T := ⟨first ρ.n T, size T hN⟩
  let Wk : Workers ρ (M.Wd C h 99) := ⟨first ρ.n ρ.t, size _ (hT.trans hN)⟩
  have sub : Wk.1 ⊆ S.1 := fun i hi => by simp only [Wk, S, first, mem_filter, mem_univ, true_and] at hi ⊢; omega
  let g : Group (setting ρ (M.Wd C h 99)) := group0 y
  let a (i : Fin ρ.n) : Rime.Held (setting ρ (M.Wd C h 99)) := held0 y i
  let ms := (List.finRange ρ.n).filter fun i => i ∈ Wk.1 ∧ i ∉ C
  let ps := (List.finRange ρ.n).filter fun i => i ∉ Wk.1 ∧ i ∉ C
  have nm : ms.Nodup := (List.nodup_finRange _).filter _
  have np : ps.Nodup := (List.nodup_finRange _).filter _
  have mm (i) : i ∈ ms ↔ i ∈ Wk.1 ∧ i ∉ C := by simp [ms]
  have mp (i) : i ∈ ps ↔ i ∉ Wk.1 ∧ i ∉ C := by simp [ps]
  have n5 : ρ.n ≤ 5 := (allowed_sizes ρ hρ).1.2.2
  have lm : ms.length ≤ 5 := (List.length_filter_le ..).trans (by simpa using n5)
  have lp : ps.length ≤ 5 := (List.length_filter_le ..).trans (by simpa using n5)
  let x := M.content M.hand g Wk 0 0 (msgOf false)
  let m : Fin ρ.K := ⟨0, row.pos⟩
  refine ⟨M.Wd C h 99, card, ⟨by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num, by show 99 ≤ _; norm_num⟩, fun c => ?_⟩
  obtain ⟨l, L, u, all, who, len, hap, hw⟩ := session (form := form) (quorum := quorum) (g := g) (a := fun i => (a i).toShare) row S Wk sub ms ps nm np
    (fun i hi => ⟨((mm i).1 hi).1, rfl, fun q => ((mp i).1 q).1 ((mm i).1 hi).1⟩) (fun i hi => ((mp i).1 hi).1) m
  have at₀ (j) (hc : j ∉ C) : (Live.honest y)[j.val]? = some j := honest_at (y := y) (place j hc)
  obtain ⟨s', go⟩ := Sign.Runs.whole (T := Tn) ⟨rfl, rfl, rfl⟩ (toyTable _ sess Sign.hash) a all (keyState (y := y) Tn) (fun z t => by
      have : z.i ∉ C := (who z t).elim (fun q => ((mm _).1 q).2) fun q => ((mp _).1 q).2
      exact ⟨by simp only [keyState, st, List.getElem?_map, at₀ _ this, Option.map_some]; rfl, rfl⟩)
    (fun i x => by rcases x with x | x | x | x <;> rfl) (fun _ => rfl) (by change 0 + _ < _; omega)
  let gates : Play (Call.Reply (T := Tn)) := ms.map fun j => ⟨.ora (.s (.gate ⟨g.gid, x.mu, x.ssid, j, S, Wk, 0⟩)), (1 : Seed)⟩
  have go' : Goes (toyTable Tn sess Sign.hash) answer s' gates s' := by
    unfold gates; generalize ms = q
    induction q with
    | nil => exact .nil _
    | cons j q ih => exact .cons (mem_ev (Prod.ext (if_pos rfl) rfl)) ih
  have rq := requests (y := y) (T := Tn) l
  have fin (P : Play (Call.Reply (T := Tn))) (at' : ∀ j ∉ C, (recovered P)[j.val]? = some j) (up : ∀ z ∈ l, z.whole ∈ P) (gt : ∀ z ∈ gates, z ∈ P) :
      Session P := by
    refine ⟨S, Wk, 0, 0, [], msgOf false, m, g.gid, x.mu, x.ssid, 0, 0, fun p hp hc => ?_, fun j hj hc => ?_⟩
    · obtain ⟨n, q⟩ := hap p ((mp p).2 ⟨(mem_sdiff.1 hp).2, hc⟩)
      exact ⟨p, 0, at' p hc, up _ q⟩
    · obtain ⟨⟨r, n, q₁⟩, ⟨n₂, q₂⟩, o, n₃, q₃, z⟩ := hw j ((mm j).2 ⟨hj, hc⟩)
      refine ⟨j, 0, u, 0, shown form, o, at' j hc, ⟨r, up _ q₁⟩, up _ q₂, up _ q₃, z, ?_⟩
      unfold shown; split_ifs
      · exact ⟨fun q => by have := congrFun q 0; simp at this, 1, by funext i; exact Fin.ext (by simp [xor]), gt _ (List.mem_map.2 ⟨j, (mm j).2 ⟨hj, hc⟩, rfl⟩)⟩
      · rfl
  exact ⟨_, plays_key (y := y) (row.fit ..) sess_support c (go.append go'), keyed_more (keyed_key (y := y) _ rq),
    fin _ (fun j hc => recovered_more ((congrArg (·[j.val]?) (recovered_key (y := y) _ rq)).trans (at₀ j hc)))
      (fun z q => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨z, q, rfl⟩)))
      fun z q => List.mem_append_right _ (List.mem_append_right _ q)⟩
theorem unapproved : Unapproved := fun ρ hρ T hT hN form => by
  obtain ⟨h, -, -, size, -⟩ := placed ρ hρ 0 (by have := (allowed_sizes ρ hρ).1; omega)
  have row := M.rowed_live ρ (live hρ)
  let W := M.Wd (∅ : Finset (Fin ρ.n)) h 99
  let S : Signers ρ T := ⟨first ρ.n T, size T hN⟩
  let Wk : Workers ρ W := ⟨first ρ.n ρ.t, size _ (hT.le.trans hN)⟩
  have sub : Wk.1 ⊆ S.1 := fun i hi => by simp only [Wk, S, first, mem_filter, mem_univ, true_and] at hi ⊢; omega
  have t := (allowed_sizes ρ hρ).1
  let i : Fin ρ.n := ⟨0, by omega⟩
  have hi : i ∈ Wk.1 := by simp only [Wk, first, mem_filter, mem_univ, true_and, i]; omega
  let g : Group (setting ρ W) := Sign.group fun _ => none
  let a : Share (setting ρ W) := Sign.share i
  let x := M.content M.hand g Wk 0 0 (msgOf false)
  obtain ⟨z, pts, s, hz, -⟩ := M.sign_ok .all g a 0 0 row.mem row.width rfl x false (ev_mu M.hand _ (fun _ => rfl) _ _) free none 0
    (fun _ j => by simp only [M.pads]; split <;> simp [M.hand, M.sess, x, M.content]) ⟨0, row.pos⟩
  have rv := M.reveals M.hand g a .all free 0 0 none none Wk 0 0 (msgOf false) (fun _ => rfl) hi (fun _ => (M.val_cm ..).symm) fun _ _ => rfl
  rw [M.val_sd] at rv
  refine ⟨W, g, a, hand, S, Wk, free, 0, 0, 0, [], msgOf false, ⟨⟨none, some ((0, 0), none)⟩, true, none⟩, shown form,
    ⟨⟨none, some ((0, 0), some x)⟩, true, some S⟩, _, 1, ⟨0, row.pos⟩, sess_support, reveal_mem g a 0 none true none S Wk sub hi, fun o ho => ?_,
    0, ⟨⟨none, some ((0, 0), some x)⟩, true, none⟩, _, z, _, mem_hand rv, mem_hand s, hz,
    fun l hl q => ?_⟩
  · cases form
    · unfold step at ho; dsimp only at ho
      rw [fixed_rime, under_hand, PMF.mem_support_map_iff] at ho
      obtain ⟨r, hr, rfl⟩ := ho
      have := M.no_sign M.hand g a free (0, 0) x none (fun _ => 1) (fun q => by
        have := congrFun (q i) 0
        simp [M.pads, x, M.content, hi, M.hand, M.sess, B.take, B.slice] at this) r hr
      rw [this]
    · unfold step at ho; dsimp only at ho
      rw [if_pos rfl, Hop.fixed_bind, fixed_noDraw _ (noDraw_derived _ _), PMF.pure_bind, ev_derived, gate_zero, if_neg fun q => ?_] at ho
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; rfl
      · have := congrFun (q ⟨⟨ρ.t, by omega⟩, by simp [S, x, M.content, Wk, first, hT]⟩) 0
        simp at this
  · refine (hT.trans_le (q.trans ((card_le_card fun j hj => ?_).trans_eq Wk.2))).false
    rcases (mem_filter.1 hj).2 with e | ⟨_, _, e⟩ | e
    exacts [(notMem_empty _ e).elim, hl _ e, hl _ e]
theorem claims : Claims := ⟨met, idle, runs, opens, unapproved⟩
end Rime.Turns.Witness
