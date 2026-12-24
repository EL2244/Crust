import Refine.Glaze.Statement.Steered
import Refine.Glaze.Proof.Steered.Rare
import Refine.Glaze.Proof.Reasons.Top
import Refine.Glaze.Proof.Reasons.Score
import Refine.Glaze.Proof.Game.Steer
/-! # Where the two rules of steering agree -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {α : Type}

/-- SampleInBall runs out on the answer. -/
def RunsOut (v : Out) : Prop := Common.sampleInBall v ∉ Common.Ball
attribute [local irreducible] Common.sampleInBall Fips204.ballAfter in
theorem ends_of (X : Fips204.Xof) (ct : Bytes) (h : ¬ RunsOut (X.out ct)) : (Fips204.sampleInBall Fips204.ml65 X Mldsa.used ct).isSome := by
  have tie (k : Fin 256) : Common.sampleInBall (X.out ct) k = (Fips204.ballAfter 49 (X.H ct) 256).1 k := by
    have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
      List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range']) fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
    unfold Common.sampleInBall Fips204.ballAfter
    rw [l]
    generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
    refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
    funext ⟨c, i⟩ j
    unfold Fips204.ballStep
    by_cases h : i < 256 ∧ j.val ≤ i
    · have e2 : X.out ct (Fin.ofNat 256 ((i - 207) / 8)) = X.H ct ((i - (256 - 49)) / 8) := congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
      simp only [if_pos h, e2]
    · simp only [h, if_false]
  obtain ⟨w1, ws⟩ := Fips204.ballStep_weight 49 (X.H ct) ((List.range' 8 (256 - 8)).map (X.H ct)) (fun _ => 0, 256 - 49) (by simp) (by simp) (by simp)
  replace w1 : ∀ k, ((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs ≤ 1 := by unfold Fips204.ballAfter; exact w1
  replace ws : ∑ k ∈ Finset.range 256, ((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs + (256 - 49) = (Fips204.ballAfter 49 (X.H ct) 256).2 := by
    unfold Fips204.ballAfter; exact ws
  unfold RunsOut Common.Ball at h
  rw [not_not, Finset.mem_filter] at h
  have cnt := h.2
  rw [← Fin.sum_univ_eq_sum_range fun k => ((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs, Finset.sum_congr rfl (g := fun k : Fin 256 =>
    if Common.sampleInBall (X.out ct) k ≠ 0 then 1 else 0) fun k _ => by have := w1 k; rw [tie]; split <;> omega, ← Finset.card_filter, cnt] at ws
  exact Option.isSome_iff_exists.2 ⟨.ofFn fun k => (Fips204.ballAfter 49 (X.H ct) 256).1 k,
    (Fips204.sampleInBall_eq_some (by decide) ct _).2 ⟨ws.symm, fun k => by simp; rfl⟩⟩
/-- The answers on which the game's rule draws its challenges. -/
def balls (g : Y.Tables) (k : Public) (mu : Bytes) (w : Pad 10) (j : Fin 64) : Out :=
  g (.inl (.inl (.ofFn (JointTest.seedOf (g (.inl (.inl (mu ++ Common.w1Encode (Y.rules.high k w j)))))))))
theorem steering_picked {X : Outer} {B} (hX : ∀ z, Gives X B z (g z)) (hr : Y.rules = .spec Y.ρ.T Y.ρ.dev₂) (k mu w)
    (h : ∀ j, ¬ RunsOut (balls g k mu w j)) : (steerOn Y X.shake k mu (padList w)).map (·.c) = (picked g k mu w).map chal := by
  let Z : Fips204.Xof := ⟨X.shake, Fips204.real.G⟩
  have tab (x : Bytes) : (g (.inl (.inl x)) : Out) = Z.out x :=
    List.ofFn_injective ((hX (.inl (.inl x))).trans (congrArg _ (funext fun j => congrArg _ (Nat.zero_add _))))
  have b (j) : balls g k mu w j = Z.out (Z.h (mu ++ Common.w1Encode (Y.rules.high k w j)) 48) := by rw [balls, tab, tab, seed_out]
  have := steer_rule Z Y.rules k (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (k.1.2 a b))) (Fips204.ofVec (Common.low k.2)).toList Y.ρ.T Y.ρ.dev₂
    mu w hr (fun r c y => same_ntt k.1.2 r c y) (fun x => ?_) fun j => ends_of Z _ (b j ▸ h j)
  · refine this.symm.trans (congrArg _ ?_)
    unfold picked
    dsimp only
    rw [show (fun j => Common.sampleInBall (Z.out (Z.h (mu ++ Common.w1Encode (Y.rules.high k w j)) 48))) = fun j => Common.sampleInBall (balls g k mu w j) from
      funext fun j => by rw [b]]
    rfl
  · have l : x.val / 256 < 6 := by omega
    rw [getElem!_pos (Fips204.ofVec (Common.low k.2)).toList _ (by simpa using l), getElem!_pos (_ : R) _ (Nat.mod_lt _ (by norm_num))]
    simp only [Fips204.ofVec, Vector.getElem_toList, Vector.getElem_ofFn]
    exact congrArg _ (Fin.ext (by simp [finProdFinEquiv]; omega))

theorem steers_own : SteersAsOwn := fun Y k A mu x hA => by
  obtain rfl : A = .ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (k.1.2 a b)) := Vector.ext fun r hr => Vector.ext fun s hs =>
    Function.LeftInverse.injective Fips204.ntt_intt (Vector.ext fun y hy => (hA ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).trans (same_ntt k.1.2 ⟨r, hr⟩ ⟨s, hs⟩ ⟨y, hy⟩).symm)
  rfl

attribute [local irreducible] steerOn
/-- The functions K with another steering. -/
def Funs.steeredBy (K : Funs Y) (s : Y.Tables → ℕ → Public → Bytes → List ℕ → Option Pick) : Funs Y := ⟨K.φ, fun g B => { K.X g B with steer := s g B }⟩
/-- The crate's pick where its challenge is the game's. -/
def patched (K : Funs Y) (g : Y.Tables) (B : ℕ) (k : Public) (mu : Bytes) (x : List ℕ) : Option Pick :=
  if (steerOn Y (K.X g B).shake k mu x).map (·.c) = ((K.X g B).steer k mu x).map (·.c) then steerOn Y (K.X g B).shake k mu x else (K.X g B).steer k mu x
def Calls.patched (K : Calls Y) : Calls Y := ⟨K.toFuns.steeredBy (Play.patched K.toFuns), fun g B hg =>
  have R := K.reads g B hg
  ⟨R.gives, fun k mu w => by
    dsimp only [Funs.steeredBy]
    unfold Play.patched
    split
    · exact Eq.trans ‹_› (R.steers k mu w)
    · exact R.steers k mu w, R.commits, R.opens, R.proves, R.verifies⟩⟩

def turnedBy (O : Outside) (s : Bytes → List ℕ → ℕ → Option Pick) : Outside := { O with steer := s }
theorem programs_steer (X : Outer) (s d i S f) :
    programsFor (Y := Y) { X with steer := s } d i S f = turnedBy (programsFor X d i S f) fun mu w _ => s d.1 mu w := by
  simp only [programsFor, turnedBy]
theorem step_steer (O : Outside) (s s' Γ κ) (σ : Signer) (c : Call) (h : ¬ (c matches .score ..)) :
    σ.step (turnedBy O s) Γ κ c = σ.step (turnedBy O s') Γ κ c := by
  cases c <;> first | exact (h rfl).elim | rfl
theorem score_steer (O : Outside) (s s' Γ κ) (p : Pool) (m seed) (h : ∀ id b seeds drawn bd cells,
    Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m = .ok (id, b, seeds) → p.names id b = .ok () →
    p.state[b]! = .bound drawn bd → bd.picks = [] → openSums O.H Γ id p.set b bd.sums seeds = some cells →
    ∀ x ∈ cells, s bd.mu x p.set.length = s' bd.mu x p.set.length) :
    p.score (turnedBy O s) Γ κ m seed = p.score (turnedBy O s') Γ κ m seed := by
  unfold Pool.score turnedBy
  rcases e1 : Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m with _ | ⟨id, b, seeds⟩
  · rfl
  simp only [Honest.lift_bind]
  rcases e2 : p.names id b with _ | _
  · rfl
  simp only [Honest.lift_bind]
  rcases e3 : p.state[b]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> try rfl
  dsimp only
  by_cases e4 : bd.picks = []
  swap; · simp only [need, if_neg e4]; rfl
  rcases p.opens _ bd.cms with _ | _
  · simp only [Honest.need_true e4]; rfl
  rcases e5 : openSums O.H Γ id p.set b bd.sums seeds with _ | cells
  · simp only [Honest.need_true e4]; rfl
  simp only [Honest.need_true e4, orElse, Option.elim_some, Honest.lift_bind]
  rw [List.map_congr_left (h id b seeds drawn bd cells e1 e2 e3 e4 e5)]
  rfl

/-- The test before a request for Score: does SampleInBall run out on an answer that steering will read? -/
def probe (k : Public) (t : Watch Y) : Y.Point ⊕ Move Y → Above₅ Y Prop
  | .inr (.send i S (.score m)) => (t.pool i S).elim (pure False) fun p => match p.state[blockIn m]! with
    | .bound _ bd => (fun v => ∃ a, v a) <$> Common.each Y.ρ.K fun a => do
      let pads ← forMembers (Γ := Y.G) S 0 fun j =>
        look₁ (.cellPad (cut 32 p.id) j (blockIn m) (cut 32 (m.drop (34 + 32 * p.set.idxOf j.val))) a)
      let w := ((anyOf (padded (G := Y.G) · = bd.sums)).getD 0) a - ∑ j ∈ S, pads j
      let y ← Common.each 64 fun n => hashed (bd.mu ++ Common.w1Encode (Y.rules.high k w n))
      (fun v => ∃ n, RunsOut (v n)) <$> Common.each 64 fun n => hashed (.ofFn (JointTest.seedOf (y n)))
    | _ => pure False
  | _ => pure False
attribute [local irreducible] Yields in
theorem probe_yields (K : Calls Y) (hg : Y.Drawn g) (hr : Y.rules = .spec Y.ρ.T Y.ρ.dev₂) {pub dealt s t c w} (keys : Keys dealt)
    (h : Sim g pub dealt s t c) (ws : Watches w s) (y : Y.Point ⊕ Move Y) : ∃ b, Yields g (probe pub.1 w y) b ∧
      (¬ b → hostTold K.toFuns.steered g dealt y s = hostTold K.patched.toFuns g dealt y s) := by
  have one (B i S f) : programsFor (K.toFuns.steered.X g B) (dealt i) i S f = _ := programs_steer (K.X g B) (steerOn Y (K.X g B).shake) (dealt i) i S f
  have two' (B i S f) : programsFor (K.patched.X g B) (dealt i) i S f = _ := programs_steer (K.X g B) (patched K.toFuns g B) (dealt i) i S f
  have same {i S x seed B σ s'} (e : ∀ f, σ.step (programsFor (K.toFuns.steered.X g B) (dealt i) i S f) (Y.numbers (K.X g B) (dealt i).1)
      (keyFor (K.X g B) (dealt i) i S) (x.call (str seed)) = σ.step (programsFor (K.patched.X g B) (dealt i) i S f) (Y.numbers (K.X g B) (dealt i).1)
      (keyFor (K.X g B) (dealt i) i S) (x.call (str seed))) :
      runsTold K.toFuns.steered g dealt i S x seed B σ s' = runsTold K.patched.toFuns g dealt i S x seed B σ s' := by
    unfold runsTold
    exact congrArg (PMF.map _) (congrArg₂ (ite _) (congrArg overTail (funext e)) (congrArg PMF.pure (e _)))
  have other {i S x} (n : ¬ (x matches .score _)) :
      hostTold K.toFuns.steered g dealt (.inr (.send i S x)) s = hostTold K.patched.toFuns g dealt (.inr (.send i S x)) s := by
    have r (seed B σ s') : runsTold K.toFuns.steered g dealt i S x seed B σ s' = runsTold K.patched.toFuns g dealt i S x seed B σ s' :=
      same fun f => by
        rw [one, two']
        generalize programsFor (K.X g B) (dealt i) i S f = O
        exact step_steer O _ _ _ _ σ _ (by cases x <;> first | exact (n rfl).elim | exact Bool.false_ne_true)
    unfold hostTold
    cases x <;> first | exact (n rfl).elim | (simp only [r]; try rfl)
  rcases y with z | ⟨i, S, x⟩ | ⟨c₀, x⟩
  · exact ⟨False, .pure _, fun _ => rfl⟩
  swap; · exact ⟨False, .pure _, fun _ => rfl⟩
  by_cases hx : ¬ ∃ m, x = .score m
  · exact ⟨False, by cases x <;> first | exact .pure _ | exact (hx ⟨_, rfl⟩).elim,
      fun _ => other (by cases x <;> first | exact Bool.false_ne_true | exact (hx ⟨_, rfl⟩).elim)⟩
  obtain ⟨m, rfl⟩ := not_not.1 hx
  have fin (e : HasSigner i S → ∀ p ∈ (s.signers i S).pool, ∀ seed f, p.score (programsFor (K.toFuns.steered.X g 0) (dealt i) i S f)
      (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m seed = p.score (programsFor (K.patched.X g 0) (dealt i) i S f)
      (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m seed) :
      hostTold K.toFuns.steered g dealt (.inr (.send i S (.score m))) s = hostTold K.patched.toFuns g dealt (.inr (.send i S (.score m))) s := by
    unfold hostTold
    dsimp only
    split
    · rfl
    refine congrArg _ (funext fun seed => same fun f => ?_)
    simp only [Request.call, Signer.step, Signer.onPool]
    split
    · rfl
    · rw [e (not_not.1 ‹_›) _ ‹_›]
  let W (a : Pool) (u : Bound) (n : Fin Y.ρ.K) : Pad 10 := ((anyOf (padded (G := Y.G) · = u.sums)).getD 0) n - ∑ l ∈ S, if l ∈ S then
    g (.inl (.inr (.inl (.inl (.cellPad (cut 32 a.id) l (blockIn m) (cut 32 (m.drop (34 + 32 * a.set.idxOf l.val))) n))))) else 0
  have main (bad : ∀ a ∈ w.pool i S, ∀ d u, a.state[blockIn m]! = .bound d u → ∀ n j, ¬ RunsOut (balls g pub.1 u.mu (W a u n) j)) := fin fun hi p hp seed f => by
    rw [one, two']
    refine score_steer (programsFor (K.X g 0) (dealt i) i S f) (fun mu w _ => steerOn Y (K.X g 0).shake (dealt i).1 mu w)
      (fun mu w _ => patched K.toFuns g 0 (dealt i).1 mu w) _ _ p m seed fun id' b seeds drawn bd cells e1 en hs h0 h5 x hx => ?_
    have X := K.reads g 0 hg
    obtain ⟨id, hd, r, md, z, rs, sz, big⟩ := h.living hi hp
    obtain ⟨K0, -⟩ := rows_K keys.row
    have pools := ws.pools i S hi
    rw [hp] at pools
    rcases ea : w.pool i S with _ | a <;> rw [ea] at pools <;> cases pools
    rename_i sh
    have parse := score_parse p.set.length m
    have len : m.length = 34 + 32 * p.set.length := not_not.1 fun len => by rw [parse.1 len] at e1; cases e1
    obtain ⟨seeds', e, n, wl, d⟩ := parse.2 len
    rw [e] at e1
    cases e1
    obtain ⟨sd, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans z.card) wl
    have cs (j) (hj : j ∈ S) : cut 32 (m.drop (34 + 32 * a.set.idxOf j.val)) = sd j := by
      rw [← List.drop_drop, d, sh.named.2.1, z.named.2.1, cut_at sd hj]
    obtain ⟨e3, hb⟩ := History.need_ok.1 en
    have sb := sh.state.2 (blockIn m)
    rw [hs] at sb
    rcases eu : a.state[blockIn m]! with _ | _ | ⟨d', u⟩ | _ | _ <;> rw [eu] at sb <;> first | exact sb.elim | skip
    obtain ⟨w₀, hw₀⟩ : ∃ w, bd.sums = padded (G := Y.G) w := by
      have st := z.stages _ hb
      rw [hs] at st
      revert st
      cases hd.stage (blockIn m) <;> intro st <;> first | exact st.elim | exact ⟨_, st.2.2.2.2.2.2⟩ | exact (st.2.2.1 h0).elim
    obtain ⟨v, hv⟩ : ∃ w, anyOf (padded (G := Y.G) · = u.sums) = some w := by
      rw [anyOf, dif_pos ⟨w₀, by rw [sb.2.2.1, hw₀]⟩]; exact ⟨_, rfl⟩
    have oe := opened_eq (i := i) (S := S) X (dealt i) f (dealt i).1 (id := id) (show blockIn m < 2 ^ 16 by nlinarith) v sd
    rw [← z.named.1, ← z.named.2.1, anyOf_some hv, sb.2.2.1, ← e3] at oe
    cases h5.symm.trans oe
    obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hx
    have good := bad a ea _ _ eu n
    have ia : cut 32 a.id = id := by rw [sh.named.1, z.named.1, cut_str]
    simp only [W, hv, Option.getD_some, ia] at good
    rw [Finset.sum_congr rfl fun l hl => by rw [cs l hl], show u.mu = bd.mu from sb.2.1, ← (h.keys i).1, ia] at good
    have eq := (steering_picked X.gives hr _ _ _ good).trans (X.steers ..).symm
    rw [patched, if_pos eq]
  rw [probe]
  rcases ea : w.pool i S with _ | a
  · exact ⟨False, .pure _, fun _ => main (by rw [ea]; nofun)⟩
  rw [Option.elim_some]
  split
  swap
  · rename_i n
    exact ⟨False, .pure _, fun _ => main fun a' ha d u e => by cases ea.symm.trans ha; exact (n _ _ e).elim⟩
  rename_i d u eu
  refine ⟨∃ n j, RunsOut (balls g pub.1 u.mu (W a u n) j), .over (fun n => ∃ j, RunsOut (balls g pub.1 u.mu (W a u n) j)) (Yields.each _ fun n => ?_) rfl,
    fun nb => main fun a' ha d' u' e n j c => ?_⟩
  · exact .next _ (Yields.members _ fun l _ => Yields.look _) (.next _ (Yields.each _ fun j => Yields.look _)
      (.over (balls g pub.1 u.mu (W a u n)) (Yields.each _ fun j => Yields.look _) rfl))
  · cases ea.symm.trans ha
    cases eu.symm.trans e
    exact nb ⟨n, j, c⟩

end Refine.Glaze.Play
