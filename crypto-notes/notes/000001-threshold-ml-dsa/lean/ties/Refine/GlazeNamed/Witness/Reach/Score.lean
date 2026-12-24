import Refine.GlazeNamed.Witness.Reach.Block
/-! # Commit, Reveal and Score -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Reach
variable {o : Out} {w : Twist .spec} {z : Sealed} {K : Calls Y₀} {pub : Public × Pair} {dealt : Party row → Public × Ledger Y₀.G × Vault Y₀.G}
  (all : ∀ y, Coupled K (table o w z) pub dealt y) (hg : Y₀.Drawn (table o w z))
/-- What stays of the pool once it is ready. -/
structure Ready (p : Pool) (t : Toss) : Prop where
  (id : p.id = str (0 : B32)) (set : p.set = set) (place : p.place = 0) (blocks : p.blocks = 1) (toss : p.toss = some t)
  (links : t.links = .replicate 8 0) (roots : ∀ l < 8, l ≠ 0 → p.roots[l]! = str (0 : Dig))
theorem seed_of {g p t} (h : Has K g dealt pub p) (R : Ready p t) : ∃ x : Dig, t.seed = str x := by
  obtain ⟨_, _, _, _, r, _, -, -, -, -, -, L⟩ := h.live mine
  have := L.link
  rw [L.tag.2.1.1 (by rw [R.toss]; rfl)] at this
  exact ⟨_, (this.2 t R.toss).1.1.symm⟩
theorem score_still {Y : Setup} {g : Y.Tables} {X φ B} (hX : ReadsAll X g φ B) {d} {i : Party Y.ρ} {S f} {p : Pool} {seed : B32} {picks drawn scores j pick n}
    (words : ∀ seed b K, g (.inl (.inr (.score seed b K))) = fun _ => nought) (id : p.id = str (0 : B32)) (hn : B.K = n + 1)
    (h0 : picks[0]! = some pick) (g0 : ∀ n : ℕ, drawn[0]!.1.g[n]! = 0)
    (k : (History.scoreFold (programsFor X d i S B f) (Y.numbers X d.1 B) (keyFor X d i S B) p picks drawn
      (stream (programsFor X d i S B f).H "glaze/score" [str seed, p.id, two (keyFor X d i S B).id, two 0]) 0 (n + 1)).Gives (scores, j)) :
    scores[0]! = p.coins[0]!.e + (roundedUp (Score.inUnits (-rounded (rounded ((Y.Δ.row B.row).b ^ 2 * 2 ^ 32 * inverseScale (Y.Δ.row B.row)) 79 * inverseScale (Y.Δ.row B.row)) 126) 0) 56 : ℤ) := by
  obtain ⟨u, j', h, e⟩ := score_first h0 k
  obtain ⟨a, ha⟩ := hX.gives (.inr (.score seed (0, i, 0) B.K)) (by norm_num) rfl
  obtain ⟨pos, p0, -, -, ch⟩ := draws_chain ha
  have := ch 0 (by omega)
  rw [p0, words, getElem!_pos _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn] at this
  rw [stream_other _ _ _ _ _ _ (by decide), id] at h
  replace h : Score.dithered (Score.padded _ _ _ _) _ 0 = _ := h
  rw [Score.dithered, standard_eq (Y.shape 0), padded_zero _ _ _ g0] at h
  erw [this] at h
  simp only [Option.map_some, nought_zero, Option.some.injEq, Prod.mk.injEq] at h
  rw [e, ← h.1]
theorem set_map {α : Type} (f : ℕ → α) : set.map f = across (G := Y₀.G) Finset.univ fun j => f j := by rw [← set_eq, across_map]
theorem pick_of {X φ} (hX : ReadsAll X (table o w z) φ B₀) (fit : JointTest.Fit (Common.sampleInBall o)) (k mu x) :
    ∃ y, X.steer k mu (padList B₀.rules.ten x) = some y ∧ y.c = chal (Common.sampleInBall o) := by
  have := hX.steers k mu x
  rw [Reach.picks fit] at this
  exact Option.map_eq_some_iff.1 this
include all hg
theorem scored (hw : w.shift = 0 ∧ w.shift' = 0) (fit : JointTest.Fit (Common.sampleInBall o)) (keys : Keys (Y := Y₀) dealt) {p t}
    (h : Has K (table o w z) dealt pub p) (R : Ready p t) (fx : p.fixed[0]! = still) (fr : p.state[0]! = .fresh) :
    ∃ drawn bd pick, Has K (table o w z) dealt pub (p.put 0 (.bound drawn bd)) ∧ drawn[0]!.1.rho = rho₀ ∧ bd.picks[0]! = some pick ∧
      pick.c = chal (Common.sampleInBall o) ∧ bd.scores[0]! = p.coins[0]!.e + (units₀ : F) := by
  have X := K.reads _ B₀ hg
  obtain ⟨sd, hs⟩ := seed_of h R
  have idl : p.id.length = 32 := by rw [R.id, str_length]
  have b0 : 0 < p.blocks := by rw [R.blocks]; norm_num
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, L⟩ := h.live mine
  have sl : 0 < p.state.length := by rw [L.lengths.2.2.2.2]; exact b0
  obtain ⟨_, h, drawn, seed, rfl, r0, g0⟩ := h.step all mine le_rfl (.commit (p.id ++ two 0)) Bool.false_ne_true
    (fun f seed p' => Run.keep p' (p'.commit (programsFor _ _ _ _ _ f) _ _ (p.id ++ two 0) (str seed)))
    (fun q => ∃ drawn, ∃ seed : B32, q = p.put 0 (.committed drawn (str seed) (str (0 : Dig))) ∧ drawn[0]!.1.rho = rho₀ ∧ ∀ n : ℕ, drawn[0]!.1.g[n]! = 0)
    (fun _ _ _ => rfl) fun f seed y p' _ k => by
      rcases Honest.keep_split k with ⟨a, -, k⟩ | ⟨out, -, k⟩
      · exact (Honest.commit_err idl b0 (by norm_num) fr R.toss k).elim
      · exact commit_still X (n := 7) le_rfl (fun _ _ => rfl) (fun _ e => e ▸ hw) R.id b0 fr R.toss hs fx rfl k
  have put2 (x y) : (p.put 0 x).put 0 y = p.put 0 y := by simp [Pool.put]
  generalize hO : programsFor (K.X (table o w z) B₀) (dealt me) me Finset.univ B₀ (fun _ => 0) = O
  generalize hΓ : Y₀.numbers (K.X (table o w z) B₀) (dealt me).1 B₀ = Γ
  let sums : ℕ → Pad 11 := B₀.read 0
  have rd : sums = B₀.read sums := (read_read B₀ 0).symm
  have e9 := Honest.reveal_eq (O := O) (Γ := Γ) (p := p.put 0 (.committed drawn (str seed) (str (0 : Dig))))
    (M := []) (sums := padded B₀ sums) (fun _ => str (0 : Dig)) idl b0 (by norm_num) (by norm_num) R.set (show 0 ∈ set by decide) R.place R.toss
    (fun _ _ => str_length _) (by rw [← hΓ]; exact padded_length B₀ sums) (History.put_same p sl)
  dsimp only at e9
  rw [put2] at e9
  generalize hm : _ ++ padded B₀ sums = msg at e9
  generalize digest _ _ _ = ct at e9
  generalize read (O.shake _) 0 64 = mu at e9
  obtain ⟨_, h, rfl⟩ := plain all h (.reveal msg []) Bool.false_ne_true Bool.false_ne_true (fun O _ p => (p.reveal O _ msg [] : Except _ _))
    (· = p.put 0 (.bound drawn ⟨ct, mu, padded B₀ sums, set.map fun _ => str (0 : Dig), [], []⟩)) (fun _ _ _ => rfl)
    (fun _ _ => by rw [hO, hΓ, e9, Honest.err_except]; nofun)
    fun _ _ _ k => by rw [hO, hΓ, e9, run_except] at k; exact (Prod.mk.inj (Except.ok.inj k)).2.symm
  have op := opened_eq (i := me) (S := Finset.univ) X (by decide) (dealt me) (fun _ => 0) (dealt me).1 (id := 0) (b := 0) (by norm_num) sums rd fun _ => 0
  rw [set_eq, ← set_map fun _ => str (0 : B32)] at op
  generalize hc : List.ofFn _ = cells at op
  have e10 (seed) := Honest.score_run (O := programsFor (K.X (table o w z) B₀) (dealt me) me Finset.univ B₀ fun _ => 0) (cells := cells)
    (Γ := Y₀.numbers (K.X (table o w z) B₀) (dealt me).1 B₀) (κ := keyFor (K.X (table o w z) B₀) (dealt me) me Finset.univ B₀) (seed := seed)
    (p := p.put 0 (.bound drawn ⟨ct, mu, padded B₀ sums, set.map fun _ => str (0 : Dig), [], []⟩)) (fun _ => str (0 : B32)) idl b0 (by norm_num) R.set
    (fun _ _ => str_length _) (History.put_same p sl) rfl (by
      rw [set_map, set_map]
      refine across_congr fun j _ => ?_
      rw [padCommit, prog_digest _ _ _ _ _ _ (by decide), show (p.put _ _).id = _ from R.id]
      exact X.gives (.inl (.inr (.inl (.inl (.padCommit 0 j 0 0))))) (by norm_num))
    (by dsimp only [Pool.put]; rw [R.id]; exact op)
  dsimp only at e10
  generalize hp : cells.map _ = picks at e10
  have pk (k : ℕ) (hk : k < 8) : ∃ x : Pick, picks[k]! = some x ∧ x.c = chal (Common.sampleInBall o) := by
    rw [← hp, ← hc, List.map_ofFn, getElem!_pos _ k (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn, Function.comp_apply]
    dsimp only [programsFor]
    exact pick_of X fit ..
  obtain ⟨pick, h0, hc⟩ := pk 0 (by norm_num)
  obtain ⟨_, h, scores, rfl, k⟩ := plain all h (.score (p.id ++ two 0 ++ (set.map fun _ => str (0 : B32)).flatten)) Bool.false_ne_true Bool.false_ne_true
    (fun O seed q => q.score O _ _ (p.id ++ two 0 ++ (set.map fun _ => str (0 : B32)).flatten) (str seed))
    (fun q => ∃ scores, q = p.put 0 (.bound drawn ⟨ct, mu, padded B₀ sums, set.map fun _ => str (0 : Dig), picks, scores⟩) ∧
      scores[0]! = p.coins[0]!.e + (units₀ : F)) (fun _ _ _ => rfl)
    (fun seed a k => by
      erw [e10] at k
      simp only [Honest.err_bind, Honest.err_pure, and_false, exists_false, or_false] at k
      obtain ⟨-, n, hn, x, hx, long⟩ := Honest.scoreFold_err k
      obtain ⟨x', e, c⟩ := pk n hn
      cases e.symm.trans hx
      rw [c] at long
      exact absurd ((room_eq _ _).trans_le (Prem.room row_mem (keys.passes me _ mine).2 fit)) (not_le.2 long))
    fun seed _ _ k => by
      erw [e10] at k
      obtain ⟨⟨scores, j⟩, k, e⟩ := run_bind.1 k
      refine ⟨scores, by rw [← (Prod.mk.inj (run_pure.1 e)).2, put2], ?_⟩
      have := score_still X (n := 7) (fun _ _ _ => rfl) R.id rfl h0 g0 k
      rwa [show Y₀.Δ.row B₀.row = row from rfl, row_b] at this
  exact ⟨drawn, _, pick, h, r0, h0, hc, k⟩
end Reach

end Refine.Glaze.Play
