import Refine.Glaze.Witness.Relay.Chain
/-! # What the members draw -/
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
namespace Relay
open Reach (row Y₀ nought still rho₀ units₀)
/-- The table at the points that the run reads. -/
structure Rigged (g : Y₁.Tables) (o : Out) (w : Twist .spec) : Prop where
  hash : ∀ x, g (.inl (.inl x)) = o
  cells : ∀ a b c d e, g (.inl (.inr (.inl (.inl (.cellPad a b c d e))))) = (0 : Pad 10)
  masks : ∀ a b c, g (.inl (.inr (.inl (.inl (.mask a b c))))) = (0 : Response)
  pads : ∀ a b c d e, g (.inl (.inr (.inl (.inr (.pads a b c d e))))) = (0 : Glaze.Game.Coin)
  twist : ∀ a b c, g (.inl (.inr (.inl (.inr (.tossOut a b c))))) = w
  finish : ∀ t q v n, g (.inl (.inr (.inr (.finish t q v n)))) = (0, Reach.places)
  pool : ∀ a b c n, (g (.inr (.pool a b c 1))).1 n = (fun _ => nought, 0, 0)
  tape : ∀ a b, g (.inr (.commit a b)) = fun n : Fin 43568 => tapeAt n
  score : ∀ a b, g (.inr (.score a b)) = fun _ => nought
  (shifts : w.shift = 0 ∧ w.shift' = 0) (fit : JointTest.Fit (Common.sampleInBall o))
variable {K : Calls Y₁} {g : Y₁.Tables} {pub : Public × Pair} {M : Bytes} {u} {X₀ : Outer} {V : Hash → Input → Bytes → Option Bool} {o w} (T : Trace M u (K.toFuns.recode V) g pub (guarded (X₀.recode K.φ V)))
  (hX : ∀ B ≤ 1, K.X g B = guarded X₀) (hg : Y₁.Drawn g) (G : Rigged g o w)
theorem keys₁ : Keys (Y := Y₁) dl := ⟨Reach.row_mem, fun i S ⟨_, _, c, _⟩ => by
  have e : Y₁.Δ.rest (dl i).2.2.key S i = 0 := by simp [Dealer.rest, dl, dealt, Deal.share, Deal.heldBy, Glaze.Game.Witness.dealer]
  rw [e]; exact ⟨Glaze.Game.Witness.flat_short, Glaze.Game.Witness.zero_passes Reach.row_mem⟩⟩
theorem start_still {Y : Setup} {g : Y.Tables} {X φ} (R : ReadsAll X g φ 1) (hρ : Y.ρ ∈ rows) {dl : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} {i S}
    (hi : HasSigner i S) (short : Short (Y.Δ.shape (Y.Δ.rest (dl i).2.2.key S i))) (small : 1 * Y.ρ.K < 2 ^ 16) (flat : ∀ seed n, (g (.inr (.pool seed 0 i 1))).1 n = (fun _ => nought, 0, 0)) {seed : B32} {v y σ}
    (st : Signer.start (programsFor X (dl i) i S fun _ => 0) (Y.numbers X (dl i).1) (keyFor X (dl i) i S) ⟨some (delivered g dl X i S 0 1 v), none, none⟩
      (str (0 : B32) ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two 1) (str seed) = some (y, σ)) :
    (∃ x, y = .ok x) ∧ ∀ p ∈ σ.pool, p.fixed[0]! = still := by
  let s : Y.S.State := (((dl i, fun _ => none), 0, fun _ => none), {})
  let u := supplied g i seed (.inr (.pool1 0 S 1))
  choose f hf using fun b => Reach.commits g (blockAt g i u s 0 S b) (0, i, b)
  obtain ⟨-, make⟩ := make_text i u s 0 S 1 R hρ (dl i) rfl short seed rfl small v hf fun _ => 0
  have fx (n) (hn : n < 1 * Y.ρ.K) : fixedAt i u s S n = still := Reach.fixed_still' i u _ S n ((dif_pos hn).trans (flat ..))
  rw [if_pos fun n hn => Reach.fits_still i u _ S n (fx n hn)] at make
  generalize hP : poolAt (g := g) i u s 0 S 1 v f (programsFor X (dl i) i S fun _ => 0).H = P at make
  have pc : (delivered g dl X i S 0 1 v).shares = P.coins := by
    rw [← hP]
    exact List.map_congr_left fun n hn => congrArg coin (if_pos (List.mem_range.1 hn)).symm
  have adm := admit_text i 0 S 1 X hρ (dl i) (fun _ => 0) hi (by norm_num) one_pos (σ := ⟨some (delivered g dl X i S 0 1 v), none, none⟩) (c := P.coins)
    (by rw [← hP]; exact (List.length_map _).trans List.length_range) nofun (by rw [← pc]; simp only [delivered])
  have pid : P.id = str (0 : B32) ∧ P.set = across (G := Y.G) S (·.val) ∧ P.place = (across (G := Y.G) S (·.val)).idxOf i.val := hP ▸ ⟨rfl, rfl, rfl⟩
  rw [pid.1, pid.2.1, pid.2.2] at make
  simp only [Signer.start, adm, Run.keep] at st
  erw [Reach.run_bind_ok make] at st
  obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj st)
  refine ⟨⟨_, a.symm⟩, fun p hp => ?_⟩
  rw [← b] at hp
  cases hp
  subst hP
  have := (row_facts hρ).1
  exact (range_at _ (by omega)).trans (fx 0 (by omega))
theorem living {Y : Setup} {g : Y.Tables} {pub dealt} {s : Hosted Y} {t c} (h : Sim g pub dealt s t c) {i S} (hi : HasSigner i S) {p}
    (hp : (s.signers i S).pool = some p) : ∃ id hd r m, Live g i S t (c.state i) id hd r m p ∧ m.B = hd.blocks := by
  have P := (h.signers i S hi).2
  rw [Pooled] at P
  split at P
  · rw [P] at hp; cases hp
  · obtain ⟨hd, r, m, -, -, -, -, -, -, a7, a8, -, -, -, z⟩ := P
    rw [hp] at z
    exact ⟨_, hd, r, m, z, a8.trans a7.symm⟩
theorem proves_flat {c} (fit : JointTest.Fit c) {e : Entry} {dir : Fin 257 → ℤ} {E x : Score} {y ct lam} (hw : w.shift = 0 ∧ w.shift' = 0)
    (i : Party row) (eκ : e.κ = Y₁.Δ.shape (Y₁.Δ.rest (dl i).2.2.key Finset.univ i)) (fx : still = ⟨.ofFn dir, .ofFn e.a, e.j.val, e.j'.val⟩)
    (hx : x = E + (units₀ : Score)) :
    Leaf.Proves (e, E, y) (⟨0, ct, c, w, lam, x, fun j => y j + lam j * E⟩ : FullClaim Y₁.G) ((rho₀ + 2 ^ 53) / 2 ^ 54) :=
  Reach.proves_still (dealt := dl) ⟨Reach.row_mem, keys₁.passes⟩ fit hw eκ fx hx
include hX hg G
theorem Trace.started (i : Party row) : (∃ x, T.res 0 i = .ok x) ∧ ∀ p ∈ ((T.c 1).2.signers i Finset.univ).pool, p.fixed[0]! = still := by
  have st := T.step 0 i
  rw [T.plain 0 i Bool.false_ne_true, before₅, if_pos rfl, show (K.toFuns.recode V).X g 1 = (guarded X₀).recode K.φ V from congrArg (·.recode K.φ V) (hX 1 le_rfl)] at st
  replace st := (step_recode (X := guarded X₀) (φ := K.φ) (V := V) _ (x := ask₅ M (T.c 0).1 0 i) Bool.false_ne_true Bool.false_ne_true _).symm.trans st
  exact start_still (hX 1 le_rfl ▸ K.reads g 1 hg) Reach.row_mem (all_sign i (Finset.mem_univ _)) (keys₁.passes _ _ (all_sign i (Finset.mem_univ _))).1 (by decide) (fun _ _ => G.pool ..) st
/-- The first attempt of a Commit. -/
theorem drawn_first {tail} {i : Party row} {p : Pool} {seed : B32} {sd : Bytes} (hs : sd.length = 64) (fx : p.fixed[0]! = still) {x j}
    (k : p.attempt { common (guarded (X₀.recode K.φ V)) tail with nonce := (bare (guarded (X₀.recode K.φ V)) i).nonce } (keyFor (Y := Y₁) (guarded (X₀.recode K.φ V)) (dl i) i Finset.univ) sd
      (spliced (guarded (X₀.recode K.φ V)) (tail i) (Glaze.strings [str seed, str (0 : B32), two i, two 0])) 0 32 = some (x, j)) :
    x.1.rho = rho₀ ∧ (∀ n : ℕ, x.1.g[n]! = 0) ∧ Near₅ x.2.y ∧ ∀ n : ℕ, x.2.cells[n]! = 0 := by
  have R := hX 0 (by norm_num) ▸ K.reads g 0 hg
  generalize hF : spliced _ _ _ = F at k
  have F0 (n) (hn : n < 43568) : F n = tapeAt n := by
    have := congrFun ((G.tape seed (0, i, 0)).symm.trans (R.gives (.inr (.commit seed (0, i, 0))) (by norm_num))) ⟨n, hn⟩
    rw [← hF]
    exact (if_neg (by omega)).trans ((congrArg _ (Nat.zero_add n).symm).trans this.symm)
  obtain ⟨sd, rfl⟩ := exists_str hs
  obtain ⟨w1, -⟩ := R.gives (.inl (.inr (.inl (.inr (.tossOut sd i 0))))) (by norm_num)
  have sh : shifts (guarded (X₀.recode K.φ V)).H (str sd) i 0 = (0, 0) := w1.symm.trans (by rw [G.twist, G.shifts.1, G.shifts.2]; rfl)
  rw [common_eq] at k
  obtain ⟨rot, -, n, e1, e2⟩ := History.attempt_inv k
  simp only [sifted, withCommit, bare, programsFor, shifts, stream, String.reduceEq, if_false] at e1 e2
  simp only [shifts, stream] at sh
  rw [fx, show (keyFor (Y := Y₁) (guarded (X₀.recode K.φ V)) (dl i) i Finset.univ).id = i from rfl, sh] at e1
  obtain ⟨e, rfl⟩ : (Sample.latent still (0, 0) rot F 32).1 = x.1 ∧ 48 = n := Prod.ext_iff.1 (Option.some.inj e1)
  rw [← e]
  have l := Reach.latent_still (F := F) (fun n hn => (F0 n (by omega)).trans (if_pos hn)) rot
  exact ⟨l.1, l.2, build_tape F0 (k := ((0, 0), 0)) (same_ntt 0) rfl (x := polys (Y₁.Δ.rest (dl i).2.2.key Finset.univ i)) (D := (row.D : ℕ)) e2⟩
theorem steer_pick (mu x) : ∃ y, (guarded (X₀.recode K.φ V)).steer key₀ mu (padList x) = some y ∧ y.c = chal (Common.sampleInBall o) := by
  have := (hX 0 (by norm_num) ▸ K.reads g 0 hg).steers key₀ mu x
  have p : picked g key₀ mu x = some (Common.sampleInBall o) := by
    have := Reach.picks (w := w) (z := (sealing 0).support_nonempty.some) G.fit key₀ mu x
    simp only [picked, G.hash] at this ⊢
    exact this
  rw [p] at this
  exact Option.map_eq_some_iff.1 this
end Relay

end Refine.Glaze.Play
