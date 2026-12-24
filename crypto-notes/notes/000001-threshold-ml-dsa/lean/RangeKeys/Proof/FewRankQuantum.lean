import RangeKeys.Proof.FewRankCount
import RangeKeys.Proof.Quantum
/-! # The solvers after the guess of a rank are quantum programs around a quantum adversary -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Finset Function RangeKeys.Solver
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ} {Q Z I' α' α C T : Type} {R : Q → Type} {V : Z → Type}
/-! ## The solvers of MLWE and SelfTargetMSIS -/
variable (E)
def rankFrame (j : ℕ) := framed (R' := ShortLived.Move.Reply) (C := (Rho × Mat) × Pairs G) Own.law
  (fun a : Rho × Mat => (fun k => ((a, fun i => (k i).1), (a, k), (([], fun _ => none) : List (Fin G.U) × Shown G))) <$>
    each G.N fun _ => G.Γ.keygen.via toSigner) Prod.fst
  (fun c => meetAll toSigner (rankMeet E j) c.1.2 c.2) fun _ f => pure (f.msg, f.sigs)
def rankInward (j : ℕ) := inward (rankFrame E j) IsFlat
theorem toRank_inward (𝒜 : RangeKeys.Adversary G) (j) : toRank E 𝒜 j = (rankInward E j).run 𝒜 := funext fun a => by
  refine Eq.trans ?_ ((congrFun (inward_run _ _ 𝒜) a).trans (framed_run ..)).symm
  rw [bind_map_left, toRank]
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun k => congrArg (fun h => Prog.serve h _ _ >>= _) ?_))
  funext x K
  rcases x with y | y <;> rfl
theorem rank_reads (j) : (rankInward E j).Reads RangeKeys.Move.isHash ShortLived.Move.isHash (fun s => s.1.2.2.2) oneAns fun k => max k 2 := by
  refine inward_reads (L := rankFrame E j) (p := IsFlat) (data := fun s => s.2.2.2) (fun s x hx => ?_) fun u x k hx => ?_
  · refine (framed_calls (h := fun _ => toSigner) (g := fun u => readG (fun z _ => call (Sum.inr z)) u.2) _ _ _ _ _
      (fun _ _ _ => rfl) (fun _ e op u => by show (fun r => (r.1, u.1, r.2)) <$> answerG e op u.2 = _; rw [answerG_readG, Functor.map_map]) s x hx).trans (congrArg _ ?_)
    refine Eq.trans ?_ (via_onCalls ..).symm
    congr 1
    funext e op; refine Eq.trans ?_ (via_readG _ _ _ e op).symm; rfl
  · have two : 2 ≤ max k 2 := le_max_right ..
    cases x with
    | hash y => exact weigh_below rfl (le_max_left ..)
    | commit e op =>
      simp only [oneAns, onCalls, readG]
      split
      · exact weigh_map _ (weigh_side _ (by omega))
      · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | _ => cases hx
variable {E}
theorem rank_steps (hG : G.Fit E w) (j) {c : ToSigner G → Bool} {b : Bool} {h m o n : ℕ}
    (M : Marks (Sum.elim c fun z => b && decide (IsFlat z)) h m o) (l : (4 * G.N * G.Λ + 2) * o + 2 * h + m + G.N * (h * w) ≤ n) :
    (rankInward E j).Steps RangeKeys.Move.isHash (Sum.elim c fun _ => b) (fun _ => True) n := by
  have onH {β : Type} {p : P β} (hp : p.Calls (fun _ => true) w) :
      (p.via toSigner).Calls (Sum.elim c fun z : Own G => b && decide (IsFlat z)) (h * w) :=
    Prog.Calls.via (fun x => (Prog.Calls.call _).mono (by simpa using M.hash x)) hp
  have hw : h * w ≤ G.N * (h * w) := Nat.le_mul_of_pos_left _ hG.size.1
  exact inward_steps (framed_costs _ _ _ _ _ hG.size.1 (w := h * w)
    (fun _ => .map ((Prog.Calls.each fun _ => onH hG.calls.1).mono (by omega))) (fun _ y u => .map (Solver.Within.simulated E M _ _ y u.2))
    (fun _ _ _ => .map (onH (hG.calls.2.1 _ _))) (fun _ _ => trivial) (by omega))
theorem rank_lattice (hG : G.Fit E w) (j) {fix : (Rho × Mat) × Vec 6 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 6 Fq → Bytes × List Sig → ShortLived.Sim → Prg α'}
    {F : ShortLived.Adversary G.signer → (Rho × Mat) × Vec 6 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer G.signer Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Prepared (fun _ : Bytes => true) (fun 𝒜 => F (toRank E 𝒜 j)) (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ G.L)
      Solver.reading 2 (perMove G w + 2 * k) 3 := by
  let L := rankInward E j
  let L' := simLayer G.signer Prod.fst fix fin
  have r' := Layers.reads G.signer Prod.fst fix fin (c := id) fun _ => le_rfl
  have s' : L'.Steps ShortLived.Move.isHash (Sum.elim (fun _ => true) fun _ => true) (fun s => Layers.Small G.signer s.2) k :=
    ⟨fun i => spends_of (P := fun y : _ × (_ × Fixed) × ShortLived.Sim => Layers.Small G.signer y.2.2) (Layers.calls_up (hf i).map.law)
        (leaves_up (Hop.leaves_map _ fun _ => by simp [Layers.Small, Sim.empty])),
      fun x s _ hs => spends_of (P := fun y : _ × (_ × Fixed) × ShortLived.Sim => Layers.Small G.signer y.2.2)
        (Layers.calls_up ((step_calls G.signer _ _ x s.2).mono h2).map.law) (leaves_up (leaves_fmap (step_small G.signer _ _ x hs))),
      fun out s _ => Layers.calls_up (hl _ out s.2).law⟩
  have all := rank_steps hG j (c := ShortLived.Move.isHash) (b := true) (h := 1) (m := 0) (o := 1) (n := perMove G w)
    ⟨fun _ => le_rfl, fun x hx => by simp [hx], fun _ => Bool.toNat_le _, fun _ => decide_eq_false id⟩ (by simp only [perMove, one_mul, mul_one]; omega)
  have msg := rank_steps hG j (c := (!ShortLived.Move.isHash ·)) (b := false) (h := 0) (m := 1) (o := 0) (n := 1)
    ⟨fun _ => le_rfl, fun _ _ => Bool.toNat_le _, fun _ => le_rfl, fun _ => rfl⟩ (by simp)
  have r := (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ (rank_reads E j)).2.1 _ _ _ _ _ L' _ _ _ _ r'
  have s := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ _ _ _ _ _ _ (Made.solves _ _ _ _ _ _ _ _ _ L' _ _ _ _ _ r').1 all msg s'
  have e : (fun (t : Solver.Tables G) x => (oneAns t.1 x).via (readsBoth (Layers.reading G.signer) t.2)) = Solver.reading := by
    funext t x
    rw [oneAns, via_onCalls, Solver.reading]
    congr 1
    · funext y
      show right (Quantum.up (look t.2 y)) >>= _ = _
      unfold look; cases t.2 y <;> rfl
    · funext e op; rw [via_readG]; rfl
  refine prepared_of (L.comp L') (data := fun s => (s.1.1.2.2.2, s.2.2.table)) (fun 𝒜 => ?_) ?_
  · rw [hF, toRank_inward, composes]
  rw [← e, show perMove G w + 2 * k = perMove G w * max 1 (id 1) + (1 + 1) * k by simp]
  refine ⟨_, _, rfl, one_le_two, r, s, fun s hs => hs.2.trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp))),
    ⟨?_, ?_⟩, small_const _, .inr (.inl ⟨fun A _ code => ?_, le_rfl, le_rfl⟩)⟩
  · rintro (z | z)
    exacts [flat_own z, z.elim]
  · rintro (z | z)
    exacts [kinds_own z, z.elim]
  · obtain ⟨side, i, b⟩ := one_coded (G := G) A code
    obtain ⟨side', i', b'⟩ := added_of one_le_two (coded G.signer 2) A code
    refine ⟨codes side side', fun u z v => ?_,
      ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two b).2 _ _ _ _ _ _ _ side' _).1 b'⟩
    rcases z with z | z
    exacts [i u z v, z.elim]

theorem rank_key (hG : G.Fit E w) (W : Widths) (m : ℕ) (j) : Prepared (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) Solver.reading 2 (perMove G w + 2 * (G.L + 7 * m + 2)) 3 :=
  rank_lattice hG j (by omega) (toKey_eq W m) (fun i => (calls_keyFix W i).mono (by show G.L ≤ _; omega)) fun i out st =>
    (calls_keyEnd m i out st).mono (by omega)
theorem rank_sis (hG : G.Fit E w) (W : Widths) (m : ℕ) (j) : Prepared (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) Solver.reading 2 (perMove G w + 2 * (G.L + 3 * m + 2)) 3 :=
  rank_lattice hG j (by omega) (toSis_eq W m) (fun i => (calls_sisFix W i).mono (by show G.L ≤ _; omega)) fun i out st =>
    (calls_sisEnd m i out st).mono (by omega)
theorem rank_cut {m : ℕ} {𝒜 : RangeKeys.Adversary G} (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) (j : ℕ) :
    ShortLived.cut m (toRank E 𝒜 j) = toRank E 𝒜 j := cut_eq m _ (toRank_leaves E h j)
end RangeKeys.Lists
