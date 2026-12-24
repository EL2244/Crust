import AllLive.Proof.KeyOnly.Notes
import Common.Ladder.Proof.Forgery
import Common.Ladder.Proof.LowPart
import Common.Tools.Mean
/-! # A win under a uniform key is a forgery under the hash as it is -/
noncomputable section
namespace AllLive.Proof.KeyOnly
open Classical Common Common.Hop Function Steps
open Finset hiding image
open Inner (Call look wary)
open scoped ENNReal
variable {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem length_encode (k : PK) : k.encode.length = 1952 := by
  simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn]
/-- A win with no clash reads no point that was set, unless the digest of the key is the start of the key. -/
theorem strict_forges (g : Bytes → Out) (o : Bytes × Sig) (s : Inner.State r) (hs : SetOk s)
    (ne : take 64 (g s.pk.encode) ≠ s.pk.encode.take 64)
    (h : eval g (strict (Inner.ending call) (fun s => look call s.set) (·.pk) innerMus o s) = true) : eval g (accepts call 55 s.pk o.1 o.2) := by
  have h0 : s.set s.pk.encode = none := by
    by_contra n; have := (unset_of hs n).1; rw [length_encode] at this; exact absurd this (by decide)
  rw [strict, eval_bind, eval_look, h0] at h
  have nc : ¬ Clash s.pk (innerMus s) (g s.pk.encode) := fun c => by simp [c] at h
  rw [if_neg (by exact nc)] at h
  have h1 : s.set (take 64 (g s.pk.encode) ++ o.1) = none := by
    by_contra n
    obtain ⟨-, c, hc, -, e⟩ := unset_of hs n
    rw [List.take_left' (length_take64 _)] at e
    exact nc ⟨List.mem_map.2 ⟨c, hc, e.symm⟩, ne⟩
  simp only [Inner.ending, accepts, verify, recompute, digest, eval_bind, eval_pure, eval_look, eval_call, decide_eq_true_eq, h0, h1,
    Option.elim_none] at h ⊢
  obtain ⟨-, ⟨⟨hz, hct⟩, hw⟩, hmu⟩ := h
  have h2 : s.set o.2.ct = none := by
    by_contra n; have := (unset_of hs n).1; rw [hct, length_take48] at this; exact absurd this (by decide)
  rw [h2, Option.elim_none] at hct
  generalize (fun i => useHint _ _ : Vec 6 (ZMod 16)) = w1 at hct ⊢
  have h3 : s.set (take 64 (g (take 64 (g s.pk.encode) ++ o.1)) ++ w1Encode w1) = none := by
    by_contra n
    obtain ⟨-, c, hc, hp, e⟩ := unset_of hs n
    rw [List.take_left' (length_take64 _)] at e
    exact hmu c hc hp e.symm
  rw [h3] at hct
  exact ⟨⟨hz, hct⟩, hw⟩
/-- The first 64 bytes of a uniform answer meet a given string with chance at most `2^-512`. -/
theorem start_rare (y z : Bytes) :
    lazy (fun _ => unif Out) ((fun e => decide (take 64 e = z)) <$> (call y : P Out)) (fun _ => none) true ≤ 1 / 2 ^ 512 := by
  show ((unif Out).bind fun e => PMF.pure (decide (take 64 e = z))) true ≤ _
  have := mean_take_set 64 (by decide) {z} 1 (by simp)
  refine le_trans (le_of_eq ?_) (this.trans_eq (by norm_num))
  rw [PMF.bind_apply, mean]
  refine tsum_congr fun e => congrArg _ ?_
  by_cases c : take 64 e = z <;> simp [c, ind]
/-- The forger's run after its first state, and the verifier. -/
def forges (a : Rho × Mat) (t : Vec 6 Fq) (y : Inner.Shown r × Inner.State r) : P Prop :=
  (B y.1).serve (Inner.answer C qs call) y.2 >>= fun z => accepts call 55 (.of a t) z.1.1 z.1.2
theorem point_le (a : Rho × Mat) (t : Vec 6 Fq) (x : r.Party → Pair) :
    let y := Inner.begin C a (t - image a.2 (∑ j, x j)) x
    lazy (fun _ => unif Out) ((B y.1).serve (Inner.answer C qs call) y.2 >>= fun z =>
        strict (Inner.ending call) (fun s => look call s.set) (·.pk) innerMus z.1 z.2) (fun _ => none) true ≤
      lazy (fun _ => unif Out) (forges C qs B a t y) (fun _ => none) True + 1 / 2 ^ 512 := by
  intro y
  have hy : Fields y.2 y.2 := ⟨fun z v h => by simp [y, Inner.begin] at h, rfl, rfl, rfl⟩
  have hpk : ∀ s : Inner.State r, Fields y.2 s → s.pk = .of a t := fun s hs => by
    simp only [Inner.State.pk, hs.2.1, hs.2.2.1, hs.2.2.2, y, Inner.begin, sub_add_cancel]
  set k : PK := .of a t
  rw [← lazy_decide]
  refine (lazy_le (fun _ : Bytes => unif Out) _ ((fun P => decide P) <$> forges C qs B a t y)
    ((fun e => decide (take 64 e = k.encode.take 64)) <$> (call k.encode : P Out)) 1 0 fun g => ?_).trans
    (by rw [one_mul, add_zero]; exact add_le_add_right (start_rare ..) _)
  rw [one_mul, add_zero]
  by_cases ne : take 64 (g k.encode) = k.encode.take 64
  · refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    show 1 = PMF.pure (decide (take 64 (g k.encode) = _)) true
    rw [decide_eq_true ne, PMF.pure_apply_self]
  refine le_add_right ?_
  rw [forges, _root_.map_bind, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun z hz => ?_
  have hr := leaves_support g (leaves_serve_inv (Fields y.2) (Inner.answer C qs call)
    (fun x s hs => fields_answer C qs call x y.2 s hs) (B y.1) y.2 hy) z hz
  have nd : NoDraw (strict (Inner.ending call) (fun s => look call s.set) (·.pk) innerMus z.1 z.2) :=
    noDraw_bind (noDraw_look _ _) fun _ => by split_ifs; exacts [noDraw_pure _, noDraw_ending _ _]
  have d (m) : NoDraw (digest (call : Bytes → P Out) k m) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
  have nd' : NoDraw (accepts (call : Bytes → P Out) 55 k z.1.1 z.1.2) :=
    noDraw_bind (noDraw_bind (noDraw_bind (d _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ =>
      noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
  rw [fixed_eval g nd, fixed_eval g (noDraw_map _ nd'), PMF.pure_apply]
  split_ifs with he
  · have := strict_forges g z.1 z.2 hr.1 (by rw [hpk _ hr]; exact ne) he.symm
    rw [hpk _ hr] at this
    rw [eval_map, decide_eq_true this, PMF.pure_apply_self]
  · exact zero_le
theorem toForgery_run (a : Rho × Mat) (t : Vec 6 Fq) : (Inner.toForgery C qs S).run B (a, t) =
    sample (r.othersLaw S) >>= fun x => let y := Inner.begin C a (t - image a.2 (∑ j, x j)) x
      Prod.fst <$> (B y.1).serve (Inner.answer C qs call) y.2 := by
  conv_rhs => rw [← aside_upper (sample (r.othersLaw S) >>= _)]
  rw [Layer.run]
  congr 1
  · funext e; exact e.elim
  · dsimp only [Inner.toForgery]
    simp only [Inner.upper, Common.via_bind, Common.via_sample, Common.via_map, Common.Hop.via_serve, _root_.map_bind, bind_assoc, pure_bind]
    rfl
/-- The chance that the forger wins under a uniform key. -/
def uniformWin (F : Ladder.KeyOnly World.rom) : ℝ :=
  World.rom.Pr (do let a ← World.rom.matrix; Ladder.toMlwe World.rom true 55 F a (← sample (unif _)))
theorem ofReal_uniformWin : ENNReal.ofReal (uniformWin ((Inner.toForgery C qs S).run B)) =
    avg (unif (Rho × Mat)) fun a => avg (unif (Vec 6 Fq)) fun t => avg (r.othersLaw S) fun x =>
      lazy (fun _ => unif Out) (forges C qs B a t (Inner.begin C a (t - image a.2 (∑ j, x j)) x)) (fun _ => none) True := by
  refine (ofReal_pr _).trans ?_
  show ((unif (Rho × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t => lazy _ ((Inner.toForgery C qs S).run B (a, t) >>= fun o =>
    accepts call 55 (.of a t) o.1 o.2) _) True = _
  rw [PMF.bind_apply]; refine tsum_congr fun a => congrArg _ ?_
  rw [PMF.bind_apply]; refine tsum_congr fun t => congrArg _ ?_
  rw [toForgery_run, LawfulMonad.bind_assoc, lazy_sample_bind, PMF.bind_apply]
  simp only [bind_map_left]; rfl
theorem keyless_le : (keyless C qs S).chance ((wary r).run B) ≤ uniformWin ((Inner.toForgery C qs S).run B) + 1 / 2 ^ 512 := by
  rw [keyless, chance_wary (inner_notes C qs) _ (fun _ _ _ => ⟨rfl, rfl⟩), chance_on]
  have n : 0 ≤ uniformWin ((Inner.toForgery C qs S).run B) := ENNReal.toReal_nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have c : ENNReal.ofReal (1 / 2 ^ 512) = 1 / 2 ^ 512 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add n (by positivity), ofReal_uniformWin, c]
  show (avg (unif (Rho × Mat)) fun a => avg (unif (Vec 6 Fq)) fun b => avg (r.othersLaw S) fun x => lazy (fun _ => unif Out)
    ((B (Inner.begin C a b x).1).serve (Inner.answer C qs call) (Inner.begin C a b x).2 >>= fun z =>
      strict (Inner.ending call) (fun s => look call s.set) (·.pk) innerMus z.1 z.2) (fun _ => none) true) ≤ _
  have add {α : Type} (p : PMF α) (F : α → ℝ≥0∞) (d : ℝ≥0∞) : avg p F + d = avg p fun a => F a + d := by
    simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [add]
  refine avg_le_avg fun a _ => ?_
  rw [avg_swap, avg_swap (unif (Vec 6 Fq)), add]
  refine avg_le_avg fun x _ => ?_
  rw [← avg_unif_add (-image a.2 (∑ j, x j)), add]
  refine avg_le_avg fun t _ => ?_
  rw [← sub_eq_add_neg]
  exact point_le C qs B a t x
/-- Under a uniform key the forger may as well draw the low part, and one step of MLWE leads to a stock key. -/
theorem uniformWin_eq (F : Ladder.KeyOnly World.rom) : uniformWin F = World.rom.nma65 false (Ladder.withRefill F) -
    World.rom.mlwe65 (Ladder.toMlwe World.rom false 55 (Ladder.withRefill F)) := by
  have h := (Ladder.lowPart World.rom Stock.key 55 F).1
  have e : World.rom.mlwe Stock.key (Ladder.toMlwe World.rom true 55 F) = World.rom.nma true Stock.key 55 F - uniformWin F := by
    rw [Ladder.nma_eq]; rfl
  simp only [World.nma65, World.mlwe65]; linarith
end AllLive.Proof.KeyOnly
