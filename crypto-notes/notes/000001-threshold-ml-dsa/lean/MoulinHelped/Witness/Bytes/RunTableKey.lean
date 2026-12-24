import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinHelped.Witness.Bytes.Rare
import MoulinHelped.Witness.OnBytes.RunScriptKey
import MoulinHelped.Witness.Runs.ReqTop
open Moulin Moulin.Engine MoulinMajority MoulinHelped.OnBytes MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def QZero (T : Table G) : Prop := ∀ i j u k, (T i j u k).2 = 0

theorem tk_qzero_shift (shift : Vals →ₗ[Twin] Table G) (v : Vals) (hv : ∀ n, (v n).2 = 0) : QZero (shift v) := by
  intro i j u k
  have e : ((1, 0) : Twin) • v = v := funext fun n => Prod.ext (by simp) (by simp [hv n])
  rw [← e, map_smul]
  simp

theorem tk_exists_totals (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t)
    (hcore : (t.core false).Nonempty) (hcoreS : t.core false ⊆ G.members t.committee) (δ : Row → ℕ → Pair) (d : ℕ → Fp) :
    ∃ T : Table G, (∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n) ∧ QZero T := by
  obtain ⟨shift, h⟩ := totals_shift hS hG hC t ht hF hcore hcoreS δ
  refine ⟨0 + shift (fun n => (d n - Find.totals t (own' t 0 δ) false n, 0)), fun n hn => ?_, ?_⟩
  · rw [h]; simp [MoulinMajority.cut, hn]
  · intro i j u k
    have := tk_qzero_shift shift (fun n => (d n - Find.totals t (own' t 0 δ) false n, 0)) (fun n => rfl) i j u k
    simp only [Pi.add_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero, this, add_zero]

theorem tk_make_values (hS : Shifts) (hF : mk0.plan.Fits mk0) (δ : Row → ℕ → Pair) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) :
    ∃ T : Table (trio 1), ¬ Find.Bad mk0 (Find.totals mk0 (own' mk0 T δ)) ∧
      (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) ∧ QZero T := by
  have hcore : (mk0.core false).Nonempty := by
    refine ⟨⟨0, by simp [trio]⟩, ?_⟩
    have hold : mk0.parties = univ := trio_on_zero
    have hh : mk0.holders = univ := hold
    simp only [Task.core, Task.dealtTo, Task.dealers, Task.degree, hold, hh, Fin.sort_univ, List.mem_toFinset]
    rw [List.filter_eq_self.2 (fun x _ => by simp only [decide_eq_true_eq]; exact notMem_empty x)]
    refine List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩
    · simp [trio]
    · simp
  obtain ⟨T, hT, hq⟩ := tk_exists_totals hS (trio_ok 1) rfl mk0 mk0_ok hF hcore
    (by intro j _; rw [show mk0.committee = 0 from rfl, trio_on_zero]; exact mem_univ _) δ
    (fun n => if n < mk0.plan.signs then sg n else 0)
  have hlen : mk0.plan.signs + mk0.plan.masks + 24 ≤ (mk0.plan.count mk0 false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T', -, -, c, d, e⟩ := exists_seen hS (trio_ok 1) mk0 rfl mk0_ok hF δ T (fun _ _ h => absurd h (notMem_empty _)) sg
    fun n hn => by have : mk0.plan.signs = 30984 := rfl; rw [hT n (by omega), if_pos (by omega)]
  refine ⟨T', bad_congr d (not_bad_of _ mk0_ok _ (fun n hn => ?_) fun c hc => ?_), e, c hq⟩
  · rw [hT n (by omega), if_pos hn]; exact hsg n
  · rw [hT _ (by omega), if_neg (by omega)]

theorem tk_key_early (planned : Planned) (hS : Shifts) (sg : ℕ → Fp) (hsg : ∀ n, sg n ≠ 0) (δ : Row → ℕ → Pair)
    (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) (r : ℕ → Broadcast (trio 1))
    (hnonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) (haud : (r 2).audited = ∅)
    (hgood : ∀ t : Task (trio 1), t = .keygen 0 → ∀ T : Table (trio 1),
      (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n) → ProgramSure t (own' t T δ)) :
    ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)),
      (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) ∧ KeyEarly T δ r N (fun _ => κ) ∧ QZero T := by
  obtain ⟨t, htm⟩ : ∃ t : Task (trio 1), t = .keygen 0 := ⟨_, rfl⟩
  have hF : t.plan.Fits t := planned (trio 1) (trio_ok 1) t (htm ▸ mk0_ok) (by rw [htm]; rfl)
  obtain ⟨T, hb, hT, hq⟩ : ∃ T : Table (trio 1), ¬ Find.Bad t (Find.totals t (own' t T δ)) ∧
      (∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg n) ∧ QZero T := by
    subst htm; exact tk_make_values hS hF δ sg hsg
  have hg : ProgramSure t (own' t T δ) := hgood t htm T hT
  obtain ⟨N, κ, hE⟩ := make_early planned t htm T δ r hδ hnonce haud hb hg
  subst htm
  exact ⟨T, N, κ, hT, hE, hq⟩

theorem tk_key_values (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T δ N κ key, (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg0 n) ∧ KeyEarly T δ keyR N (fun _ => κ) ∧
      KeyLate g T δ keyR N (fun _ => κ) (fun _ => 0) 9 key ∧ QZero T := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Row → ℕ → Pair, ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support :=
    ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩
  obtain ⟨T, N, κ, hT, hE, hq⟩ := tk_key_early planned shifts sg0 sg0_ne δ hδ keyR
    (fun j => ⟨rfl, fun j' i h => by simp only [keyR, if_true, Sum.inl.injEq] at h; subst h; exact j'.2⟩) rfl
    fun t htm T hT => program_sure_make t 0 htm _ fun n h1 h2 =>
      (hT n h2).trans (sg0_gate n h1)
  obtain ⟨key, hl⟩ := key_late_goes (fun _ => wide_zero g) (key_goes_trio rfl hT hE g hA)
  exact ⟨T, δ, N, κ, key, hT, hE, hl, hq⟩
end MoulinHelped.Witness

namespace MoulinHelped.ByteMove.Run
open Classical Finset Shared.Games Moulin.Proof _root_.Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Run.Script
open Moulin.Proof.Box (Ora)
theorem tk_keyRun_of {g : Oracles} {T : Table Tri} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast Tri} {N : ℕ} {κ : Sit → PrepResult Tri}
    {wd : Sit → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ) (hl : KeyLate g T δ r N κ wd M key) :
    ∃ B rid v, KeyRun g (plainOf T) B rid wd key v ∧ Lined v := by
  have k : Run.Script.Kind (.keygen 0) := .inl rfl
  have s₀ : Sit := ⟨0, by decide⟩
  have aud : (r 2).audited = ∅ := by
    have a := done_at k (he.done s₀); rw [List.length_map, L_length] at a
    obtain ⟨m, f, e, -⟩ := he.calm.fly 3 (lt_of_lt_of_le (by decide) a) s₀ (k.old ▸ mem_univ _)
    obtain ⟨σ, st, -⟩ := (member_fly k.k).1 ⟨f, e⟩
    have sq : (Task.keygen 0 : Task Tri).plan.Squared (.keygen 0) (V (.keygen 0) T δ r 2).broadcast := by
      by_contra c
      have : _ = _ := st
      simp only [L_succ, show L (.keygen 0) T δ r 0 = [] from rfl, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Plan.stage,
        k.new, if_true, Plan.engineStage, if_neg c] at this
      cases this
    exact card_eq_zero.1 sq.2.1
  set q₀ := keyQ (.keygen 0) (D (.keygen 0) T δ r N)
  set own := keepK T δ r N κ wd
  let B := wholeB (.keygen 0) (earlyB (.keygen 0) T δ r) (lateB g (.keygen 0) own q₀)
  have b1 : B 1 = earlyB (.keygen 0) T δ r 1 := whole_early 1 (by decide)
  have d0 : dithOf (.keygen 0 : Task Tri) δ = 0 := by funext j; simp [dithOf, Task.attempts]
  obtain ⟨-, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨aud, .inl rfl⟩ whole_early
  have eo : (fun j => outOf (.keygen 0) (plainOf T) 0 B κ j + Pi.single .wideMask (wd j)) = own := funext fun j => by
    rw [← d0, ← entry_out k b1 he.long he.done j]; rfl
  have part (j) (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : own j x = (κ j).out j (own' (.keygen 0) T δ j) x := by
    rw [← eo, ← d0]; simp only [out_eq k b1 (he.done j), Pi.add_apply, Pi.single_eq_of_ne a, Pi.single_eq_of_ne b, add_zero]
  have w (j) : Wk (Tight (.keygen 0) j (own j)) 8 (fun _ _ => True) (q₀ j) 0 := wk_keying (by
    obtain ⟨_, _, -, u, -⟩ := fol_done (member_shape k.ok (by rw [k.old]; exact mem_union_left _ (mem_univ j))) (he.done j)
    rw [part j .seedCoin nofun nofun]; exact van_of_cut (u _)) _
  have st (j) : 8 ≤ M ∧ ∃ sh m f, stores (lateAt g (.keygen 0) univ own q₀ 8 j).1 = [(key, sh)] ∧ lq g (.keygen 0) univ own q₀ 8 j = .send m f ∧
      sh = shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) := by
    obtain ⟨n, le, sh, mem⟩ := hl.store j
    have mem' : (key, sh) ∈ stores (lateAt g (.keygen 0) univ own q₀ n j).1 := List.mem_filterMap.2 ⟨_, mem, rfl⟩
    rcases (walk_at hl.calm (w j) n le).2 with e | ⟨rfl, x, m, f, e, e'⟩ <;> rw [e] at mem'
    · cases mem'
    · exact ⟨le, sh, m, f, by rw [e, List.mem_singleton.1 mem'], e', store_share _ _ _ _ _ mem⟩
  have same (j) : κ j = κ s₀ := by
    have hs : shape (Witness.after (.keygen 0) j (L (.keygen 0) T δ r N)) = shape (Witness.after (.keygen 0) s₀ (L (.keygen 0) T δ r N)) := by
      simp only [Witness.after, shape_after, same_member (.keygen 0) j s₀]
    rw [he.done, he.done] at hs; simpa [shape] using hs
  have curve' (x : Output) (a : x ≠ .pad) (b : x ≠ .wideMask) : ∃ C : ℕ → Vals, ∀ j, own j x = curve 1 C (Tri.point j) := by
    obtain ⟨C, hC⟩ := out_curve (.keygen 0) (own' (.keygen 0) T δ) (trio_ok 1) k.ok rfl (agree_ownOf _ T _)
      (fun b j m => by cases b; exacts [k.dealers j, by simpa [Task.dealtTo, k.new] using m]) (engine_kept _ s₀ rfl _ _ (he.done s₀)) x
    exact ⟨C, fun j => by rw [part j x a b, same, hC j (k.old ▸ mem_univ j), k.f]⟩
  obtain ⟨K, hK⟩ := curve' .key nofun nofun; obtain ⟨Mb, hM⟩ := curve' .tieMask nofun nofun
  obtain ⟨Gd, hG⟩ := curve' .macKeys nofun nofun
  refine ⟨B, ((D (.keygen 0) T δ r N).reply 1).sid, fun j => shareOf (firstLate g (.keygen 0) univ own (D (.keygen 0) T δ r N)) (own j), ⟨κ, fun n j => (lateAt g (.keygen 0) univ own q₀ n j).1,
    lq g (.keygen 0) univ own q₀, d0 ▸ early, hl.wide, hl.home, ?_, fun j => ⟨fun n u => ?_, ?_⟩⟩, share_line own _ hK hM hG⟩
  · rw [eo]; exact late_of k hl.calm (st s₀).1 w whole_late
  · exact (walk_at hl.calm (w j) n (by have := (st j).1; omega)).2.resolve_right fun c => by omega
  · obtain ⟨-, sh, m, f, a, b, c⟩ := st j
    rw [eo]
    refine ⟨⟨sh, a, by rw [c]⟩, m, f, b, ?_⟩
    rw [show B 31 = _ from whole_late (t := .keygen 0) 8]; simp only [lateB, b]

theorem tk_plain_qzero {T : Table Tri} (h : QZero T) : QZero (plainOf T) := by
  intro i j u k
  unfold plainOf
  split_ifs
  · rfl
  · cases u <;> first | rfl | exact h i j _ k

theorem tk_key_run (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T B rid key v, KeyRun g T B rid (fun _ => 0) key v ∧ Lined v ∧ QZero T := by
  obtain ⟨T, δ, N, κ, key, -, hE, hl, hq⟩ := tk_key_values g hA
  obtain ⟨B, rid, v, hr, hv⟩ := tk_keyRun_of hE hl
  exact ⟨plainOf T, B, rid, key, v, hr, hv, tk_plain_qzero hq⟩

def tkOra : Oracles := fun | .h _ => fun _ => 0 | .a _ => 0 | .tie .. => 0
theorem tk_ora_h (y) : ¬ OnBytes.Short (tkOra (.h y)) := Witness.short_zero

theorem tk_tame_script : ∃ (g : Oracles) (T : Table Tri) (B : ℕ → Sit → Message Tri) (rid : Dig) (key : KeyInfo) (v : Sit → Vals),
    KeyRun g T B rid (fun _ => 0) key v ∧ Lined v ∧ QZero T ∧ (∀ y, ¬ OnBytes.Short (g (.h y))) ∧
    ∀ rho c j k, g (Ora.a rho) c j k = 0 := by
  obtain ⟨T, B, rid, key, v, hr, hv, hq⟩ := tk_key_run tkOra fun _ _ _ _ => rfl
  exact ⟨tkOra, T, B, rid, key, v, hr, hv, hq, tk_ora_h, fun _ _ _ _ => rfl⟩
end MoulinHelped.ByteMove.Run
