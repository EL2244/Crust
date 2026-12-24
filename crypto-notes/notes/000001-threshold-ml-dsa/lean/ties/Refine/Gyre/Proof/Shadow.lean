import Refine.Gyre.Proof.Sets
import Refine.Gyre.Proof.Check
/-! # The shadow of a batch: its circuits on zero shares tell the size of each round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine

def roundsOf : task.Kind → ℕ | .Keygen => 2 | .Sign => 10 | .Reshare => 0
/-- The values that one live circuit opens in round number i + 1. -/
def roundSize (x : task.Task) (i : ℕ) : ℕ := match x.kind with | .Keygen => [5904, 5640].getD i 0 | _ => (sizes x.form).getD i 0
def liveOf (w : work.Work) : ℕ := w.live.val.count true
variable [Ext]
theorem rounds_of (k : task.Kind) : work.rounds k ⦃ r => r.val = roundsOf k ⦄ := spec_mono (rounds_spec k) fun _ h => by cases k <;> exact h
theorem opens_size (x : task.Task) (i : Usize) (hi : i.val < roundsOf x.kind) : work.opens x i ⦃ r => r.val = roundSize x i.val ⦄ := by
  refine spec_mono (work_opens_spec x i ?_) fun r h => ?_
  · revert hi; cases x.kind <;> simp [roundsOf]
  · rw [h, roundSize]; cases x.kind <;> rfl
/-- The shadow has a round to ask, after rounds that left the given number of claims. -/
def ShadowAt (x : task.Task) (After : work.Work → Plan Fq → Prop) : ℕ → ℕ → work.Work → Plan Fq → Prop
  | 0, _, _, _ => False
  | n + 1, left, w, P => ∃ v k, P = .sum v k ∧ v.length = liveOf w * roundSize x w.taken.val ∧ v.length ≤ 2 ^ 23 ∧
    w.taken.val < roundsOf x.kind ∧ left + v.length ≤ 2 ^ 24 ∧ work.Work.ask w ⦃ _ w' => ∀ (o : Slice U32) u, Holds o.val u → u.length = v.length →
      work.Work.take w' x o ⦃ w'' => if w''.taken.val < roundsOf x.kind ∧ 0 < liveOf w'' then ShadowAt x After n (left + v.length) w'' (k u)
        else ∃ cs K, k u = check 0 cs K ∧ cs.length = left + v.length ∧ 2 ≤ cs.length ∧ cs.length ≤ 16 ^ 6 ∧ After w'' K ⦄ ⦄
/-- After the shadow of key generation: nothing follows the lock if the key is void. -/
def AfterKey (w : work.Work) (K : Plan Fq) : Prop := work.Work.ready w ⦃ rs => rs.val = [] ⦄ ∧
  if liveOf w = 0 then K = .stop else ∃ k : Material Fq, K = .echo (byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k))

section
variable {β : Type} {a : mldsa.ring.Matrix} {Is : circuit.Ready → β → Prop} {n : ℕ} {ns : List ℕ}
  {atts : List circuit.Attempt} {live : List Bool} {cs : List (Circ Fq (Option β))}
theorem sum_flags (l : List Bool) (n : ℕ) : (l.map fun b => if b then n else 0).sum = l.count true * n := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih, Nat.add_mul, Nat.add_comm]
theorem Stand.count (hS : Stand a Is (n :: ns) atts live cs) : (cs.flatMap partOf).length = live.count true * n := by
  rw [List.length_flatMap, ← sum_flags]
  congr 1
  refine List.ext_getElem (by simp [hS.2.1]) fun b h1 h2 => ?_
  have hb : b < cs.length := by simpa using h1
  obtain ⟨s, c, -, e, -, h3, h4⟩ := hS.asks hb
  rw [List.getElem?_eq_getElem hb, Option.some.injEq] at e
  rw [List.getD_eq_getElem _ _ (hS.2.1 ▸ hb)] at h3 h4
  rw [List.getElem_map, List.getElem_map, e]
  cases h : live[b]'(hS.2.1 ▸ hb)
  · rw [h4 h]; simp [partOf]
  · obtain ⟨r, k, rfl, hn, -⟩ := h3 h
    rw [partOf, gatesOf_length, hn]; rfl
theorem shadow_sign_run {x : task.Task} {sharing : gyre.task.Sharing} (hk : x.kind = .Sign) (hsh : x.sharing = some sharing)
    (K : List (Circ Fq (Option β)) → Plan Fq) (After : work.Work → Plan Fq → Prop) {B : ℕ} (hB : B ≤ 64)
    (hA : ∀ (w : work.Work) cs, w.keygen = none → Stand sharing.key.stock.a Is [] w.attempts.val w.live.val cs → cs.length = B →
      After w (K cs)) (ns : List ℕ) : ∀ (w : work.Work) cs CS, w.keygen = none → w.taken.val + ns.length = 10 →
      ns = (sizes x.form).drop w.taken.val →
      Stand sharing.key.stock.a Is ns w.attempts.val w.live.val cs → cs.length = B → ClaimsAre w.claims CS →
      CS.length + 64 * ns.sum ≤ 2 ^ 24 → (∀ m ∈ ns, 2 ≤ m ∧ m ≤ 2 ^ 17) → ns ≠ [] → true ∈ w.live.val →
      ShadowAt x After ns.length CS.length w (bySums (fun l c => check 0 c (K l)) (together true ns.length cs) CS) := by
  induction ns with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
  | cons n ns ih =>
    intro w cs CS hkey ht hns hS hlen hC hsum hm _ hlive
    obtain ⟨hn, hn'⟩ := hm n (List.mem_cons_self ..)
    obtain ⟨hask, hlow⟩ := hS.some hlive
    have hsize := hS.size.trans (Nat.mul_le_mul_right n (hlen ▸ hB))
    have en : roundSize x w.taken.val = n := by
      have := congrArg (·.getD 0 0) hns
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at this
      rw [roundSize, hk]; dsimp only; rw [List.getD_eq_getElem?_getD, ← this]
    have ens : ns = (sizes x.form).drop (w.taken.val + 1) := by rw [← List.tail_drop, ← hns]; rfl
    have er : roundsOf x.kind = 10 := by rw [hk]; rfl
    rw [List.sum_cons] at hsum
    rw [List.length_cons] at ht
    rw [List.length_cons, together_ask _ _ hask, bySums_ask, gatesOf_joint]
    refine ⟨_, _, rfl, by rw [List.length_map, en, hS.count]; rfl, by rw [List.length_map]; omega, by omega, by rw [List.length_map]; omega,
      spec_mono (ask_sign w hkey hS hn' (hlen ▸ hB)) ?_⟩
    rintro ⟨l, _⟩ ⟨-, rs, rfl, hrs⟩ o u hu hul
    rw [List.length_map] at hul ⊢
    unfold work.Work.take
    dsimp only
    rw [hkey]
    refine spec_bind (take_loop_spec x sharing hsh _ _ cs hS rs hrs _ CS hC o u hu hul (by omega) _) ?_
    rintro ⟨i1, v, v1, o', c⟩ ⟨rfl, rfl, h1, h2⟩
    dsimp only at h1 h2 ⊢
    step as ⟨i2, hi2⟩
    have hl' : (fed cs u).length = B := by rw [fed, List.length_mapIdx, hlen]
    have hcl : (CS ++ claimsOf (cs.flatMap partOf) u).length = CS.length + (cs.flatMap partOf).length := by
      rw [List.length_append, claimsOf, List.length_mapIdx]
    rw [er]
    split
    · rename_i h
      rw [← hcl]
      exact ih ⟨i2, v, v1, none, _, c⟩ _ _ rfl (by dsimp only; omega) (by dsimp only; rw [hi2, ens]) h1 hl' h2 (by omega)
        (fun m h => hm m (List.mem_cons_of_mem _ h)) (by rintro rfl; simp at ht; omega) (List.count_pos_iff.1 h.2)
    · rename_i h
      have h0 : Stand sharing.key.stock.a Is [] v.val v1.val (fed cs u) := by
        by_cases e : true ∈ v1.val
        · have : 0 < v1.val.count true := List.count_pos_iff.2 e
          have : ¬ i2.val < 10 := fun c => h ⟨c, this⟩
          obtain rfl : ns = [] := List.length_eq_zero_iff.1 (by omega)
          exact h1
        · exact h1.void e
      rw [together_ret _ _ h0.ended, bySums_ret]
      exact ⟨_, _, rfl, hcl, by omega, by omega, hA ⟨i2, v, v1, none, _, c⟩ _ rfl h0 hl'⟩
theorem zero_tapes (form : circuit.Form) (fresh : Slice U32) (B size : Usize) {m : ℕ}
    (hf : fresh.val = List.replicate m 0#u32) (hn : B.val * size.val ≤ m) (P : circuit.Attempt → Prop)
    (h : 0 < B.val → ∀ tape : field.Shares, Has tape.val size.val 0 → circuit.Attempt.new form tape ⦃ P ⦄) :
    work.Work.new_loop ⟨0#usize, B⟩ form fresh 0#usize size (alloc.vec.Vec.with_capacity circuit.Attempt B) ⦃ l =>
      l.val.length = B.val ∧ ∀ s ∈ l.val, P s ⦄ := by
  unfold work.Work.new_loop
  have hm : fresh.val.length = m := by simp [hf]
  have hz : Holds fresh.val (List.replicate m 0) := hf ▸ holds_zeros m
  refine index_loop _ (fun j (l : alloc.vec.Vec circuit.Attempt) => l.val.length = j ∧ ∀ s ∈ l.val, P s) _ _ _ _
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro j it it' l hj e ⟨h1, h2⟩
    simp only [work.Work.new_loop.body, e, bind_tc_ok]
    have : (j.val + 1) * size.val ≤ B.val * size.val := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    step as ⟨i, hi⟩
    step as ⟨f, hf'⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (stretch hz f i1 (by simp; omega)) fun s hs => spec_bind (to_vec32 s) fun v hv => spec_bind (h (Nat.zero_lt_of_lt hj) v ?_) fun s' hs' => ?_
    · rw [← holds_range, hv]
      convert hs using 1
      refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
      simp
    step as ⟨l', hl'⟩
    refine ⟨_, rfl, by simp [hl', h1], fun s e => ?_⟩
    rw [hl', List.mem_append, List.mem_singleton] at e
    exact e.elim (h2 s) (· ▸ hs')
  · intro it it' l e hl
    simp only [work.Work.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl⟩
end
theorem shadow_sign (x : task.Task) (hk : x.kind = .Sign) (sharing : gyre.task.Sharing) (hs : x.sharing = some sharing)
    (rho : Rho) (t : Vec 6 Fq) (hkey : KeyIs sharing.key rho t) (k : ℕ) (B : Usize) (hB : 1 ≤ B.val ∧ B.val ≤ 64)
    (fresh : Slice U32) (n : ℕ) (hf : fresh.val = List.replicate n 0#u32) (hn : B.val * (suite x.form).len ≤ n) :
    work.Work.new x B fresh 0#usize ⦃ w => w.taken.val = 0 ∧ liveOf w = B.val ∧ ShadowAt x (AfterSign x.form rho t 0 k B.val) 10 0 w
      (sign (suite x.form) H (rho, E rho) t 0 k B.val 0) ⦄ := by
  unfold work.Work.new
  have := N2_val
  refine spec_bind (values_form x.form) fun size ⟨hsize, hle⟩ => ?_
  refine spec_bind (zero_tapes x.form fresh B size hf (hsize ▸ hn) _ fun _ tape h =>
    prepares_form x.form hkey.shaped tape 0 (hsize ▸ h)) fun l ⟨hl, hP⟩ => ?_
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_neg (by rw [hb, hk]; nofun), bind_tc_ok]
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_neg (by rw [hb, hk]; nofun), bind_tc_ok]
  step as ⟨i, hi⟩
  have : B.val * i.val ≤ 64 * 160000 := Nat.mul_le_mul hB.2 (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  have e : sign (suite x.form) H (rho, E rho) t 0 k B.val 0 = bySums (fun l c => check 0 c (spend (suite x.form) H (.of (rho, E rho) t)
      t 0 k (2 * B.val) none (l.filterMap kept))) (together true (sizes x.form).length ((List.range B.val).map fun _ =>
        (suite x.form).prepare (matrixOf sharing.key.stock.a) fun i => (0 : ℕ → Fq) i)) [] := by
    rw [hkey.matrix, Engine.sign, show (suite x.form).rounds = (sizes x.form).length by cases x.form <;> rfl]
    congr; funext l c; congr; funext c; cases c <;> rfl
  have h10 : (sizes x.form).length = 10 := by cases x.form <;> rfl
  refine ⟨rfl, by simp [liveOf, hv], ?_⟩
  rw [e, ← h10]
  refine shadow_sign_run hk hs _ _ hB.2 (fun w cs h1 h2 h3 => ⟨spec_mono (ready_spec w h2) fun rs h =>
      ⟨_, h, h3 ▸ List.length_filterMap_le _ _, rfl⟩, by unfold work.Work.fresh_key; rw [h1]; exact (spec_ok _).2 rfl⟩)
    _ _ _ [] rfl (by simpa using h10) rfl ⟨by simpa using hl, by simp [hv], fun b hb s c hs hc => ?_⟩ (by simp) hc
    (by cases x.form <;> decide) (by cases x.form <;> decide) (by cases x.form <;> nofun) (by simp [hv]; omega)
  have hb : b < B.val := by simpa using hb
  rw [List.getElem?_map, List.getElem?_range hb] at hc
  cases hc
  rw [if_pos (by simp [hv, hb])]
  exact hP s (List.mem_of_getElem? hs)
theorem shadow_key_run {x : task.Task} (hk : x.kind = .Keygen) (ns : List ℕ) : ∀ (w : work.Work) run c CS, KeyRun w run true →
    w.taken.val + ns.length = 2 → ns = [5904, 5640].drop w.taken.val →
    Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs ns c run →
    ClaimsAre w.claims CS → CS.length + ns.sum ≤ 2 ^ 20 → (∀ m ∈ ns, 2 ≤ m) → ns ≠ [] →
    ShadowAt x AfterKey ns.length CS.length w (bySums (fun k cs => check 0 cs <| k.elim .stop fun k =>
      .echo <| byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) c CS) := by
  induction ns with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
  | cons n ns ih =>
    intro w run c CS hw ht hns hF hC hsum hm _
    obtain _ | ⟨r, k⟩ := c
    · exact hF.elim
    obtain ⟨hsz, hask, htake⟩ := hF
    have hn := hm n (List.mem_cons_self ..)
    have hg := gatesOf_length r
    have en : roundSize x w.taken.val = n := by
      have := congrArg (·.getD 0 0) hns
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at this
      rw [roundSize, hk]; dsimp only; rw [List.getD_eq_getElem?_getD, ← this]
    have ens : ns = [5904, 5640].drop (w.taken.val + 1) := by rw [← List.tail_drop, ← hns]; rfl
    have er : roundsOf x.kind = 2 := by rw [hk]; rfl
    rw [List.sum_cons] at hsum
    rw [List.length_cons] at ht
    rw [List.length_cons, bySums_ask]
    refine ⟨_, _, rfl, by rw [List.length_map, en, liveOf, hw.2.2]; simp; omega, by rw [List.length_map]; omega, by omega,
      by rw [List.length_map]; omega, spec_mono (ask_key hw hask (by omega)) ?_⟩
    rintro ⟨l, _⟩ ⟨-, rs, rfl, hrs⟩ o u hu hul
    rw [List.length_map] at hul ⊢
    refine spec_mono (take_key (w := { w with asked := rs }) hw x hrs hC hu hul (by omega) (by dsimp only; omega)
      fun s hs => htake s u hs (by omega)) ?_
    rintro w' ⟨l, run', hw', hP, ht', hC'⟩
    dsimp only at ht'
    have e3 : liveOf w' = [l].count true := by rw [liveOf, hw'.2.2]
    have hcl : (CS ++ claimsOf (gatesOf r) u).length = CS.length + (gatesOf r).length := by
      rw [List.length_append, claimsOf, List.length_mapIdx]
    rw [er]
    cases l
    · rw [if_neg (by simp [e3]), show k u = .ret none from hP, bySums_ret]
      exact ⟨_, _, rfl, hcl, by omega, by omega, no_ready hw'.2.1, (if_pos (by simp [e3])).mpr rfl⟩
    split
    · rw [← hcl]
      exact ih w' run' _ _ hw' (by omega) (by rw [ht', ens]) hP hC' (by omega) (fun m h => hm m (List.mem_cons_of_mem _ h))
        (by rintro rfl; simp at ht; omega)
    · obtain rfl : ns = [] := List.length_eq_zero_iff.1 (by simp at e3; omega)
      generalize k u = c at hP
      obtain (_ | m) | _ := c
      · exact hP.elim
      · exact ⟨_, _, rfl, hcl, by omega, by omega, no_ready hw'.2.1, (if_neg (by simp [e3])).mpr ⟨m, rfl⟩⟩
      · exact hP.elim
theorem shadow_keygen (x : task.Task) (hk : x.kind = .Keygen) (ht : x.target = none) (fresh : Slice U32)
    (hf : fresh.val = List.replicate 11544 0#u32) :
    work.Work.new x 0#usize fresh 0#usize ⦃ w => w.taken.val = 0 ∧ liveOf w = 1 ∧ ShadowAt x AfterKey 2 0 w (keygen E 0) ⦄ := by
  unfold work.Work.new
  have := N2_val
  have hm : fresh.val.length = 11544 := by rw [hf, List.length_replicate]
  have hz : Holds fresh.val (List.replicate 11544 0) := hf ▸ holds_zeros _
  refine spec_bind (values_form x.form) fun size ⟨hsize, hle⟩ => ?_
  refine spec_bind (zero_tapes x.form fresh 0#usize size hf (by simp) (fun _ => True) nofun) fun l ⟨hl, _⟩ => ?_
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_pos (hb.2 hk)]
  have one : (do
      let i ← task.Task.work_values x
      let i1 ← 0#usize + i
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) fresh ⟨0#usize, i1⟩
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let k ← circuit.Keygen.new v
      ok (some k)) ⦃ r => ∃ run, r = some run ∧ Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs
        [5904, 5640] (keyPrepare fun _ => 0) run ⦄ := by
    have values : task.Task.work_values x ⦃ i => i.val = 11544 ⦄ := by
      simp only [task.Task.work_values, ht]
      exact spec_bind (work_kind_eq _ _) fun b hb => if_pos (hb.2 hk) ▸ sizes_hold.2.2.1
    refine spec_bind values fun i hi => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (stretch hz _ i1 (by rw [List.length_replicate]; simp; omega)) fun s hs => spec_bind (to_vec32 s) fun v hv =>
      spec_bind (generates.1 v _ ?_) fun run h => (spec_ok _).2 ⟨run, rfl, h⟩
    rw [List.ofFn_const, hv]
    rwa [show i1.val - (0#usize).val = 11544 by simp; omega, show (0#usize).val = 0 from rfl, List.drop_zero,
      List.take_of_length_le (by rw [List.length_replicate])] at hs
  refine spec_bind one ?_
  rintro _ ⟨run, rfl, hF⟩
  refine spec_bind (work_kind_eq _ _) fun b hb => ?_
  rw [if_pos (hb.2 hk), bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  exact ⟨rfl, by simp [liveOf, hv], shadow_key_run hk [5904, 5640] _ run _ [] ⟨rfl, List.length_eq_zero_iff.1 hl, by simp [hv]⟩ rfl rfl hF hc
    (by decide) (by decide) nofun⟩

/-! ## The folds of the check -/
/-- The check has M claims or terms left, and K follows the lock. -/
def FoldsAt (K : Plan Fq) (M : ℕ) (P : Plan Fq) : Prop := ∃ i w X Y Z, 1 ≤ M ∧ M ≤ 16 ^ i ∧ P = folds 0 K i M w X Y Z
def Meet (w : List Fq) : Prop := Engine.Ext.mul (.read (w.getD · 0) 0) (.read (w.getD · 0) 16) = .read (w.getD · 0) 32
open Classical in
/-- The three ends open, and the lock follows if they meet. -/
def EndsAt (K P : Plan Fq) : Prop := ∃ u g, P = .show u [] g ∧ u.length = 48 ∧ ∀ w, g w = if Meet w then .lock K else .stop
theorem check_folds {cs : List (Claim Fq)} (h1 : 1 ≤ cs.length) (h : cs.length ≤ 16 ^ 6) (K : Plan Fq) :
    ∃ f, check 0 cs K = .coin f ∧ ∀ ρ, FoldsAt K cs.length (f ρ) :=
  ⟨_, if_neg (by omega), fun _ => ⟨6, _, _, _, _, h1, h, rfl⟩⟩
theorem FoldsAt.more {K P : Plan Fq} {M : ℕ} (h : FoldsAt K M P) (hM : 2 ≤ M) : ∃ v, ∃ f : List Fq → Engine.Ext Fq → Plan Fq,
    P = .sum v (fun o => .coin (f o)) ∧ v.length = 480 ∧ ∀ o ρ, FoldsAt K ((M + 15) / 16) (f o ρ) := by
  obtain ⟨i, w, X, Y, Z, -, h2, rfl⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  obtain _ | i := i
  · simp at h2
  rw [pow_succ] at h2
  refine ⟨_, _, rfl, by simp [List.length_flatMap], fun o ρ => ⟨i, _, _, _, _, by omega, by omega, rfl⟩⟩
theorem FoldsAt.last {K P : Plan Fq} (h : FoldsAt K 1 P) : ∃ v, ∃ f : List Fq → Engine.Ext Fq → Plan Fq,
    P = .sum v (fun o => .coin (f o)) ∧ v.length = 32 ∧ ∀ o ρ, (ρ = 0 → f o ρ = .stop) ∧ (ρ ≠ 0 → ∃ Q, f o ρ = .echo Q ∧ EndsAt K Q) := by
  obtain ⟨i, w, X, Y, Z, -, -, rfl⟩ := h
  rw [last_eq]
  exact ⟨_, _, rfl, by simp, fun o ρ => ⟨fun h => if_pos h, fun h => ⟨_, if_neg h, _, _, rfl, by simp, fun _ => by unfold Meet; congr⟩⟩⟩
end Refine.Gyre
