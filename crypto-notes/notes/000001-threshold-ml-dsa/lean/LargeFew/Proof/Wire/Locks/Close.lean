import LargeFew.Proof.Wire.Locks.Tabs

/-! # The last message on a view, with true locks and with late ones -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds coupled_unif)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Thin (reads_each reads_ite reads_via reads_foldlM)
open LargeTables (Long)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer) (g : (c : Cell R) → c.Val) {α : Type}

def lockTrue (v : View p) (i : ℕ) (l : p.Signer) : OnC R (Vec 5 Fq) := onC do look (.hash (.lock v i l (← look (.sigma v i l true))))
/-- The streams of all honest locks at a pass are read. -/
def touch (v : View p) (d : Shown) : OnC R Unit := (List.finRange 16).foldlM (fun _ (i : Fin 16) => (d.2 i).join.elim (pure ()) fun _ =>
  (honest Cs v).toList.foldlM (fun _ l => (fun _ => ()) <$> lockTrue v i l) ()) ()
def allKeys (v : View p) : Bare R (Fin 16 → p.Signer → Bool → R.K) := each 16 fun i => each p.N' fun o => if Answers v i ∧ o ∈ honest Cs v then do
    let a : R.K ← if p.chain then look (.sigma v i o false) else pure 0
    let b : R.K ← look (.sigma v i o true); pure fun c => if c then b else a
  else pure 0
def trueSums (M : Sums R) (J : Job R) (v : View p) (key : Fin 16 → R.K) (β k : Fin 16 → p.Signer → Bool → R.K) (i : Fin 16) (o : p.Signer) (c : Bool) : R.K :=
  k i o c + β i o c * (((said R v).2 i).2 + ((M.opened v.list i).2 - if J.Passes v i then key i else 0) + if c then key i else 0)
theorem onC_fresh (M : Sums R) (J j v) : onC (Sum.closing C Cs M J j v) = (do
    let f ← onC (front C M J.named.points (J.number v ·) v)
    let T ← midKeys Cs f.2 v; let t ← sample (unif (p.Signer → p.Signer → R.P))
    let key ← sample (unif (Fin 16 → R.K)); let β ← sample (unif (Fin 16 → p.Signer → Bool → R.K)); let k ← onC (allKeys Cs v)
    pure (pack f.1 f.2 v (cuts Cs f.1 j v T.1 t) (trueSums f.2 J v key β k), f.2)) := by
  simp only [Sum.closing, midKeys, totals, front]
  simp only [onC, via_bind, via_sample, via_pure, bind_assoc, pure_bind, map_bind, map_pure]
  rfl
def fronted (M : Sums R) (D : Fin 16 → Long) (v : View p) (W : Fin 16 → R.P) (E : Fin 16 → R.P × R.K) : Sums R := { M with
  masked := update M.masked v.list fun i => if Masks v i then withNumber (W i) (D i) else M.masked v.list i
  opened := update M.opened v.list fun i => if Opens v i then E i else M.opened v.list i }
def keysOf (v : View p) (i : Fin 16) (o : p.Signer) (c : Bool) : R.K :=
  if Answers v i ∧ o ∈ honest Cs v then (if c then sig g v i o true else if p.chain then sig g v i o false else 0) else 0
def shownOf (M : Sums R) (v : View p) (d : Shown) (u : Fin 16 → p.Signer → Bool → R.K) (i : Fin 16) : p.Signer → Bool → R.K :=
  ((d.2 i).filter fun _ => decide (((said R v).2 i).2 = (M.opened v.list i).2)).elim (u i) fun z o =>
    update (u i o) z.isSome (if o ∈ honest Cs v then sig g v i o z.isSome else 0)

variable {C Cs g} {B B' : Rec R} {T T' : Cells R} {set} {v : View p} {i : ℕ} {j : p.Signer} {J : Job R} {M M' : Sums R}
theorem law_each {n : ℕ} {f : Fin n → OnC R α} {a : Fin n → α} (h : ∀ i, law g (f i) T = .pure (a i, T)) : law g (each n f) T = .pure (a, T) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    rw [each, law_seq, h 0, PMF.pure_bind, law_seq, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail a) rfl)
theorem onC_each {n : ℕ} (f : Fin n → Bare R α) : onC (each n f) = each n fun i => onC (f i) := via_each ..
theorem law_sig {l b} : law g (onC (look (.sigma v i l b))) T = .pure (sig g v i l b, T) := (congrArg (law g · T) (onC_look _)).trans (law_cell id)
theorem law_front {y D} : law g (onC (front C M y D v)) T = (unif (Fin 16 → R.P)).bind fun W => (unif (Fin 16 → R.P × R.K)).bind fun E =>
    .pure ((restOf C g y v.list.coin.1, fronted M D v W E), T) := law_hard_seq (.table (.rows v.list.coin.1)) id _
theorem law_allKeys : law g (onC (allKeys Cs v)) T = .pure (keysOf Cs g v, T) := by
  rw [allKeys, onC_each]
  refine law_each fun i => ?_
  rw [onC_each]
  refine law_each fun o => ?_
  unfold keysOf
  by_cases a : Answers v i ∧ o ∈ honest Cs v
  · simp only [if_pos a]
    by_cases c : p.chain = true
    · simp only [if_pos c]; exact (law_hard_seq (.table (.sigma v i o false)) id _).trans (law_hard_seq (.table (.sigma v i o true)) id _)
    · simp only [if_neg c]; exact law_hard_seq (.table (.sigma v i o true)) id _
  · simp only [if_neg a]; rfl
theorem law_shown {d u} : law g (onC (shownKeys Cs M v d u)) T = .pure (shownOf Cs g M v d u, T) := by
  rw [shownKeys, onC_each]
  refine law_each fun i => ?_
  unfold shownOf
  cases (d.2 i).filter fun _ => decide (((said R v).2 i).2 = (M.opened v.list i).2) with
  | none => rfl
  | some z =>
    rw [Option.elim_some, Option.elim_some, onC_each]
    refine law_each fun o => ?_
    split_ifs
    · exact law_hard_seq (.table (.sigma v i o z.isSome)) id _
    · rfl
theorem reads_onC {A : Cell R → Prop} {q : Bare R α} (h : Reads (fun | .inr z => A (.table z)) q) : Reads A (onC q) :=
  reads_via (fun | .inr _, a => ⟨a, fun _ => trivial⟩) h
theorem reads_xis {A : Cell R → Prop} (h : ∀ o ∈ honest Cs v, (∃ i, Answers v i) → A (.table (.xi v o))) : Reads A (onC (xis Cs v)) := by
  refine reads_onC (reads_each fun o => ?_)
  split_ifs with c
  exacts [⟨h o c.1 c.2, fun _ => trivial⟩, trivial]
theorem reads_mid {A : Cell R → Prop} (h : ∀ o ∈ honest Cs v, (∃ i, Answers v i) → A (.table (.xi v o))) : Reads A (midKeys Cs M v) :=
  (reads_xis h).bind fun _ _ _ => trivial
theorem mid_congr (a : M.masked = M'.masked) (b : M.opened = M'.opened) : midKeys Cs M v = midKeys Cs M' v := by
  have : omega M v = omega M' v := by funext key i; simp only [omega, a, b]
  simp only [midKeys, totals, factored, this]

/-- The sums in bodies: on live positions they agree, unless λ' meets the error of the reply. -/
theorem sums_coupled {d : Shown} (sh : J.Shows v d) (op : M.opened = M'.opened) :
    Coupled (fun u u' => ∀ (i : Fin 16) o (c : Bool), Answers v i → J.Live v i → (c = true ∨ p.chain = true) → u i o c = u' i o c) 1 (#(answers v) / Fintype.card R.K)
      ((unif (Fin 16 → R.K)).bind fun key => (unif (Fin 16 → p.Signer → Bool → R.K)).map fun β => trueSums M J v key β (keysOf Cs g v))
      ((unif (Fin 16 → p.Signer → Bool → R.K)).map (shownOf Cs g M' v d)) := by
  intro F F' one le
  let ε (i : Fin 16) : R.K := ((said R v).2 i).2 + (M.opened v.list i).2
  have rare : mean (unif (Fin 16 → R.K)) (fun key => ind (∃ i ∈ answers v, key i = ε i)) ≤ #(answers v) / Fintype.card R.K := by
    refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (Fintype.card R.K : ℝ≥0∞)⁻¹ fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul, div_eq_mul_inv]))
    refine (Guess.mean_onto (Pi.evalAddMonoidHom (fun _ : Fin 16 => R.K) i) (fun y => ⟨fun _ => y, rfl⟩) fun y => ind (y = ε i)).trans_le ?_
    rw [mean_ind_eq, unif_apply]
  rw [mean_bind, one_mul, ← mean_const (unif (Fin 16 → R.K)) (mean _ F')]
  refine (mean_le_add_bad _ (B := fun key => ∃ i ∈ answers v, key i = ε i) (fun _ => mean_le_one _ one) fun key _ good => ?_).trans (add_le_add_right rare _)
  let x (i : Fin 16) (c : Bool) : R.K := ((said R v).2 i).2 + ((M.opened v.list i).2 - if J.Passes v i then key i else 0) + if c then key i else 0
  let e (i o c) : R.K ≃ R.K := if h : x i c = 0 then .refl _ else (Equiv.mulRight₀ (x i c) h).trans (Equiv.addLeft (keysOf Cs g v i o c))
  rw [mean_map, mean_map, ← mean_unif_equiv (Equiv.piCongrRight fun i => Equiv.piCongrRight fun o => Equiv.piCongrRight fun c => e i o c)
    fun u => F' (shownOf Cs g M' v d u)]
  refine mean_mono _ fun β _ => le _ _ fun i o c a lv ch => ?_
  have ne : key i ≠ ε i := fun q => good ⟨i, mem_filter.2 ⟨mem_univ _, a⟩, q⟩
  have fresh (h : x i c ≠ 0) : trueSums M J v key β (keysOf Cs g v) i o c = e i o c (β i o c) := by simp only [e, dif_neg h]; rfl
  have same (h : c = true ↔ J.Passes v i) : x i c = ε i := by
    simp only [x, ε]; by_cases q : J.Passes v i
    · rw [if_pos q, if_pos (h.2 q)]; ring
    · rw [if_neg q, if_neg (mt h.1 q)]; ring
  have other (h : ¬ (c = true ↔ J.Passes v i)) : x i c ≠ 0 := by
    have : x i c = ε i - key i := by
      simp only [x, ε]; by_cases q : J.Passes v i
      · rw [if_pos q, if_neg fun z => h (iff_of_true z q)]; ring
      · rw [if_neg q, if_pos (by_contra fun z => h (iff_of_false z q)), CharTwo.sub_eq_add (x := _ + _)]; ring
    rw [this]; exact sub_ne_zero.2 ne.symm
  have vb : (J.verdict v i).isSome = true ↔ J.Passes v i := by unfold Job.verdict; split_ifs with q <;> simp [q]
  simp only [shownOf, (sh i).2, if_pos (And.intro a lv), ← op, Option.filter]
  split_ifs with q
  · rw [Option.elim_some]
    by_cases h : c = true ↔ J.Passes v i
    · obtain rfl : c = (J.verdict v i).isSome := Bool.eq_iff_iff.2 (h.trans vb.symm)
      rw [update_self]
      show keysOf Cs g v i o _ + β i o _ * x i _ = _
      rw [same h, show ε i = 0 by simp only [ε]; rw [of_decide_eq_true q]; exact CharTwo.add_self_eq_zero _, mul_zero, add_zero, keysOf]
      by_cases m : o ∈ honest Cs v
      · rw [if_pos ⟨a, m⟩, if_pos m]
        cases z : (J.verdict v i).isSome
        · simpa [z] using fun n : p.chain = false => by simp [z, n] at ch
        · rfl
      · rw [if_neg (m ·.2), if_neg m]
    · rw [update_of_ne (fun z => h (by rw [z]; exact vb))]; exact fresh (other h)
  · refine fresh ?_
    by_cases h : c = true ↔ J.Passes v i
    · rw [same h]; exact fun z => q (decide_eq_true (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z))
    · exact other h

/-- The notes but for the values on locks, which only grow. -/
structure Grown (M M' : Sums R) : Prop where
  (terms : M'.terms = M.terms) (sent : M'.sent = M.sent) (masked : M'.masked = M.masked) (opened : M'.opened = M.opened) (set : ∀ c, M.set c ≠ none → M'.set c ≠ none)
theorem Grown.trans {M'' : Sums R} (a : Grown M M') (b : Grown M' M'') : Grown M M'' :=
  ⟨b.terms.trans a.terms, b.sent.trans a.sent, b.masked.trans a.masked, b.opened.trans a.opened, fun c h => b.set c (a.set c h)⟩
theorem law_lock {l} : law g (lockTrue v i l) T = ro Cell.law (hashAt (.lock v i l (sig g v i l true))) T :=
  (law_hard_seq (.table (.sigma v i l true)) id _).trans ((congrArg (law g · T) (onC_look _)).trans (law_soft trivial))
theorem onC_fold {β γ : Type} (f : β → γ → Bare R β) (l : List γ) (b : β) : onC (l.foldlM f b) = l.foldlM (fun b c => onC (f b c)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp only [List.foldlM_cons, onC_seq, ih]
theorem locks_coupled (e : B.jobs v.list.coin.1 = some J) (h : Tabs C Cs g B M.set T T') :
    Coupled (fun r r' => Tabs C Cs g B r'.1.set r.2 r'.2 ∧ Grown M r'.1 ∧ ∀ l ∈ honest Cs v, r'.1.set (v, i, l, sig g v i l true) ≠ none) 1 0
      (law g ((honest Cs v).toList.foldlM (fun _ l => (fun _ => ()) <$> lockTrue v i l) ()) T) (law g (onC (setLocks Cs M v i (share C Cs g J v i))) T') := by
  rw [setLocks, onC_fold]
  refine (coupled_fold (fun L (r : Unit × Cells R) (r' : Sums R × Cells R) => Tabs C Cs g B r'.1.set r.2 r'.2 ∧ Grown M r'.1 ∧
    ∀ l ∈ honest Cs v, l ∉ L → r'.1.set (v, i, l, sig g v i l true) ≠ none) (fun l L r r' ⟨t, gr, done⟩ => ?_) _
    ⟨h, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun l m n => (n (mem_toList.2 m)).elim⟩).mono (fun r r' k => ⟨k.1, k.2.1, fun l m => k.2.2 l m List.not_mem_nil⟩) le_rfl le_rfl
  have e' : law g (onC (do pure { r'.1 with set := update r'.1.set (v, i, l, ← look (.sigma v i l true)) (some ((← look (.ahead v i l)) - share C Cs g J v i l)) })) r'.2 =
      (ro Cell.law (.table (.ahead v i l)) r'.2).map fun a => ({ r'.1 with set := update r'.1.set (v, i, l, sig g v i l true) (some (a.1 - share C Cs g J v i l)) }, a.2) :=
    (law_hard_seq (.table (.sigma v i l true)) id _).trans (law_soft_seq (.table (.ahead v i l)) trivial _)
  refine coupled_congr ((law_map ..).trans (congrArg _ law_lock)) e' ?_
  refine Coupled.map ((t.lock e).mono (fun a a' ⟨q, t', w⟩ => ?_) le_rfl le_rfl)
  have keep (c) (n : r'.1.set c ≠ none) : update r'.1.set (v, i, l, sig g v i l true) (some (a'.1 - share C Cs g J v i l)) c ≠ none := by
    rw [update_apply]; split_ifs; exacts [nofun, n]
  refine ⟨q ▸ t'.put w, ⟨gr.terms, gr.sent, gr.masked, gr.opened, fun c n => keep c (gr.set c n)⟩, fun o m n => ?_⟩
  by_cases c : o = l
  · subst c; dsimp only; rw [update_self]; nofun
  · exact keep _ (done o m (by simp [c, n]))
theorem unlock_coupled {d : Shown} (e : B.jobs v.list.coin.1 = some J) (sh : J.Shows v d) (h : Tabs C Cs g B M.set T T') :
    Coupled (fun r r' => Tabs C Cs g B r'.1.set r.2 r'.2 ∧ Grown M r'.1 ∧
        ∀ i : Fin 16, (d.2 i).join ≠ none → ∀ l ∈ honest Cs v, r'.1.set (v, i, l, sig g v i l true) ≠ none) 1 0 (law g (touch Cs v d) T)
      (law g ((List.finRange 16).foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
        onC (setLocks Cs M v i (← byStreams C Cs v i j (Z - response (restOf C g J.named.points v.list.coin.1) v i)))) M) T') := by
  refine (coupled_fold (fun L (r : Unit × Cells R) (r' : Sums R × Cells R) => Tabs C Cs g B r'.1.set r.2 r'.2 ∧ Grown M r'.1 ∧
    ∀ i : Fin 16, i ∉ L → (d.2 i).join ≠ none → ∀ l ∈ honest Cs v, r'.1.set (v, i, l, sig g v i l true) ≠ none) (fun i L r r' ⟨t, gr, done⟩ => ?_) _
    ⟨h, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun i n => (n (List.mem_finRange i)).elim⟩).mono (fun r r' k => ⟨k.1, k.2.1, fun i => k.2.2 i List.not_mem_nil⟩) le_rfl le_rfl
  rcases z : (d.2 i).join with _ | Z
  · refine Coupled.pure ⟨t, gr, fun i' n c => done i' (fun m => ?_) c⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [c z, n m]
  · obtain rfl : Z = whole J v i := by
      rw [(sh i).2] at z
      split_ifs at z
      · rw [Job.verdict] at z; split_ifs at z <;> cases z; rfl
      · cases z
    rw [Option.elim_some, Option.elim_some]
    refine coupled_congr rfl (law_hard_seq (.table (.streams v.list.coin.1)) id _) ?_
    refine (locks_coupled e t).mono (fun a a' ⟨t', gr', new⟩ => ⟨t', gr.trans gr', fun i' n c l m => ?_⟩) le_rfl le_rfl
    by_cases q : i' = i
    · exact q ▸ new l m
    · exact gr'.set _ (done i' (by simp [q, n]) c l m)

end LargeFew.Wire.Locks
