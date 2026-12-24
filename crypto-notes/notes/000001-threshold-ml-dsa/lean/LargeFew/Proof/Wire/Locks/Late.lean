import LargeFew.Proof.Wire.Locks.Close

/-! # From true locks to late ones, until a guess at a shut key holds -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds coupled_unif)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Thin (reads_each reads_ite reads_via reads_foldlM)
open MoulinTables (Name)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer) (k : ℕ) (g : (c : Cell R) → c.Val) {α : Type}

abbrev Jobs (R : Rings p) := p.Req → Option (Job R)
def firstPart (s : Sums R × Jobs R) (j : p.Signer) (v : View p) (d : Option Shown) : Bare R (Msg R × Sums R) :=
  ((s.2 v.list.coin.1).filter fun _ => d.isSome).elim ((·, s.1) <$> sample (unif (Msg R))) fun J =>
    (fun r => (r.1 - ∑ l ∈ (v.list.signers \ Cs).erase j, s.1.sent v l, r.2)) <$> Sum.closing C Cs s.1 J j v
/-- The board with true locks, where these are read at a pass. -/
def eager : (x : Post R) → Sums R × Jobs R → OnC R (x.Reply × Sums R × Jobs R)
  | .step j v _ d, s => do
    let r ← onC (firstPart C Cs s j v d) >>= fun r => d.elim (pure ()) (touch Cs v) >>= fun _ => pure r
    let b ← bodiesBy ownTrue v j
    pure ((only v r.1, 0) + b, { r.2 with sent := update r.2.sent v (update (r.2.sent v) j r.1) }, s.2)
  | x, s => lifted (Sum.fresh C Cs) x s
theorem blur_eager (x : Post R) (s) : Blur Cell.law (eager C Cs x s) (lifted (Sum.fresh C Cs) x s) := by
  cases x with
  | step j v y d =>
    have e : lifted (Sum.fresh C Cs) (.step j v y d) s = (onC (firstPart C Cs s j v d) >>= fun r => pure r) >>= fun r => bodiesBy ownTrue v j >>= fun b =>
        pure ((only v r.1, 0) + b, { r.2 with sent := update r.2.sent v (update (r.2.sent v) j r.1) }, s.2) := by
      rw [lifted, Sum.fresh, onC_eq, onC_seq, bind_pure, ← onC_bodies]
      exact congrArg _ (funext fun r => onC_seq ..)
    rw [e]
    exact (Blur.right _ fun r => Blur.drop _ _).left _
  | _ => exact .refl _
structure Alike (B : Rec R) (M M' : Sums R) : Prop where
  (terms : M.terms = M'.terms) (masked : M.masked = M'.masked) (opened : M.opened = M'.opened) (sent : ∀ v, ¬ Complete Cs B v → M.sent v = M'.sent v)
def Locked (B : Rec R) (M : Sums R) : Prop := ∀ v i l, Opened Cs B (.sigma v i l true) → M.set (v, i, l, sig g v i l true) ≠ none
def Near (B : Rec R) (s : (Sums R × Jobs R) × Cells R) (t : St R × Cells R) : Prop :=
  t.1.B = B ∧ Good C Cs k B ∧ s.1.2 = B.jobs ∧ Alike Cs B s.1.1 t.1.M ∧ Tabs C Cs g B t.1.M.set s.2 t.2 ∧ Locked Cs g B t.1.M
abbrev lateBoard := board (R := R) C Cs false (midKeys Cs) (byStreams C Cs)

variable {C Cs k g} {B B' : Rec R} {T T' : Cells R} {v : View p} {i : ℕ} {j : p.Signer} {J : Job R} {M M' : Sums R}
theorem close_coupled {d : Shown} (e : B.jobs v.list.coin.1 = some J) (sh : J.Shows v d) (al : Alike Cs B M M') (h : Tabs C Cs g B M'.set T T') :
    Coupled (fun (r : (Msg R × Sums R) × Cells R) (r' : (Msg R × Sums R × Leak R) × Cells R) =>
        (r.1.1.1 = r'.1.1.1 ∧ r.1.1.2.1 = r'.1.1.2.1 ∧ r.1.1.2.2.1 = r'.1.1.2.2.1 ∧
          ∀ (i : Fin 16) o (c : Bool), Answers v i → J.Live v i → (c = true ∨ p.chain = true) → r.1.1.2.2.2 i o c = r'.1.1.2.2.2 i o c) ∧
        Alike Cs B r.1.2 r'.1.2.1 ∧ Tabs C Cs g B r'.1.2.1.set r.2 r'.2 ∧ (∀ c, M'.set c ≠ none → r'.1.2.1.set c ≠ none) ∧
        ∀ i : Fin 16, (d.2 i).join ≠ none → ∀ l ∈ honest Cs v, r'.1.2.1.set (v, i, l, sig g v i l true) ≠ none) 1 (#(answers v) / Fintype.card R.K)
      (law g (onC (Sum.closing C Cs M J j v) >>= fun r => touch Cs v d >>= fun _ => pure r) T)
      (law g (closeBy C Cs (midKeys Cs) (byStreams C Cs) M' J.named.points j v d) T') := by
  rw [onC_fresh, closeBy]
  simp only [bind_assoc, pure_bind, law_seq, law_front, PMF.bind_bind, PMF.pure_bind]
  have bind0 {α β α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {μ μ' ε} {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel 1 0 μ μ')
      (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 ε (f a) (f' b)) : Coupled Rel₂ 1 ε (μ.bind f) (μ'.bind f') := by simpa using c.bind c₂
  refine bind0 (.refl _) ?_; rintro W _ rfl
  refine bind0 (.refl _) ?_; rintro E _ rfl
  set N := fronted M (J.number v ·) v W E
  set N' := fronted M' (fun i => (d.1 i).getD 0) v W E
  have al' : Alike Cs B N N' := by
    refine ⟨al.terms, ?_, by simp only [N, N', fronted, al.opened], al.sent⟩
    simp only [N, N', fronted, al.masked]
    congr 1; funext i; split_ifs with m
    · rw [(sh i).1 m]; rfl
    · rfl
  rw [mid_congr al'.masked al'.opened, law, law, law_hard (reads_mid fun _ _ _ => id), law_hard (reads_mid fun _ _ _ => id), PMF.bind_map, PMF.bind_map]
  refine bind0 (.refl _) ?_; rintro t₁ _ rfl
  simp only [Function.comp, law, lawWith_sample, PMF.bind_map]
  refine bind0 (.refl _) ?_; rintro t₂ _ rfl
  simp only [Function.comp_def, law_allKeys, law_shown, PMF.pure_bind]
  have := (sums_coupled (g := g) (Cs := Cs) sh al'.opened).bind (k₂ := 1) (ε₂ := 0) fun u u' q => coupled_seq (unlock_coupled (j := j) (M := N') e sh h)
    (f := fun r => .pure ((pack (restOf C g J.named.points v.list.coin.1) N v (cuts Cs (restOf C g J.named.points v.list.coin.1) j v t₁.1 t₂) u, N), r.2))
    (g := fun r => .pure ((pack (restOf C g J.named.points v.list.coin.1) r.1 v (cuts Cs (restOf C g J.named.points v.list.coin.1) j v t₁.1 t₂) u', r.1, t₁.2), r.2))
    fun r r' ⟨t, gr, new⟩ => Coupled.pure (Rel := fun (r : (Msg R × Sums R) × Cells R) (r' : (Msg R × Sums R × Leak R) × Cells R) =>
        (r.1.1.1 = r'.1.1.1 ∧ r.1.1.2.1 = r'.1.1.2.1 ∧ r.1.1.2.2.1 = r'.1.1.2.2.1 ∧
          ∀ (i : Fin 16) o (c : Bool), Answers v i → J.Live v i → (c = true ∨ p.chain = true) → r.1.1.2.2.2 i o c = r'.1.1.2.2.2 i o c) ∧
        Alike Cs B r.1.2 r'.1.2.1 ∧ Tabs C Cs g B r'.1.2.1.set r.2 r'.2 ∧ (∀ c, M'.set c ≠ none → r'.1.2.1.set c ≠ none) ∧
        ∀ i : Fin 16, (d.2 i).join ≠ none → ∀ l ∈ honest Cs v, r'.1.2.1.set (v, i, l, sig g v i l true) ≠ none)
      (by exact ⟨⟨by simp only [pack, gr.masked, al'.masked], by simp only [pack, gr.opened, al'.opened], rfl, fun i o c a b ch => by simp only [pack, Pi.sub_apply, q i o c a b ch]⟩,
        ⟨al'.terms.trans gr.terms.symm, al'.masked.trans gr.masked.symm, al'.opened.trans gr.opened.symm, fun u n => (al'.sent u n).trans (by rw [gr.sent])⟩,
        t, gr.set, new⟩)
  simpa only [mul_one, add_zero, PMF.bind_bind, PMF.bind_map, Function.comp_def, lawWith_pure] using this

theorem opened_back (gd : Good C Cs k B) {x : Post R} (a : B.Allows C Cs k x) (r) {u n l b} (o : Opened Cs (B.after x r) (.sigma u n l b)) :
    Opened Cs B (.sigma u n l b) ∨ ∃ j y d, x = .step j u y (some d) := by
  obtain ⟨o₁, o₂, o₃, J, e, o₄⟩ := o
  suffices Complete Cs B u ∨ ∃ j y d, x = .step j u y (some d) from this.imp_left fun c => by
    obtain ⟨o, m⟩ := c.2
    obtain ⟨J', e'⟩ := Option.ne_none_iff_exists'.1 (gd.who u o m).2.2.2
    cases e.symm.trans ((later B x r).jobs _ _ e')
    exact ⟨o₁, c, o₃, J, e', o₄⟩
  cases x with
  | step j v y d =>
    refine ((complete_step a).1 o₂).imp_right fun ⟨q, h⟩ => ?_
    obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨j, y, d, by rw [q]⟩
  | _ => exact .inl o₂
theorem handing_eq (M : Sums R) (done Ω a x) : M.handing (X := Empty) (Y := fun _ => Unit) C done Ω a x =
    (fun r => (r.1, { M with terms := r.2.terms })) <$> ({ terms := M.terms } : Sums R).handing C done Ω a x := by
  simp only [Sums.handing, map_bind, map_pure]
theorem reads_handing {A : Cell R → Prop} (h : ∀ x, A (.table (.rows x))) (M : Sums R) (done Ω a x) : Reads A (onC (M.handing C done Ω a x)) :=
  reads_onC (Reads.bind ⟨h x, fun _ => trivial⟩ fun _ => Reads.bind (reads_each fun _ => reads_each fun _ =>
    reads_ite (reads_ite trivial (reads_ite trivial fun _ => trivial)) trivial) fun _ => trivial)
theorem hard_of_mine {z : Table R} (h : Toss.Mine z) : ¬ Soft (.table z) := by
  rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact id | exact h.elim
theorem law_readH {z : Hash R} (n : ¬ Toss.Mine (.hash z)) (h : ∀ v i j k, z = .lock v i j k → M.set (v, i, j, k) = none) :
    law g (readH M z) T = ro Cell.law (hashAt z) T := by
  cases z with
  | commit => exact (n trivial).elim
  | lock v i j k => rw [readH, Sums.read, h v i j k rfl]; exact (congrArg (law g · T) (onC_look _)).trans (law_soft trivial)
  | _ => exact law_soft trivial

theorem late_send {y d log leak acc} (a : B.Allows C Cs k (.step j v y d)) (gd : Good C Cs k B) (al : Alike Cs B M M') (tb : Tabs C Cs g B M'.set T T')
    (lk : Locked Cs g B M') : Coupled (fun (r : (Message R × Sums R × Jobs R) × Cells R) (r' : (Message R × St R) × Cells R) => Bad g r'.1.2.log ∨ r.1.1 = r'.1.1 ∧
      Near C Cs k g (B.after (.step j v y d) r.1.1) (r.1.2, r.2) (r'.1.2, r'.2)) 1 (cost (.step j v y d) / Fintype.card R.K)
      (law g (eager C Cs (.step j v y d) (M, B.jobs)) T) (law g (lateBoard C Cs (.step j v y d) ⟨B, M', log, leak, acc⟩) T') := by
  have gd' := gd.after a
  obtain ⟨a₁, a₂, a₃, -, -, -, ⟨J, e, rfl, sh⟩, -⟩ := id a
  replace e : B.jobs v.list.coin.1 = some J := e
  have l := later B (.step j v J.named.points d) 0
  have mine : j ∈ (B.after (.step j v J.named.points d) 0).who v := mem_step.2 (.inr ⟨rfl, rfl⟩)
  have tail (δ) {μ : PMF ((Msg R × Sums R) × Cells R)} {μ' : PMF ((Msg R × Sums R × Leak R) × Cells R)} (c : Coupled (fun r r' =>
      (r.1.1.1 = r'.1.1.1 ∧ r.1.1.2.1 = r'.1.1.2.1 ∧ r.1.1.2.2.1 = r'.1.1.2.2.1 ∧ ∀ (i : Fin 16) o (c : Bool), Answers v i → (d = none ∨ J.Live v i) →
        (c = true ∨ p.chain = true) → r.1.1.2.2.2 i o c = r'.1.1.2.2.2 i o c) ∧ (d = none → r.1.1 = r'.1.1) ∧ Alike Cs B r.1.2 r'.1.2.1 ∧
        Tabs C Cs g B r'.1.2.1.set r.2 r'.2 ∧ Locked Cs g (B.after (.step j v J.named.points d) 0) r'.1.2.1) 1 δ μ μ') :
      Coupled (fun (r : (Message R × Sums R × Jobs R) × Cells R) (r' : (Message R × St R) × Cells R) => Bad g r'.1.2.log ∨ r.1.1 = r'.1.1 ∧
        Near C Cs k g (B.after (.step j v J.named.points d) r.1.1) (r.1.2, r.2) (r'.1.2, r'.2)) 1 δ
        (μ.bind fun r => law g (bodiesBy ownTrue v j >>= fun b =>
          pure ((only v r.1.1, 0) + b, { r.1.2 with sent := update r.1.2.sent v (update (r.1.2.sent v) j r.1.1) }, B.jobs)) r.2)
        (μ'.bind fun r => law g (bodiesBy ownTrue v j >>= fun b => pure ((only v r.1.1, 0) + b, (⟨B.after (.step j v J.named.points d) 0,
          { r.1.2.1 with sent := update r.1.2.1.sent v (update (r.1.2.1.sent v) j r.1.1) }, log, update leak v (r.1.2.2.or (leak v)),
          acc + r.1.2.2.elim 0 fun e => Guess.weight R.wide e.2⟩ : St R))) r.2) := by
    refine coupled_then c fun r r' ⟨⟨q₁, q₂, q₃, q₄⟩, q₅, al', t, lk'⟩ => ?_
    rw [law_seq, law_seq]
    refine coupled_seq ((t.mono l).bodies mine (fun i => if J.Live v i then 0 else r'.1.1.2.2.2 i - r.1.1.2.2.2 i) (fun i => t.same _ fun x => a₂ x.2.1)
      fun i b ne => ?_) fun b b' ⟨q, t'⟩ => Coupled.pure (.inr ⟨?_, rfl, gd' _, rfl, ⟨al'.terms, al'.masked, al'.opened, fun u n => ?_⟩, t', lk'⟩)
    · have dead : ¬ J.Live v i := fun x => ne (if_pos x)
      exact ⟨⟨mine, b, J, e, dead⟩, by_contra fun x => (t.asked (.body ..) x rfl).elim a₂ (dead_shut a₃ e b dead (by simp [trueChain]))⟩
    · rw [q, add_comm b'.1, ← add_assoc]
      refine congrArg (· + b'.1) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) (add_zero _))
      · funext i; simp [only, q₁]
      · funext i; simp [only, q₂]
      · funext i; simp [only, q₃]
      · funext i o c
        simp only [only, Prod.snd_add, Prod.fst_add, Pi.add_apply]
        split_ifs with x z
        · simp [q₄ i o c x.1 (.inr z) x.2.2]
        · simp
        · simp
    · dsimp only
      by_cases c : u = v
      · subst c
        rw [update_self, update_self, al'.sent u (not_complete a), q₅ (by_contra fun z => n ((complete_step a).2 (.inr ⟨rfl, z⟩)))]
      · rw [update_of_ne c, update_of_ne c, al'.sent u fun z => n (z.mono l)]
  simp only [eager, lateBoard, board, Bool.false_eq_true, if_false]
  refine coupled_congr (law_seq ..) (law_seq ..) (tail _ ?_)
  cases d with
  | none =>
    have e₁ : firstPart C Cs (M, B.jobs) j v none = (·, M) <$> sample (unif (Msg R)) := by simp only [firstPart, e]; rfl
    rw [e₁]
    refine (coupled_binds (unif (Msg R)) fun m _ => Coupled.pure ⟨⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl⟩, fun _ => rfl, al, tb, fun u n o x => ?_⟩).mono
      (fun _ _ => id) le_rfl zero_le
    exact lk u n o ((opened_back gd a _ x).resolve_right nofun)
  | some d =>
    have e₁ : onC (firstPart C Cs (M, B.jobs) j v (some d)) >>= (fun r => touch Cs v d >>= fun _ => pure r) =
        (fun r => (r.1 - ∑ l ∈ (honest Cs v).erase j, M.sent v l, r.2)) <$> (onC (Sum.closing C Cs M J j v) >>= fun r => touch Cs v d >>= fun _ => pure r) := by
      simp only [firstPart, e, Option.filter, Option.isSome_some, if_true, Option.elim_some, onC_map, bind_map_left, map_bind, map_pure]
    rw [Option.elim_some, Option.elim_some, e₁, law_map, law_map, al.sent v (not_complete a)]
    refine Coupled.map ((close_coupled e (sh d rfl) al tb).mono (fun r r' ⟨⟨q₁, q₂, q₃, q₄⟩, al', t, old, new⟩ => ⟨⟨by simp [q₁], by simp [q₂], by simp [q₃],
      fun i o c b lv ch => by simp [q₄ i o c b (lv.resolve_left nofun) ch]⟩, nofun, al', t, fun u n o x => ?_⟩) le_rfl le_rfl)
    rcases opened_back gd a _ x with z | ⟨_, _, _, z⟩
    · exact old _ (lk u n o z)
    · cases z
      obtain ⟨o₁, -, o₃, J', e', o₄, o₅⟩ := x
      cases e.symm.trans e'
      refine new ⟨n, a₃.lt16 o₃⟩ ?_ o o₁
      rw [(sh d rfl _).2, if_pos ⟨o₃, o₄⟩, Job.verdict, if_pos (o₅.1 rfl)]; nofun

theorem late_step {x : Post R} {s t} (a : B.Allows C Cs k x) (h : Near C Cs k g B s t) :
    Coupled (fun r r' => Bad g r'.2.1.log ∨ r.1 = r'.1 ∧ Near C Cs k g (B.after x r.1) r.2 r'.2) 1 (cost x / Fintype.card R.K)
      (under (mix Cell.law Soft g) (eager C Cs) x s) (under (mix Cell.law Soft g) (lateBoard C Cs) x t) := by
  obtain ⟨⟨M, jobs⟩, T⟩ := s
  obtain ⟨⟨B, M', log, leak, acc⟩, T'⟩ := t
  obtain ⟨rfl, gd, rfl, al, tb, lk⟩ := h
  have gd' := gd.after a
  refine Coupled.map ?_
  cases x with
  | other z =>
    refine coupled_congr (law_hard_seq (.table z) (hard_of_mine a) _) (a' := .pure _) (b' := .pure ((g (.table z), ⟨B, M', log, leak, acc⟩), T')) ?_
      ((Coupled.pure (.inr ⟨rfl, rfl, gd, rfl, al, tb, lk⟩)).mono (fun _ _ => id) le_rfl zero_le)
    simp only [lateBoard, board, if_pos (show Toss.Mine z from a)]
    exact law_hard_seq (.table z) (hard_of_mine a) _
  | hash z =>
    have sf : Soft (hashAt z) := by cases z <;> first | trivial | exact (a trivial).elim
    refine coupled_congr (b' := (law g (readH M' z) T').map fun r => ((r.1, ⟨B, M', (shut Cs B z).toList ++ log, leak, acc⟩), r.2))
      (a' := (ro Cell.law (hashAt z) T).map fun r => ((r.1, M, B.jobs), r.2)) ?_ ?_ (Coupled.mono ?_ (fun _ _ => id) le_rfl zero_le)
    · rw [eager, lifted, Sum.fresh, onC_eq]; exacts [law_soft_seq (hashAt z) sf _, nofun]
    · simp only [lateBoard, board, Bool.false_eq_true, false_and, if_false]; exact law_map ..
    have same (n : ∀ v i j k, z = .lock v i j k → M'.set (v, i, j, k) = none) (ex : ¬ Exempt g B T' z) (own : Real g z → Own Cs B z) :
        Coupled (fun (r : (z.Val × Sums R × Jobs R) × Cells R) (r' : (z.Val × St R) × Cells R) => Bad g r'.1.2.log ∨ r.1.1 = r'.1.1 ∧
          Near C Cs k g B (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 ((ro Cell.law (hashAt z) T).map fun r => ((r.1, M, B.jobs), r.2))
          ((law g (readH M' z) T').map fun r => ((r.1, ⟨B, M', (shut Cs B z).toList ++ log, leak, acc⟩), r.2)) := by
      rw [law_readH a n]
      exact Coupled.map ((tb.read (tb.same z ex) own).mono (fun r r' ⟨e, t, _⟩ => .inr ⟨e, rfl, gd, rfl, al, t, lk⟩) le_rfl le_rfl)
    by_cases re : Real g z
    swap
    · refine same (fun v i j k e => by_contra fun c => re ?_) (fun x => re ?_) (re · |>.elim)
      · obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c; exact e ▸ (tb.set _ _ _ _ _ c).1
      · cases z <;> first | exact x.1 | exact x.elim
    obtain ⟨sp, all⟩ := real_iff.1 re
    rcases q : shut Cs B z with _ | q'
    swap
    · refine Coupled.of_forall _ fun b hb _ => .inl ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      exact ⟨q', List.mem_cons_self, all _ (shut_some q).1⟩
    have op := shut_none sp q
    rw [← q]
    cases z with
    | commit => exact re.elim
    | tell => exact same nofun id fun _ => trivial
    | body v i j c =>
      refine same nofun (fun ⟨_, m, b, J, e, d⟩ => dead_shut (gd.who _ _ m).2.1 e b d sp op) fun _ => .inr op
    | lock v i j c =>
      obtain rfl : c = sig g v i j true := re
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (lk v i j (op _ List.mem_cons_self))
      rw [ro_some _ (tb.set _ _ _ _ _ e).2, readH, Sums.read, e, PMF.pure_map]
      exact coupled_congr rfl (PMF.pure_map ..) (Coupled.pure (.inr ⟨rfl, rfl, gd, rfl, al, tb, lk⟩))
  | hand a' x J Ω done =>
    rw [eager, lifted, Sum.fresh, onC_eq]
    swap; · nofun
    simp only [lateBoard, board]
    rw [handing_eq M, handing_eq M', al.terms, onC_map, onC_map, onC_map, lawWith_map, lawWith_map, lawWith_map, lawWith_map,
      law_hard (reads_handing (fun _ => id) ..), law_hard (reads_handing (fun _ => id) ..)]
    simp only [PMF.map_comp]
    refine (coupled_maps _ fun r _ => .inr ⟨rfl, rfl, gd' _, rfl, ⟨rfl, al.masked, al.opened, fun v n => al.sent v n⟩, tb.mono (later ..), fun v i l o => ?_⟩).mono
      (fun _ _ => id) le_rfl zero_le
    exact lk v i l ((opened_back gd a _ o).resolve_right nofun)
  | respond j v i =>
    obtain ⟨J, e⟩ := Option.ne_none_iff_exists'.1 (gd.who v j a.1).2.2.2
    refine coupled_congr (a' := (ro Cell.law (hashAt (.lock v i j (sig g v i j true))) T).map fun r => ((share C Cs g J v i j + r.1, M, B.jobs), r.2))
      (b' := (ro Cell.law (.table (.ahead v i j)) T').map fun r => ((r.1, ⟨B, M', log, leak, acc⟩), r.2)) ?_ (law_soft_seq (.table (.ahead v i j)) trivial _)
      ((Coupled.map ((tb.lock e).mono (fun r r' ⟨q, t, _⟩ => .inr ⟨by rw [q]; exact add_sub_cancel .., rfl, gd, rfl, al, t, lk⟩) le_rfl le_rfl)).mono
        (fun _ _ => id) le_rfl zero_le)
    rw [eager, lifted, Sum.fresh, onC_eq]
    swap; · nofun
    dsimp only
    rw [e, Option.elim_some]
    exact (law_hard_seq (.table (.rows v.list.coin.1)) id _).trans ((law_hard_seq (.table (.streams v.list.coin.1)) id _).trans
      ((law_hard_seq (.table (.sigma v i j true)) id _).trans (law_soft_seq (hashAt (.lock v i j _)) trivial _)))
  | «show» j v i c ok =>
    refine coupled_congr (a' := .pure ((c = sig g v i j true, M, B.jobs), T)) ?_ rfl (Coupled.mono ?_ (fun _ _ => id) le_rfl zero_le)
    · rw [eager, lifted, Sum.fresh, onC_eq]; exacts [law_hard_seq (.table (.sigma v i j true)) id _, nofun]
    simp only [lateBoard, board, Bool.false_eq_true, if_false]
    split_ifs with o
    · refine coupled_congr rfl (law_hard_seq (.table (.sigma v i j true)) id _) (Coupled.pure (.inr ⟨propext ⟨fun e => ⟨e, by_contra fun n => ?_⟩, And.left⟩,
        rfl, gd, rfl, al, tb, lk⟩))
      obtain ⟨-, o₂, o₃, J, e, o₄, o₅⟩ := o
      exact a.2.2 n (gd.passed v i J o₂ o₃ e o₄ (o₅.1 rfl))
    · refine coupled_congr rfl (law_hard_seq (.table (.sigma v i j true)) id _) (Coupled.pure ?_)
      by_cases e : c = sig g v i j true
      · exact .inl ⟨_, List.mem_cons_self, e⟩
      · exact .inr ⟨propext ⟨fun x => (e x).elim, And.left⟩, rfl, gd, rfl, al, tb, lk⟩
  | step j v y d => exact late_send a gd al tb lk
theorem log_grows (second mid sh) (x : Post R) (s : St R) : Leaves (fun r => ∀ q ∈ s.log, q ∈ r.2.log) (board C Cs second mid sh x s) := by
  have seq {α β : Type} (c : OnC R α) {f : α → OnC R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
    induction c with
    | ret a => exact h a
    | draw l k ih | ask x k ih => exact ih
  cases x with
  | hash z => exact seq _ fun _ _ => List.mem_append_right _
  | step => exact seq _ fun _ => seq _ fun _ _ => id
  | «show» =>
    simp only [board]; split_ifs
    exacts [seq _ fun _ _ => id, fun _ => List.mem_cons_of_mem _, seq _ fun _ _ => List.mem_cons_of_mem _]
  | _ => exact seq _ fun _ _ => id
theorem bad_stays {h : (c : Cell R) → Cells R → PMF (c.Val × Cells R)} (second mid sh) (x : Post R) (t : St R × Cells R) (b : Bad g t.1.log) :
    ∀ r ∈ (under h (board C Cs second mid sh) x t).support, Bad g r.2.1.log := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨q, m, e⟩ := b
  exact ⟨q, lawWith_leaves (log_grows second mid sh x t.1) _ y hy q m, e⟩
theorem late_le {D : Prog (Post R) Post.Reply Prop} (fair : Sum.Always C Cs k D {}) :
    mean (lawWith (under (mix Cell.law Soft g) (eager C Cs)) D (({}, fun _ => none), fun _ => none)) (ind ·.1) ≤
      mean (lawWith (under (mix Cell.law Soft g) (lateBoard C Cs)) D ({}, fun _ => none)) (fun r => ind r.1 + ind (Bad g r.2.1.log)) + k / Fintype.card R.K := by
  refine (fair_le (Inv := Near C Cs k g) (Bad := fun t => Bad g t.1.log) (Ψ := fun B => (k - #(answered Cs B) : ℕ) / Fintype.card R.K)
    (fun B x s t a h => ⟨_, fun r => ?_, late_step a h⟩) (bad_stays _ _ _) (fun _ => ind_le_one _) (fun _ _ _ _ _ => le_self_add)
    (fun r b => (ind_pos b).ge.trans le_add_self) D fair ⟨rfl, .start, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ _ _ e => (Option.some_ne_none _ e.symm).elim, fun _ _ _ _ _ e => (Option.some_ne_none _ e.symm).elim, fun _ n => (n rfl).elim⟩,
      fun _ _ _ o => (o.2.1.2.ne_empty rfl).elim⟩).trans (add_le_add_right (ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.sub_le ..)) _) _)
  rw [← ENNReal.add_div, ← Nat.cast_add]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  have := answered_step h.2.1 a r
  have := answered_le' (h.2.1.after a r)
  omega

end LargeFew.Wire.Locks
