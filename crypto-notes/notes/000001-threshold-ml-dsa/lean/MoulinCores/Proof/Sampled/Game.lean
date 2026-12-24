import MoulinCores.Statement.Sampled
import MoulinCores.Proof.Hash.Ruled
import MoulinCores.Proof.Redraw
import MoulinCores.Proof.Counts

/-! # A dominated sampler costs its factor at each honest entry -/
noncomputable section
namespace MoulinCores.Sampled
open Common Common.KeyOnly Function Classical Hash
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {α β τ : Type}

/-! ## The calls that code makes -/
/-- Each call of the vault meets `P`. -/
def Asks (P : Ask p → Prop) : Code p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask (.inl _) k => ∀ r, Asks P (k r)
  | .ask (.inr x) k => P x ∧ ∀ r, Asks P (k r)
namespace Asks
variable {P : Ask p → Prop}
theorem bind {c : Code p α} {f : α → Code p β} (h : Asks P c) (hf : ∀ a, Asks P (f a)) : Asks P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {c : Code p α} {f : α → β} (h : Asks P c) : Asks P (f <$> c) := h.bind (f := fun a => pure (f a)) fun _ => trivial
theorem ite {Q : Prop} {_ : Decidable Q} {c c' : Code p α} (h : Asks P c) (h' : Asks P c') : Asks P (if Q then c else c') := by
  split <;> assumption
theorem hash (x : Bytes) : Asks P (hash (p := p) x) := fun _ => trivial
theorem vault {x : Ask p} (h : P x) : Asks P (vault x) := ⟨h, fun _ => trivial⟩
theorem mono {P' : Ask p → Prop} (i : ∀ x, P x → P' x) {c : Code p α} (h : Asks P c) : Asks P' c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
theorem onHash (c : Common.P α) : Asks P (c.via MoulinCores.hash) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Code p (R x × σ)} (hh : ∀ x s, Asks P (h x s)) (A : Prog Q R α) (s : σ) :
    Asks P (A.serve h s) := by
  induction A generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact (hh x s).bind fun r => ih r.1 r.2
end Asks

/-- An attempt starts with at most `T` honest signers. -/
def Small : Ask p → Prop | .start _ π => #π.honest ≤ p.T | _ => True
def IsEntry : Ask p → Prop | .enter .. => True | _ => False
def Enters : Call p → Prop | .act _ (.enter ..) => True | _ => False

variable (C : Finset p.Party) (N : Counts)
theorem asks_act (ok : p.Ok) (B : Book p) (pk : PK) (m : ℕ) (r : Request p) (x : Act p) :
    Asks (fun y => Small y ∧ (IsEntry y → Enters (.act m x))) (B.act C N pk m r x) := by
  cases x with
  | hear i l w =>
    simp only [Book.act]
    split
    · refine Asks.bind ?_ fun mu => Asks.bind ?_ fun _ => trivial
      · exact (Asks.hash _).bind fun _ => (Asks.hash _).bind fun _ => trivial
      · exact (Asks.hash _).bind fun _ => (Asks.hash _).bind fun _ => trivial
    · trivial
  | «open» i l kit =>
    simp only [Book.act]
    split
    · refine Asks.ite (Asks.map ?_) trivial
      exact (Asks.vault ⟨trivial, id⟩).bind fun ψ => Asks.ite
        ((Asks.vault ⟨trivial, id⟩).bind fun _ => (Asks.vault ⟨trivial, id⟩).bind fun _ => trivial) trivial
    · trivial
  | tell i l ψ D => simp only [Book.act]; split <;> trivial
  | release i l =>
    simp only [Book.act]
    split
    · exact Asks.ite (Asks.map (Asks.ite ((Asks.vault ⟨trivial, id⟩).bind fun _ => trivial) trivial)) trivial
    · trivial
  | ask i =>
    simp only [Book.act]
    split
    · exact Asks.ite (Asks.vault ⟨trivial, id⟩).map.map trivial
    · trivial
  | top i l msg => exact Asks.ite (Asks.map (Asks.ite (Asks.vault ⟨trivial, id⟩).map (Asks.vault ⟨trivial, id⟩).map)) trivial
  | close i l => trivial
  | join l | fail l | pass l _ | spoil => exact Asks.ite trivial trivial
  | start i => exact Asks.ite (Asks.vault ⟨(card_le_card sdiff_subset).trans (ok.sizes.2.2 _).le, id⟩).map.map trivial
  | nonce | kit | block | enter | round | showBlock | showDither => exact Asks.ite (Asks.vault ⟨trivial, id⟩).map.map trivial
theorem asks_step (ok : p.Ok) (x : Call p) (B : Book p) : Asks (fun y => Small y ∧ (IsEntry y → Enters x)) (Book.step C N x B) := by
  cases x with
  | key => exact Asks.ite trivial (Asks.vault ⟨trivial, id⟩).map
  | act m x =>
    simp only [Book.step]
    split
    · exact asks_act C N ok ..
    · trivial
  | propose | drop | restart => trivial
theorem small_judged (ok : p.Ok) (A : Adversary p (Bytes × Sig)) (pk : PK) : Asks Small (judged N C A pk) := by
  refine Asks.bind (Asks.serve ?_ _ _) fun r => Asks.bind (by rw [accepts_hash]; exact Asks.onHash _) fun _ => trivial
  rintro (x | x) B
  · exact (Asks.hash x).map
  · exact (asks_step C N ok x B).mono fun _ h => h.1

/-! ## The factor -/
/-- A vault with the record and the rules. -/
def guarded (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (x : Ask p) (s : Seen p × τ) : PMF (x.Reply × Seen p × τ) :=
  if s.1.Allows N x ∧ Small x then (fun r => (r.1, s.1.note x r.1, r.2)) <$> h x s.2 else pure (x.refuse, s)
theorem serve_guarded (h : (x : Ask p) → τ → PMF (x.Reply × τ)) (c : Code p α) (s : Seen p) (V : τ) (o : Obeys N c s)
    (m : Asks Small c) : (Prod.fst <$> c.serve (besideHost h) V).Same (Prod.fst <$> c.serve (besideHost (guarded N h)) (s, V)) := by
  induction c generalizing s V with
  | ret a => exact Prog.Same.of_eq rfl
  | draw l k ih => exact Prog.Same.sample_right l fun b _ => ih b s V (o b) (m b)
  | ask x k ih =>
    rcases x with x | x
    · exact Prog.Same.call_right x fun r => ih r s V (o r) (m r)
    · show (sample (h x V) >>= fun r => Prod.fst <$> (k r.1).serve _ r.2).Same
        (sample (guarded N h x (s, V)) >>= fun r => Prod.fst <$> (k r.1).serve _ r.2)
      rw [guarded, if_pos ⟨o.1, m.1⟩]
      refine Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm
      exact Prog.Same.right _ fun r => ih r.1 _ r.2 (o.2 r.1) (m.2 r.1)

/-- The vault that draws the move itself. -/
def mixed (μ : PMF (Vec 5 ℝ)) (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .enter a j R _, V => μ.bind fun u => Vault.answer key (.enter a j R u) V
  | x, V => Vault.answer key x V
theorem mixed_eq (μ) (key : Key) {x : Ask p} (h : ¬ IsEntry x) : mixed μ key x = Vault.answer key x := by
  cases x <;> first | rfl | exact (h trivial).elim
theorem sampled_eq (ν) (key : Key) {x : Ask p} (h : ¬ IsEntry x) : Vault.sampled ν key x = Vault.answer key x := by
  cases x <;> first | rfl | exact (h trivial).elim

/-- The entries that may still come on attempts that have started. -/
def missing (s : Seen p) : Set (Name × p.Party) := {z | z.2 ∈ (s.plan z.1).honest ∧ z.2 ∉ s.entered z.1}
def left (s : Seen p × τ) : ℕ := (N.tries - s.1.tries) * p.T + (missing s.1).ncard
theorem quiet {x : Ask p} (h : ¬ IsEntry x) (h' : ∀ a π, x ≠ .start a π) (s : Seen p) (r) :
    missing (s.note x r) = missing s ∧ (s.note x r).tries = s.tries := by
  cases x with
  | start a π => exact (h' a π rfl).elim
  | enter => exact (h trivial).elim
  | truth => simp only [Seen.note]; split_ifs <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
theorem missing_start (s : Seen p) (a π r) : missing (s.note (.start a π) r) ⊆ (π.honest.image (a, ·) : Set _) ∪ missing s := by
  rintro ⟨b, j⟩ h
  by_cases e : b = a
  · subst e
    exact .inl (by simpa [missing, Seen.note, Seen.plan] using h.1)
  · exact .inr (by simpa [missing, Seen.note, Seen.plan, e] using h)
theorem missing_enter (s : Seen p) (a j R u r) : missing (s.note (.enter a j R u) r) ⊆ missing s \ {(a, j)} := by
  rintro ⟨b, l⟩ h
  by_cases e : b = a
  · subst e
    have : l ∈ (s.plan b).honest ∧ l ≠ j ∧ l ∉ s.entered b := by simpa [missing, Seen.note, Seen.plan, not_or] using h
    exact ⟨⟨this.1, this.2.2⟩, fun e => this.2.1 (congrArg Prod.snd e)⟩
  · exact ⟨by simpa [missing, Seen.note, Seen.plan, e] using h, fun e' => e (congrArg Prod.fst e')⟩

variable {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞} (key : Key)
theorem entry_ratio (h : ∀ a, RatioLe F (ν a) (μ.bind (p.noise a))) (a j R u) (V : Vault p) :
    RatioLe F (Vault.sampled ν key (.enter a j R u) V) (mixed μ key (.enter a j R u) V) := by
  simp only [Vault.sampled, mixed, Vault.answer, bind]
  exact ((h _).bind_left _).trans (.of_eq (PMF.bind_bind ..) le_rfl) |>.mono (mul_one _).le
theorem step (h : ∀ a, RatioLe F (ν a) (μ.bind (p.noise a))) (x : Ask p) (s : Seen p × Vault p) (fin : (missing s.1).Finite) :
    (∀ r ∈ (guarded N (Vault.sampled ν key) x s).support, (missing r.2.1).Finite) ∧
    (guarded N (Vault.sampled ν key) x s = guarded N (mixed μ key) x s ∧
      (∀ r ∈ (guarded N (Vault.sampled ν key) x s).support, left N r.2 ≤ left N s) ∨
    RatioLe F (guarded N (Vault.sampled ν key) x s) (guarded N (mixed μ key) x s) ∧
      ∀ r ∈ (guarded N (Vault.sampled ν key) x s).support, left N r.2 < left N s) := by
  by_cases al : s.1.Allows N x ∧ Small x
  swap
  · simp only [guarded, if_neg al]
    have e (r) (hr : r ∈ (pure (x.refuse, s) : PMF (x.Reply × Seen p × Vault p)).support) : r = (x.refuse, s) :=
      (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun r hr => e r hr ▸ fin, .inl ⟨trivial, fun r hr => e r hr ▸ le_rfl⟩⟩
  simp only [guarded, if_pos al, PMF.monad_map_eq_map, PMF.mem_support_map_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, left]
  by_cases en : IsEntry x
  · cases x with
    | enter a j R u =>
      have was : (a, j) ∈ missing s.1 := al.1
      refine ⟨fun r _ => fin.diff.subset (missing_enter _ a j R u _), .inr ⟨(entry_ratio key h a j R u _).map _, fun r _ => ?_⟩⟩
      have := (Set.ncard_le_ncard (missing_enter s.1 a j R u r.1) fin.diff).trans_lt (Set.ncard_diff_singleton_lt_of_mem was fin)
      exact Nat.add_lt_add_left this _
    | _ => exact en.elim
  rw [mixed_eq μ key en, sampled_eq ν key en]
  by_cases st : ∃ a π, x = .start a π
  · obtain ⟨a, π, rfl⟩ := st
    have f := (π.honest.image (a, ·)).finite_toSet.union fin
    refine ⟨fun r _ => f.subset (missing_start _ a π _), .inl ⟨rfl, fun r _ => ?_⟩⟩
    have := (Set.ncard_le_ncard (missing_start s.1 a π r.1) f).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset] at this
    have c : #(π.honest.image (a, ·)) ≤ p.T := card_image_le.trans al.2
    have t : (s.1.note (.start a π) r.1).tries = s.1.tries + 1 := rfl
    obtain ⟨n, hn⟩ : ∃ n, N.tries = s.1.tries + 1 + n := Nat.exists_eq_add_of_le al.1.2.1
    rw [t, hn, show s.1.tries + 1 + n - (s.1.tries + 1) = n by omega, show s.1.tries + 1 + n - s.1.tries = n + 1 by omega, add_mul]
    omega
  · have q r := quiet en (fun a π e => st ⟨a, π, e⟩) s.1 r
    exact ⟨fun r _ => (q r.1).1 ▸ fin, .inl ⟨rfl, fun r _ => by rw [(q r.1).1, (q r.1).2]⟩⟩

theorem bounded {F : ℝ} (h : ∀ a, RatioLe (.ofReal F) (ν a) (μ.bind (p.noise a))) :
    Bounded (runOf (guarded N (Vault.sampled (p := p) ν key)) ({}, {})) (runOf (guarded N (mixed μ key)) ({}, {}))
      fun y => F ^ (N.tries * p.T) * y := by
  intro D
  have one : 1 ≤ ENNReal.ofReal F := (h 0).one_le
  have pos : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 one)
  have e : missing ({} : Seen p) = ∅ := by ext z; simp [missing, Seen.plan]
  have two := ratioLe_left one (fun s : Seen p × Vault p => (missing s.1).Finite) (left N) (step N key h) D (fun r => ind r.1) ({}, {})
    (by rw [e]; exact Set.finite_empty)
  have l : left N (({}, {}) : Seen p × Vault p) = N.tries * p.T := by simp [left, e]
  rw [l, mean_ind, mean_ind, ← ENNReal.ofReal_pow pos] at two
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [← mean_ind]; exact mean_ind_ne_top _ _)) two
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg pos _)] at this

/-! ## The move passes to the adversary -/
theorem serve_quiet (μ) (c : Code p α) (h : Asks (¬ IsEntry ·) c) (V : Vault p) :
    c.serve (besideHost (mixed μ key)) V = c.serve (besideHost (Vault.answer key)) V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) V)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun r => ih r (h r) V)
    · show (sample (mixed μ key x V) >>= fun r => (k r.1).serve _ r.2) = sample (Vault.answer key x V) >>= fun r => (k r.1).serve _ r.2
      rw [mixed_eq μ key h.1]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)

/-- The relay of `moving`. -/
def relay (μ : PMF (Vec 5 ℝ)) : (x : Bytes ⊕ Call p) → Adversary p (Two (fun _ => Out) Call.Reply x)
  | .inr (.act n (.enter i j R _)) => do call (R := Two (fun _ => Out) Call.Reply) (.inr (.act n (.enter i j R (← sample μ))))
  | x => call (R := Two (fun _ => Out) Call.Reply) x
theorem moving_eq (μ) (A : Adversary p α) : moving μ A = A.via (relay μ) := by
  unfold moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | (_ | _ | ⟨n, x⟩ | _ | _) <;> rfl
theorem relay_eq (μ) {x : Call p} (h : ¬ Enters x) : relay μ (.inr x) = call (R := Two (fun _ => Out) Call.Reply) (.inr x) := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> first | rfl | exact (h trivial).elim
/-- The signers' code. -/
def signing : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C N x B
theorem around_eq (A : Adversary p α) : around C N A = A.serve (signing C N) {} := by
  unfold around
  congr 1
theorem entry_same (μ) (n i j R u) (B : Book p) (V : Vault p) :
    ((Book.step C N (.act n (.enter i j R u)) B).serve (besideHost (mixed μ key)) V).Same
      (((relay μ (.inr (.act n (.enter i j R u)))).serve (signing C N) B).serve (besideHost (Vault.answer key)) V) := by
  simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left, signing, Book.step]
  split
  · simp only [Book.act]
    split_ifs
    · simp only [serve_map, vault, serve_call, besideHost, mixed, ← bind_pure_comp, bind_assoc]
      exact Prog.Same.sample_bind _ _ _
    · exact (Prog.Same.sample_const _ _).symm
  · exact (Prog.Same.sample_const _ _).symm
theorem around_same (ok : p.Ok) (μ) (A : Adversary p α) : ((around C N A).serve (besideHost (mixed μ key)) {}).Same
    ((around C N (moving μ A)).serve (besideHost (Vault.answer key)) {}) := by
  rw [around_eq, around_eq, moving_eq, serve_via, serve_serve_pair, serve_serve_pair]
  refine Prog.Same.map (Prog.Same.serve_host _ (fun x s => Prog.Same.map ?_ _) _) _
  rcases x with x | x
  · exact .of_eq rfl
  · by_cases e : Enters x
    · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.elim
      cases x with
      | enter i j R u => exact entry_same C N key μ n i j R u s.1 s.2
      | _ => exact e.elim
    · rw [relay_eq μ e, serve_call]
      exact .of_eq (serve_quiet key μ _ ((asks_step C N ok x s.1).mono fun y h (en : IsEntry y) => e (h.2 en)) s.2)

theorem gameWith_eq (ν) (A : Adversary p (Bytes × Sig)) :
    gameWith ν C N A = sample (ideal Stock.key) >>= fun key => beside N C A key.pub.pk (Vault.sampled ν key) {} := by
  simp only [gameWith, beside_host, bind_pure_comp]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (Prog.serve · _ _) (funext₂ ?_)) rfl)
  rintro (x | x) s <;> rfl
theorem calls_moving (μ) (A : Adversary p α) {o : Bytes ⊕ Call p → Bool} (ho : ∀ x y, o (.inr x) = o (.inr y)) {n}
    (h : Law.Calls o A n) : Law.Calls o (moving μ A) n := by
  rw [moving_eq]
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · by_cases e : Enters x
    · rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.elim
      cases x with
      | enter i j R u => exact fun _ _ => Costs.call (by rw [ho])
      | _ => exact e.elim
    · rw [relay_eq μ e]; exact Costs.call le_rfl

theorem _root_.MoulinCores.dominated (hr : OneReader) : Dominated := by
  intro p C N ν μ F A ok hC h
  refine ⟨?_, fun a b c => ⟨calls_moving μ A (fun _ _ => rfl) c.1, calls_moving μ A (fun _ _ => rfl) c.2⟩⟩
  have pos : 0 ≤ F ^ (N.tries * p.T) := pow_nonneg (zero_le_one.trans (ENNReal.one_le_ofReal.1 (h 0).one_le)) _
  have one (c : P Prop) : ENNReal.ofReal (Pr c) ≤ 1 := by rw [ofReal_pr]; exact PMF.coe_le_one _ _
  have key (key : Key) : Pr (beside N C A key.pub.pk (Vault.sampled ν key) {}) ≤
      F ^ (N.tries * p.T) * Pr (beside N C (moving μ A) key.pub.pk (Vault.answer key) {}) := by
    have o := obeys_judged N (hr p C N _ A ok hC) key.pub.pk
    have m := small_judged C N ok A key.pub.pk
    have e : Pr (beside N C A key.pub.pk (mixed μ key) {}) = Pr (beside N C (moving μ A) key.pub.pk (Vault.answer key) {}) := by
      rw [beside_host, beside_host]; exact pr_same ((around_same C N key ok μ A).left _)
    have b := stepBeside p N C A key.pub.pk _ _ _ _ _ _ _ (bounded N key h)
    rw [beside_eq, beside_eq, ← pr_same (serve_guarded N (Vault.sampled ν key) _ {} {} o m), ← pr_same (serve_guarded N (mixed μ key) _ {} {} o m), ← beside_eq,
      ← beside_eq, e] at b
    exact b
  rw [gameWith_eq, game_eq, pr_sample, pr_sample, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_mul, ← mean_mul]
  refine ENNReal.toReal_mono ?_ (mean_mono _ fun k _ => ?_)
  · rw [mean_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ne_top _ fun k => one _)
  · rw [← ENNReal.ofReal_mul pos]; exact ENNReal.ofReal_le_ofReal (key k)

end MoulinCores.Sampled
