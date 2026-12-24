import LargeFew.Proof.Wire.Fresh.Codes

/-! # The two ends: the true board and the fresh one on small cells -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open Common.LowBits (fixed_bind fixed_pure fixed_sample fixed_call fixed_map fixed_each)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Outer R) (C C' : Finset p.Helper) (Cs : Finset p.Signer)

/-! ## Code of the statement under a fixed table -/
/-- The law of code of the statement under the table G. -/
def ev (G : Outer R) {α : Type} (q : Bare R α) : PMF α := fixed G (onCells q)
section Ev
variable (G : Outer R) {α β : Type}
theorem ev_pure (a : α) : ev G (pure a) = .pure a := rfl
theorem ev_bind (q : Bare R α) (f : α → Bare R β) : ev G (q >>= f) = (ev G q).bind fun a => ev G (f a) := by simp only [ev, onCells, via_bind, fixed_bind]
theorem ev_map (q : Bare R α) (f : α → β) : ev G (f <$> q) = (ev G q).map f := by simp only [ev, onCells, via_map, fixed_map]
theorem ev_look (z : Table R) : ev G (α := no_index z.Val) (look z) = .pure (G z) := rfl
theorem ev_sample (l : PMF α) : ev G (sample l) = l := fixed_sample G l
theorem ev_ite (c : Prop) [Decidable c] (q q' : Bare R α) : ev G (if c then q else q') = if c then ev G q else ev G q' := by split_ifs <;> rfl
theorem ev_each (n : ℕ) (f : Fin n → Bare R α) : ev G (each n f) = each n fun i => ev G (f i) := by simp only [ev, onCells, via_each, fixed_each]
theorem each_pure' {n : ℕ} (v : Fin n → α) : each n (fun i => (PMF.pure (v i) : PMF _)) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih => rw [each_succ]; simp only [bind, pure, ih, PMF.pure_bind]; exact congrArg _ (Fin.cons_self_tail v)
theorem ev_mapM (l : List α) (f : α → Bare R β) (v : α → β) (h : ∀ a, ev G (f a) = .pure (v a)) : ev G (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ev_bind, h, ih, PMF.pure_bind, ev_pure, List.map_cons]
theorem ev_keys (v : View p) (l : p.Signer) : ev G (keys v l) = .pure (kv G v l) := by
  simp only [keys, ev_bind, ev_ite, ev_look, ev_pure, ev_each, PMF.pure_bind, ← apply_ite PMF.pure, each_pure', kv]
  have q (i : ℕ) : (fun c => if c = true then G (.sigma v i l true) else G (.sigma v i l false)) = fun c => G (.sigma v i l c) := funext fun c => by cases c <;> rfl
  refine congrArg PMF.pure ?_
  split_ifs with e <;> refine only_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ c => by first | rfl | exact (e c).elim) fun i c o _ b _ => ?_ <;>
    simp only [if_pos c, q]
theorem ev_bodies (v : View p) (j : p.Signer) : ev G (bodies v j) = .pure (bd G v j) := by
  have c (i) : ev G (chain v i j) = .pure (chainOf G v i j) := by
    rw [chain, ev_bind, ev_mapM G _ _ (fun n => (G (.xi (home v n) j), G (.sigma (home v n) n j false))) fun _ => by
      simp only [ev_bind, ev_look, ev_pure, PMF.pure_bind]]
    simp only [ev_bind, ev_look, ev_pure, PMF.pure_bind, chainOf]
  simp only [bodies, ev_bind, ev_map, ev_ite, ev_look, ev_pure, ev_each, c, PMF.pure_bind, PMF.pure_map, ← apply_ite PMF.pure, each_pure', bd]
end Ev
theorem fixed_guardsAt (h : Full R) {I : Type} [Fintype I] (P₁ P₂ P₃ P₄ : I → Prop) (κ : I → Name) : fixed h (guardsAt P₁ P₂ P₃ P₄ κ) = .pure fun i =>
    glue (if P₁ i then h ⟨.cover, κ i⟩ else 0) (if P₂ i then h ⟨.key, κ i⟩ else 0) (if P₃ i then h ⟨.screen, κ i⟩ else 0) (if P₄ i then h ⟨.factor, κ i⟩ else 0) := by
  simp only [guardsAt, fixed_bind, fixed_many, PMF.pure_bind, fixed_pure]
theorem fixed_guardsFor (h : Full R) (x : p.Req) : fixed h (guardsFor x) = .pure (guardsOf x (gdOf h)) := by
  simp only [guardsFor, fixed_map, fixed_guardsAt, PMF.pure_map]
  congr 1; funext o s
  simp only [curry, guardsOf, gdOf]; split_ifs <;> rfl

/-! ## The true board -/
/-- The pads that a reads in a hand-off. -/
def Pads (a : p.Helper) (x : p.Req) (z : Fin p.most × Slot R × p.Helper) : Prop := let n := nameOf x.attempts z.1 z.2.1
  (z.1 ∈ x.groups ∧ z.2.1.val < x.slots) ∧ a ∈ makers C x n ∧ z.2.2 ∈ (makers C x n).erase a
def noiseOf (J : Job R) (x : p.Req) (a : p.Helper) (n : Name) : Vec 6 Fq := image J.key.1.2 (∑ t with p.maker x n t = a, J.vault.noise x n t)
def padTerms (J : Job R) (a : p.Helper) (x : p.Req) (f : Fin p.most × Slot R × p.Helper → Vec 6 Fq) (b : Fin p.most) (s : Slot R) : Vec 6 Fq :=
  let n := nameOf x.attempts b s
  if b ∈ x.groups ∧ s.val < x.slots then (if a ∈ makers C x n then noiseOf J x a n + ∑ l ∈ (makers C x n).erase a, signed a l (f (b, s, l)) else 0) else 0
def padded : (x : Sum.Post R) → Unit → OnBits R (x.Reply × Unit)
  | .other z, _ => pure (g z, ())
  | .hash z, _ => pure (g (.hash z), ())
  | .hand a x J .., _ => do
    let r ← (code₁ g C C' Cs).hand a x J
    (fun f => ((r, padTerms C J a x f), ())) <$> many .maker (Pads C a x) fun z => (x, nameOf x.attempts z.1 z.2.1, s(a, z.2.2))
  | .step j v .., _ => do
    let r ← one .streams v.list.coin.1
    (fun f => ((only v (termOf g C r v j + ∑ l ∈ (hon Cs v).erase j, signed j l (f l)), 0) + bd g v j, ())) <$>
      many .pad (· ∈ (hon Cs v).erase j) fun l => (v, s(j, l))
  | .respond j v i, _ => (fun r => (response (weigh v.list.coin.1 C (r · j)) v i + lockOf g v i j, ())) <$> one .streams v.list.coin.1
  | .show j v i k _, _ => pure (k = g (.sigma v i j true), ())
variable {C Cs} {k : ℕ}
theorem joined_mine {h : Full R} {z : Table R} (hz : Toss.Mine z) : joined g h z = g z := by cases z <;> first | rfl | exact hz.elim
theorem real_le {D} (fr : Sum.Always C Cs k D {}) :
    score (fair R) (fun x s => (Sum.real C C' Cs x s).via (cellOf g)) {} D ≤ score (fair R) (padded g C C' Cs) () D := by
  refine score_le_fixed _ (fun _ _ _ _ => True) (fun h B x s t a _ => ?_) fr fun _ => trivial
  rw [fixed_cellOf]
  suffices e : (fixed (joined g h) (Sum.real C C' Cs x s)).map (·.1) = (fixed h (padded g C C' Cs x t)).map (·.1) from
    (Coupled.of_map (.of_eq e)).mono (fun _ _ q => ⟨q, trivial⟩) le_rfl le_rfl
  cases x with
  | other z => simp only [Sum.real, padded, fixed_map, fixed_call, fixed_pure, PMF.pure_map, joined_mine g a]
  | hash z => exact (PMF.pure_map ..).trans (PMF.pure_map (·.1) (g (.hash z), ())).symm
  | hand a x J Ω done =>
    change (ev _ _).map _ = _
    simp only [hand, eachAttempt, padded, code₁, ev_bind, ev_map, ev_ite, ev_look, ev_pure, ev_each, PMF.pure_bind, PMF.pure_map, ← apply_ite PMF.pure, each_pure',
      fixed_bind, fixed_map, fixed_guardsFor, fixed_one, fixed_many]
    refine congrArg PMF.pure (Prod.ext rfl ?_)
    funext b s
    simp only [padTerms]
    split_ifs with c c' <;> try rfl
    exact congrArg _ (sum_congr rfl fun l hl => by rw [if_pos ⟨c, c', hl⟩]; rfl)
  | step j v y d =>
    change (ev _ _).map _ = _
    simp only [send, shares, padded, ev_bind, ev_map, ev_look, ev_pure, ev_keys, ev_bodies, PMF.pure_bind, PMF.pure_map, fixed_bind, fixed_map, fixed_one, fixed_many]
    refine congrArg (fun m => PMF.pure ((only v m, 0) + _)) (congrArg _ (sum_congr rfl fun l hl => by rw [if_pos hl]; rfl))
  | respond j v i =>
    change (ev _ _).map _ = _
    simp only [respond, shares, padded, ev_bind, ev_map, ev_look, PMF.pure_bind, PMF.pure_map, fixed_map, fixed_one]; rfl
  | «show» j v i k ok => exact (PMF.pure_map ..).trans (PMF.pure_map (·.1) (k = g (.sigma v i j true), ())).symm

/-! ## The fresh board -/
theorem sum_kv (v : View p) : ∑ l ∈ hon Cs v, kv g v l = only v (0, 0, fun o => if o ∈ hon Cs v then R.wide.top (g (.xi v o)) else 0,
    fun i o c => if o ∈ hon Cs v then g (.sigma v i o c) else 0) := by
  simp only [kv, only_eq, ← map_sum]
  congr 1
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) (Prod.ext (funext fun o => ?_) (funext fun i => funext fun o => ?_)))
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · simp only [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, sum_ite_eq]; split_ifs <;> rfl
theorem split_apply {A ι : Type} [AddCommGroup A] (H : Finset p.Signer) (j) (T : ι → A) (t : p.Signer → ι → A) (l o) :
    Sums.split H j T t l o = if l = j then T o - ∑ i ∈ H.erase j, t i o else t l o := by
  unfold Sums.split; split_ifs <;> simp [Finset.sum_apply]
theorem only_mix {v : View p} {j} {T T' : Parts R R.P} {t t' : p.Signer → p.Signer → R.P} (a : ∀ i : Fin 16, Masks v i → T.1 i = T'.1 i)
    (b : ∀ i : Fin 16, Opens v i → T.2.1 i = T'.2.1 i) (c : ∀ o ∈ v.list.signers, (∃ i, Answers v i) → T.2.2.1 o = T'.2.2.1 o ∧ ∀ l ∈ (hon Cs v).erase j, t l o = t' l o)
    (d : ∀ i : Fin 16, Answers v i → ∀ l ∈ v.list.signers, ∀ b : Bool, b ∨ p.chain → T.2.2.2 i l b = T'.2.2.2 i l b) :
    only v (mix Cs v j T t) = only v (mix Cs v j T' t') := by
  refine only_congr a b (fun o ho e => sum_congr rfl fun l hl => ?_) d
  simp only [split_apply, (c o ho e).1, sum_congr rfl (c o ho e).2]
  split_ifs with q; exacts [rfl, by rw [(c o ho e).2 l (mem_erase.2 ⟨q, hl⟩)]]
theorem le_fresh {D} (fr : Sum.Always C Cs k D {}) :
    run g C Cs (code₄ g C Cs keyDraws) D ≤ score (fair R) (fun x s => (Sum.fresh C Cs x s).via (cellOf g)) ({}, fun _ => none) D := by
  refine score_le_fixed _ (fun _ B s t => Good C Cs B ∧ s.2 = t.2 ∧ s.1.terms = t.1.terms ∧ s.1.masked = t.1.masked ∧ s.1.opened = t.1.opened ∧
    ∀ v, ¬ Done Cs B v → s.1.sent v = t.1.sent v) (fun h B x s t a r => ?_) fr fun _ => ⟨good_init, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨M, js⟩ := s; obtain ⟨M', js'⟩ := t
  obtain ⟨gd, rfl, e₁, e₂, e₃, e₄⟩ := r
  dsimp only at e₁ e₂ e₃ e₄
  have ga := good_after gd a
  rw [fixed_cellOf]
  cases x with
  | other z => simp only [Sum.fresh, board, fixed_map, fixed_call, fixed_pure, PMF.pure_map, joined_mine g a]; exact .pure ⟨rfl, gd, rfl, e₁, e₂, e₃, e₄⟩
  | hash z => exact .pure ⟨rfl, gd, rfl, e₁, e₂, e₃, e₄⟩
  | «show» j v i k ok => exact .pure ⟨rfl, gd, rfl, e₁, e₂, e₃, e₄⟩
  | hand a x J Ω done =>
    change Coupled _ _ _ _ (ev _ _)
    simp only [Sums.handing, eachAttempt, board, code₄, ev_bind, ev_map, ev_ite, ev_look, ev_pure, ev_each, ev_sample, PMF.pure_bind, PMF.pure_map, PMF.map_bind,
      fixed_bind, fixed_map, fixed_one, fixed_sample, e₁]
    exact of_maps _ fun d => ⟨rfl, ga 0, rfl, by simp only [noted, e₁], e₂, e₃, e₄⟩
  | respond j v i =>
    change Coupled _ _ _ _ (ev _ _)
    simp only [board, fixed_map, ev_map]
    refine Coupled.map ((Coupled.of_eq ?_).mono (fun r r' q => ⟨q, gd, rfl, e₁, e₂, e₃, e₄⟩) le_rfl le_rfl)
    cases js v.list.coin.1 with
    | none => rfl
    | some J => simp only [Option.elim, code₄, late, Sum.response', Sums.rest, ev_bind, ev_map, ev_look, fixed_bind, fixed_one, fixed_pure, PMF.pure_bind, PMF.pure_map]; rfl
  | step j v y d =>
    have dn {v'} (r) := done_step (v' := v') (r := r) a
    have up {m m' : Msg R} {u r} (h : ¬ Done Cs (B.after (.step j v y d) r) u) (q : u = v → m = m') :
        update M.sent v (update (M.sent v) j m) u = update M'.sent v (update (M'.sent v) j m') u := by
      by_cases c : u = v
      · subst c; rw [update_self, update_self, e₄ u (not_done a), q rfl]
      · rw [update_of_ne c, update_of_ne c, e₄ u fun n => h ((dn r).2 (.inl n))]
    change Coupled _ _ _ _ (ev _ _)
    simp only [board, closed, fixed_map, ev_bind, ev_bodies, PMF.pure_bind, ev_pure]
    refine Coupled.map (g := fun r : Msg R × Sums R => _) ?_
    cases q : Option.filter (fun _ => d.isSome) (js v.list.coin.1) with
    | none =>
      simp only [Option.elim, fixed_map, fixed_sample, ev_map, ev_sample]
      exact of_maps _ fun u => ⟨rfl, ga 0, trivial, e₁, e₂, e₃, fun u' n => up n fun _ => rfl⟩
    | some J =>
      have hd : d ≠ none := by rintro rfl; cases js v.list.coin.1 <;> simp at q
      simp only [Option.elim, fixed_map, ev_map, code₄, keyDraws, Sum.closing, Sums.rest, fixed_bind, fixed_one, fixed_sample, ev_bind, ev_look, ev_sample, ev_each,
        ev_ite, ev_pure, PMF.pure_bind, PMF.pure_map, ← apply_ite PMF.pure, each_pure']
      refine Coupled.map fun F F' _ hF => ?_
      have two {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (φ : (I → A × B) → ℝ≥0∞) :
          mean (unif (I → A × B)) φ = mean (unif (I → A)) fun a => mean (unif (I → B)) fun b => φ fun i => (a i, b i) := by
        rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow ..).symm, mean_unif_prod]; rfl
      simp only [mean_bind, mean_map, mean_pure, one_mul, add_zero]
      rw [mean_comm]; refine mean_mono _ fun W _ => ?_
      rw [mean_comm]; refine mean_mono _ fun E _ => ?_
      rw [two]; refine mean_mono _ fun key _ => ?_
      simp only [two (B := p.Signer → Bool → R.K)]
      rw [mean_comm]; refine mean_mono _ fun β _ => ?_
      rw [show ∀ φ : _ → _ → _ → ℝ≥0∞, (mean (unif (Fin 16 → R.K)) fun a => mean (unif (Fin 16 → p.Signer → Bool → R.K)) fun b =>
        mean (unif (p.Signer → p.Signer → R.P)) fun c => φ a b c) = mean (unif (p.Signer → p.Signer → R.P)) fun c => mean (unif (Fin 16 → R.K)) fun a =>
          mean (unif (Fin 16 → p.Signer → Bool → R.K)) fun b => φ a b c from fun φ => by simp only [mean_comm (unif (Fin 16 → p.Signer → Bool → R.K))]; exact mean_comm ..]
      refine mean_mono _ fun t _ => mean_mono _ fun key₂ _ => mean_mono _ fun β₂ _ => hF _ _ ⟨?_, ga 0, trivial, e₁, by simp only [closeWith, e₂], by simp only [closeWith, e₃],
        fun u' n => up n fun c => (n ((dn _).2 (.inr ⟨c, hd⟩))).elim⟩
      refine congrArg (fun m => (m, 0) + bd g v j) ?_
      simp only [only_eq, map_sub, e₄ v (not_done a)]
      congr 1
      simp only [← only_eq, closeWith, sum_kv, e₂, e₃]
      refine only_congr (fun i c => ?_) (fun i c => ?_) (fun o ho c => sum_congr rfl fun l _ => ?_) fun i c o ho b hb => ?_
      · simp [mix, only, restOf, joined]
      · simp [mix, only, restOf, joined]
      · simp only [split_apply, Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, only, ho, c, and_true, if_true,
          apply_ite R.wide.top, show R.wide.top 0 = 0 by simp [Wide.top], restOf, joined]
        split_ifs <;> first | rfl | (congr 1; ring)
      · simp only [mix, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, only, c, ho, hb, true_and, if_true, restOf, joined]
        rw [add_comm, add_sub_assoc]
        refine congrArg (· + _) ?_
        by_cases a₁ : o ∈ hon Cs v
        · rw [if_pos a₁, if_pos a₁]
          by_cases a₂ : p.chain = true
          · rw [if_pos a₂]; cases b <;> rfl
          · obtain rfl := hb.resolve_right a₂; rw [if_neg a₂]; rfl
        · rw [if_neg a₁, if_neg a₁]; rfl

end LargeFew.Wire.Fresh
