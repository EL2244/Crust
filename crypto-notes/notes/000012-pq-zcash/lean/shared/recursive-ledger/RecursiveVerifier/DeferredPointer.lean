import RecursiveVerifier.TaggedStep
/-! A transcript whose first segment names strings by digests, and further strings by a LATE pointer that is computed from the segment and those strings (the fold: headers, pad commitment, pads). -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell w8 part fst)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
/-- string j < k1 hangs under call tp j of the first segment, by table j's route; string j < k2 under the late pointer, by the route rl j -/
structure Lt extends Lay where
  cm0 : ∀ x i, cm x i = false
  (k1 k2 : X → ℕ)
  tp : X → ℕ → ℕ
  lt : X → List K → (ℕ → List K) → D
  rl : X → ℕ → List ((D × Bool) × Bool)
  /-- the classes that late pointers name; nothing else names them -/
  LC : D × Bool → Prop
  lc1 : ∀ x, ∀ i < n x, ¬ LC (tg x i, false)
  lc2 : ∀ x j, ∀ c ∈ rt x j 0, ¬ LC c.1
  lc3 : ∀ x j c r, rl x j = c :: r → LC c.1 ∧ ∀ c ∈ r, ¬ LC c.1
theorem Lay.Pa.off {N : Lay} {D : Finset (In × Cell)} {n r w d} (t : N.Pa (fst (· ∈ insert n D)) r w d) (h : ∀ c ∈ r.tail, c.1 ≠ N.cz n.1) (g : ∀ c ∈ r.head?, c.1 = N.cz n.1 → low (n.2 0) ≠ d) : N.Pa (fst (· ∈ D)) r w d := by
  have k : ∀ {z y t}, N.Is z t → fst (· ∈ insert n D) (z, y) → (t = N.cz n.1 → low (n.2 0) ≠ y.lo) → fst (· ∈ D) (z, y) := fun i ⟨c, m, u⟩ g =>
    ⟨c, (mem_insert.1 m).resolve_left fun e => by subst e; exact g i.1.symm (congrArg Out.lo u), u⟩
  induction t with
  | first i m => exact .first i (k i m (g _ rfl))
  | next i e m _ ih => exact .next i e (k i m (g _ rfl)) (ih (fun c m => h c (.tail _ m)) (by rintro _ ⟨⟩ e; exact (h _ (.head _) e).elim))
theorem Lay.Tx.off {N : Lay} {D : Finset (In × Cell)} {n x L z} (t : N.Tx (· ∈ insert n D) x L z) (h : ∀ i < N.n x, N.cz n.1 ≠ (N.tg x i, false)) : N.Tx (· ∈ D) x L z := by
  induction t with
  | start a => exact .start a
  | more t m a ih => exact .more ih ((mem_insert.1 m).resolve_left fun e => h _ t.is.1.1 (e ▸ t.cz)) a
namespace Lt
variable (N : Lt) (B : In × Out → Prop) (x : N.X) (o : List In)
def D1 (d : ℕ → List K) : Prop := ∀ j, if j < N.k1 x then ∃ z ∈ o[N.tp x j]?, N.Opn B x j z 0 (d j) else d j = []
def D2 (d e : ℕ → List K) : Prop := N.D1 B x o d ∧ ∀ j, if j < N.k2 x then N.Pa B (N.rl x j) (e j) (N.lt x (wds o) d) else e j = []
variable {α : Type} (p : N.X → (ℕ → List K) → (ℕ → List K) → IOP (List K) Cell (List K) α) (Φ : N.X → (ℕ → List K) → (ℕ → List K) → α → Prop) (ε : ℝ)
/-- every run that accepts on calls of the log, with strings that open on calls of the log, has its conclusion -/
def Know (D : Finset (In × Cell)) : Prop := ∀ x o d e a, N.D2 (prim N.xo (· ∈ D)) x o d e → N.Ex (prim N.xo (· ∈ D)) x (p x d e) 0 (N.fd x) o (wds o) [] false a → Φ x d e a
/-- strings under one digest are equal -/
def Bind (D : Finset (In × Cell)) : Prop := ∀ r w w' d, N.Pa (prim N.xo (· ∈ D)) r w d → N.Pa (prim N.xo (· ∈ D)) r w' d → w = w'
def Bad (C : Log In Cell) (n : In × Cell) : Prop := ∃ x o t d e, N.fmt.Chain C x (.msg o :: t) n.1 ∧ N.D2 (fst C) x o d e ∧ N.fmt.badAt ε (fun _ => Φ x d e) (fun _ _ _ => none) n.2 (norm (p x d e) (wds o) (lcv o)) t []
def R (D : Finset (In × Cell)) : Prop := N.sig.Col (· ∈ D) ∨ ∃ n ∈ D, N.Bad p Φ ε (· ∈ D) n
def Late (C : Log In Cell) (z : In) (a : D) : Prop := ∃ x o t d, N.fmt.Chain C x (.msg o :: t) z ∧ N.D1 (fst C) x o d ∧ a = N.lt x (wds o) d
variable {N B x o p Φ ε} {C : Log In Cell}
theorem D1.uniq (hc : ¬ N.sig.Col C) {d d'} (a : N.D1 (fst C) x o d) (b : N.D1 (fst C) x o d') : d = d' := funext fun j => by
  have a := a j; have b := b j; split_ifs at a b; swap; rw [a, b]
  obtain ⟨z, m, a⟩ := a; obtain ⟨z', m', b⟩ := b; cases Option.mem_unique m m'; exact N.fmt.opens_uniq hc a b
theorem D2.uniq (hc : ¬ N.sig.Col C) {d d' e e'} (a : N.D2 (fst C) x o d e) (b : N.D2 (fst C) x o d' e') : d = d' ∧ e = e' := by
  cases a.1.uniq hc b.1; refine ⟨rfl, funext fun j => ?_⟩
  have a := a.2 j; have b := b.2 j; split_ifs at a b; exacts [a.uniq hc b rfl, a.trans b.symm]
theorem st0 : ∀ L, roots (N.st x L).1 = [] ∧ ∀ o, .msg o ∈ (N.st x L).1 → ∀ u ∈ o, u ∈ L.map (·.1)
  | [] => by simp [Lay.st, roots]
  | e :: L => by
    rw [Lay.st]; split; swap; exact ⟨(st0 L).1, fun o m u n => .tail _ ((st0 L).2 o m u n)⟩
    refine ⟨by simp [roots_append, (st0 L).1, N.cm0, Lay.seg, roots], fun o m u n => ?_⟩
    simp only [N.cm0, Lay.seg, Bool.false_eq_true, if_false, List.mem_append, List.mem_singleton, Itm.msg.injEq, reduceCtorEq, or_false] at m
    rcases m with m | rfl; exact .tail _ ((st0 L).2 o m u n)
    exact (List.mem_append.1 n).elim (fun m => .tail _ (Lay.st_mem L (.inr m))) fun m => List.mem_singleton.1 m ▸ .head _
theorem chainMsg {t z} (h : N.fmt.Chain C x (.msg o :: t) z) : roots t = [] ∧ ∀ u ∈ o, u = z ∨ ∃ e, C e ∧ e.1 = u := by
  obtain ⟨L, a, e⟩ := h
  refine ⟨by simpa [roots_append, (st0 L).1, N.cm0, Lay.seg, roots] using congrArg roots e, fun u n => ?_⟩
  have m : Itm.msg o ∈ _ := e ▸ List.mem_cons_self
  have k : u ∈ L.map (·.1) → u = z ∨ ∃ e, C e ∧ e.1 = u := fun m => have ⟨e, m, q⟩ := List.mem_map.1 m; .inr ⟨e, a.is.2 e m, q⟩
  simp only [N.cm0, Lay.seg, Bool.false_eq_true, if_false, List.mem_append, List.mem_singleton, Itm.msg.injEq] at m
  rcases m with m | rfl; exact k ((st0 L).2 o m u n)
  exact (List.mem_append.1 n).elim (fun m => k (Lay.st_mem L (.inr m))) fun m => .inl (List.mem_singleton.1 m)
variable {D : Finset (In × Cell)} {n : In × Cell}
theorem flip (hy : N.sig.dg n ∉ N.sig.L1 D n.1) (hl : N.Sl n.1.ct → ¬ N.LC (N.cz n.1)) (h : N.R p Φ ε (insert n D)) : N.R p Φ ε D ∨ N.Bad p Φ ε (· ∈ D) n := by
  rcases h with h | ⟨u, m, x, o, t, d, e, c, k, b⟩; exact .inl (.inl (Sig.col_insert hy h))
  have no : ∀ u ∈ insert n D, ¬ N.sig.W u.1 (N.sig.cls n.1) (N.sig.dg n) := fun u hu w => hy <| by
    rcases mem_insert.mp hu with rfl | hu
    exacts [mem_union_left _ w, mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_union_right _ w⟩)]
  have old : ∀ P, ¬ P (N.sig.cls n.1) (N.sig.dg n) → ∀ e, N.sig.Reach (· ∈ insert n D) P e → e ∈ D := fun P q e r => (mem_insert.1 r.mem).resolve_left fun z => by
    subst z; cases r with | base _ w => exact q w | step r _ w => exact no _ r.mem w
  have c' := N.fmt.chain_mono (old _ (no u m)) (N.fmt.chain_cl c)
  have k1 : N.D1 (fst (· ∈ D)) x o d := fun j => by
    have a := k.1 j; split_ifs at a ⊢; swap; exact a
    refine a.imp fun z a => ⟨a.1, N.fmt.opens_mono (old _ ?_) (N.fmt.opens_cl a.2)⟩
    rcases (chainMsg c).2 z (List.mem_of_getElem? a.1) with rfl | ⟨e, y, rfl⟩; exacts [no u m, no e y]
  have : N.Bad p Φ ε (· ∈ D) u := ⟨x, o, t, d, e, c', ⟨k1, fun j => by
    have a := k.2 j; split_ifs at a ⊢; swap; exact a
    refine (a.cl (P := fun c _ => ∃ t, c = .inl t ∧ N.LC t) fun c y => .inl ⟨_, rfl, ?_⟩).mono fun _ _ _ y => y.imp fun _ y => ⟨old _ (fun ⟨t, q, l⟩ => ?_) _ y.1, y.2⟩
    · obtain ⟨r, e⟩ := List.head?_eq_some_iff.1 y; exact (N.lc3 _ _ _ _ e).1
    · dsimp only at q; split at q <;> cases q; exact hl ‹_› l⟩, b⟩
  rcases mem_insert.1 m with rfl | m; exacts [.inr this, .inl (.inr ⟨u, m, this⟩)]
theorem flipCls (l : N.LC (N.cz n.1)) (hy : ∀ u ∈ D, N.sig.cls u.1 = N.sig.cls n.1 → N.sig.dg u ≠ N.sig.dg n) (hl : ∀ u ∈ D, ¬ N.Late (· ∈ D) u.1 (N.sig.dg n)) (h : N.R p Φ ε (insert n D)) : N.R p Φ ε D := by
  rcases h with ⟨e, e', he, he', ne, t, v⟩ | ⟨u, m, x, o, t, d, e, ⟨L, c, q⟩, k, b⟩
  · rcases mem_insert.mp he with rfl | h1 <;> rcases mem_insert.mp he' with rfl | h2
    exacts [absurd rfl ne, absurd v.symm (hy _ h2 t.symm), absurd v (hy _ h1 t), .inl ⟨e, e', h1, h2, ne, t, v⟩]
  have m := (mem_insert.1 m).resolve_left fun e => N.lc1 _ _ c.is.1.1 (c.cz ▸ e ▸ l)
  have c' : N.fmt.Chain (· ∈ D) x (.msg o :: t) u.1 := ⟨L, c.off fun i v e => N.lc1 _ _ v (e ▸ l), q⟩
  have k1 : N.D1 (fst (· ∈ D)) x o d := fun j => by
    have a := k.1 j; split_ifs at a ⊢; swap; exact a
    obtain ⟨z, m, b, c, d, w, t, e⟩ := a
    exact ⟨z, m, b, c, d, w, t.off (fun c m e => N.lc2 _ _ c (List.mem_of_mem_tail m) (e ▸ l)) fun c m e => (N.lc2 _ _ c (List.mem_of_mem_head? m) (e ▸ l)).elim, e⟩
  refine .inr ⟨u, m, x, o, t, d, e, c', ⟨k1, fun j => ?_⟩, b⟩
  have a := k.2 j; split_ifs at a ⊢; swap; exact a
  refine a.off (fun c y e => ?_) fun _ _ _ e => hl u m ⟨x, o, t, d, c', k1, e⟩
  cases r : N.rl x j <;> rw [r] at y; cases y; exact (N.lc3 _ _ _ _ r).2 c y (e ▸ l)
theorem fwd (e0 : 0 ≤ ε) (z) (h : ¬ N.R p Φ ε D) : (#{c | N.R p Φ ε (insert (z, c) D)} : ℝ) ≤ (ε + 1 / 2 ^ 256 * #D) * Fintype.card Cell := by
  have hc : ¬ N.sig.Col (· ∈ D) := fun c => h (.inl c)
  let S := if N.Sl z.ct ∧ N.LC (N.cz z) then D.image fun u => if N.sig.cls u.1 = N.sig.cls z then N.sig.dg u else epsilon (N.Late (· ∈ D) u.1) else N.sig.L1 D z
  have a : (#S : ℝ) ≤ #D := by
    have := Sig.L1_card N.wt.hw N.wt.h0 D z
    refine Nat.cast_le.2 ?_; unfold S; split; exacts [card_image_le, by omega]
  have b : (#{c | N.Bad p Φ ε (· ∈ D) (z, c)} : ℝ) ≤ ε * Fintype.card Cell := Fmt.card_of_ex e0 fun _ ⟨x, o, t, d, e, c, k, _⟩ => le_trans (Fmt.card_mono fun y ⟨_, _, _, _, _, c', k', b⟩ => by
    obtain ⟨rfl, q⟩ := N.fmt.chain_uniq hc c c'; cases q; obtain ⟨rfl, rfl⟩ := k.uniq hc k'; exact b) (N.fmt.badAt_density e0 (fun _ => Φ x d e) (fun _ _ _ => none) (norm (p x d e) (wds o) (lcv o)) t [])
  have h3 := add_le_add b ((Sig.hit_card N.wt.hp z S).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)))
  rw [← Nat.cast_add] at h3
  refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
  simp only [mem_union (s := filter _ _), mf, mem_univ, true_and] at m ⊢
  refine or_iff_not_imp_right.2 fun g => ?_
  unfold S at g; split at g <;> rename_i s; swap; exact (flip (n := (z, c)) g (not_and.1 s) m).resolve_left h
  refine (h (flipCls (n := (z, c)) s.2 (fun u v a b => g (mem_image.2 ⟨u, v, (if_pos a).trans b⟩)) (fun u v l => g (mem_image.2 ⟨u, v, ?_⟩)) m)).elim
  obtain ⟨_, _, _, _, c', k', e'⟩ := epsilon_spec ⟨_, l⟩; obtain ⟨_, _, _, _, c, k, e⟩ := l
  obtain ⟨rfl, q⟩ := N.fmt.chain_uniq hc c c'; cases q; cases k.uniq hc k'; have ⟨_, t, _⟩ := c
  refine (if_neg fun y => N.lc1 _ _ t.is.1.1 (t.cz ▸ ?_)).trans (e'.trans e.symm)
  simp only [t.sl, s.1, if_true, Sum.inl.injEq] at y; exact y ▸ s.2
/-- The fold's step: ρ (Q ε + Q^2 / 2^257), for ε ≥ 2^-152 and Q ≤ 2^131 calls -/
theorem know (s : ∀ x d e, (p x d e).Safe ε (fun _ => Φ x d e) []) (e0 : 1 / 2 ^ 152 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ (In × Cell) β) (hQ : ∀ ω, (A.calls ((bun N.xo).ideal.ans ω)).length ≤ Q) :
    (bun N.xo).ideal.Pr (fun ω => ¬ (N.Know p Φ ((bun N.xo).ideal.log ω A ∅) ∧ N.Bind ((bun N.xo).ideal.log ω A ∅))) ≤ ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := (bun N.xo).step (R := N.R p Φ ε) (u := ε) (v := 1 / 2 ^ 256) (by positivity) (by positivity) ro.1 rp.1 rp.2 (fun D x n => by convert fwd e1 x n) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (Lay.wf_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : N.Sl ((bun N.xo).own (k, v)).1.ct := by
        by_contra g
        refine (flip (fun u => ?_) (fun s => (g s).elim) b).elim n fun ⟨_, _, _, _, _, ⟨_, t, _⟩, _⟩ => g t.sl
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      exact own_wf (N.wf _ this)
  refine ((bun N.xo).ideal.bound0 (by positivity) (by positivity) st (by simp [R, Sig.Col]) q0 A hQ fun ω c => by_contra fun n => c ⟨fun x o d e a k t => ?_, fun _ _ _ _ a b => (a.mono ent).uniq (fun c => n (.inl c)) (b.mono ent) rfl⟩).trans (le_of_eq (by ring))
  have g := (bun N.xo).ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  obtain ⟨suf, u⟩ := t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] rfl rfl rfl fun _ => .start
  refine (N.fmt.acc_split (Φ := fun _ => Φ x d e) (fun c => n (.inl c)) u (norm_safe _ _ (s x d e))).elim id fun ⟨t, z, y, c, m, b⟩ => (n (.inr ⟨(z, y), m, x, o, t, d, e, c, ⟨fun j => ?_, fun j => ?_⟩, N.fmt.badAt_congr (fun _ _ y => by rw [(chainMsg (o := o) (t := t) c).1] at y; cases y) b⟩)).elim
  · have a := k.1 j; split_ifs at a ⊢; exacts [have ⟨z, m, b, c, d, w, t, e⟩ := a; ⟨z, m, b, c, d, w, t.mono ent, e⟩, a]
  · have a := k.2 j; split_ifs at a ⊢; exacts [a.mono ent, a]
theorem rare (s : ∀ x d e, (p x d e).Safe ε (fun _ => Φ x d e) []) (e0 : 1 / 2 ^ 152 ≤ ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 131) : (bun N.xo).ideal.Rare (fun D => ¬ (N.Know p Φ D ∧ N.Bind D)) ∅ Q (ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  Ideal.rare _ (fun _ => id) fun A a => by rw [Ideal.PrC_empty]; exact know s e0 q0 A a
#print axioms rare
end Lt
end RecursiveVerifier.Tag
