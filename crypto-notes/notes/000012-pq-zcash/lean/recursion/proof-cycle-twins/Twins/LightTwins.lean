import Twins.UnfoldingLastStep
import Twins.HistoryEventBound
import Twins.UnfoldingDefinitions
import Twins.EventBoundConsequences
/-! Light twins: ledger, signer and F are code; τ is uniform. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} (S : Sys T) (b : Com T) (Hs : List (HSys T U))
/-- No ledger cell. The fields of SoundBoth, but the application premise ends in: the application holds, or the table uses the
branch br, which is code. History formats have no record. -/
structure Light (br : T.Id → T.W → Prop) : Prop where
  noapp : ∀ c, ¬ S.isApp c
  noclaim : ∀ i t h, S.leaf i = true → S.claims i t h = []
  HGates : ∀ (O : T.C → T.V) s W, (∀ p ∈ S.cst, O p.1 = p.2) → S.valid s W →
    (∀ q ∈ S.pairs s.id (S.Lam s.id W), S.ok q.2 (O q.1)) →
    (∃ out, S.Holds (on O (S.pairs s.id (S.Lam s.id W))) s (S.Lam s.id W) (S.frame s.id W) out) ∧
    (run (on O (S.pairs s.id (S.Lam s.id W))) (S.app s.id W ((S.frame s.id W).kids.map (·.root))) =
      some (S.frame s.id W).root ∨ br s.id W)
  HFold : ∀ i rk t (ks : List (Kid T)) a, S.Fits (S.fdom i rk) t → kidsOf t = ks.map some →
       S.fdec i (S.fcl ks (S.fh (S.fdom i rk) (t.map (·.1)))) (t.findSome? (·.2.1.2)) (clear t) a →
       S.tru (S.accCl i a) → NoBad (S.fbad (S.fdom i rk)) t → ∀ c ∈ S.fcl ks (S.fh (S.fdom i rk) (t.map (·.1))), S.tru c
  norec : ∀ i R, ∀ q ∈ S.pairs i R, S.enc none (.rcd i R) ≠ some q.1
  an : ∀ i, b.an i ≤ S.len i ∧ (¬ b.com i → b.an i = 0)
  HHashed : ∀ s lam R t v0 h, ¬ b.com s.id → S.Pass s lam t v0 h → t.getLast?.bind (·.2.1.1) = some R →
    v0 = S.ev R (S.xi s.id (clear t)) → S.valid s (S.Ext t) ∧ S.Lam s.id (S.Ext t) = R
  HCommitted : ∀ s lam t v0 h, b.com s.id → S.Pass s lam t v0 h → ∀ r ∈ nth t (b.an s.id), S.valid s (S.Ext t) ∧
    (∃ W ∈ b.cand s.id r.1 r.2.1.2, S.Lam s.id W = S.Lam s.id (S.Ext t)) ∧
    ∀ W ∈ b.cand s.id r.1 r.2.1.2, b.sp s.id (S.xi s.id (clear t)) W → S.Lam s.id W = S.Lam s.id (S.Ext t)
  code : ∀ i m W l U, b.code i m W l → (∀ y ∈ l, U y.1 = y.2) → W ∈ b.cand i m U
  tag : ∀ i (t : Ct T), ∀ x ∈ t.head?, ∀ y ∈ t.getLast?, b.tag (S.xi i t) = ((S.st y.1).1.rk, S.dg x.2)
  am : ∀ i (t : Ct T), b.com i → ∀ x ∈ nth t (b.an i), b.am (S.xi i t) = x.1
  hist : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none
def EvL (D : L T) (c : T.C) (v : T.V) : Prop := S.EvLast D c v ∨ ∃ H ∈ Hs, H.Ev S D c v
/-- node proofs, fold, headers, records and pairs, h history formats; no ledger row -/
noncomputable def kapLt {J : Type} [Fintype J] (p : ℝ) (ε : J → ℝ) (t : J → ℕ) (εf : ℝ) (a h : ℕ) (εh : ℝ) (Q : ℕ) : ℝ :=
  (∑ j, (Q * ε j + (t j + 1) / 4 * Q ^ 2 * p)) + (Q * εf + (a + 1) / 4 * Q ^ 2 * p) + Q ^ 2 / 2 * p +
    (Q ^ 2 / 2 * p + 2 * Q * p) + h * (Q * εh + Q ^ 2 * p / 2)
/-- The conclusion: the unfolding theorem at every moment, no table uses the branch, and history proofs have their tables. -/
def EndL (br : T.Id → T.W → Prop) (D0 E : L T) : Prop := S.AlwaysLast (S.AccBoth b) D0 E ∧ ∀ D, D0 <:+ D → D <:+ E →
  ∀ us, (∀ u ∈ us, S.AccBoth b D u) → let l := S.gr D (S.size D) us
    S.Graph (get D) us l ∧ (∀ r ∈ l, ¬ br r.id r.W) ∧ S.HRows Hs (get D) l fun H => H.tab S D
variable {S b Hs} {br : T.Id → T.W → Prop} {D D' E D0 : L T}
theorem Light.soundBoth (Z : S.Light b Hs br) (n : ∀ i W, ¬ br i W) : S.SoundBoth b :=
  ⟨⟨Z.noclaim, fun O s W x y z => (Z.HGates O s W x y z).imp_right fun h => .inl (h.resolve_right (n _ _)), Z.HFold⟩,
    Z.norec, Z.an, Z.HHashed, Z.HCommitted, Z.code, Z.tag, Z.am⟩
theorem EvL.last (h : Free (S.EvL Hs) D) : Free S.EvLast D := h.mono fun _ _ _ => .inl
theorem size_le_H : S.size D ≤ S.sizeH Hs D :=
  List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)
theorem cell_count_light (Z : S.SoundBoth b) (K : S.Keys D) {k M u Rs r} (a : Len (S.ver S.reg u) k)
    (x : Ends (S.TVBoth b M u Rs) D r E) (s : D' <:+ E) (f : Free S.EvLast D'.tail) :
    S.sizeH Hs D' ≤ S.sizeH Hs D + k + 1 := by
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (sizeH_suf s).trans ((sizeH_add x.suf (a _ _ _ x)).trans (Nat.le_succ _))
  have e := sizeH_add (S := S) (Hs := Hs) x.suf (a _ _ _ x)
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (sizeH_suf c).trans (e.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact e.trans (Nat.le_succ _)
  refine le_trans ?_ (Nat.succ_le_succ e)
  have c1 : ∀ p, S.sizeH Hs (p :: D1) ≤ S.sizeH Hs D1 + 1 := fun p => sizeH_add (List.suffix_cons _ _) le_rfl
  rcases Tight.test (fun t => .bind (visitBoth_tightLast Z (K.ends x) (f.suffix c) fun l m =>
    ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) fun _ _ => .ret) _ _ y with rfl | ⟨p, a, ⟨rfl, -⟩ | c⟩
  · exact (sizeH_suf s).trans (Nat.le_succ _)
  · exact (sizeH_suf s).trans (c1 p)
  · rcases List.suffix_or_suffix_of_suffix s a with d | d
    · exact (sizeH_suf d).trans (c1 p)
    · rcases suffix_tail d with rfl | d
      exacts [c1 p, absurd (f.suffix d) c]
theorem uptoL (Z : S.SoundBoth b) {k} (W : WorldMemo T) {M q n} (a : W.Cheap S k) (w : W.Bound q n)
    (K : S.Keys D) : UptoX (S.sizeH Hs) S.EvLast (W.prog S b M) D (S.sizeH Hs D + q + n * (k + 1)) := by
  intro r E x D' s f
  induction W generalizing q n D M with
  | stop => cases x; exact (sizeH_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (a _) (w _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (a _) (w _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := sizeH_add (S := S) (Hs := Hs) (n := 1) (List.suffix_cons (c, v) D) le_rfl
      omega
  | check u Rs j ih =>
    obtain ⟨b1, w⟩ := w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_light (Hs := Hs) Z K a.1 x c f; omega
    · have := cell_count_light (Hs := Hs) Z K a.1 x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (a.2 _) (w _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega
variable [Fintype T.V] [Nonempty T.V] {J α β : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a k q n Q : ℕ} {P : P T α}
omit [Nonempty T.V] [Fintype J] in
/-- set-up calls make no event -/
theorem freeL (Z : S.Light b Hs br) (R : S.RareRows fam p ε t εf a) (d : Free (fun _ _ _ => False) D)
    (h : ∀ x ∈ D, S.parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) : Free (S.EvL Hs) D := by
  suffices S.regL D = [] ∧ Free (S.EvL Hs) D from this.2
  induction D with
  | nil => exact ⟨rfl, trivial⟩
  | cons y D ih =>
    have h' := fun z m => h z (List.mem_cons_of_mem _ m)
    obtain ⟨i, j⟩ := ih d.tail h'
    obtain ⟨h1, h2⟩ := h y List.mem_cons_self
    have c : S.cls y.1 = .free := by simp [cls, h1, Z.noapp]
    refine ⟨by simp [regL, endTab, i, h1], d.1, ?_, j⟩
    rintro ((((⟨_, _, x, -⟩ | ⟨z, m, e, x, -⟩ | x) | ⟨e, x, -⟩ | ⟨z, m, _, x, -⟩ | x) | x) | ⟨H, m, ⟨z, w, x⟩ | ⟨_, _, x, -⟩⟩)
    · exact x c
    · simp [(h' z m).1] at x
    · simp [c] at x
    · simp [h1] at x
    · simp [late, (h' z m).1] at x
    · simpa [c] using R.trapc _ _ x
    · simp [LastPair, i] at x
    · simp [HSys.bar, (h' z w).2 H m] at x
    · simp [h2 H m] at x
variable (Z : S.Light b Hs br) (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh)
  (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include Z R e0 RH
/-- **The event bound**, light, without the ledger row. -/
theorem eventL_le (f : Free (S.EvL Hs) D0) (s : UptoX (S.sizeH Hs) (S.EvL Hs) P D0 Q) :
    pr P D0 (fun E => ¬ Free (S.EvL Hs) E) ≤ kapLt p ε t εf a Hs.length εh Q := by
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (Z.hist H h).1.toForm R.dg e0 (RH H h) P
        (f.mono fun _ _ _ e => .inr ⟨H, h, e⟩) Q) (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  have X := stepEv_badCoin R fun D _ => D
  have v : pr P D0 (S.Hits S.EvLast Q) ≤ _ := shows_or (fun _ _ _ => Iff.rfl) (EvL.last f) (fun f => shows_or (fun D c v =>
    (rows_iff R X D c v).trans (or_iff_left fun h => Z.noapp c (app_iff.1 h.1))) f (fun f => shows_or (fun _ _ _ => .rfl) f
    (fun f => shows_or (by simp) f (rowsN R X Finset.univ) (rowF R X)) (rowH R)) (rowR R))
    (rowLast ((dens_nonneg _).trans (R.dg S.zero)) R.ok)
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans ((add_le_add v (u Hs fun _ => id)).trans_eq (by
    unfold kapLt; ring)))
  obtain ⟨D, x, y, z⟩ := first_event n
  have q := s r E e D x y
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free S.EvLast (c :: D)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvL Hs D c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl ⟨_, x, size_le_H.trans q, i⟩
/-- Where no table can use the branch (τ has no preimage), a light twin serves the theorems built on twins. -/
theorem twinL (nb : ∀ i W, ¬ br i W) : S.TwinX (S.AccBoth b) (S.EvL Hs) (S.sizeH Hs) (fun D H => H.tab S D) (S.HRows Hs) Q
    (kapLt p ε t εf a Hs.length εh Q) where
  covers _ _ _ e := .inl (.inl (.inl e))
  graph D us n k f x l :=
    have g := (twinLast (Q := Q) (Z.soundBoth nb) R).graph D us n k (EvL.last f) x l
    ⟨g.1, g.2, lk_hist (fun H h => ⟨(Z.hist H h).1, (Z.hist H h).2, f.mono fun _ _ _ e => .inr ⟨H, h, e⟩⟩) (k.const f) g.1.1⟩
  mono := (twinLast (Q := Q) (Z.soundBoth nb) R).mono
  rare _ _ _ f s := (pr_mono fun r E x n g => n ⟨g, size_le_H.trans (s r E x E List.suffix_rfl
    (g.suffix (List.tail_suffix E)))⟩).trans (eventL_le Z R e0 RH f s)
theorem endL (nb : ∀ i W, ¬ br i W) (K : S.Keys D0) (f : Free (S.EvL Hs) E) : S.EndL b Hs br D0 E :=
  ⟨alwaysLast (Z.soundBoth nb) K (EvL.last f), fun D x y us z =>
    have g := (twinL (Q := 0) Z R e0 RH nb).graph D us _ (K.mono (f.suffix y) x) (f.suffix y) z le_rfl
    ⟨g.1, fun _ _ => nb _ _, g.2.2⟩⟩
omit Z R RH
/-- **The unfolding theorem, light twins**, any caller. τ is uniform; set-up, system and parties depend on it. The
branch says F(s) = τ for the word s of the table. The terms after kapLt are the ledger term and δ_K. -/
theorem unfolding_light_any {Sec Tau : Type} [Fintype Sec] [Fintype Tau] [Nonempty Tau] (F : Sec → Tau)
    (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (sec : T.Id → T.W → Sec)
    (A : Tau → L T → Sys.P T β) (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧
      (Sy τ D).RareRows fam p ε t εf a) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → (∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) ∧
      ((Sy τ D).SoundBoth (bd τ D) → (Sy τ D).Keys D → UptoX ((Sy τ D).sizeH Hs) ((Sy τ D).EvL Hs) (A τ D) D Q)) :
    (avg fun τ => ex (fun _ D0 => pr (A τ D0) D0 fun E =>
      ¬ (Sy τ D0).EndL (bd τ D0) Hs (fun i W => F (sec i W) = τ) D0 E) (su τ) []) ≤ kapLt p ε t εf a Hs.length εh Q +
      Fintype.card Sec / Fintype.card Tau + avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh Q := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) (hyp τ []).1 (hyp τ []).2 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  have := avg_preimage F (fun τ => ex (fun _ D0 => pr (A τ D0) D0 fun E =>
      ¬ (Sy τ D0).EndL (bd τ D0) Hs (fun i W => F (sec i W) = τ) D0 E) (su τ) [] +
      -1 * pr (su τ) [] fun D => ¬ (Sy τ D).Keys D) k0
    (fun τ => (add_le_add (ex_le fun _ _ _ => pr_le_one) (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      pr_nonneg)).trans_eq (add_zero 1)) fun τ n => by
    rw [neg_one_mul, add_neg_le_iff_le_add]
    refine two_phase (su τ) _ _ k0 (fun _ => pr_le_one) fun r D x K => ?_
    obtain ⟨Z, R⟩ := hyp τ D
    exact (pr_mono fun _ _ _ m g => m (endL Z R e0 RH (fun _ _ => n _) K g)).trans (eventL_le Z R e0 RH
      (freeL Z R (x.nodup trivial) (h0 τ r D x).1) ((h0 τ r D x).2 (Z.soundBoth fun _ _ => n _) K))
  rw [avg_add, avg_mul] at this
  linarith
/-- **The unfolding theorem, light twins**: q own calls, n runs of TV with marks; set-up calls are in no class. -/
theorem unfolding_light {Sec Tau : Type} [Fintype Sec] [Fintype Tau] [Nonempty Tau] (F : Sec → Tau)
    (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T) (sec : T.Id → T.W → Sec)
    (A : Tau → L T → WorldMemo T) (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧
      (Sy τ D).RareRows fam p ε t εf a ∧ (A τ D).Cheap (Sy τ D) k ∧ (A τ D).Bound q n)
    (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) :
    (avg fun τ => ex (fun _ D0 => pr ((A τ D0).prog (Sy τ D0) (bd τ D0) ∅) D0 fun E =>
      ¬ (Sy τ D0).EndL (bd τ D0) Hs (fun i W => F (sec i W) = τ) D0 E) (su τ) []) ≤
      kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) + Fintype.card Sec / Fintype.card Tau +
      avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D :=
  unfolding_light_any e0 F su Sy bd sec _ (fun τ D => ⟨(hyp τ D).1, (hyp τ D).2.1⟩) RH fun τ r D x =>
    ⟨h0 τ r D x, fun Z K r' E y G s f => by
      have := uptoL (Hs := Hs) Z _ (hyp τ D).2.2.1 (hyp τ D).2.2.2 K r' E y G s (EvL.last f)
      have z : (Sy τ D).sizeH Hs D = 0 := List.countP_eq_zero.2 fun c m => by
        simpa [cls, (h0 τ r D x c m).1, (hyp τ D).1.noapp] using (h0 τ r D x c m).2
      omega⟩
end LazyTwins.Sys
