import Twins.LightTwins
import Twins.JudgeHistoryFormats
/-! Small parts of the unfolding theorem: history nodes in the count and in the order; unfolding for the judge with light gates; means over τ. -/
open Classical
namespace LazyTwins
section
variable {C V α β : Type} {I : C → Prop}
/-- the program calls cells in I only -/
def Only (I : C → Prop) : Prog C V α → Prop | .call c k => I c ∧ ∀ v, Only I (k v) | _ => True
theorem Only.bind {P : Prog C V α} {f : α → Prog C V β} (a : Only I P) (b : ∀ x, Only I (f x)) : Only I (P.bind f) := by
  induction P with
  | ret x => exact b x
  | fail => trivial
  | call c k ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem Only.test {p : Prop} : Only I (test p : Prog C V Unit) := by unfold LazyTwins.test; split_ifs <;> trivial
theorem Only.each {γ} {f : γ → Prog C V Unit} (h : ∀ a, Only I (f a)) (l : List γ) : Only I (each f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind fun _ => ih
theorem Only.run {P : Prog C V α} (a : Only I P) {B B' : C → Option V} (e : ∀ c, I c → B c = B' c) : run B P = run B' P := by
  induction P with
  | ret => rfl
  | fail => rfl
  | call c k ih => simp only [run_call, e c a.1, fun v => ih v (a.2 v)]
end
/-- a loss bounded by κ + m τ where τ has no preimage -/
theorem avg_share {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (F : A → B) (g m : B → ℝ) {κ : ℝ} (h0 : 0 ≤ κ)
    (h1 : ∀ τ, g τ ≤ 1) (m0 : ∀ τ, 0 ≤ m τ) (h : ∀ τ, (∀ x, F x ≠ τ) → g τ ≤ κ + m τ) :
    avg g ≤ κ + Fintype.card A / Fintype.card B + avg m := by
  have := avg_preimage F (fun τ => g τ + -1 * m τ) h0 (fun τ => by linarith [h1 τ, m0 τ]) fun τ n => by linarith [h τ n]
  rw [avg_add, avg_mul] at this
  linarith
namespace Sys
variable {T : Ty} {U : HTy} {S : Sys T} {Hs : List (HSys T U)} {br : T.Id → T.W → Prop} {D D' D0 : L T}
/-- nodes of all formats, history formats too, number at most sizeH -/
theorem countH (k : S.Keys D') (Z : Finset T.C) (h : ∀ z ∈ Z, (∃ a, S.At D a (S.len a.id) z) ∨
    ∃ H ∈ Hs, ∃ b, H.parse z = some (H.stp H.len, b) ∧ (get D z).isSome) : Z.card ≤ S.sizeH Hs D := by
  have : Z ⊆ ((D.filter fun p => decide (S.cls p.1 ≠ .free ∨ ∃ H ∈ Hs, H.parse p.1 ≠ none)).map (·.1)).toFinset := fun z m => by
    rcases h z m with ⟨a, x⟩ | ⟨H, i, b, p, x⟩
    · obtain ⟨_, _, _, v, -, -, -, y, p⟩ := x.ch k
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨y, by simp [cls_parse p, Ent.cls]⟩, rfl⟩)
    · obtain ⟨v, x⟩ := Option.isSome_iff_exists.1 x
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨get_mem x,
        decide_eq_true (.inr ⟨H, i, by simp [p]⟩)⟩, rfl⟩)
  have := (Finset.card_le_card this).trans (List.toFinset_card_le _)
  rwa [List.length_map, ← List.countP_eq_length_filter] at this
/-- if no history cell is an entry of S, 'no younger than the node z' means older than z -/
theorem hist_older {H : HSys T U} (ap : ∀ k b c, H.enc k b = some c → S.parse c = none) (k : S.Keys D') {a j z}
    (az : S.At D a j z) (c) : run (get (upto D z)) (H.ver S c) = run (get (older D z)) (H.ver S c) := by
  have q : ∀ k b, Only (S.parse · = none) (H.ask k b) := fun k b => by
    unfold HSys.ask; split
    exacts [⟨ap _ _ _ ‹_›, fun _ => trivial⟩, trivial]
  have ch : ∀ l, Only (S.parse · = none) (H.chain S l) := fun l => by
    induction l with
    | nil => trivial
    | cons b l ih => exact ih.bind fun _ => Only.test.bind fun _ => (q _ _).bind fun _ => trivial
  have dn : ∀ r k b es, Only (S.parse · = none) (H.down S k b r es) := fun r => by
    induction r with
    | nil => rintro _ _ (_ | _) <;> trivial
    | cons j r ih =>
      rintro _ _ (_ | ⟨e, es⟩)
      exacts [trivial, (q _ _).bind fun _ => Only.test.bind fun _ => ih _ _ _]
  refine Only.run (I := (S.parse · = none)) ?_ fun y n => ?_
  · refine Only.test.bind fun _ => (ch _).bind fun _ => (Only.each (fun y => ?_) _).bind fun _ => Only.test.bind fun _ => ?_
    · split
      exacts [dn _ _ _ _, trivial]
    · trivial
  · obtain ⟨_, _, _, _, -, -, -, -, p⟩ := az.ch k
    obtain ⟨_, _, -, -, g, -⟩ := az
    obtain ⟨v, g⟩ := Option.isSome_iff_exists.1 g
    rw [upto_eq g, get, if_neg fun e : z = y => by rw [e, n] at p; cases p]
/-- Light gates, for the game: no ledger cell; plain soundness; the premise on rows ends in the application or the branch br, which
is code; history formats have no gates. -/
structure LightL (S : Sys T) (Hs : List (HSys T U)) (br : T.Id → T.W → Prop) : Prop where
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
  HProof : ∀ s lam t v0 h, S.Pass s lam t v0 h → S.valid s (S.Ext t)
  hist : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none
  plain : ∀ H ∈ Hs, ∀ R, S.pairs H.hid R = []
theorem LightL.soundL (Z : S.LightL Hs br) (n : ∀ i W, ¬ br i W) : S.SoundL :=
  ⟨⟨Z.noclaim, fun O s W x y z => (Z.HGates O s W x y z).imp_right fun h => .inl (h.resolve_right (n _ _)), Z.HFold⟩, Z.HProof⟩
theorem Light.lightL {b : Com T} (Z : S.Light b Hs br) (c : ∀ i, b.com i) (N : ∀ H ∈ Hs, ∀ R, S.pairs H.hid R = []) :
    S.LightL Hs br :=
  ⟨Z.noapp, Z.noclaim, Z.HGates, Z.HFold, fun s lam t v0 h P => (HSys.nth_lt (l := t) (n := b.an s.id)
      (by rw [P.1]; exact Nat.lt_succ_of_le (Z.an _).1)).elim fun r e => (Z.HCommitted s lam t v0 h (c _) P r e).1, Z.hist, N⟩
theorem LightL.evJ (Z : S.LightL Hs br) (g : Free (S.EvL Hs) D) : Free (S.EvJ Hs) D := by
  have z : ∀ D, S.regH Hs D = [] := fun D => by
    induction D with
    | nil => rfl
    | cons y D ih => simp +contextual [regH, ih, Z.plain]
  exact g.mono fun D c v e => e.resolve_right (by simp [HistPair, z])
variable [Fintype T.V] [Nonempty T.V] {J α : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a k q n Q : ℕ} {P : P T α}
omit [Nonempty T.V] [Fintype J] in
theorem freeLL (Z : S.LightL Hs br) (R : S.RareRows fam p ε t εf a) (d : Free (fun _ _ _ => False) D)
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
theorem eventLL_le (Z : S.LightL Hs br) (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh)
    (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh) (f : Free (S.EvL Hs) D0) (s : UptoX (S.sizeH Hs) (S.EvL Hs) P D0 Q) :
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
variable {Sec Tau : Type} [Fintype Sec] [Fintype Tau] [Nonempty Tau] (F : Sec → Tau) (sec : T.Id → T.W → Sec)
  (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include e0 RH
/-- **Unfolding for the judge, light gates, whole**: τ uniform, set-up, q calls, n hearings, history formats. -/
theorem judge_unfold_light (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (A : Tau → L T → World T)
    (hyp : ∀ τ D, (Sy τ D).LightL Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ D).RareRows fam p ε t εf a ∧
      (∀ u, Len ((Sy τ D).ver (Sy τ D).reg u) k) ∧ (A τ D).Bound q n)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) :
    (avg fun τ => ex (fun _ D0 => ex (fun r E => if (Sy τ D0).UpheldH Hs D0 r E ∧ ∀ i W, F (sec i W) ≠ τ then 0 else 1)
      ((A τ D0).courtH (Sy τ D0) Hs (D0, []) []) D0) (su τ) []) ≤ kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) +
      Fintype.card Sec / Fintype.card Tau + avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventLL_le (P := .ret ()) (D0 := []) (hyp τ []).1 (hyp τ []).2.1 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  refine avg_share F _ _ k0 (fun τ => ex_le fun _ _ _ => ex_le fun _ _ _ => by split_ifs <;> norm_num) (fun _ => pr_nonneg)
    fun τ nb => two_phase (su τ) _ _ k0 (fun _ => ex_le fun _ _ _ => by split_ifs <;> norm_num) fun r D x K => ?_
  obtain ⟨Z, R, hk, w⟩ := hyp τ D
  have y := fun r E x => upheldH (E := E) (r := r) Z.hist (Z.soundL fun _ _ => nb _) hk w K x
  have z : (Sy τ D).sizeH Hs D = 0 := List.countP_eq_zero.2 fun c m => by
    simpa [cls, (h0 τ r D x c m).1, Z.noapp] using (h0 τ r D x c m).2
  refine le_trans (le_of_eq ?_) ((ex_le_pr (G := fun r E => (Sy τ D).UpheldH Hs D r E ∧ ∀ i W, F (sec i W) ≠ τ)
    fun r E x g => ⟨(y r E x).2 (Z.evJ g), fun _ _ => nb _⟩).trans (eventLL_le Z R e0 RH
    (freeLL Z R (x.nodup trivial) (h0 τ r D x)) fun r E x G s f => ((y r E x).1 G s (Z.evJ f)).trans (by omega)))
  congr!
/-- Theorems over uniform τ: a loss g that a twin bounds by κ plus machine terms m -/
theorem light_mean (Sy : Tau → Sys T) (bd : Tau → Com T) (hyp : ∀ τ, (Sy τ).Light (bd τ) Hs (fun i W => F (sec i W) = τ) ∧
      (Sy τ).RareRows fam p ε t εf a) (g m : Tau → ℝ) (g1 : ∀ τ, g τ ≤ 1) (m0 : ∀ τ, 0 ≤ m τ)
    (h : ∀ τ κ, (Sy τ).TwinX ((Sy τ).AccBoth (bd τ)) ((Sy τ).EvL Hs) ((Sy τ).sizeH Hs) (fun D H => H.tab (Sy τ) D)
      ((Sy τ).HRows Hs) Q κ → 0 ≤ κ → g τ ≤ κ + m τ) :
    avg g ≤ kapLt p ε t εf a Hs.length εh Q + Fintype.card Sec / Fintype.card Tau + avg m := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh Q := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) (hyp τ).1 (hyp τ).2 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  exact avg_share F g m k0 g1 m0 fun τ nb => h τ _ (twinL (hyp τ).1 (hyp τ).2 e0 RH fun _ _ => nb _) k0
end Sys
end LazyTwins
