import Twins.SimulatedChance
/-! The hop to the programmed game, and extraction beside simulated proofs as a join. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {Sl : Type} {N : ℕ} {ω : Fin N → Sl} {G : SG T Sl N} {s : St T N}
  {U : List T.M → L T → Prop} {r : List T.M} {hs : Log (Fin N) T.C} {Z : Log (T.C ⊕ ℕ) T.V}
theorem adv_bad {B} (h : s.bad) : (S.adv ω B G s).2.bad := by
  induction G generalizing s with
  | stop => exact h
  | call c k ih => cases e : B c <;> simp only [adv, e]; exacts [h, ih _ (.inl h)]
  | ask r k ih => exact ih (s := sask s r) h
  | hide f k ih =>
    by_cases n : s.pb.n < N
    · cases e : B (f (ω ⟨_, n⟩)) <;> simp only [adv, n, dite_true, e]; exacts [h, ih _ (.inl h)]
    · simpa only [adv, n, dite_false]
  | shw i k ih =>
    by_cases n : s.pb.lo ≤ i ∧ i < s.pb.n <;> simp only [adv, n, and_self, ite_true, ite_false]
    exacts [ih _ (s := sshw s i) h, h]
noncomputable def pubS (s : St T N) (F : L T) : L T := F.filter fun p => @decide (¬ ∃ i, (i, p.1) ∈ s.hs) (@instDecidableNot _ (propDecidable _))
def Evr (S : Sys T) (ω : Fin N → Sl) (U : List T.M → L T → Prop) (G : SG T Sl N) (s : St T N) (r : List T.M) (E : L T) :
    Prop := ¬ (S.adv ω (get E) G s).2.bad ∧ ∃ F, s.D <:+ F ∧ F <:+ E ∧
  U (if F = s.D then r else (S.adv ω (get F.tail) G s).2.pb.rq) (pubS (S.adv ω (get F) G s).2 F)
def RelCell (l : List (Fin N × T.C)) (p : T.C × T.V) (e : (T.C ⊕ ℕ) × T.V) : Prop :=
  e.2 = p.2 ∧ ((e.1 = .inl p.1 ∧ ∀ i, (i, p.1) ∉ l) ∨ ∃ i : Fin N, e.1 = .inr i ∧ (i, p.1) ∈ l)
structure Rz (s : St T N) (hs : Log (Fin N) T.C) (Z : Log (T.C ⊕ ℕ) T.V) : Prop where
  all : List.Forall₂ (RelCell s.hs) s.D Z
  el : ∀ e ∈ s.hs, get hs e.1 = some e.2 ∧ e.1 < s.pb.n ∧ get s.D e.2 ≠ none
  one : ∀ i j c, (i, c) ∈ s.hs → (j, c) ∈ s.hs → i = j
theorem Rz.pub (h : Rz s hs Z) : filled Z = pubS s s.D := by
  have := h.all
  generalize s.D = D at this
  clear h
  induction this with
  | nil => rfl
  | @cons p e _ _ x _ ih =>
    obtain ⟨e, v⟩ := e
    obtain ⟨rfl, ⟨rfl, x⟩ | ⟨i, rfl, x⟩⟩ := x
    · rw [pubS, List.filter_cons_of_pos (by simpa using x), ← pubS, ← ih]; rfl
    · rw [pubS, List.filter_cons_of_neg (by simpa using ⟨i, x⟩), ← pubS, ← ih]; rfl
theorem all_imp {A B} {R R' : A → B → Prop} {f : B → B} {l m} (h : List.Forall₂ R l m)
    (i : ∀ a ∈ l, ∀ b, R a b → R' a (f b)) : List.Forall₂ R' l (m.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (i _ List.mem_cons_self _ x) (ih fun a m => i a (List.mem_cons_of_mem _ m))
variable [Fintype T.V] [Nonempty T.V]
theorem val_nonneg {P : PG T N} {b} : 0 ≤ S.val U P b r Z := by
  have a : ∀ {f : T.V → ℝ}, (∀ v, 0 ≤ f v) → 0 ≤ avg f := fun h => (avg_const 0).ge.trans (avg_mono h)
  induction P generalizing b r Z with
  | stop => simp only [val]; split_ifs <;> norm_num
  | call c k ih => simp only [val]; split; exact ih _; split_ifs; exacts [zero_le_one, a fun _ => ih _]
  | ask y k ih => exact ih
  | blank k ih => simp only [val]; split_ifs; exacts [zero_le_one, a fun _ => ih _]
  | fill i c k ih => simp only [val]; split_ifs; exacts [ih, zero_le_one, le_rfl]
theorem val_one {P : PG T N} {b} : S.val U P b r Z ≤ 1 := by
  induction P generalizing b r Z with
  | stop => simp only [val]; split_ifs <;> norm_num
  | call c k ih => simp only [val]; split; exact ih _; split_ifs; exacts [le_rfl, avg_le fun _ => ih _]
  | ask y k ih => exact ih
  | blank k ih => simp only [val]; split_ifs; exacts [le_rfl, avg_le fun _ => ih _]
  | fill i c k ih => simp only [val]; split_ifs; exacts [ih, le_rfl, zero_le_one]
theorem val_zero {P : PG T N} {b} (h : ∀ r D, ¬ U r D) : S.val U P b r Z = 0 := by
  induction P generalizing b r Z with
  | call c k ih => simp only [val]; split <;> simp [h, ih, avg]
  | _ => simp [val, avg, *]
section
variable {c : T.C} {k : T.V → SG T Sl N} {s' : T.V → St T N} (d : Free (fun _ _ _ => False) s.D)
  (e1 : ∀ B v, B c = some v → S.adv ω B G s = S.adv ω B (k v) (s' v)) (e2 : ∀ v, (s' v).D = put s.D c v)
include d e1 e2
theorem hop_old {v} (g : get s.D c = some v) : pr (.call c fun v => S.play ω (k v) (s' v)) s.D (S.Evr ω U G s r) ≤
    pr (S.play ω (k v) (s' v)) (s' v).D (S.Evr ω U (k v) (s' v) r) := by
  have e : (s' v).D = s.D := by simp [e2, put, g]
  rw [pr, ex_old g, e]
  refine pr_mono fun _ E x ⟨a, F, b1, b2, u⟩ => ?_
  have f := x.nodup d
  rw [e1 _ v (x.keep _ _ g)] at a
  rw [e1 _ v ((f.suffix b2).get_mono b1 _ _ g)] at u
  refine ⟨a, F, e ▸ b1, b2, ?_⟩
  rw [e]; split_ifs at u ⊢ with y; · exact u
  rwa [e1 _ v ((f.suffix ((List.tail_suffix F).trans b2)).get_mono ((suffix_tail b1).resolve_left (Ne.symm y)) _ _ g)] at u
theorem hop_new (g : get s.D c = none) (e3 : ∀ B, B c = none → (S.adv ω B G s).2 = s) (n : ¬ U r (pubS s s.D)) :
    pr (.call c fun v => S.play ω (k v) (s' v)) s.D (S.Evr ω U G s r) ≤
      avg fun v => pr (S.play ω (k v) (s' v)) (s' v).D (S.Evr ω U (k v) (s' v) s.pb.rq) := by
  rw [pr, ex_new g]
  refine avg_mono fun v => ?_
  have e : (s' v).D = (c, v) :: s.D := by simp [e2, put, g]
  rw [e]
  refine pr_mono fun _ E x ⟨a, F, b1, b2, u⟩ => ?_
  have f := x.nodup (D := (c, v) :: s.D) ⟨g, not_false, d⟩
  have gv : ∀ F, (c, v) :: s.D <:+ F → F <:+ E → get F c = some v := fun F x y =>
    (f.suffix y).get (x.subset List.mem_cons_self)
  have y : F ≠ s.D := by rintro rfl; rw [if_pos rfl, e3 _ g] at u; exact n u
  have b : (c, v) :: s.D <:+ F := List.suffix_of_suffix_length_le x.suffix b2
    (lt_of_le_of_ne b1.length_le fun h => y (b1.eq_of_length h).symm)
  rw [e1 _ v (gv E x.suffix List.suffix_rfl)] at a
  rw [e1 _ v (gv F b b2), if_neg y] at u
  refine ⟨a, F, e ▸ b, b2, ?_⟩
  rw [e]; split_ifs with z
  · subst z; rwa [List.tail_cons, e3 _ g] at u
  · rwa [e1 _ v (gv _ ((suffix_tail b).resolve_left (Ne.symm z)) ((List.tail_suffix F).trans b2))] at u
end
theorem put_free {C V} {D : Log C V} {c v} (d : Free (fun _ _ _ => False) D) : Free (fun _ _ _ => False) (put D c v) := by
  unfold put; split_ifs with g; exacts [⟨g, not_false, d⟩, d]
/-- until the hidden-leaf event the real game and the programmed game have the same public log -/
theorem hop (d : Free (fun _ _ _ => False) s.D) (h : ¬ s.bad → Rz s hs Z) :
    pr (S.play ω G s) s.D (S.Evr ω U G s r) ≤ S.val U (G.prog ω s.pb.n hs) s.pb r Z := by
  have bd : ∀ {G : SG T Sl N} {s : St T N} {r}, s.bad → pr (S.play ω G s) s.D (S.Evr ω U G s r) = 0 :=
    fun b => pr_zero fun _ _ _ x => x.1 (adv_bad b)
  have fin : ∀ {G : SG T Sl N} {s : St T N} {r hs Z}, Rz s hs Z → (∀ B, (S.adv ω B G s).2 = s) →
      pr (.ret s : Sys.P T _) s.D (S.Evr ω U G s r) ≤ if U r (filled Z) then 1 else 0 := fun h e => by
    split_ifs with u
    · exact pr_le_one
    · refine (pr_zero fun _ E x ⟨_, F, a, b, y⟩ => ?_).le
      cases x; cases a.eq_of_length_le b.length_le
      rw [if_pos rfl, e, ← h.pub] at y; exact u y
  induction G generalizing s r hs Z
  all_goals
    refine (Classical.em s.bad).elim (fun b => (bd b).trans_le val_nonneg) fun b => ?_
    replace h := h b
  case stop => exact fin h fun _ => rfl
  case ask y k ih => exact ih (s := sask s y) d fun _ => ⟨h.all, h.el, h.one⟩
  case call c k ih =>
    have e1 : ∀ B v, B c = some v → S.adv ω B (.call c k) s = S.adv ω B (k v) (S.scall s c v) :=
      fun B v e => by simp only [adv, e]
    have gf : get (filled Z) c = if ∃ i, (i, c) ∈ s.hs then none else get s.D c := by
      rw [h.pub, pubS]; convert get_filter (F := s.D) (κ := fun c => ∃ i, (i, c) ∈ s.hs) c
    cases g : get s.D c with
    | some v =>
      refine (hop_old d e1 (fun _ => rfl) g).trans ?_
      by_cases x : ∃ i, (i, c) ∈ s.hs
      · exact (bd (s := S.scall s c v) (.inr x)).trans_le val_nonneg
      simp only [SG.prog, val, gf, x, g, ite_false]
      have e : (S.scall s c v).D = s.D := by simp [scall, put, g]
      exact ih v (put_free d) fun _ => ⟨e ▸ h.all, e ▸ h.el, h.one⟩
    | none =>
      simp only [SG.prog, val, gf, g, ite_self]
      split_ifs with u
      · exact pr_le_one
      refine (hop_new d e1 (fun _ => rfl) g (fun B e => by simp only [adv, e]) (h.pub ▸ u)).trans
        (avg_mono fun v => ih v (put_free d) fun x => ⟨?_, fun e m => (h.el e m).imp_right (.imp_right
          fun y z => y (put_none.1 z).1), h.one⟩)
      simp only [scall, put, g, ite_true]
      exact .cons ⟨rfl, .inl ⟨rfl, fun i y => x (.inr ⟨i, y⟩)⟩⟩ h.all
  case hide f k ih =>
    by_cases n : s.pb.n < N <;> simp only [play, SG.prog, val, n, dite_true, dite_false]
    swap
    · exact fin h fun _ => by simp only [adv, n, dite_false]
    have e1 : ∀ B v, B (f (ω ⟨_, n⟩)) = some v → S.adv ω B (.hide f k) s =
        S.adv ω B (k v) (shide s ⟨_, n⟩ (f (ω ⟨_, n⟩)) v) := fun B v e => by simp only [adv, n, dite_true, e]
    split_ifs with u
    · exact pr_le_one
    cases g : get s.D (f (ω ⟨_, n⟩)) with
    | some v =>
      exact (hop_old d e1 (fun _ => rfl) g).trans ((bd (s := shide s _ _ v) (.inr (by simp [g]))).trans_le
        ((avg_const 0).ge.trans (avg_mono fun _ => val_nonneg)))
    | none =>
      refine (hop_new d e1 (fun _ => rfl) g (fun B e => by simp only [adv, n, dite_true, e]) (h.pub ▸ u)).trans
        (avg_mono fun v => ih v (put_free d) fun _ => ⟨?_, fun e m => ?_, fun i j c x y => ?_⟩)
      · simp only [shide, put, g, ite_true]
        refine .cons ⟨rfl, .inr ⟨⟨_, n⟩, rfl, List.mem_cons_self⟩⟩ (List.map_id Z ▸ all_imp h.all fun p m e x =>
          ⟨x.1, x.2.imp (.imp_right fun y i z => ?_) fun ⟨i, y, z⟩ => ⟨i, y, List.mem_cons_of_mem _ z⟩⟩)
        exact (List.mem_cons.1 z).elim (fun z => get_none g p.2 ((Prod.mk.inj z).2 ▸ m)) (y i)
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨by simp [get], Nat.lt_succ_self _, fun z => (put_none.1 z).2 rfl⟩
        · obtain ⟨x, y, z⟩ := h.el e m
          exact ⟨by rw [get, if_neg fun w => by rw [← w] at y; exact lt_irrefl _ y]; exact x, y.trans (Nat.lt_succ_self _),
            fun w => z (put_none.1 w).1⟩
      · rcases List.mem_cons.1 x with x | x <;> rcases List.mem_cons.1 y with y | y
        · cases x; cases y; rfl
        · cases x; exact ((h.el _ y).2.2 g).elim
        · cases y; exact ((h.el _ x).2.2 g).elim
        · exact h.one i j c x y
  case shw i k ih =>
    by_cases n : s.pb.lo ≤ i ∧ i < s.pb.n <;> simp only [play, SG.prog, val, n, and_self, ite_true, ite_false]
    swap
    · exact fin h fun _ => by simp only [adv, n, ite_false]
    have e : S.Evr ω U (.shw i k) s r = S.Evr ω U (k (ω i)) (sshw s i) r := by
      funext E; simp only [Evr, adv, n, and_self, ite_true]; rfl
    rw [e]
    refine ih _ (s := sshw s i) d fun _ => ⟨all_imp h.all ?_, fun e m => h.el e (List.mem_of_mem_filter m),
      fun i j c x y => h.one i j c (List.mem_of_mem_filter x) (List.mem_of_mem_filter y)⟩
    rintro p - ⟨e, v⟩ ⟨rfl, ⟨rfl, x⟩ | ⟨j, rfl, x⟩⟩
    · exact ⟨by simp, .inl ⟨by simp, fun j y => x j (List.mem_of_mem_filter y)⟩⟩
    · by_cases y : j = i
      · subst y
        refine ⟨by simp, .inl ⟨by simp [(h.el _ x).1], fun l z => ?_⟩⟩
        obtain ⟨z1, z2⟩ := List.mem_filter.1 z
        exact (of_decide_eq_true z2) (h.one _ _ _ z1 x)
      · rw [if_neg (by simpa [Fin.ext_iff] using y)]
        exact ⟨rfl, .inr ⟨j, rfl, List.mem_filter.2 ⟨x, by simpa using y⟩⟩⟩
omit [Fintype T.V] [Nonempty T.V] in
theorem uses_on {m : Marks T} {F} (h : S.Uses m F) (i : ∀ y ∈ r, m.req F y) : S.UsesOn m.brn r (m.pub F) := by
  obtain ⟨u, a, W, x1, x2, x3, x4, x5⟩ := h
  have e : Marks.pub ⟨fun _ _ => False, fun _ _ => False, fun _ y => y ∈ r, m.brn⟩ (m.pub F) = m.pub F := by
    rw [Marks.pub]; simp
  exact ⟨u, a, W, e.symm ▸ x1, Relation.ReflTransGen.mono (fun _ _ y => ⟨fun ⟨z, v, w⟩ => y.1 ⟨z, v, i z w⟩, e.symm ▸ y.2⟩) _ _ x2,
    fun ⟨z, v, w⟩ => x3 ⟨z, v, i z w⟩, e.symm ▸ x4, x5⟩
/-- the chance of the branch event in the programmed game P -/
noncomputable def bBranch (S : Sys T) (brn : T.Id → T.W → Prop) (D0 : L T) (P : PG T N) : ℝ :=
  S.val (S.UsesOn brn) P ⟨[], 0, 0, D0⟩ [] (D0.map fun p => (.inl p.1, p.2))
theorem hop_top {D0 ev brn} (f : Free ev D0) : pr (S.play ω G (st0 D0)) D0 (fun E => ¬ (S.now ω G D0 E).bad ∧
    ∃ F, D0 <:+ F ∧ F <:+ E ∧ S.Uses (S.marks ω G D0 brn) F) ≤ S.bBranch brn D0 (G.prog ω 0 []) := by
  refine (pr_mono fun _ E _ ⟨a, F, b, c, u⟩ => ⟨a, F, b, c, uses_on u fun y m => ?_⟩).trans
    (hop (s := st0 D0) (f.mono fun _ _ _ => False.elim) fun _ => ⟨?_, by simp [st0], by simp [st0]⟩)
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, .inl ⟨rfl, by simp [st0]⟩⟩)
  · split_ifs at m; exacts [(by cases m), m]
theorem beside_sim' {J Sec Tau Mu Nu X : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Fintype Mu] [Fintype Nu]
    [Fintype Sl] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J} {light : Prop}
    {p εf η δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A q s0 : ℕ} {D0 : L T} (F : Sec → Tau) (Sy : Tau → Sys T)
    (brn : Tau → T.Id → T.W → Prop) (Gm : Sec → Mu → SG T Sl N) (Sm : Tau → Nu → PG T N) {ix : T.C → X} {τ : ℕ → X}
    (H : ∀ x, (Sy x).Sound ∧ (Sy x).RareRows fam p ε t εf a ∧ (Sy x).Keys D0 ∧ Free (Sy x).Ev D0 ∧
      (∀ y ∈ D0, (Sy x).parse y.1 = none) ∧ (Sy x).size D0 = s0) (l : light → ∀ x c, ¬ (Sy x).isApp c) (η0 : 0 ≤ η)
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A)
    (w : ∀ s μ, (Sy (F s)).Salted η (Gm s μ) (D0.map (·.1)) q ∧ (Gm s μ).Tagged ix τ 0)
    (pre : ∀ x i W, brn x i W → ∃ s, F s = x)
    (zk : ∀ s, (avg fun μ => avg fun ω => (Sy (F s)).bBranch (brn (F s)) D0 ((Gm s μ).prog ω 0 [])) ≤
      (avg fun ν => (Sy (F s)).bBranch (brn (F s)) D0 (Sm (F s) ν)) + δ) :
    let g := fun x => avg fun ν => (Sy x).bBranch (brn x) D0 (Sm x ν)
    (avg fun s => avg fun μ => avg fun ω => pr ((Sy (F s)).play ω (Gm s μ) (st0 D0)) D0 fun E =>
      ¬ ((Sy (F s)).Won ω (Gm s μ) D0 (brn (F s)) E ∧ Free ((Sy (F s)).EvSim ((Sy (F s)).marks ω (Gm s μ) D0 (brn (F s)))) E ∧
        ¬ ((Sy (F s)).now ω (Gm s μ) D0 E).bad)) ≤ kapL light p ε t εf a (s0 + q) + A * (D0.length + q) * η + δ +
      ((avg fun s => g (F s)) - avg g) + Fintype.card Sec / Fintype.card Tau := by
  intro g
  have g1 : avg g ≤ Fintype.card Sec / Fintype.card Tau := by
    refine (avg_mono (g := fun x => if ∃ s, F s = x then 1 else 0) fun x => avg_le fun ν => ?_).trans ?_
    · split_ifs with h
      · exact val_one
      · exact (val_zero fun _ _ ⟨_, _, _, _, _, _, _, y⟩ => h (pre _ _ _ y)).le
    · rw [avg_ind, dens]; gcongr
      exact (Finset.card_le_card (t := Finset.univ.image F) fun x => by simp).trans Finset.card_image_le
  refine (avg_mono (g := fun s => (kapL light p ε t εf a (s0 + q) + A * (D0.length + q) * η + δ) + g (F s)) fun s => ?_).trans
    (by rw [avg_add, avg_const]; linarith)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H (F s)
  refine (avg_mono fun μ => (sim_game' h1 h2 (l · _) h3 h4 h5 η0 hA (w s μ).1 (w s μ).2 _).trans
    (add_le_add le_rfl (avg_mono fun ω => (pr_mono fun _ _ _ x => x.2).trans (hop_top h4)))).trans ?_
  rw [avg_add, avg_const, h6]
  linarith [zk s]
/-- **Extraction beside simulated proofs.** τ = F(s), s uniform; Gm s μ is the game with the prover's draws μ. Premise zk:
in the programmed game the prover may be replaced, at cost δ, by a sampler Sm τ ν that is not given s.
The bracket is prg for that machine; the last term is the light ledger row. -/
theorem beside_sim {J Sec Tau Mu Nu X : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Fintype Mu] [Fintype Nu]
    [Fintype Sl] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J} {light : Prop}
    {p εf η δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A q s0 : ℕ} {D0 : L T} (F : Sec → Tau) (Sy : Tau → Sys T)
    (brn : Tau → T.Id → T.W → Prop) (Gm : Sec → Mu → SG T Sl N) (Sm : Tau → Nu → PG T N) {ix : T.C → X} {τ : ℕ → X}
    (H : ∀ x, (Sy x).Sound ∧ (Sy x).RareRows fam p ε t εf a ∧ (Sy x).Keys D0 ∧ Free (Sy x).Ev D0 ∧
      (∀ y ∈ D0, (Sy x).parse y.1 = none) ∧ (Sy x).size D0 = s0) (l : light → ∀ x c, ¬ (Sy x).isApp c) (η0 : 0 ≤ η)
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A)
    (w : ∀ s μ, (Sy (F s)).Salted η (Gm s μ) (D0.map (·.1)) q ∧ (Gm s μ).Tagged ix τ 0)
    (pre : ∀ x i W, brn x i W → ∃ s, F s = x)
    (zk : ∀ s, (avg fun μ => avg fun ω => (Sy (F s)).bBranch (brn (F s)) D0 ((Gm s μ).prog ω 0 [])) ≤
      (avg fun ν => (Sy (F s)).bBranch (brn (F s)) D0 (Sm (F s) ν)) + δ) :
    let g := fun x => avg fun ν => (Sy x).bBranch (brn x) D0 (Sm x ν)
    (avg fun s => avg fun μ => avg fun ω => pr ((Sy (F s)).play ω (Gm s μ) (st0 D0)) D0 fun E =>
      ¬ (Sy (F s)).Won ω (Gm s μ) D0 (brn (F s)) E) ≤ kapL light p ε t εf a (s0 + q) + A * (D0.length + q) * η + δ +
      ((avg fun s => g (F s)) - avg g) + Fintype.card Sec / Fintype.card Tau :=
  (avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => pr_mono fun _ _ _ n x => n x.1).trans
    (beside_sim' F Sy brn Gm Sm H l η0 hA w pre zk)
/-- Untimed, the premise zk is always met for injective F, by a sampler that inverts F. So prg has
content only for a named efficient sampler; the model has no clock. -/
theorem zk_inv {Sec Tau Mu : Type} [Fintype Mu] [Fintype Sl] [Nonempty Sec] {F : Sec → Tau} (i : F.Injective)
    (φ : Tau → PG T N → ℝ) (Gm : Sec → Mu → SG T Sl N) (s) : (avg fun μ => avg fun ω => φ (F s) ((Gm s μ).prog ω 0 [])) =
      avg fun ν : Mu × (Fin N → Sl) => φ (F s) ((Gm (Function.invFun F (F s)) ν.1).prog ν.2 0 []) := by
  simp only [Function.leftInverse_invFun i s, avg, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div,
    Nat.cast_mul, div_div, mul_comm]
/-- all cells that P calls or fills have the property x -/
def _root_.LazyTwins.PG.Only (x : T.C → Prop) : PG T N → Prop
  | .stop => True
  | .call c k => x c ∧ ∀ v, (k v).Only x
  | .ask _ k => k.Only x
  | .blank k => ∀ v, (k v).Only x
  | .fill _ c k => (∀ y ∈ c, x y) ∧ k.Only x
theorem val_only {P : PG T N} {b x} (h : ∀ r D, (∀ y ∈ D, x y.1) → ¬ U r D) (o : P.Only x)
    (z : ∀ e ∈ Z, ∀ c, e.1 = .inl c → x c) : S.val U P b r Z = 0 := by
  have n : ∀ {r} {Z : Log (T.C ⊕ ℕ) T.V}, (∀ e ∈ Z, ∀ c, e.1 = .inl c → x c) → ¬ U r (filled Z) := fun z =>
    h _ _ fun y m => by
      obtain ⟨e, m', u⟩ := List.mem_filterMap.1 m
      obtain ⟨c, u', rfl⟩ := Option.map_eq_some_iff.1 u
      exact z e m' c (Sum.getLeft?_eq_some_iff.1 u')
  induction P generalizing b r Z with
  | stop => exact if_neg (n z)
  | call c k ih =>
    simp only [val]; split
    · exact ih _ (o.2 _) z
    · rw [if_neg (n z), ← avg_const (Ω := T.V) 0]
      exact congrArg _ (funext fun v => ih v (o.2 v) (List.forall_mem_cons.2 ⟨fun _ e => by cases e; exact o.1, z⟩))
  | ask y k ih => exact ih o z
  | blank k ih =>
    rw [val, if_neg (n z), ← avg_const (Ω := T.V) 0]
    exact congrArg _ (funext fun v => ih v (o v) (List.forall_mem_cons.2 ⟨nofun, z⟩))
  | fill i c k ih =>
    rw [val, if_neg (n z)]; split_ifs; swap; · rfl
    refine ih o.2 (List.forall_mem_map.2 fun e m y u => ?_)
    split_ifs at u; swap; · exact z e m y u
    cases c with
    | none => exact z e m y u
    | some c => cases u; exact o.1 _ rfl
end LazyTwins.Sys
