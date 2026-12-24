import Model.AX.Stmt
import Model.AG.Tail
/-! The upper hops, joined. -/
namespace E2E.AG
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {α : Type}

theorem stopA_bud {c : RCmdA K → Nat} {A : Prog (RCmdA K) (RAnsA K) α} {n : Nat} (h : Budget c A n) : Budget c (stopA A) n := by
  induction A generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => by dsimp only; split; trivial; exact ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem stops_stopA (A : Prog (RCmdA K) (RAnsA K) α) : StopsA A (stopA A) := by
  induction A with
  | ret x => exact .ret x
  | ask q k ih => exact .ask q fun a e => by simp only [e, Bool.false_eq_true, if_false]; exact ih a
  | coin d k ih => exact .coin d ih
theorem onlyH_cut {fin : EndA K α} (h : OnlyHA fin) : OnlyHA (orCutA fin) := fun E o U s => by
  cases o with
  | none => trivial
  | some x => exact h E x U s
/-- A guard only loses. -/
theorem guard_le {Q A σ τ : Type} (ok : τ → Q → Prop) (nx : τ → Q → A → τ) (st : Step σ Q A) (T : Prog Q A α) (g : α → Rat) (h0 : ∀ x, 0 ≤ g x) :
    ∀ t s, ((T.via (fun t q => if ok t q then .ask q fun a => .ret (a, nx t q a) else Prog.fail) t).run st s).E (fun r => g r.1.1) ≤
      (T.run st s).E fun r => g r.1 := by
  induction T with
  | ret x => intro t s; simp only [via, run, E_pure]; exact Rat.le_refl
  | coin d k ih => intro t s; simp only [via, run, E_bind]; exact E_mono _ fun b => ih b t s
  | ask q k ih =>
    intro t s
    by_cases c : ok t q
    · simp only [via, if_pos c, Prog.bind, run, E_bind]; exact E_mono _ fun r => ih _ _ _
    · simp only [via, if_neg c, E_run_bind, E_run_fail]; exact E_nonneg _ fun _ => h0 _
theorem fairX_le (cd : Codec) (S : Sys (BQX K) (BAX K)) (T : XP K Bool) : ((fairX cd T).out S).Pr id ≤ (T.out S).Pr id := by
  simp only [fairX, Dist.Pr, out, E_map, E_bind, E_run_map, id]
  exact E_mono _ fun s => guard_le (FairX cd) (fun t q a => (q, a) :: t) S.step T ind ind_nonneg [] s
theorem run_wrap {Q A Q' A' σ τ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (T : Prog Q A α) (g : α → Rat) :
    ∀ t s, ((T.via impl t).run st s).E (fun r => g r.1.1) = (T.run (Prog.wrap impl st) (t, s)).E fun r => g r.1 := by
  induction T with
  | ret x => intro t s; simp only [via, run, E_pure]
  | coin d k ih => intro t s; simp only [via, run, E_bind]; exact E_congr _ fun b => ih b t s
  | ask q k ih => intro t s; simp only [via, run, E_run_bind, E_bind, Prog.wrap, E_map]; exact E_congr _ fun r => ih _ _ _
theorem onL_eq (S : Sys (BQX K) (BAX K)) (T : AP K Bool) : ((onL T).out S).Pr id = (T.out (over boxL {} S)).Pr id := by
  simp only [onL, Dist.Pr, out, E_map, E_bind, E_run_map, id]
  exact Eq.trans (E_congr _ fun s => run_wrap boxL S.step T ind {} s)
    (E_map (fun s => (({} : LSt K), s)) S.init fun x => (T.run (Prog.wrap boxL S.step) x).E fun r => ind r.1).symm
/-- The chance that the game with openings is won. -/
noncomputable def wonN (cd : Codec) (nk cm : Nat) (T : AP K Bool) (s : NSt K) (t : Table (Slot K) Big) (o : OSt K) : Rat :=
  (((runN cd true T s).via slotsBy t).run (kemO K nk cm).step o).E fun r => ind r.2.won
theorem via_bind {Q A Q' A' τ β : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) {σ : Type} (st : Step σ Q' A')
    (g : (β × τ) × σ → Rat) : ∀ t s, (((T.bind f).via impl t).run st s).E g =
      ((T.via impl t).run st s).E fun r => (((f r.1.1).via impl r.1.2).run st r.2).E g := by
  induction T with
  | ret x => intro t s; simp only [Prog.bind, via, run, E_pure]
  | coin d k ih => intro t s; simp only [Prog.bind, via, run, E_bind]; exact E_congr _ fun b => ih b t s
  | ask q k ih => intro t s; simp only [Prog.bind, via, E_run_bind]; exact E_congr _ fun r => ih _ _ _
theorem end_le (cd : Codec) (nk cm : Nat) {T : AP K Bool} (h : Budget (BQA.cost BQ.isCall 1) T 0) :
    ∀ s t o, wonN cd nk cm T s t o ≤ ind o.won := by
  unfold wonN
  induction T with
  | ret x => intro s t o; simp only [runN, via, run, E_pure]; exact Rat.le_refl
  | coin d k ih => intro s t o; simp only [runN, via, run, E_bind]; exact E_le_const _ (ind_nonneg _) fun b hb => ih b (h b hb) s t o
  | ask q k ih =>
    intro s t o
    have h1 := h.1
    obtain ⟨x, rfl⟩ : ∃ x, q = .q (.hash x) := by
      rcases q with q | _ | _
      · cases q <;> first | exact ⟨_, rfl⟩ | (simp only [BQA.cost, BQ.isCall] at h1; omega)
      all_goals (simp only [BQA.cost] at h1; omega)
    simp only [runN, boxN, Prog.bind, via, run, E_bind]
    exact E_le_const _ (ind_nonneg _) fun r _ => ih _ (h.2 _) _ t o
theorem wonN_coin (cd : Codec) (nk cm : Nat) {β : Type} (d : Dist β) (k : β → AP K Bool) (s t o) :
    wonN cd nk cm (.coin d k) s t o = d.E fun b => wonN cd nk cm (k b) s t o := by
  simp only [wonN, runN, via, run, E_bind]
attribute [local irreducible] boxN in
theorem wonN_ask (cd : Codec) (nk cm : Nat) (q : BQA K) {k k' : BAA K → AP K Bool} (h : ∀ a s t o, wonN cd nk cm (k a) s t o ≤ wonN cd nk cm (k' a) s t o)
    (s t o) : wonN cd nk cm (.ask q k) s t o ≤ wonN cd nk cm (.ask q k') s t o := by
  unfold wonN
  rw [runN, runN]
  refine Rat.le_trans (le_of_eq' (via_bind slotsBy _ _ (kemO K nk cm).step _ t o))
    (Rat.le_trans (E_mono _ fun r => ?_) (le_of_eq' (via_bind slotsBy _ _ (kemO K nk cm).step _ t o).symm))
  split
  · exact Rat.le_refl
  · exact h _ _ _ _
theorem drop_end (cd : Codec) (nk cm : Nat) (X : AP K α) {f : α → AP K Bool} (h : ∀ x, Budget (BQA.cost BQ.isCall 1) (f x) 0) :
    ∀ s t o, wonN cd nk cm (X.bind f) s t o ≤ wonN cd nk cm (X.bind fun _ => .ret false) s t o := by
  induction X with
  | ret x =>
    intro s t o
    refine Rat.le_trans (end_le cd nk cm (h x) s t o) (le_of_eq' ?_)
    simp only [wonN, Prog.bind, runN, via, run, E_pure]
  | coin d k ih => intro s t o; rw [Prog.bind, Prog.bind, wonN_coin, wonN_coin]; exact E_mono _ fun b => ih b s t o
  | ask q k ih => intro s t o; rw [Prog.bind, Prog.bind]; exact wonN_ask cd nk cm q ih s t o
theorem up_bud {T : BP K α} {n : Nat} (h : Budget BQ.isCall T n) : Budget (BQA.cost BQ.isCall 1) (up T) n := by
  induction T generalizing n with
  | ret x => rw [up]; trivial
  | coin d k ih => rw [up]; exact fun b hb => ih b (h b hb)
  | ask q k ih => rw [up]; exact ⟨h.1, fun a => by cases a <;> first | exact budget_fail _ _ | exact ih _ (h.2 _)⟩
theorem advOpen_eq (cd : Codec) (nk cm : Nat) (T : AP K Bool) : advOpen K nk cm (kemProgA cd T) = wonN cd nk cm T {} [] {} := by
  unfold advOpen kemProgA wonN Dist.Pr
  exact E_run_map ..
attribute [local irreducible] wonN rctrlA in
theorem advOpen_le (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (pr) (A : RAdvA K α) {fin : EndA K (Option α)} (hf : OnlyHA fin) :
    (envLaw.E fun E => advOpen K nk cm (kemProgA cd (rprogA U cap np named pr (fun E => stopA (A E)) fin E))) ≤
      advOpen K nk cm (kemA cd U cap np named A) := by
  unfold kemA rprogA
  rw [advOpen_eq, wonN_coin]
  refine E_mono _ fun E => ?_
  rw [advOpen_eq]
  exact drop_end cd nk cm _ (fun r => by split; exact up_bud (hf ..); trivial) {} [] {}
theorem map_false (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (A : RAdvA K α) (E : Env) :
    (((A E).via (rctrlA cap E np named) { U := U }).map fun _ => false) = rprogA U cap np named (fun _ _ => False) A (fun _ _ _ _ => .ret false) E := by
  simp only [rprogA, if_false]; rfl
theorem δAlias_nonneg {γ : Rat} (h : 0 ≤ γ) (a b c : Nat) : 0 ≤ δAlias γ a b c :=
  have n : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have p : ∀ k : Nat, (0 : Rat) ≤ 2 ^ k := fun _ => Rat.pow_nonneg (by decide)
  Rat.add_nonneg (Rat.add_nonneg (div_nonneg' (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (n _)) (p _))
    (div_nonneg' (Rat.mul_nonneg (by decide) (n _)) (p _))) (Rat.mul_nonneg (Rat.mul_nonneg (n _) (Rat.add_nonneg (n _) (n _))) h)
theorem arU {a b c d e f k x y u v : Rat} (h1 : a ≤ b) (h2 : b ≤ c + k + x) (h3 : c + v ≤ d + y) (h4 : d ≤ e) (h5 : e ≤ f + u) (l : u ≤ v) :
    a ≤ f + k + (x + y) := by grind
theorem arV {a b k k' x : Rat} (h1 : a ≤ b + k + x) (h3 : k ≤ k') : a ≤ b + (k' + x) := by grind
structure HopsU (K : Kem1) : Prop where
  fair : StmtFairA K
  count : StmtCountA K
  cuts : StmtCutsA K
  names : StmtAlias K
  bud : StmtBud K
  box : StmtBoxX K
  early : StmtEarlyX K
  nocut : StmtNoCutA K
section
variable (H : HopsU K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) {qH qR qM qA : Nat} {A : RAdvA K α} (hA : WithinA A qH qR qM qA)
include H hA
attribute [local irreducible] rprogA boxRA boxX kemProgA
/-- To the game that stops at a cut, for any premises and ends. -/
theorem to_cutA {δ γ : Rat} (G : K.toKem.Good δ γ) {pr pr' : Setup → RWorld K → Prop} {fin : EndA K α} {fin' : EndA K (Option α)}
    (hf : OnlyHA fin) (hf' : OnlyHA fin')
    (hc : ∀ E, CutsA (rprogA U cap c.np named pr A fin E) (rprogA U cap c.np named pr' (fun E => stopA (A E)) fin' E)) :
    rplayA U cap c.np named pr A fin (boxRA K cd c.nk c.cm) ≤ rplayA U cap c.np named pr' (fun E => stopA (A E)) fin' (boxLE K cd c.nk c.cm) +
      (advOpen K c.nk c.cm (kemA cd U cap c.np named A) + roLossA c γ qR qM) := by
  have n := fun E => H.count U cap c.np named pr' _ (fun E => stopA (A E)) fin' E qR qM hf' (stopA_bud (hA E).2.1) (stopA_bud (hA E).2.2.1)
  have b := fun E m => H.bud cd (rprogA U cap c.np named pr' (fun E => stopA (A E)) fin' E) m
  have one := fun E => arU (H.fair cd U cap c.np c.nk c.cm named pr _ A fin E hf)
    (H.names cd δ γ G c.nk c.cm _ _ _ _ (hc E) (n E).2.1 (n E).2.2.1)
    (H.box cd δ γ G c.nk c.cm _ _ _ _ ((b E _).2.1 (n E).1) ((b E _).1 (n E).2.1).2.1 ((b E _).1 (n E).2.1).1) (fairX_le ..)
    (H.early cd c.nk c.cm _ _ ((b E _).2.1 (n E).1)) Rat.le_refl
  have z := Rat.add_nonneg (δAlias_nonneg (SK.γ_nonneg G) (c.nk * c.cm) (510 * qM) (qR + 2 ^ 15 * qM))
    (δBox_nonneg (SK.γ_nonneg G) (256 * qM) (2 * (qR + 2 ^ 15 * qM)) (2 * (qR + 2 ^ 15 * qM)))
  have all := plus_const envLaw z one
  simp only [E_add, onL_eq] at all
  exact arV all (advOpen_le cd U cap c.np c.nk c.cm named pr' A hf')
theorem kemA_bud : (kemA cd U cap c.np named A).Budget OQ.isUse (255 * qM) ∧ (kemA cd U cap c.np named A).Budget OQ.isTest (qR + 2 ^ 15 * qM) := by
  have z0 := fun E => H.count U cap c.np named (fun _ _ => False) _ (fun E => stopA (A E)) (fun _ _ _ _ => .ret false) E qR qM
    (fun _ _ _ _ => trivial) (stopA_bud (hA E).2.1) (stopA_bud (hA E).2.2.1)
  simp only [← map_false] at z0
  have b0 := H.bud cd (.coin envLaw fun E => ((stopA (A E)).via (rctrlA cap E c.np named) { U := U }).map fun _ => false)
  exact ⟨(b0 _).2.2 fun E _ => (z0 E).2.2.2, ((b0 _).1 fun E _ => (z0 E).2.1).2.2⟩
end
theorem storeA (H : HopsU K) : StmtStoreA K := fun cd U cap c named _ _ _ _ _ A hA =>
  ⟨fun _ _ fin G hp hf => add_left_le (to_cutA H cd U cap c named hA G hf (onlyH_cut hf) fun E => H.cuts U cap c.np named _ A fin E hf)
    (H.nocut cd U cap c.np c.nk c.cm named _ A _ fin hp fun E => stops_stopA (A E)), kemA_bud H cd U cap c named hA⟩

end E2E.AG
