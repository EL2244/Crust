import Model.PF2.BlkPsiA
import Model.LF.LinkB
import Model.Skel.FSMain
/-! Late shifts, selection and trials of a phase. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog E2E.LF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unif pickPts Lighter.Layer.points kitDraw Lighter.Row.trial

theorem iid_split {γ : Type} (d : Dist γ) (m n : Nat) (G : List γ → Rat) :
    (iid d (m + n)).E G = (iid d m).E fun a => (iid d n).E fun b => G (a ++ b) := by
  induction m generalizing G with
  | zero => simp [iid]
  | succ m ih => rw [Nat.succ_add]; simp only [iid, E_bind, E_map, ih]; rfl
theorem out2 {α β γ : Type} (a : Dist α) (b : α → Dist β) (c : Dist γ) (F : α → β → γ → Rat) :
    (a.E fun u => (b u).E fun o => c.E (F u o)) = c.E fun x => a.E fun u => (b u).E fun o => F u o x :=
  (E_congr _ fun _ => E_comm _ _ _).trans (E_comm _ _ _)
theorem swap5 {α β γ δ ε : Type} (a : Dist α) (b : α → Dist β) (c : Dist γ) (d : Dist δ) (e : Dist ε) (F : α → β → γ → δ → ε → Rat) :
    (d.E fun y => e.E fun z => c.E fun x => a.E fun u => (b u).E fun o => F u o x y z) =
      a.E fun u => (b u).E fun o => c.E fun x => d.E fun y => e.E fun z => F u o x y z := by
  refine Eq.trans ?_ (out2 a b c _).symm
  refine ((E_congr _ fun _ => E_comm _ _ _).trans (E_comm _ _ _)).trans (E_congr _ fun x => ?_)
  exact ((out2 a b d _).trans (E_congr _ fun y => out2 a b e _)).symm
theorem hash_ask (l : List Bytes) : Lighter.Layer.hashAll l = askAll l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Lighter.Layer.hashAll, ih]; rfl
theorem choose_eq (E : Env) (A : Mat) (μ : Y) (L : List (Lighter.Vq × (Nat → Fq))) (hL : ∀ x ∈ L, ∀ i, i < 8 → x.1 i = vq x.2 i) (τ : Tb)
    (G : List (Y × Option Lighter.Two) × Tb → Rat) :
    ((KL.choose E.sib (cutA A) μ (L.map (·.1))).run (lazy (univ Y)) τ).E G =
      (iid (unifT Y) L.length).E fun ds => ((picks E A μ ((L.map (·.2)).zip ds)).run (lazy (univ Y)) τ).E fun o => G (ds.zip o.1, o.2) := by
  induction L generalizing τ G with
  | nil => simp only [List.map_nil, Lighter.Layer.choose, run, E_pure, List.length_nil, iid, List.zip_nil_left, picks]
  | cons x L ih =>
    have u : unif (univ Y) = unifT Y := by unfold unifT; rfl
    simp only [List.map_cons, Lighter.Layer.choose, run, E_bind, List.length_cons, iid, E_map, List.zip_cons_cons, picks, E_run_bind, E_run_map, u,
      points_shift A μ x.1 x.2 (hL x List.mem_cons_self), select_eq, hash_ask]
    refine E_congr _ fun d => ?_
    rw [E_comm]
    exact E_congr _ fun r => ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) r.2 fun l => G ((d, _) :: l.1, l.2)
/-- All outputs have the property P. -/
def Ends {α : Type} (P : α → Prop) : Prog Bytes Y α → Prop
  | .ret a => P a
  | .ask _ c => ∀ y, Ends P (c y)
  | .coin _ c => ∀ b, Ends P (c b)
theorem ends_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {T : Prog Bytes Y α} {c : α → Prog Bytes Y β} (h : Ends P T)
    (hc : ∀ a, P a → Ends Q (c a)) : Ends Q (T.bind c) := by
  induction T with
  | ret a => exact hc a h
  | ask x q ih => exact fun y => ih y (h y)
  | coin d q ih => exact fun b => ih b (h b)
theorem ends_true {α : Type} (T : Prog Bytes Y α) : Ends (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask x q ih => exact ih
  | coin d q ih => exact ih
theorem ends_supp {α : Type} {P : α → Prop} {T : Prog Bytes Y α} (h : Ends P T) (τ : Tb) {r} (s : (T.run (lazy (univ Y)) τ).Supp r) : P r.1 := by
  induction T generalizing τ with
  | ret a => rw [supp_pure s]; exact h
  | ask x q ih => obtain ⟨u, _, s⟩ := supp_bind s; exact ih _ (h _) _ s
  | coin d q ih => obtain ⟨u, _, s⟩ := supp_bind s; exact ih _ (h _) _ s
theorem picks_len (E : Env) (A : Mat) (μ : Y) (l : List ((Nat → Fq) × Y)) : Ends (·.length = l.length) (picks E A μ l) := by
  induction l with
  | nil => exact rfl
  | cons x l ih => exact ends_bind (ends_true _) fun _ _ => ends_bind ih fun o ho => congrArg (· + 1) ho
theorem asks_all (l : List Bytes) (h : ∀ x ∈ l, x.length ≠ 52) : Asks (fun x => x.length ≠ 52) (askAll l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h x List.mem_cons_self, fun _ => asks_bind (T := askAll l) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ => trivial⟩
theorem asks_picks (E : Env) (A : Mat) (μ : Y) (l : List ((Nat → Fq) × Y)) : Asks (fun x => x.length ≠ 52) (picks E A μ l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact asks_bind (asks_all _ (pickPts_len A μ _)) fun _ => asks_bind ih fun _ => trivial
theorem lazy_has {τ : Tb} {x : Bytes} {r : Y × Tb} (h : (lazy (univ Y) τ x).Supp r) : look r.2 x = some r.1 := by
  cases e : look τ x with
  | some v => simp only [lazy, e] at h; rw [supp_pure h]; exact e
  | none =>
    simp only [lazy, e] at h
    obtain ⟨v, _, rfl⟩ := supp_map h
    simp [look]
theorem mu_supp (k : Key) (M : Bytes) (τ : Tb) {r} (h : ((muProg k M).run (lazy (univ Y)) τ).Supp r) :
    ∃ tr, look r.2 k.pk = some tr ∧ look r.2 (bytesOf tr ++ M) = some r.1 := by
  obtain ⟨u, a, h'⟩ := supp_bind h
  refine ⟨u.1, run_ext (askH (bytesOf u.1 ++ M)) u.2 h' _ _ (lazy_has a), ?_⟩
  obtain ⟨v, b, h'⟩ := supp_bind h'
  rw [supp_pure h']; exact lazy_has b
theorem each_trial {α : Type} (T T' : α → Int) (F : α → Dist ((Nat × Nat) × Option Bool)) (l : List α)
    (h : ∀ e ∈ l, F e = rowL.trial (T e) (T' e)) (G : List ((Nat × Nat) × Option Bool) → Rat) :
    (Lighter.each F l).E G = (iid kitDraw l.length).E fun er => G ((l.zip er).map fun x =>
      ((sc (T x.1) x.2 0, sc (T' x.1) x.2 1), Lighter.Row.pick (bt (T x.1) x.2 0) (bt (T' x.1) x.2 1))) := by
  induction l generalizing G with
  | nil => simp only [Lighter.each, E_pure, List.length_nil, iid, List.zip_nil_left, List.map_nil]
  | cons e l ih =>
    simp only [Lighter.each, E_bind, E_map, List.length_cons, iid, List.zip_cons_cons, List.map_cons, h e List.mem_cons_self]
    rw [← trial_law]
    exact E_congr _ fun t => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
theorem mapM_of {α β γ : Type} (g : α → β) (ν : β → Option γ) (N : α → γ) (l : List α) (h : ∀ a ∈ l, ν (g a) = some (N a)) :
    (l.map g).mapM ν = some (l.map N) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.mapM_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem mapM_zip {α β : Type} (ds : List α) (o : List (Option β)) (h : ds.length = o.length) : (ds.zip o).mapM (·.2) = o.mapM id := by
  induction ds generalizing o with
  | nil => cases o with | nil => rfl | cons _ _ => cases h
  | cons d ds ih => cases o with
    | nil => cases h
    | cons x o => rw [List.zip_cons_cons, List.mapM_cons, List.mapM_cons, ih o (by simpa using h)]; rfl
theorem mapM_len {β : Type} {o : List (Option β)} {cs} (h : o.mapM id = some cs) : cs.length = o.length := by
  induction o generalizing cs with
  | nil => cases h; rfl
  | cons x o ih =>
    rw [List.mapM_cons] at h
    cases x with
    | none => cases h
    | some x =>
      cases e : o.mapM id with
      | none => rw [e] at h; cases h
      | some c => rw [e] at h; cases h; rw [List.length_cons, ih e]; rfl

end E2E.PF2.Bk
