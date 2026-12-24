import Model.PM.LateA
/-! The values of rejecting records are drawn at their use. -/
namespace E2E.PM
namespace La
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant takeAll Rec)
open Lighter.Layer (stock)
attribute [local irreducible] unifT ysLaw prodF unifP playM Lighter.Layer.records

def backs : Ph → Lighter.Pool Got | .fixed _ _ b => b | .tested _ b => b | .done => []
def putH (val : Val) : Ph → Ph
  | .fixed v o b => .fixed v o (b.map (putE val)) | .tested o b => .tested o (b.map (putE val)) | .done => .done
def putS (val : Val) (s : SM) : SM := (⟨s.1.low, s.1.blocks, s.1.pool.map (putE val), s.1.phases.map (putH val)⟩, s.2)
/-- The cell of j is unread, and j lies in the pool (u = 0) or waits in phase u − 1. -/
def Own (val : Val) (ow : Nat × Nat → Nat) (n : Nat) (κ : Cells) (u : Nat) (j : Nat × Nat) : Prop :=
  ow j = u ∧ j.1 < n ∧ κ j.1 j.2 = some (val j)
def Held (val : Val) (ow : Nat × Nat → Nat) (s : PS Got Ph) (κ : Cells) : Prop :=
  (∀ e ∈ s.pool, Own val ow s.blocks κ 0 e.1) ∧ ∀ (p : Nat) φ, s.phases[p]? = some φ → ∀ e ∈ backs φ, Own val ow s.blocks κ (p + 1) e.1
def Rel (s : SM × Unit) (s' : SM × Cells) : Prop := ∃ val ow, s.1 = putS val s'.1 ∧ Held val ow s'.1.1 s'.2
theorem putE_congr {val val' : Val} {p : Lighter.Pool Got} (h : ∀ e ∈ p, val e.1 = val' e.1) : p.map (putE val) = p.map (putE val') :=
  List.map_congr_left fun e m => by unfold putE; rw [h e m]
theorem putH_congr {val val' : Val} : ∀ {φ : Ph}, (∀ e ∈ backs φ, val e.1 = val' e.1) → putH val φ = putH val' φ
  | .fixed .., h => congrArg _ (putE_congr h)
  | .tested .., h => congrArg _ (putE_congr h)
  | .done, _ => rfl
theorem zip_tab {α β : Type} (n : Nat) (g : Nat → α) (F : α × Nat → β) : (tab n g).zipIdx.map F = tab n fun a => F (g a, a) :=
  List.ext_getElem (by simp [tab]) fun i h1 h2 => by simp [tab]
theorem set_cases {l : List Ph} {p q : Nat} {a φ : Ph} (h : (l.set p a)[q]? = some φ) : (q = p ∧ φ = a) ∨ (q ≠ p ∧ l[q]? = some φ) := by
  rw [List.getElem?_set] at h
  split at h
  · split at h
    · cases h; exact .inl ⟨by omega, rfl⟩
    · cases h
  · exact .inr ⟨by omega, h⟩
theorem stock_rel {val ow} {s : SM} {κ : Cells} (h : Held val ow s.1 κ) (g : Nat → Got) (c : Nat → List Y) :
    (stock (putS val s).1 (tab 32 fun a => put (c a) (g a))).1 = (stock s.1 (tab 32 g)).1 ∧
    Rel (((stock (putS val s).1 (tab 32 fun a => put (c a) (g a))).2, s.2), ())
      (((stock s.1 (tab 32 g)).2, s.2), setAt κ s.1.blocks fun j => if j ∈ List.range 32 then some (c j) else none) := by
  let val' : Val := fun j => if j.1 = s.1.blocks then c j.2 else val j
  have v : ∀ {u j}, Own val ow s.1.blocks κ u j → val j = val' j := fun o => (if_neg (Nat.ne_of_lt o.2.1)).symm
  have k : ∀ {u j}, Own val ow s.1.blocks κ u j → Own val' (fun j => if j.1 = s.1.blocks then 0 else ow j) (s.1.blocks + 1)
      (setAt κ s.1.blocks fun j => if j ∈ List.range 32 then some (c j) else none) u j := fun o =>
    ⟨(if_neg (Nat.ne_of_lt o.2.1)).trans o.1, Nat.lt_succ_of_lt o.2.1, by rw [setAt_ne _ _ (Nat.ne_of_lt o.2.1), ← v o]; exact o.2.2⟩
  refine ⟨congrArg AnsS.ws (funext fun a => ?_), val', fun j => if j.1 = s.1.blocks then 0 else ow j, ?_, fun e m => ?_,
    fun p φ e x m => k (h.2 p φ e x m)⟩
  · simp only [tab, List.getElem?_map, Option.map_map]; rfl
  · simp only [stock, putS, zip_tab, List.map_append]
    rw [putE_congr (val' := val') fun e m => v (h.1 e m), List.map_congr_left (f := putH val) (g := putH val') fun φ m => by
      obtain ⟨p, e⟩ := List.mem_iff_getElem?.1 m
      exact putH_congr fun x m => v (h.2 p φ e x m)]
    simp only [tab, List.map_map, Function.comp_def, putE, val', if_true]
  · simp only [stock, zip_tab] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      exact ⟨if_pos rfl, Nat.lt_succ_self _, by simp only [setAt_self, if_pos ha, val', if_true]⟩
    · exact k (h.1 e m)

theorem step (sb M ka) (H : Lighter.Sims) (t : Vq) (s : SM × Unit) (s' : SM × Cells) (q : CallS) (h : Rel s s') (f : AnsS × SM × Unit → Rat)
    (f' : AnsS × SM × Cells → Rat) (hf : ∀ a u u', Rel u u' → f (a, u) ≤ f' (a, u')) (_ : ∀ r, 0 ≤ f' r) :
    (wrap (srv srcK sb M false ka (KL.simLaws sb M H t)) stF s q).E f ≤ (wrap (srv srcC sb M false ka (KL.simLaws sb M H t)) stO s' q).E f' := by
  obtain ⟨s, ⟨⟩⟩ := s
  obtain ⟨s', κ⟩ := s'
  obtain ⟨val, ow, e, hd⟩ := h
  dsimp only at e hd
  subst e
  have sm : ∀ a, f (a, putS val s', ()) ≤ f' (a, s', κ) := fun a => hf _ _ _ ⟨val, ow, rfl, hd⟩
  have e1 : (putS val s').1.low = s'.1.low := rfl
  have e2 : (putS val s').1.pool = s'.1.pool.map (putE val) := rfl
  have e3 : ∀ p : Nat, (putS val s').1.phases[p]? = s'.1.phases[p]?.map (putH val) := fun p => List.getElem?_map
  rw [wrap, wrap, E_map, E_map]
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [srv, e1]
      cases look s'.1.low.tbl x with
      | some v => simp only [run, E_pure]; exact sm _
      | none =>
        simp only [srcK, srcC, E_run_map, run, E_bind, E_pure]
        exact E_mono _ fun y => hf _ _ _ ⟨val, ow, rfl, hd⟩
    | key =>
      simp only [srv, run, E_pure]
      by_cases c : s'.1.low.stage = 0
      · rw [if_pos c, if_pos (show (putS val s').1.low.stage = 0 from c)]; exact hf _ _ _ ⟨val, ow, rfl, hd⟩
      · rw [if_neg c, if_neg (show ¬ (putS val s').1.low.stage = 0 from c)]; exact sm _
    | convert V =>
      simp only [srv]
      by_cases c : s'.1.low.stage = 1
      · rw [if_pos c, if_pos (show (putS val s').1.low.stage = 1 from c)]
        simp only [run, E_bind, E_pure]
        exact E_mono _ fun y => hf _ _ _ ⟨val, ow, rfl, hd⟩
      · rw [if_neg c, if_neg (show ¬ (putS val s').1.low.stage = 1 from c)]; simp only [run, E_pure]; exact sm _
    | sample row f₀ xa void =>
      simp only [srv]
      cases KL.rows[row]? with
      | none => simp only [run, E_pure]; exact sm _
      | some R =>
        dsimp only
        split
        · simp only [Bool.false_eq_true, false_and, if_false, srcK, srcC, Lighter.Layer.simLaws, run, E_bind, E_run_map, E_pure, U.once, E_map]
          rw [recs_put sb M t _ R f₀ xa fun gs => f ((stock (putS val s').1 gs).1, ((stock (putS val s').1 gs).2, (putS val s').2), ())]
          refine E_mono _ fun b => E_mono _ fun c => ?_
          obtain ⟨a1, a2⟩ := stock_rel hd (fun a => rawOf (b a)) c
          rw [a1]; exact hf _ _ _ a2
        · simp only [run, E_pure]; exact sm _
    | _ => simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure]; exact sm _
  | phase μ l =>
    have tk := take_put val l s'.1.pool
    simp only [srv, e1, e2]
    rw [show (l.map fun p => (p.1, p.2.1)) = keys l from rfl]
    cases h' : takeAll (keys l) s'.1.pool with
    | none => rw [h'] at tk; simp only [tk, run, E_pure]; exact sm _
    | some r =>
      rw [h'] at tk
      obtain ⟨⟨gs, a1, a2⟩, a3, a4, a5, a6⟩ := tk
      simp only [a1]
      split
      case isFalse => simp only [run, E_pure]; exact sm _
      rw [E_run_map, E_run_map, a2]
      have o : ∀ k ∈ keys l, Own val ow s'.1.blocks κ 0 k := fun k m => let ⟨g, m⟩ := a5 k m; hd.1 (k, g) m
      refine play_le sb M μ val _ _ _ _ _ _ _ (a3 ▸ a4) (fun k m => (o k (a3 ▸ m)).2.2) fun x κ' a b => ?_
      rw [a3] at a b
      have k : ∀ {u j}, Own val ow s'.1.blocks κ u j → j ∉ keys l →
          Own val (fun j => if j ∈ keys l then s'.1.phases.length + 1 else ow j) s'.1.blocks κ' u j := fun o n =>
        ⟨(if_neg n).trans o.1, o.2.1, (a _ n).trans o.2.2⟩
      refine hf _ _ _ ⟨val, fun j => if j ∈ keys l then s'.1.phases.length + 1 else ow j, ?_, fun e m => k (hd.1 e (a6 e m).1) (a6 e m).2,
        fun p φ e y m => ?_⟩
      · simp only [putS, putB, List.map_append, List.map_cons, List.map_nil]
        by_cases c : x.1.ok = true <;> simp only [c, if_true, Bool.false_eq_true, if_false, putH]
      · dsimp only at e
        by_cases c : p < s'.1.phases.length
        · rw [List.getElem?_append_left c] at e
          have w := hd.2 p φ e y m
          exact k w fun n => by have := (o _ n).1.symm.trans w.1; omega
        · rw [List.getElem?_append_right (by omega)] at e
          have z : p - s'.1.phases.length = 0 := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
          rw [z] at e
          cases e
          have m' : y ∈ x.1.back := by
            split at m
            · exact m
            · cases m
          exact ⟨(if_pos (b y m').1).trans (by omega), (o _ (b y m').1).2.1, (b y m').2⟩
  | test p =>
    simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure, e3]
    rcases c : s'.1.phases[p]? with _ | ⟨v, o, b⟩ | _ | _
    case some.fixed =>
      refine hf _ _ _ ⟨val, ow, by simp only [putS, Option.map_some, putH, List.map_set], hd.1, fun u φ e y m => ?_⟩
      rcases set_cases e with ⟨rfl, rfl⟩ | ⟨_, e⟩
      · exact hd.2 _ _ c y m
      · exact hd.2 _ _ e y m
    all_goals exact sm _
  | release p =>
    simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure, e3]
    rcases c : s'.1.phases[p]? with _ | _ | ⟨o, b⟩ | _
    case some.tested =>
      refine hf _ _ _ ⟨val, fun j => if ow j = p + 1 then 0 else ow j,
        by simp only [putS, Option.map_some, putH, List.map_set, List.map_append], fun y m => ?_, fun u φ e y m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact let w := hd.2 _ _ c y m; ⟨if_pos w.1, w.2⟩
        · exact let w := hd.1 y m; ⟨(if_neg (by have := w.1; omega)).trans w.1, w.2⟩
      · rcases set_cases e with ⟨rfl, rfl⟩ | ⟨n, e⟩
        · cases m
        · exact let w := hd.2 _ _ e y m; ⟨(if_neg (by have := w.1; omega)).trans w.1, w.2⟩
    all_goals exact sm _
end La
open Skel Skel.Prog Skel.Dist La in
theorem stLate : StLate := fun H E ρ sd m t α T g g0 => by
  unfold valC
  refine Rat.le_trans ?_ (PW.onceLe Nat _ _ _ [] (List.range 32) Lighter.ysLaw_mass List.nodup_range
    (T.via (srvT H E ρ sd m srcC false t) sM0) (fun r => g r.1) fun _ => g0 _)
  rw [E_run_via _ stF T sM0 () fun r => g r.1, E_run_via _ stO T sM0 _ fun r => g r.1]
  exact run_sim La.Rel (La.step _ _ _ _ _) T _ _ ⟨fun _ => [], fun _ => 0, rfl, fun _ h => (List.not_mem_nil h).elim,
    fun _ _ h => by simp [sM0, Lighter.PS.init] at h⟩ _ _
    (fun _ _ _ _ => Rat.le_refl) fun _ => g0 _

end E2E.PM
