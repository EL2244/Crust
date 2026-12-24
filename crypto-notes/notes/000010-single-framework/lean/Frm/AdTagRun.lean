import Frm.AdTagTop
import Frm.AdPadRun
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Ad.Sum (Par ofMod)

theorem lazy_facts {I T : Type} [DecidableEq I] {u : List T} (hu : u ≠ []) (τ : Table I T) (x : I) :
    (lazy u τ x).mass = 1 ∧ ∀ r, (lazy u τ x).Supp r → look r.2 x = some r.1 := by
  unfold lazy; split
  · next e => exact ⟨mass_pure _, fun r h => by cases supp_pure h; exact e⟩
  · exact ⟨(Unif.map_mass _ _).trans (mass_unif hu), fun r h => by obtain ⟨_, _, rfl⟩ := supp_map h; exact if_pos rfl⟩
section
variable {Pt L N X O H B A C T : Type} [IntModule N] [IntModule X] [IntModule O]
/-- The network reads the tags of the listed senders and hands them to j. -/
def relay (l : L) (j : Pt) : List Pt → NP Pt L X O H B (GA Pt L T ⊕ A) ((Option T ⊕ Bool) ⊕ C) Unit
  | [] => .ret ()
  | k :: V => .ask (.inr (.inl (.inr (.inl (.read (k, j, l)))))) fun a => match a with
    | .inr (.inl (.inr (.inl (.inl (some v))))) => .ask (.inr (.inl (.inr (.inl (.hand (k, j, l) v))))) fun _ => relay l j V
    | _ => Prog.fail
variable {P : Par Pt L N X O} {fit : List Pt → Prop} {D : Dist N} {ps} {Z : Host Pt L X H B A C} {u : List T} {e : Nat} {pass} {no : C}
theorem E_relay (hu : u ≠ []) {c ω p l j} {s : Z.σ} (V : List Pt) (h : ∀ k ∈ V, Shown c (Z.log s) (k, j, l)) : ∀ (t : TT Pt L T) {F},
    t.1.2 + V.length ≤ e → (∀ t' : TT Pt L T, t.1.1 ⊆ t'.1.1 → (∀ k ∈ V, (k, j, l) ∈ t'.1.1) → F ((), (c, ((ω, p), (t', s)))) = 1) →
    ((relay l j V).run (stR P fit D ps (tags u e pass no False Z)) (c, ((ω, p), (t, s)))).E F = 1 := by
  induction V with
  | nil => intro t F _ k; exact (E_ret _ _ _ _).trans (k t (fun _ a => a) fun _ a => nomatch a)
  | cons k V ih =>
    intro ⟨t, τ⟩ F n hF
    have a := h k List.mem_cons_self
    have lt : t.2 < e := by simp only [List.length_cons] at n; omega
    rw [relay, E_ask, stR_src]
    simp only [E_map, E_wrap, tagP, a, if_true, E_ask, E_ret]
    refine (E_congr_supp (g := fun _ => 1) fun r hr => ?_).trans (lazy_facts hu τ _).1
    rw [stR_src]
    simp only [E_map, E_wrap, tagP, lt, if_true, false_and, if_false, E_ask, E_ret, E_lazy_some ((lazy_facts hu τ _).2 r hr)]
    refine ih (fun k b => h k (List.mem_cons_of_mem _ b)) _ (by simp only [List.length_cons] at n; dsimp only; omega) fun t' x y =>
      hF t' (fun _ b => x (List.mem_cons_of_mem _ b)) fun k' b => (List.mem_cons.1 b).elim (fun e => e ▸ x List.mem_cons_self) (y k')
end

variable {K Pt Pb L X O A C T : Type} [Field K] [Mod K X] [Mod K O] [Arith.FinT K] [Arith.FinT Pt] [Arith.FinT X] [Arith.FinT O]
  [Arith.FinT T] {m g : Nat} {B : BoxPar Pt X O} {pt : Pt → K} {S : Src Pt Pb X A C} {val : S.σ → Nat → X} (h : Degree K pt B m g)
/-- The network hands j the tags of the members, adds the messages on l and delivers the sums. The result is what j then gets. -/
noncomputable def deliverT (c : List Pt) (l : Rq L B) (j : Pt) : NP Pt (Rq L B) (Vals m Pt X) (Option Pt → O) (BH Pt L X O) (BB Pb O)
    (GA Pt (Rq L B) T ⊕ MA Pt L X O A) ((Option T ⊕ Bool) ⊕ MC m K Pt L X O C) (Option O) :=
  letI := ofMod K X; letI := ofMod K O
  (relay l j l.1.W).bind fun _ => (collect (shamir L (Option Pt) h) c l j).bind fun y =>
    .ask (.inr (.inl (.inr (.inr (.dlv j l.1 (y none) (y (some j))))))) fun _ =>
      .ask (.inl (.inl (.get j l.1))) fun v => match v with | .inl (.inl (.val o)) => .ret o | _ => Prog.fail
/-- **Verified sums with dealt tags complete.** In any state, whoever is corrupted, below both caps and once all uncorrupted members
have asked, an uncorrupted member accepts the tags and the sums and gets the true value. -/
theorem tagged_value [Nonempty T] (hS : Fixed S val) (f d e : Nat) {c : List Pt} {l : Rq L B} {j : Pt} (co α) (t : TT Pt (Rq L B) T)
    {s : MS L O S m} (can : Can B d s.n c (Mac.Vs.names s.b) j l.1) (hj : j ∈ l.1.W) (he : t.1.2 + l.1.W.length ≤ e) :
    ((deliverT h c l j).run (tagged L T h hS f d e).sys.step (c, (co, (t, (α, s))))).Pr (fun r => decide (r.1 = some (l.1.fn (val s.s)))) = 1 := by
  letI := ofMod K X; letI := ofMod K O
  obtain ⟨ω, p⟩ := co
  let U := untagged (L := L) B m d hS (keys K Pt) (Unif.unifT _)
  let Z := tags (Arith.univ T) e (Tagged B) (.bit false) False U
  let st := stR (shamir L (Option Pt) h) (·.length ≤ f) (Unif.unifT _) (Arith.univ _) Z
  have k := sums_pass (val := val) (P := shamir L (Option Pt) h) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩) α s ω (fun _ _ => 0) l j
  dsimp only at k
  erw [Sum.complete (shamir L (Option Pt) h) (ω, fun _ _ _ => 0) (vals S val m s) l] at k
  have asked : ∀ i ∈ l.1.W, i ∉ c → (i, l) ∈ adm B (Mac.Vs.names s.b) := fun i a b => mem_adm.2 (can.2.2.1.1 i a b)
  refine (E_run_bind st _ _ _ _).trans (E_relay (Z := U) (s := (α, s)) (List.ne_nil_of_mem (Arith.mem_univ (choice ‹_›))) _
    (fun i a => if b : i ∈ c then .inl b else .inr (.inr (asked i a b))) t he fun t' _ got => ?_)
  refine (E_run_bind st _ _ _ _).trans (E_collect (Z := Z) (s := (t', (α, s))) (List.ne_nil_of_mem (Arith.mem_univ fun _ _ => 0))
    (mem_adm.2 can.2.1) asked p fun p => ?_)
  generalize hy : (shamir L (Option Pt) h).φ l (Z.val (t', (α, s))) = y
  have hy' : (shamir L (Option Pt) h).φ l (vals S val m s) = y := hy
  rw [hy'] at k
  refine (E_ask st _ _ _ _).trans ?_
  dsimp only [st]
  rw [stR_src, E_map, E_map, E_map]
  have tg : Tagged (A := A) B t'.1.1 (.dlv j l.1 (y none) (y (some j))) := ⟨l.2, hj, fun i a _ => got i a⟩
  show (if Tagged (A := A) B t'.1.1 (.dlv j l.1 (y none) (y (some j))) then ((advU (val := val) B m d α c s (.dlv j l.1 (y none) (y (some j)))).map
    fun r => (r.1, (α, r.2))).map fun r => (Sum.inr r.1, (t', r.2)) else _).E _ = _
  simp only [advU]
  rw [if_pos tg, E_map, E_map, if_pos ⟨can.1, can.2.1, can.2.2.2⟩, if_pos k.2, E_pure]
  refine (E_ask st _ _ _ _).trans ?_
  dsimp only [st]
  rw [stR_hon, E_map, E_map, E_map]
  show (((hon B S m c _ (.get j l.1)).map fun r => (r.1, (α, r.2))).map fun r => (r.1, (t', r.2))).E _ = _
  simp only [hon, E_map, E_pure, List.find?_cons, and_self, decide_true, Option.map_some, k.1]
  exact (E_ret st _ _ _).trans (by simp [ind])
end Frm.Ad.Pad
