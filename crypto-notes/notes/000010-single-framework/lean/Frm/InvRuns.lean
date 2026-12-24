import Frm.InvStd
import Frm.InvLive
import Frm.RunLiveStd
import Frm.StdCut
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Live
variable {Pt Ky Pk Sp In X O HX HY A C γ : Type} (D : Cls Ky Pk Sp In X O HX HY)

/-- **The source of a class does not stop** if keys and slots are drawn with probability 1. -/
theorem src_total (hg : D.gen.mass = 1) (hs : ∀ k, D.gen.Supp k → (D.slot k).mass = 1) (n : Nat) : Answers (D.src (Pt := Pt) n) :=
  Live.plain (mass_bind_supp hg fun k u => (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => hs k u) _))
    (fun _ _ => mass_pure _) (fun _ _ => mass_pure _) 0

/-- Read the public key, give the key to V, name the set W of slot g and hand the slot to V. The result is the public key and the
public part of the slot. -/
def setupSrc (V W : List Pt) (g : Nat) : Prog (SA Pt) (SC Pk Sp) (SC Pk Sp × SC Pk Sp) :=
  .ask .pub fun p => (each (fun i => call (.give i)) V).bind fun _ => (call (.new g W)).bind fun s =>
    (each (fun i => call (.hand g i)) V).map fun _ => (p, s)
/-- Call H on the input, then compute K on the public key, the public part of the slot, the value of H and what was delivered. -/
def Cls.after (m : In) (K : Pk → Sp → HY → List (List (Option O)) → Prog HX HY γ) :
    SC Pk Sp × SC Pk Sp → List (List (Option O)) → Prog HX HY γ
  | (.pk y, .sp s), l => .ask (D.pt m) fun h => K y s h l
  | _, _ => Prog.fail

variable {D} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {m : In} {W V : List Pt} {n g : Nat}
theorem src_ready (lt : g < n) (H : ∀ k (e : Sp × X), Opens D.prg P B g m (recs (.key (D.pk k), D.kval k) (.slot W e.1, e.2)) W V) :
    Ready D.prg P B (D.src n) (setupSrc V W g) g m (D.gen.bind fun k => (D.slots k n).map (k, ·))
      (fun y => (.pk (D.pk y.1), .sp (y.2 g).1)) (fun y => recs (.key (D.pk y.1), D.kval y.1) (.slot W (y.2 g).1, (y.2 g).2)) W V := by
  refine ⟨fun y => ⟨y.1, y.2, V.reverse ++ [], put (fun _ => none) g (some W), (V.reverse ++ []).map (g, ·)⟩, fun G => ?_,
    fun y _ => ⟨H y.1 (y.2 g), (· = _), rfl, fun s e i hi j hj => ?_⟩⟩
  · simp only [E_bind, E_map]
    refine E_congr _ fun k => E_congr _ fun xs => ?_
    refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ((E_run_bind _ _ _ _ _).trans ?_))
    refine (E_each (st := (D.src n).adv) SA.give (fun l => { k := k, xs := xs, given := l }) V (fun _ _ _ => ⟨_, fun _ => E_pure _ _⟩)
      (fun s => (Prog.run _ _ s).E _) V (fun _ => id) []).trans ?_
    refine (E_run_bind _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_)
    simp only [lt, and_self, if_true, E_pure]
    refine (E_run_map _ _ _ _ _).trans ?_
    refine E_each (st := (D.src n).adv) (SA.hand g)
      (fun l => ⟨k, xs, V.reverse ++ [], put (fun _ => none) g (some W), l.map (g, ·)⟩) V (fun _ i q => ⟨.bit true, fun _ => ?_⟩)
      (fun s => G ((.pk (D.pk k), .sp (xs g).1), s)) V (fun _ => id) []
    simp only []; rw [if_pos ⟨_, put_self _ _ _, (((H k (xs g)).mem i).1 q).1⟩]; exact E_pure _ _
  · subst e
    refine ⟨mass_pure _, fun r x => ?_⟩
    cases supp_pure x
    refine ⟨?_, rfl⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · simp [hi, recs, ans]
    · cases List.mem_singleton.1 hj; simp [hi, recs, ans, put_self]
theorem trace_prg (a p) (v : Nat → X) : Std.trace (D.prg (Pt := Pt)) a p m v D.d [] = Std.trace D.std a p m v D.d [] :=
  (trace_cut D.prg D.d a p m v D.d [] (Nat.le_refl _)).symm

/-- **Completeness for a class on its source.** On any complete layer, the network that delivers gives each honest member the echo
and then the values that one machine computes from a key, a slot and the value of H, up to δ. -/
theorem Cls.complete (hd : 0 < D.d) (hs : ∀ k, D.gen.Supp k → (D.slot k).mass = 1) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) X O) (BB (Pub Pt Pk Sp) O) A C} {ρ} (c : Complete δ B (D.src n) R ρ) (lt : g < n)
    (H : ∀ k (e : Sp × X), Opens D.prg P B g m (recs (.key (D.pk k), D.kval k) (.slot W e.1, e.2)) W V) {o} (ho : o = none ∨ o = some W)
    (K : Pk → Sp → HY → List (List (Option O)) → Prog HX HY γ) :
    Close δ (D.gen.bind fun k => (D.slot k).bind fun e => (lazy uY [] (D.pt m)).bind fun r =>
        ((K (D.pk k) e.1 r.1 (rows V (D.d + 1) (D.o0 :: D.go k e m r.1 D.d []))).run (lazy uY) r.2).map (·.1))
      ((((ρ.left HX HY).right _ _).absorb (honestRun (setupSrc V W g) true V o g m D.d (D.after m K))).out (scheme D.prg P uY R).sys) := by
  refine (complete_blind c (src_ready lt H) ho (D.after m K) fun y F vs _ l τ => ?_).congr (fun G => ?_) (Eqv.refl _)
  · simp only [pd, Cls.prg, recs, List.map, HP.prog, Cls.after, E_ask, E_ret]
    exact E_congr_supp fun r hr => E_lazy_some (Run.lazy_ext hr).1 _
  · have e : ∀ k x : Pub Pt Pk Sp × X, (fun j => (recs k x j).2) = Std.two k.2 x.2 := fun k x => funext fun j => by cases j <;> rfl
    have o : (D.prg (Pt := Pt)).once = true := rfl
    have q : (D.prg (Pt := Pt)).G g = [0, g + 1] := rfl
    simp only [Live.law, E_bind, E_map, e]
    simp only [q, List.map, recs, trace_prg, E_run_bind, run_trace D hd, delivered, o,
      if_true, Cls.after, E_ask]
    refine E_congr_supp fun k u => ?_
    rw [Cls.slots, prodF_extract _ _ List.nodup_range (List.mem_range.2 lt) (D.s0, D.x0)]
    refine E_congr _ fun x => ?_
    simp only [setAt_self]
    have w : ∀ j, (setAt (fun _ : Nat => D.slot k) g (.pure (D.s0, D.x0)) j).mass = 1 := fun j => by
      unfold setAt; split; exact mass_pure _; exact hs k u
    rw [E_const, prodF_mass _ w, Rat.one_mul]
    exact E_congr_supp fun r hr => by simp only [E_lazy_some (Run.lazy_ext hr).1]; rfl

end Frm.Inv
