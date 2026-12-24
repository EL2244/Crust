import Frm.RunForEx
import Frm.CmaLevel
import Frm.MacFree
import Frm.LssLiveAll
namespace Comp
open Skel Skel.Prog Skel.Dist Frm.Ev Unif Arith
variable {H B A C : Type} {δ : Rat}

/-- The bound for a budget of calls is the bound against each distinguisher with one bit of output that keeps to the budget. -/
theorem leB_iff {c : A → Nat} {n : Nat} {R R' : Res H B A C} :
    LeB c n δ R R' ↔ ∀ D, Budget (advCost H c) D n → pr R D ≤ pr R' D + δ := by
  refine ⟨fun h D b => h _ D b _ test_id, fun h α T b g hg => ?_⟩
  have e : ∀ Z : Res H B A C, pr Z (T.bind fun x => .coin (flip (g x) (hg x)) .ret) = (T.out Z.sys).E g := fun Z => by
    refine (E_out _ _ _).trans (Eq.trans (E_congr _ fun s => ?_) (E_out T Z.sys g).symm)
    rw [E_run_bind]
    exact E_congr _ fun r => by rw [E_coin]; simp only [E_ret]; simp [E, flip, ind]
  have := h (T.bind fun x => .coin (flip (g x) (hg x)) .ret) (Prog.Budget.bind (m := 0) b fun _ _ _ => trivial)
  rwa [e, e] at this
theorem Pw.try_budget (K : Type) : ∀ l g, Budget (advCost Unit fun _ => 1) (Pw.tryAll K l g) l.length
  | [], _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  | _ :: l, _ => ⟨Nat.le_add_left _ _, fun _ => Pw.try_budget K l _⟩
/-- **The budget counts.** With q guesses the error is q/|K|, and with |K| guesses it is 1/2 at least, for every simulator. -/
theorem Pw.budget_counts (K : Type) [FinT K] [Nonempty K] :
    (∀ q : Nat, LeB (fun _ => 1) q (q * (1 / (card K : Nat))) (Pw.locked K) ((Pw.refuse K).on Pw.plain)) ∧
      ∀ σ δ, LeB (fun _ => 1) (univ K).length δ (Pw.locked K) (Simu.on σ Pw.plain) → 1 / 2 ≤ δ := by
  refine ⟨fun q => leB_iff.2 fun D b => Pw.locked_at K b, fun σ δ h => ?_⟩
  have := leB_iff.1 h _ (Pw.try_budget K (univ K) false)
  rw [Pw.pr_l, Pw.pr_p] at this
  have a := Pw.ideal_try K σ (univ K) false σ.t0
  have r := fun b w => Pw.real_try K b w (univ K) false (.inl (mem_univ w))
  simp only [r, E_const, unifT_mass, mass_unif (List.cons_ne_nil _ _)] at this
  rw [E_unif] at this
  simp at this; grind

/-- A resource that answers n calls of the adversary and stops at the next. -/
def countdown (n : Nat) : Res Unit Unit Unit Unit :=
  ⟨Nat, .pure n, fun s _ => .pure ((), s), fun s _ => match s with | 0 => .zero | s + 1 => .pure ((), s)⟩
/-- **Live counts the calls exactly.** -/
theorem countdown_live (n m : Nat) : Live (countdown n) Frm.any Frm.anyA Frm.any (fun _ => 1) m ↔ m ≤ n := by
  refine ⟨fun ⟨I, h⟩ => ?_, fun l => ⟨fun s k : Nat => k ≤ s, fun _ _ _ i k => Nat.le_trans k i, mass_pure _,
    fun s x => supp_pure x ▸ l, fun _ _ _ i _ => ⟨mass_pure _, fun r x => supp_pure x ▸ ⟨i, trivial⟩⟩, fun k (s : Nat) _ (i : k ≤ s) _ (c : 1 ≤ k) => ?_⟩⟩
  · have : ∀ s k : Nat, I s k → k ≤ s := fun s => by
      induction s with
      | zero => exact fun k i => Nat.le_of_not_lt fun p => absurd (h.adv k (0 : Nat) () i trivial p).1 (by show ¬ (Dist.zero : Dist (Unit × Nat)).mass = 1; simp [mass])
      | succ s ih =>
        refine fun k i => Nat.le_of_not_lt fun p => ?_
        have := ih _ ((h.adv k (s + 1) () i trivial (by omega)).2 ((), s) ⟨1, List.mem_singleton.2 rfl, by decide⟩)
        omega
    exact this n m (h.init n ⟨1, List.mem_singleton.2 rfl, by decide⟩)
  · obtain ⟨s, rfl⟩ : ∃ p : Nat, s = p + 1 := ⟨s - 1, by omega⟩
    exact ⟨mass_pure _, fun r x => by cases supp_pure x; show k - 1 ≤ s; omega⟩
end Comp

namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb L In X O Out HX HY A C A' C' : Type} {δ : Rat}

/-- With acceptance as the trivial forgeries, the game of the levels is the forgery game. -/
theorem Ev.forgeTf_signed (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    Ev.forgeTf (P.Signed once) vf R T = forge P once vf R T := rfl

/-- **A complete layer gives the value to the party itself.** Let i be the one honest member of a request r on no records. If R
never gives i the value of r, then R is complete, with any relay, only for an error of the whole mass of the source. -/
theorem Live.complete_gives {B : BoxPar Pt X O} {S : Src Pt Pb X A C} {R : Res (BH Pt L X O) (BB Pb O) A' C'} {ρ}
    {i : Pt} {r : Req Pt L X O} (G : r.G = []) (ci : B.cor i = false) (hi : i ∈ r.W) (q : B.Q r.W) (ad : B.adm [] r.fn)
    (one : ∀ j ∈ r.W, B.cor j = false → j = i)
    (no : ∀ s x, (R.hon s (.get i r)).Supp x → x.1 ≠ .val (some (r.fn fun _ => B.x0))) (c : Live.Complete δ B S R ρ) :
    S.init.mass ≤ δ := by
  have h := c Bool (.ask (.inl (.opn i r)) fun _ => .ask (.inr (.inl (.allow i r))) fun _ => .ask (.inl (.get i r)) fun a =>
    .ret (decide (a = .inl (.val (some (r.fn fun _ => B.x0)))))) ind (test_ind id)
  rw [E_out, E_out] at h
  have al : Ad.All B.cor [(i, r, r.fn fun _ => B.x0)] r :=
    ⟨fun j m x => ⟨r.fn fun _ => B.x0, by rw [one j m x]; exact List.mem_singleton.2 rfl⟩, i, hi, ci⟩
  have v : Cache.val (Pb := Pb) (fun _ => none) B.x0 = fun _ => B.x0 := rfl
  refine leL (Eq.symm ((on_init _ _ _).trans (E_congr _ fun s => ?_))) (Rat.le_trans h (Run.leR (Rat.zero_add δ)
    (Rat.add_le_add_right.2 (E_le_const _ Rat.le_refl fun s _ => ?_))))
  · simp [Prog.run, wrap, Ad.vbox, box, G, ci, hi, q, ad, readAll, Prog.map, Prog.bind, v, al, BSt.Asked, Dist.map]
  · simp only [E_ask]
    refine E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun y _ => ?_
    simp only [E_map, E_ret]
    exact E_le_const _ Rat.le_refl fun x u => by simp [no _ x u]

end Frm
