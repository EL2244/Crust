import Moulin.Proof.Majority.Roster.FourKeyBent
import MoulinUnaided.Proof.Box.KeyCheck
import MoulinUnaided.Proof.Box.KeyCheckLink
import MoulinUnaided.Proof.Box.KeyFactAll
import MoulinUnaided.Proof.Box.TopJoin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {l : Log} {D : Duo G} {j : Party G} {key : StoredShare} {b : List ℕ}

def marked (O : Table) (x : Call G) (s : State G × Log × List ℕ) : PMF (x.Reply × State G × Log × List ℕ) :=
  (fixed O (answer x s.1)).map fun r => (r.1, r.2, s.2.1.after O s.1 x r.2, offs x r.1 s.1 r.2 s.2.2)
def chanceMarked (O : Table) (A : Attacker G Unit) (E : State G → Log → List ℕ → Prop) : ℝ≥0∞ :=
  Hop.val (marked O) (fun _ s => if E s.1 s.2.1 s.2.2 then 1 else 0) (A ()) (.init, ⟨fun _ => none, False⟩, [])
def bothMarked (O : Table) (x : Call G) (t : Duo G × Log × List ℕ) : PMF (x.Reply × Duo G × Log × List ℕ) :=
  (fixed O (both x t.1)).map fun y => (y.1, y.2, t.2.1.next O t.1.book x y.2.book, offs x y.1 t.1.1.s t.1.1.s t.2.2)
theorem offs_plus (x : Call G) (a n s) : offs x a (D.plus O n) s b = offs x a D.1.s D.1.s b := by
  cases x
  case keygen => cases a <;> rfl
  case reshare => cases a <;> rfl
  all_goals rfl

theorem marked_le (couples : Always fun _ O D => ∀ x, Couples O D x) (keeps : Always fun _ O D => ∀ x, Keeps O D x)
    (first : (Duo.init : Duo G).Facts O) (pays : Pays) (ghosts : Ghosts) (untied : Untied) (reads : Reads) (ok : G.Ok)
    (A : Attacker G Unit) {E : State G → Log → List ℕ → Prop}
    (out : ∀ (D : Duo G) l b n, D.Facts O → D.book.Mine O l → D.1.Bent b → ¬ E (D.plus O n) l b) :
    chanceMarked O A E ≤ (State.init : State G).budget * unit := by
  have := link (h := marked O) (b := bothMarked O) (b' := bothMarked O)
    (κ := fun t => (unif (Noises G)).map fun n => (t.1.plus O n, t.2))
    (Inv := fun t => t.1.Facts O ∧ t.1.book.Mine O t.2.1 ∧ t.1.1.Bent t.2.2)
    (Done := fun _ => False) (bud := fun t => t.1.1.s.budget) (c := fun x t => t.1.1.s.lawCost x)
    (c' := fun x t => t.1.1.s.checkCost x) (u := unit) (fin := fun _ s => if E s.1 s.2.1 s.2.2 then 1 else 0)
    (fin' := fun _ _ => 0) (fun _ _ => by split_ifs <;> simp)
    (fun _ t f => by rw [mean_map]; exact mean_le _ fun n _ => (if_neg (out _ _ _ n f.1 f.2.1 f.2.2)).le)
    (fun x ⟨D, l, b⟩ F f hF => ?_) (fun x ⟨D, l, b⟩ f => ?_) (fun x ⟨D, l, b⟩ f y hy => ?_) (fun _ _ _ => .inr rfl) nofun (A ())
    (.init, ⟨fun _ => none, False⟩, []) ⟨first, mine_init, nofun⟩
  · simp only [plus_init, mean_map, mean_const] at this
    exact this.trans (add_le_add_left (mean_const _ 0).le _) |>.trans_eq (zero_add _)
  · let next (s : State G) : Log := ⟨if (D.1.s.named x).isSome then update l.ghost D.1.s.runs.length (D.1.s.ghost x s)
      else l.ghost, l.fooled ∨ D.book.Fooling O x⟩
    have after (n s) : l.after O (D.plus O n) x s = next s := by
      rw [Log.after, propext (fooling_plus ok f.1 f.2.1 n x)]
      cases x <;> rfl
    simp only [marked, bothMarked, mean_map, after, offs_plus]
    refine (couples G O D ok f.1 x (fun y => F (y.1, y.2, next y.2, offs x y.1 D.1.s D.1.s b)) fun _ => hF _).trans
      (add_le_add_left (le_of_eq ?_) _)
    refine mean_congr _ fun y hy => mean_congr _ fun n _ => congrArg (fun z => F (y.1, _, z, _)) ?_
    by_cases h : (D.1.s.named x).isSome
    · simp only [next, ghosts G O D ok f.1 x h y hy n]; rfl
    · simp only [next, Log.next, if_neg h]
      rw [if_neg (show ¬ (D.book.s.named x).isSome from h)]
  · refine le_trans ?_ (keeps G O D ok f.1 x)
    rw [bothMarked, mean_map]
    refine mean_mono _ fun y hy => ?_
    by_cases h : y.2.Facts O
    · rw [if_pos h, if_pos]
      refine ⟨h, ?_⟩
      have lasts := both_key_lasts x y hy
      rw [fixed_both, PMF.mem_support_map_iff] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨(f.1.judged lasts ok untied reads f.2.1 x).onBox O _ y hy, (f.2.2.judged ok _ x _ _ rfl).onBox O _ y hy⟩
    · rw [if_neg h, if_neg fun z => h z.1]
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact pays G O D ok f.1 x z hz

variable (ok : G.Ok) (F : D.Facts O) (M : D.book.Mine O l) (B : D.1.Bent b)
include ok F M B
theorem Duo.Facts.fit_off (reads : Reads) (tested : Tested') (n : Noises G) (w : (j, key) ∈ D.1.s.stored) (out : key.run ∉ b) :
    (D.plus O n).Fit (O (.a key.rho)) key (D.holder key.of).s := by
  have has := F.recs _ w
  obtain ⟨u, e, k, of, home⟩ := has.run
  have rng := F.inRange reads has.lt
  have img := (F.keys _ (List.mem_of_getElem? (Duo.holder_at has.lt))).2.1 _ has.live
  refine ⟨rng, tested _ _ rng ?_, img, ?_⟩
  · obtain ⟨ρ, x, g⟩ := M.gens key.of (F.counts.1 ▸ has.lt)
    obtain ⟨r, g⟩ := List.getElem?_of_mem g
    have live := has.live.symm.trans ((F.runs r _ g).gen _ _ _ rfl).2.2.2
    have cls : G.cls ρ = G.cls key.home := (F.runs r _ g).cls.symm.trans (by rw [← home, ← (F.runs _ u e).cls, of]; rfl)
    split_ifs at live with t
    exact cls ▸ t.1
  · obtain ⟨_, e', valid⟩ := M.written _ w
    cases e.symm.trans e'
    obtain ⟨tk, ψ, _, sh⟩ := Duo.plus_shares (O := O) e k n
    rw [← home, ← of]
    refine ⟨_, ((onCurve_shift ok _ ψ).2 (((B _ _ e k out).add (onCurve_const ok key.d)).congr ?_ fun _ _ => rfl)).congr
      (whole_shift valid tk) fun j _ => (sh j).1⟩
    exact (add_sub_cancel_left _ _).trans (sub_eq_neg_add _ _)
theorem Duo.Facts.whole_off (reads : Reads) (tested : Tested') (n : Noises G) (fool : ¬ l.fooled)
    (w : (j, key) ∈ D.1.s.reports) (out : key.run ∉ b) : (D.plus O n).Whole (O (.a key.rho)) key (D.holder key.of).s := by
  obtain ⟨u, e, ⟨i, one⟩, all, shares⟩ := M.reports _ w
  obtain ⟨_, e', k, of, home⟩ := (F.recs _ one).run
  cases e.symm.trans e'
  obtain ⟨a, b, c, d⟩ := F.fit_off ok M B reads tested n one out
  obtain ⟨_, _, ψ, sh⟩ := Duo.plus_shares (O := O) e k n
  refine ⟨home ▸ all, a, b, c, d, ?_⟩
  rw [← home, ← of]
  exact ((onCurve_shift ok _ ψ).2 ((shares.resolve_left fool).congr (sub_self _) fun _ _ => rfl)).congr rfl fun j _ => (sh j).2
end MoulinUnaided.Box
