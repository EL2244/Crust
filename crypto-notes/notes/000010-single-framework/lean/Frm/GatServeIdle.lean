import Frm.GatServeTop
import Frm.GatMutLayer
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss Frm.Sum Frm.Arr
variable {Pt K L Pb X O A C : Type}

/-- The simulator that passes on the calls to the source and makes no other call. -/
def toSrc (N D A C : Type) : Simu A C (N ⊕ A) (D ⊕ C) := ⟨Unit, (), fun _ a => (inR (call a)).map fun c => (c, ())⟩
/-- **An idle layer**: it takes requests as F_sum does and sends nothing. -/
noncomputable def mute (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (S : Src Pt Pb X A C) := (toSrc _ _ A C).on ((gbox B Q').on S)

variable (B : BoxPar Pt K K) (Q' : GReq Pt L K K → Prop) (γ : GReq Pt L K K → Nat) (r : GReq Pt L K K)
noncomputable def fH : (BSt Pt K L K K × GL Pt L K K) × List (GReq Pt L K K) → GH Pt L K K →
    SP Pt K K (BB K K × ((BSt Pt K L K K × GL Pt L K K) × List (GReq Pt L K K))) := (fairSum B Q' γ).hon
theorem fair_asks (hG : r.r.G = [0]) (x : K) (G) : ∀ (l : List Pt) (c : Cache K K) (gl : GL Pt L K K),
    (∀ i ∈ l, B.cor i = false ∧ i ∈ r.r.W ∧ Q' r ∧ r.Ok B) → c.keep 0 (x, x) = Cache.keep (fun _ => none) 0 (x, x) →
    ((asks (l.map (·, r))).run (wrap (fH B Q' γ) sH) (((⟨c, [], []⟩, gl), []), x)).E G =
      G ((), (((⟨if l = [] then c else Cache.keep (fun _ => none) 0 (x, x), [], []⟩, (l.map (·, r)).reverse ++ gl), []), x))
  | [], c, gl, _, _ => E_ret ..
  | i :: l, c, gl, h, e => by
    have s : fH B Q' γ ((⟨c, [], []⟩, gl), []) (.inr (i, r)) = (gxH B Q' (⟨c, [], []⟩, gl) (.inr (i, r))).map fun y => (y.1, (y.2, [])) := rfl
    simp only [List.map_cons, asks, E_ask, E_wrap, s, gxH_r, if_pos (h i List.mem_cons_self), E_run_map, hG, readAll, E_run_bind, read1, sH,
      E_pure, E_ret, e, keep0, Option.map_some, Option.isSome_some, if_true]
    rw [fair_asks hG x G l _ _ (fun j m => h j (List.mem_cons_of_mem _ m)) (keep00 _ _)]
    simp
/-- **An idle layer does not serve.** It realizes F_sum with error 0. But let r open record 0 among a set with an honest member,
under claims that hold. Then no network obtains from it what the coordinator that adds returns, up to an error below 1 − 1/|u|. -/
theorem mute_fails (hG : r.r.G = [0]) (hf : r.r.fn = fun v => v 0) (hc : r.gate = true → ∀ v, Holds r.chk v) (hq : Q' r ∧ r.Ok B) {i : Pt}
    (hi : i ∈ r.r.W ∧ B.cor i = false) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    Realizes 0 (mute B Q' (secret Pt u)) (toSrc _ _ _ _) ((gbox B Q').on (secret Pt u)) ∧
    ∀ net δ, Realizes δ ((fairSum B Q' γ).on (secret Pt u)) net (mute B Q' (secret Pt u)) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine ⟨Le.of_map id (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl, fun net δ h => ?_⟩
  let l := honest B.cor r.r.W
  have il : i ∈ l := mem_honest.2 hi
  refine leak h (T := guessIn (asks (l.map (·, r))) (.ask (.inl r) fun a => .ret (match a with | .inl v => v | .inr e => e.elim)) (reveal i)) ?_ ?_
  · rw [E_guess, on_init]
    refine secret_one hu fun x => ?_
    refine (fair_asks B Q' γ r hG x _ l _ [] (fun j m => ⟨(mem_honest.1 m).2, (mem_honest.1 m).1, hq⟩) rfl).trans ?_
    have mem : ∀ j ∈ l, (j, r) ∈ (l.map (·, r)).reverse ++ [] := fun j m => by simpa using m
    rw [if_neg (List.ne_nil_of_mem il), on_adv, E_ask]
    refine (E_map ..).trans ((E_wrap ..).trans ?_)
    simp only [fairSum]
    rw [if_pos ⟨List.not_mem_nil, ⟨⟨i, mem i il⟩, fun j a b => mem j (mem_honest.2 ⟨a, b⟩)⟩, fun g => hc g _, fun _ y m _ _ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (by simpa using m)); rfl⟩]
    refine (E_ret ..).trans ((E_ret ..).trans ((E_ask ..).trans ((E_wrap ..).trans ((E_run_map ..).trans ((E_run_map ..).trans
      ((E_run_map ..).trans ?_))))))
    refine (E_ask ..).trans ((E_pure ..).trans ((E_ret ..).trans ?_))
    simp only [keep00, keep0, hf, Cache.val, Option.map_some]
    exact (E_ret ..).trans (congrArg ind (_root_.decide_eq_true rfl))
  · refine unguessed net (mute B Q' (secret Pt u)) hn (S := Unit) (fun x _ z => ∃ gl, Quiet x gl z.2) (fun _ e => e.elim) ()
      (fun F g k => ?_) (fun _ _ _ e => e.elim) (fun x _ z y k => ?_) _
    · refine Rat.le_trans (le_of_eq' ((E_map ..).trans (E_map _ (unif u) _))) (E_mono _ fun x => ?_)
      obtain ⟨z', q, e⟩ := run_asks B Q' x (l.map (·, r)) [] ((⟨fun _ => none, [], []⟩, []), x) ⟨rfl, rfl, rfl, nofun⟩
      exact Rat.le_trans (le_of_eq' ((on_hon ..).trans (e _))) (k x ((), z') ⟨_, q⟩)
    · obtain ⟨_, ⟨b, gl⟩, s⟩ := z
      obtain ⟨_, -, -, rfl, h4⟩ := k
      exact le_of_eq' ((on_hon ..).trans (quiet_reveal B Q' gl h4 i y))

end Frm.Mut
