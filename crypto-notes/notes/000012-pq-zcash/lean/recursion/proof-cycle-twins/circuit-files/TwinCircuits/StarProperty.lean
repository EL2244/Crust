import TwinCircuits.GatesMeetOk
import TwinCircuits.VerAnyLog
import TwinCircuits.NodeTexts
import RecursiveGate.RareStep
/-! The star property for the proof calls of nodes, folds, headers and pads: the node holds for any function O on whole messages. No chance is stated. -/
set_option linter.deprecated false
namespace TwinCircuits
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep GenericNodeText RecursiveGate
open CompiledCircuits hiding ev ev_add Rg V4
open Leaf (D d4 BK Calls)
open TowerProofs.ChildLayoutSteps (Cell)
open RecursiveGate.RootCheck (wi)
theorem plain_ev {σ c c' X X'} : ∀ {t}, plain t = true → t.ev ⟨σ, c, X⟩ = t.ev ⟨σ, c', X'⟩
  | .nil, _ => rfl
  | .cons _ _, h => have h := Bool.and_eq_true_iff.1 h; congrArg₂ (fun a b => getD a 0 0 :: b) (plain_ev h.1) (plain_ev h.2)
  | .out j _, h => congrArg (fun a => [getD a j 0]) (plain_ev h)
  | .app o _, h => by obtain ⟨u, h⟩ := Bool.and_eq_true_iff.1 h; rw [Tm.ev, Tm.ev, plain_ev h]; cases o <;> first | rfl | cases u
theorem ev_args {ρ} : ∀ {t}, proper t = true → t.ev ρ = vk ρ (args t)
  | .nil, _ => rfl
  | .cons _ t, h => congrArg (_ :: ·) (ev_args (t := t) h)
theorem mark {v} : ∀ (l : List ℕ) (A : Array Bool), (l.foldl (fun A v => A.setIfInBounds v true) A).getD v false = true → A.getD v false = true ∨ v ∈ l
  | [], _, h => .inl h
  | u :: l, A, h => (mark l _ h).elim (fun h => if e : u = v then .inr (e ▸ .head _) else .inl (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne e] using h)) fun h => .inr (.tail _ h)
/-- the gate words: mode, block, extra words, key, message -/
def Pr.gw (p : Pr) := (p.md, p.j, p.u, p.a)
theorem same {s : S} {ρ ρ' l} (g : s.z.all gOk = true) (h : shown s l = true) (e : (pairs ρ s).map (·.gw) = (pairs ρ' s).map (·.gw)) : vk ρ l = vk ρ' l := by
  have q : ∀ ρ, pairs ρ s = (s.z.filterMap fun | .app (.ext c) a => some (c, a) | _ => none).map fun g => .of g.1 (g.2.ev ρ) := fun _ =>
    (filterMap_congr fun t _ => by rcases t with _ | _ | ⟨o, _⟩ | _ <;> first | rfl | cases o <;> rfl).trans map_filterMap.symm
  rw [q, q, map_map, map_map, map_inj_left] at e
  refine map_congr_left fun t m => ?_
  have := all_eq_true.1 h t m; split at this; swap; cases this
  next v _ =>
  obtain ⟨z, m, u⟩ := mem_flatMap.1 ((mark _ _ this).resolve_left (by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> simp))
  split at u; swap; cases u
  next c a =>
  split at u; cases u
  obtain ⟨t, n, u⟩ := mem_filterMap.1 u; split at u <;> cases u
  have p := all_eq_true.1 g _ m; simp only [gOk, Bool.and_eq_true] at p
  have e := e _ (mem_filterMap.2 ⟨_, m, rfl⟩); simp only [Function.comp, Pr.gw, Pr.of, Prod.mk.injEq, ev_args p.1.1.1.2] at e
  generalize 4 + 4 * (c / 2 % 2) = j at e n; rw [two_mul, ← drop_drop, ← drop_drop] at e
  have e := (take_append_drop ..).symm.trans ((congrArg₂ (· ++ ·) e.2.2.1 e.2.2.2).trans (take_append_drop ..))
  simp only [vk, ← map_drop] at e; exact (map_inj_left.1 e _ n :)
theorem vid_eq {σ c c' X X'} : ∀ {l m : List Tm}, l.all (0 < vid ·) = true → m.map vid = l.map vid → vk ⟨σ, c, X⟩ m = vk ⟨σ, c', X'⟩ l
  | [], [], _, _ => rfl
  | t :: _, u :: _, h, e => have h := Bool.and_eq_true_iff.1 h; congrArg₂ cons (by
    have e := (cons.inj e).1; have h := of_decide_eq_true h.1; unfold vid at e h; split at h; swap; omega
    split at e <;> cases e; rfl) (vid_eq h.2 (cons.inj e).2)
theorem in_msg {s : S} {σ c c' X X'} {d : D Tm} (g : s.z.all gOk = true) (h : inMsg s d.l = true) : ∃ p ∈ pairs ⟨σ, c, X⟩ s, p.md = false ∧ sig.W (wi p.a) () (D4 ⟨σ, c', X'⟩ d) := by
  obtain ⟨v, h⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨z, m, h⟩ := any_eq_true.1 h; split at h; swap; cases h
  next n a =>
  have p := all_eq_true.1 g _ m; simp only [gOk, Bool.and_eq_true, decide_eq_true_eq] at p h; obtain ⟨e, x, y, h⟩ := h
  obtain ⟨_, y, k, u, -⟩ := map_eq_append_iff.1 h.symm; obtain ⟨x, q, rfl, -, u⟩ := map_eq_append_iff.1 u
  have l := congrArg length k; have l' : q.length = 4 := (length_map _).symm.trans (congrArg length u)
  simp only [length_drop, length_append] at l
  refine ⟨_, mem_filterMap.2 ⟨_, m, rfl⟩, by simp [Pr.of, e], ?_⟩
  convert win _ (show x.length < 2048 by omega) using 1
  rw [← Nat.add_zero x.length, ← RareEvents.w4_drop]; simp only [wi, ms, Pr.of, ev_args p.1.1.1.2]
  rw [drop_drop, vk, ← map_drop, k, take_of_length_le (by simp only [length_map, length_append]; omega), append_assoc, map_append, drop_left' (length_map _), map_append, show map _ q = _ from vid_eq (c' := c') (X' := X') v u]; rfl
variable (kg : Bool) (R : Rg) (X : Fx) (i : ℕ) (a : S → AdC) (w : Asg) (c : Cf) (O : Wi → Cell) (Ms : TowerProofs.Log Wi Cell)
/-- The pairs of a table; the keyed points, with O's values -/
def prs : List Pr := pairs (env (tvT kg) R X i a RecursiveGate.RootCheck.noC w) (txt (tvT kg) R X i).2
def Ls : TowerProofs.Log Wi Cell := fun e => e.2 = O e.1 ∧ ∃ p ∈ prs kg R X i a w, p.md = false ∧ e.1 = wi p.a
/-- a keyed pair whose blocks are the stock call of its point is in Ms and true -/
def Pr.Ask (p : Pr) : Prop := p.md = false → p.Stock c → Ms (wi p.a, O (wi p.a)) ∧ p.Tru O
open Classical in
noncomputable def envT : Env := { env (tvT kg) R X i a c w with x := fun n x => [if (Pr.of n x).Ask c O Ms then 0 else 1] }
noncomputable def kdT : List Nm := (txt (tvT kg) R X i).1.2.map (Kd.nm (envT kg R X i a w c O Ms) Ms R)
variable {kg R X i a w c O Ms} {xb cap F} (t : twinOk kg R X i xb cap F a = true)
include t
theorem tests : let V := tvT kg; let y := txt V R X i; szOk V R X i = true ∧ ((y.2.z.all gOk = true ∧ shown y.2 (names (nd V R X i) y.1) = true) ∧ (y.1.2.all fun x => inMsg y.2 x.y.st.l) = true) ∧ chkC (R.C i) xb cap (rows y.2) (y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) (ports y.1.2) F (a y.2) = true := by
  simpa only [twinOk, checkT, txt, Bool.and_eq_true] using t
/-- a pair fixes 256 or 512 bits of a block of its cell, and names its point whole -/
theorem sizes : ∀ p ∈ prs kg R X i a w, (p.u.length = 4 ∨ p.u.length = 8) ∧ p.j < 257 ∧ p.a = (wi p.a).1.l ++ ms (wi p.a) := fun p m => by
  obtain ⟨z, n, u⟩ := mem_filterMap.1 m; split at u <;> cases u
  have g := all_eq_true.1 (tests t).2.1.1.1 _ n; simp only [gOk, Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨-, g⟩, l⟩, l'⟩, j⟩ := g; rw [ev_args g, vk]
  refine ⟨by simp only [Pr.of, length_take, length_drop, length_map]; omega, j, ?_⟩
  generalize e : (Pr.of _ _).a = y; have : 4 ≤ y.length ∧ y.length ≤ 2052 := by simp only [← e, Pr.of, length_drop, length_map]; omega
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, y⟩⟩⟩⟩ := y <;> simp only [length_cons, length_nil] at this <;> try omega
  exact congrArg (_ :: _ :: _ :: _ :: ·) (take_of_length_le (by omega)).symm
/-- gate words show the header and the children: tables with the same gate words have the same headers, digests, last states and claims -/
theorem whole {w'} (e : (prs kg R X i a w).map (·.gw) = (prs kg R X i a w').map (·.gw)) : let V := tvT kg; let l := names (nd V R X i) (txt V R X i).1
    vk (env V R X i a RecursiveGate.RootCheck.noC w) l = vk (env V R X i a RecursiveGate.RootCheck.noC w') l := same (tests t).2.1.1.1 (tests t).2.1.1.2 e
variable (o : R.Ok) {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (one : w 168 = 1#64) (bk : ∀ j < cap, BK Lg (RowChecker.blk w j)) (rows : ∀ r ∈ tableC (R.C i), (LedgerRules.BackendDecider.WideChildrenModel.ren xb r).Holds w)
include o hL one bk rows
theorem frame (h : ∀ p ∈ prs kg R X i a w, p.Ask c O Ms) : let ρ := envT kg R X i a w c O Ms; let y := (txt (tvT kg) R X i).1
    AnyLog.NodeOk ρ (On Lg) Ms R i (nd (tvT kg) R X i) y.1 y.2 ∧ (d4 w 169 = V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ vk ρ (ports y.2) = F.map w := by
  intro ρ y
  obtain ⟨s, ⟨⟨g, -⟩, -⟩, k⟩ := tests t
  obtain ⟨z, u, q⟩ := chkC_sat hL ρ.x one bk k rows
  have P := fun o tw => hpT_ok (ρ := ρ) (B := fun _ => On Lg) (o := o) (O := O) (Ms := Ms) (fun n x e => by_contra fun v => by simp only [ρ, envT, getD_cons_zero, if_neg (show ¬ (Pr.of n x).Ask c O Ms from v)] at e; cases e) kg tw
  refine ⟨AnyLog.wp_node (ρ := ρ) (P 99 _).lf (fun _ => fl_ok (P 99 _)) (AnyLog.nd_ok (fun j m f _ _ _ => ?_) s) _ ⟨fun e m => ?_, z.2⟩, ⟨D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), u 4 _ rfl, u 5 _ rfl, u 6 _ rfl⟩, q⟩
  · have k := (o.2.2 j m).2.1
    generalize R.sh j = s at f k ⊢; cases s
    exacts [ver_nM R (fun _ => P ..) (of_decide_eq_true f), ver_wN R (fun _ => P ..) k]
  cases v : isG e; exact z.1 e (mem_filter.2 ⟨m, by rw [v]; rfl⟩)
  unfold isG at v; split at v; swap; cases v
  have p := all_eq_true.1 g _ m; simp only [gOk, Bool.and_eq_true] at p
  exact if_pos (h _ (mem_filterMap.2 ⟨_, m, congrArg (some <| Pr.of _ ·) (plain_ev p.1.1.1.1)⟩))
theorem node (h : ∀ p ∈ prs kg R X i a w, p.Ask c O Ms) : R.Node Ms i (kdT kg R X i a w c O Ms) F w (hd (tvT kg) R X i a c w) :=
  have h := frame t o hL one bk rows h; (show vk (envT kg R X i a w c O Ms) (GenericNodeText.hdr (dim R i) 0) = hd (tvT kg) R X i a c w by simp only [hd, vk, GenericNodeText.hdr, map_R]; rfl) ▸ h.1.node (map_map.trans (map_id' _)) h.2.1.1 h.2.2
/-- each child's last state stands in the message of a pair -/
theorem named (h : ∀ p ∈ prs kg R X i a w, p.Ask c O Ms) (k : w4 (hd (tvT kg) R X i a c w) 2 = R.key) : ∀ y ∈ kdT kg R X i a w c O Ms, ∃ p ∈ prs kg R X i a w, p.md = false ∧ sig.W (wi p.a) () (R.st y) := forall_mem_map.2 fun x m => by
  obtain ⟨j, u⟩ := getElem?_of_mem m; obtain ⟨_, -, z⟩ := f2get (frame t o hL one bk rows h).1.2.2.2.2.1.flip j x u
  rw [← show D4 _ x.y.st = _ from D4_of (y := x.y.st.l) (e := []) ((z.2 (by rw [← k, hd, w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl)).2.1.symm.trans (append_nil _).symm)]
  exact in_msg (tests t).2.1.1.1 (all_eq_true.1 (tests t).2.1.2 x m)
/-- rows and true pairs give the node on the listed points, for every O -/
theorem star (h : ∀ p ∈ prs kg R X i a w, p.md = false → p.Tru O) : let L := Ls kg R X i a w O; R.Node L i (kdT kg R X i a w c O L) F w (hd (tvT kg) R X i a c w) :=
  node t o hL one bk rows fun p m u _ => ⟨⟨rfl, p, m, u, rfl⟩, h p m u⟩
/-- if the extra words hold what the blocks give, nothing is asked and O is the stock hash -/
theorem stock (h : ∀ p ∈ prs kg R X i a w, p.u = p.r) : let L := Ls kg R X i a w (xo c); R.Node L i (kdT kg R X i a w c (xo c) L) F w (hd (tvT kg) R X i a c w) :=
  node t o hL one bk rows fun p m u s => ⟨⟨rfl, p, m, u, rfl⟩, (h p m).trans s⟩
#print axioms star
#print axioms stock
#print axioms whole
#print axioms sizes
#print axioms named
end TwinCircuits
