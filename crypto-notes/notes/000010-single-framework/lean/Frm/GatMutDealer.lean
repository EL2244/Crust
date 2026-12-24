import Frm.GatMutReuse
import Frm.DlMut
import Frm.DlLayers
import Frm.DlLive
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl
set_option linter.unusedSectionVars false

section ideal
variable {Pt K L O : Type}
theorem late_read (x : K) (f : Bool) (c : Cache K K) (h : True' x c) (i : Pt) (g : Nat) :
    ∃ c', True' x c' ∧ ∀ G, ((read1 c i g).run lH (x, f)).E G = G ((if f = true ∧ g = 0 then some x else none, c'), (x, f)) := by
  by_cases k : f = true ∧ g = 0
  · exact ⟨_, (h.keep g).1, fun G => by simp only [read1, E_ask, lH, E_pure, if_pos k, E_ret, (h.keep g).2, Option.map_some]⟩
  · exact ⟨c, h, fun G => by simp only [read1, E_ask, lH, E_pure, if_neg k, E_ret]⟩
theorem late_readAll (f : Bool) (i : Pt) : ∀ l : List Nat, ∃ b, ∀ (x : K) (c : Cache K K), True' x c →
    ∃ c', True' x c' ∧ ∀ G, ((readAll i l c).run lH (x, f)).E G = G ((b, c'), (x, f))
  | [] => ⟨true, fun _ c h => ⟨c, h, fun _ => E_ret _ _ _ _⟩⟩
  | g :: l => by
    obtain ⟨b, ih⟩ := late_readAll f i l
    by_cases k : f = true ∧ g = 0
    · refine ⟨b, fun x c h => ?_⟩
      obtain ⟨c₁, a₁, e₁⟩ := late_read x f c h i g
      obtain ⟨c₂, a₂, e₂⟩ := ih x c₁ a₁
      exact ⟨c₂, a₂, fun G => by simp only [readAll, E_run_bind, e₁, if_pos k, Option.isSome_some, if_true, e₂]⟩
    · refine ⟨false, fun x c h => ?_⟩
      obtain ⟨c₁, a₁, e₁⟩ := late_read x f c h i g
      exact ⟨c₁, a₁, fun G => by
        simp only [readAll, E_run_bind, e₁, if_neg k, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]⟩
variable (B : BoxPar Pt K O) (Q' : GReq Pt L K O → Prop)
def Calm (x : K) (s : GL Pt L K O × Bool) (z : (BSt Pt K L K O × GL Pt L K O) × (K × Bool)) : Prop :=
  ∃ b, z = ((b, s.1), (x, s.2)) ∧ b.log = [] ∧ True' x b.c
theorem late_asks (f : Bool) : ∀ (l gl : GL Pt L K O), ∃ gl', (∀ y ∈ gl', y ∈ l ∨ y ∈ gl) ∧ ∀ x z, Calm x (gl, f) z →
    ∃ z', Calm x (gl', f) z' ∧ ∀ G, ((asks l).run (wrap (gxH B Q') lH) z).E G = G ((), z')
  | [], gl => ⟨gl, fun _ m => .inr m, fun _ z h => ⟨z, h, fun _ => E_ret _ _ _ _⟩⟩
  | (i, r) :: l, gl => by
    obtain ⟨b, rd⟩ := late_readAll (K := K) f i r.r.G
    by_cases ok : B.cor i = false ∧ i ∈ r.r.W ∧ Q' r ∧ r.Ok B
    · obtain ⟨gl', m, ih⟩ := late_asks f l (if b then (i, r) :: gl else gl)
      refine ⟨gl', fun y hy => (m y hy).elim (fun k => .inl (List.mem_cons_of_mem _ k)) fun k => ?_,
        fun x _ ⟨s, e0, h1, h4⟩ => ?_⟩
      · split at k
        · exact (List.mem_cons.1 k).imp_left fun (e : y = _) => e ▸ List.mem_cons_self ..
        · exact .inr k
      · obtain ⟨c', a, e⟩ := rd x s.c h4
        obtain ⟨z', q, e'⟩ := ih x _ ⟨{ s with c := c' }, rfl, h1, a⟩
        exact ⟨z', q, fun G => by simp only [e0, asks, E_ask, E_wrap, gxH_r, if_pos ok, E_run_map, e, e']⟩
    · obtain ⟨gl', m, ih⟩ := late_asks f l gl
      refine ⟨gl', fun y hy => (m y hy).imp_left (List.mem_cons_of_mem _), fun x _ ⟨s, e0, h1, h4⟩ => ?_⟩
      obtain ⟨z', q, e'⟩ := ih x _ ⟨s, rfl, h1, h4⟩
      exact ⟨z', q, fun G => by simp only [e0, asks, E_ask, E_wrap, gxH_r, if_neg ok, E_ret, e']⟩
def calm (s : GL Pt L K O × Bool) : JA Pt L K O Unit → JC Pt L K O Unit × (GL Pt L K O × Bool)
  | .inl (.inl .log) => (.inl (.inl (.log [])), s)
  | .inl (.inl (.allow ..)) => (.inl (.inl (.bit false)), s)
  | .inl (.inr .log) => (.inl (.inr (.log s.1)), s)
  | .inl (.inr (.look _)) => (.inl (.inr (.val none)), s)
  | .inr _ => (.inr (), (s.1, true))
theorem calm_log (s : GL Pt L K O × Bool) (a) : (calm s a).2.1 = s.1 := by rcases a with ((_ | _) | _ | _) | _ <;> rfl
theorem calm_adv {l : GL Pt L K O} (hl : ∀ r v, AllAsked B.cor l r → r.gate = true ∧ ¬ Holds r.chk v) {x : K} {b : BSt Pt K L K O}
    {gl : GL Pt L K O} (f : Bool) (m : ∀ y ∈ gl, y ∈ l) (h1 : b.log = []) (a) (G) :
    (onAdv (gxN B Q') lH lA ((b, gl), (x, f)) a).E G = G ((calm (gl, f) a).1, ((b, gl), (x, (calm (gl, f) a).2.2))) := by
  rcases a with ((_ | ⟨j, r⟩) | _ | r) | _
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_log, E_run_map, E_ret, h1, calm]
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_allow, E_run_map, calm]
    rw [if_neg fun ⟨⟨_, m⟩, _⟩ => (by rw [h1] at m; cases m), E_ret]
  · simp only [onAdv, E_map, E_wrap, gxN_log, E_ret, calm]
  · simp only [onAdv, E_map, E_wrap, gxN_look, E_ret, calm]
    rw [if_neg fun ⟨⟨⟨j, a⟩, e⟩, c⟩ =>
      have := hl r (b.c.val B.x0) ⟨⟨j, m _ a⟩, fun j w o => m _ (e j w o)⟩
      this.2 (c this.1)]
  · simp only [onAdv, E_map, lA, E_pure, calm]
/-- **F_sum hides the value** also on the source whose record the adversary creates, after any first call a. -/
theorem gbox_hides_late {A' C' : Type} (σ : Simu A' C' _ _) {u : List K} (hn : u.Nodup) (l : List (Pt × GReq Pt L K O))
    (hl : ∀ r v, AllAsked B.cor l r → r.gate = true ∧ ¬ Holds r.chk v) (a : A') (P : Prog A' C' K) (i : Pt) :
    ((Prog.ask (.inr a) fun _ => guessIn (asks l) P (reveal i)).out (σ.on ((gbox B Q').on (late Pt u))).sys).E ind ≤
      (u.length : Rat)⁻¹ := by
  let I := (gbox B Q').on (late Pt u)
  let z : K → Bool → I.σ := fun x f => ((⟨fun _ => none, [], []⟩, []), (x, f))
  let st : Step Bool (JA Pt L K O Unit) (JC Pt L K O Unit) := fun f q => .pure ((calm ([], f) q).1, (calm ([], f) q).2.2)
  rw [E_after]
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map (fun x => (x, false)) (unif u) _).trans
    (E_congr _ fun x => (E_wrap ..).trans (Prog.run_map (st := st) (st' := I.adv) (z x) (fun f q G => ?_) _ false _)))))) ?_
  · rw [E_pure, on_adv]; exact calm_adv B Q' hl (gl := []) f (fun _ k => nomatch k) rfl q G
  rw [E_comm]
  refine E_le_const _ (natInv_nonneg _) fun r _ => ?_
  obtain ⟨gl, m, run⟩ := late_asks B Q' r.2 l []
  have := unguessed { σ with t0 := r.1.2 } { I with init := (unif u).map (z · r.2) } hn
    (fun x s z => s.1 = gl ∧ Calm x s z) calm (gl, r.2) (pre := asks l) (post := reveal i) (fun F g h => ?_) (fun x s z q h => ?_)
    (fun x s z y h => ?_) P
  · rw [E_guess] at this
    refine Rat.le_trans (le_of_eq' (Eq.symm ?_)) this
    exact (E_map (fun s => (r.1.2, s)) ((unif u).map (z · r.2)) _).trans ((E_map (z · r.2) (unif u) _).trans (E_congr _ fun _ => rfl))
  · refine Rat.le_trans (le_of_eq' (E_map (z · r.2) (unif u) _)) (E_mono _ fun x => ?_)
    obtain ⟨z', q, e⟩ := run x (z x r.2) ⟨_, rfl, rfl, nofun⟩
    exact Rat.le_trans (le_of_eq' (e _)) (h x z' ⟨rfl, q⟩)
  · obtain ⟨e, b, rfl, h1, h4⟩ := h
    refine ⟨((b, s.1), (x, (calm s q).2.2)), ⟨(calm_log _ q).trans e, b, by rw [calm_log]; rfl, h1, h4⟩, fun G => ?_⟩
    show (I.adv _ q).E G = _
    rw [on_adv]
    exact calm_adv B Q' hl s.2 (fun y k => (m y (e ▸ k)).resolve_right nofun) h1 q G
  · obtain ⟨-, b, rfl, -, h4⟩ := h
    obtain ⟨c, -, e⟩ := late_read x s.2 b.c h4 i 0
    show ((reveal i).run (wrap (gxH B Q') lH) ((b, s.1), (x, s.2))).E (fun o => ind (decide (o.1 = some y))) ≤ _
    simp only [reveal, E_ask, E_wrap, gxH_l, bxH_info, E_run_map, e, E_ret]
    exact Mac.ind_imp fun k => by split at k; exact Option.some.inj k; cases k
end ideal

variable {Pt R K L : Type} [Field K] {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt K K} {Q' : GReq Pt L K K → Prop}
  {U : Dist (Nat → K)} {u : List K} {lab : L} {W : List Pt}
/-- Read the listed rows of record 0 from corrupt parties and combine them with the coefficients a. -/
noncomputable def rowsOf {N D A C : Type} (a : Pt × R → K) : List (Pt × R) →
    Prog (N ⊕ ((((Nat × Pt) ⊕ Unit) ⊕ Unit) ⊕ A)) (D ⊕ (((Option (R → K) ⊕ Unit) ⊕ List (Pt × Msg Pt R L K K)) ⊕ C)) K
  | [] => .ret 0
  | b :: l => .ask (.inr (.inl (.inl (.inl (0, b.1))))) fun c => (rowsOf a l).map fun y =>
      (match c with | .inr (.inl (.inl (.inl (some e)))) => a b * e b.2 | _ => 0) + y
theorem E_rowsOf {N D A C Q Z τ π : Type} (a : Pt × R → K) (x : K) (ρ : Nat → K) (net : τ → N → Prog Q Z (D × τ)) (lo) (ad : Step π A C) (t T p) :
    ∀ l : List (Pt × R), (∀ b ∈ l, B.cor b.1 = true ∧ b.2 ∈ S.rows b.1) → ∀ G,
    ((rowsOf (L := L) a l).run (onAdv net lo (both (both (dlA S B.cor U u) tgA) ad))
      (t, ((((x, true), put (fun _ => none) 0 (some ρ)), T), p))).E G =
      G (msum K l fun b => a b * S.row 0 x ρ b.2, (t, ((((x, true), put (fun _ => none) 0 (some ρ)), T), p)))
  | [], _, _ => E_ret _ _ _ _
  | b :: l, h, G => by
    have hb := h b (List.mem_cons_self ..)
    rw [rowsOf, E_ask]
    refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ?_))
    rw [dlA_peek x ρ hb.1, E_pure, E_run_map, E_rowsOf a x ρ net lo ad t T p l fun c m => h c (List.mem_cons_of_mem _ m)]
    simp only [plain, hb.2, if_true]; rfl
theorem piece_plain (i : Pt) (x : K) (ρ : Nat → K) (y : Nat → R → K) (hy : y 0 = plain S x ρ i) :
    piece S co W i (S.ent i (plainSum lab W).r y) = piece S co W i (S.row 0 x ρ) :=
  msum_congr fun k hk => by simp only [Par.ent, plainSum, hy, plain, hk, if_true]
/-- The rows Bs of corrupt parties and the piece of i determine the value. -/
def Opens (S : Par Pt R K) (co : List Pt → Pt × R → K) (cor : Pt → Bool) (W : List Pt) (i : Pt) (Bs : List (Pt × R)) (a : Pt × R → K)
    (c : K) : Prop := (∀ b ∈ Bs, cor b.1 = true ∧ b.2 ∈ S.rows b.1) ∧
  ∀ x ρ, msum K Bs (fun b => a b * S.row 0 x ρ b.2) + c * piece S co W i (S.row 0 x ρ) = x
variable {i j : Pt} {Bs : List (Pt × R)} {a : Pt × R → K} {c : K}
theorem first_dealt {A C : Type} (hi : i ∈ W ∧ B.cor i = false) (hj : j ∈ W ∧ B.cor j = false) (ne : j ≠ i)
    (hq : Q' (plainSum lab W)) (hb : B.adm [0] fun v => v 0) (ho : Opens S co B.cor W i Bs a c) (x : K) (ρ : Nat → K)
    (ad : Step (PadSt Pt L K K) A C) :
    let lo := both (both (Dl.gH S (lH (K := K))) (tgH B.cor)) (paAll K B.cor (.pure 0))
    ((asks [(i, plainSum lab W)]).run (wrap (sumH S B Q') lo) ((fun _ => {}, fun _ => {}),
      ((((x, true), put (fun _ => none) 0 (some ρ)), []), (fun _ _ => 0, fun _ => [])))).E (fun r =>
      (((firstMsg i (plainSum lab W) 1).bind fun m => (rowsOf a Bs).map (· + c * m)).run
        (onAdv (sumN S co B) lo (both (both (dlA S B.cor U u) tgA) ad)) r.2).E fun y =>
        ((reveal i).run (wrap (sumH S B Q') lo) y.2).E fun o => ind (decide (o.1 = some y.1))) = 1 := by
  intro lo
  have ok : B.cor i = false ∧ i ∈ (plainSum (K := K) lab W).r.W ∧ Q' (plainSum lab W) ∧ (plainSum lab W).Ok B := ⟨hi.2, hi.1, hq, hb, nofun⟩
  have nl : ¬ Last B.cor ([] : List (Pt × K)) (plainSum (K := K) lab W).r.W i := fun l => nomatch l j hj.1 hj.2 ne
  simp only [lo, asks, E_ask, E_wrap, sumH, if_pos ok, E_run_map, E_bothL, show (plainSum lab W : GReq Pt L K K).r.G = [0] from rfl, readAll,
    E_run_bind, read1, Dl.gH, lH, if_true, E_pure, E_ret, keep0, Option.map_some, Option.isSome_some, firstMsg, onAdv, E_map, sumN,
    put_self, and_self, E_bothR, E_call]
  rw [paAll_new (by exact nofun), if_neg nl]
  simp only [E_map, E_pure, E_rowsOf a x ρ _ _ _ _ _ _ Bs ho.1, reveal, E_ask, E_wrap, sumH, E_run_map, E_bothL, paH, onCall, who, read1,
    Dl.gH, lH, if_true, E_ret, put_self, keep0, keep00, Option.map_some, and_self]
  rw [show (plainSum (K := K) lab W).r.W = W from rfl,
    piece_plain i x ρ _ (by simp only [Cache.val, keep0, Option.map_some, Option.getD_some]), _root_.decide_eq_true (by
    have := ho.2 x ρ
    show some x = some (msum K Bs (fun b => a b * S.row 0 x ρ b.2) + c * (1⁻¹ * (piece S co W i (S.row 0 x ρ) + 0)))
    congr 1; grind), ind_true]
theorem reuse_dealt {A C : Type} {d : Dist K} (hd : d.mass = 1) (hi : i ∈ W ∧ B.cor i = false) (hj : j ∈ W ∧ B.cor j = false) (ne : j ≠ i)
    (hq : Q' (plainSum lab W) ∧ Q' (zeroSum lab W)) (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0)
    (ho : Opens S co B.cor W i Bs a c) (x : K) (ρ : Nat → K) (ad : Step (PadSt Pt L K K) A C) :
    let lo := both (both (Dl.gH S (lH (K := K))) (tgH B.cor)) fun s (q : Pt × GReq Pt L K K) => paAll K B.cor d s (q.1, plainSum lab W)
    ((asks [(i, plainSum lab W), (i, zeroSum lab W)]).run (wrap (sumH S B Q') lo) ((fun _ => {}, fun _ => {}),
      ((((x, true), put (fun _ => none) 0 (some ρ)), []), (fun _ _ => 0, fun _ => [])))).E (fun r =>
      (((twoMsgs i (plainSum lab W) (zeroSum lab W) 1).bind fun m => (rowsOf a Bs).map (· + c * m)).run
        (onAdv (sumN S co B) lo (both (both (dlA S B.cor U u) tgA) ad)) r.2).E fun y =>
        ((reveal i).run (wrap (sumH S B Q') lo) y.2).E fun o => ind (decide (o.1 = some y.1))) = 1 := by
  intro lo
  have ok : B.cor i = false ∧ i ∈ (plainSum (K := K) lab W).r.W ∧ Q' (plainSum lab W) ∧ (plainSum lab W).Ok B := ⟨hi.2, hi.1, hq.1, hb.1, nofun⟩
  have ok' : B.cor i = false ∧ i ∈ (zeroSum (K := K) lab W).r.W ∧ Q' (zeroSum lab W) ∧ (zeroSum lab W).Ok B := ⟨hi.2, hi.1, hq.2, hb.2, nofun⟩
  have nl : ¬ Last B.cor ([] : List (Pt × K)) (plainSum (K := K) lab W).r.W i := fun l => nomatch l j hj.1 hj.2 ne
  have old : ∀ (p : K) (c), paAll K B.cor d (c, put (fun _ => []) (plainSum lab W) [(i, p)]) (i, plainSum lab W) =
      .pure (p, (c, put (fun _ => []) (plainSum lab W) [(i, p)])) := fun p c => by simp [paAll, padsAll, put_self, lookup]
  simp only [lo, asks, E_ask, E_wrap, sumH, if_pos ok, if_pos ok', E_run_map, E_bothL,
    show (plainSum lab W : GReq Pt L K K).r.G = [0] from rfl, show (zeroSum lab W : GReq Pt L K K).r.G = [0] from rfl, readAll,
    E_run_bind, read1, Dl.gH, lH, if_true, E_pure, E_ret, keep0, keep00, Option.map_some, Option.isSome_some, twoMsgs, onAdv, E_map, sumN,
    put_self, put_ne _ _ sums_ne.symm, and_self, E_bothR, E_call]
  rw [paAll_new (by exact nofun), if_neg nl, E_map]
  refine (E_congr _ fun p => ?_).trans hd
  simp only [put_self, put_ne _ _ sums_ne, and_self, if_true, E_run_map, E_bothR, E_call, old, E_map, E_pure, reveal, E_ask, E_wrap,
    E_rowsOf a x ρ _ _ _ _ _ _ Bs ho.1, sumH, E_bothL, paH, onCall, who, read1, Dl.gH, lH, E_ret, keep0, keep00, Option.map_some]
  rw [show (plainSum (K := K) lab W).r.W = W from rfl, show (zeroSum (K := K) lab W).r.W = W from rfl, piece_zero,
    piece_plain i x ρ _ (by simp only [Cache.val, keep0, Option.map_some, Option.getD_some]), _root_.decide_eq_true (by
    have := ho.2 x ρ
    show some x = some (msum K Bs (fun b => a b * S.row 0 x ρ b.2) + c * (1⁻¹ * (piece S co W i (S.row 0 x ρ) + p - (0 + p))))
    congr 1; grind), ind_true]
/-- After the call that creates the record, the parties on the dealer start from a sharing with coins ρ. -/
theorem created {A C : Type} (hU : U.mass = 1) (hu : u ≠ []) (P : Res (Pt × GReq Pt L K K) K A C) (p0 : P.σ) (h0 : P.init = .pure p0) (pre) (T : Prog _ _ K) (post)
    (h : ∀ x ρ, let E := (summers S co B Q').on (((dealerG S B.cor U (lateBorn Pt u)).par (tags B.cor _)).par P)
      (pre.run E.hon ((fun _ => {}, fun _ => {}), ((((x, true), put (fun _ => none) 0 (some ρ)), []), p0))).E (fun r =>
        (T.run E.adv r.2).E fun y => (post.run E.hon y.2).E fun o => ind (decide (o.1 = some y.1))) = 1) :
    ((Prog.ask (.inr (.inr (.inl (.inl (.inr ()))))) fun _ => guessIn pre T post).out
      ((summers S co B Q').on (((dealerG S B.cor U (lateBorn Pt u)).par (tags B.cor _)).par P)).sys).E ind = 1 := by
  rw [E_after, on_init, par_init, par_init, h0]
  refine (E_map (fun s => (s, fun _ => none)) (late Pt u).init _).trans ((E_map (fun x => (x, false)) (unif u) _).trans
    ((E_congr _ fun x => ?_).trans (mass_unif hu)))
  refine (E_pure _ _).trans ((E_pure _ _).trans ?_)
  have e : ∀ G, (((summers S co B Q').on (((dealerG S B.cor U (lateBorn Pt u)).par (tags B.cor _)).par P)).adv
      ((fun _ => {}, fun _ => {}), ((((x, false), fun _ => none), []), p0)) (.inr (.inl (.inl (.inr ()))))).E G =
      U.E fun ρ => G (.inr (.inl (.inl (.inr ()))),
        ((fun _ => {}, fun _ => {}), ((((x, true), put (fun _ => none) 0 (some ρ)), []), p0))) := fun G => by
    rw [on_adv, par_adv, par_adv]
    simp only [onAdv, both, E_map]
    exact dlA_new (S := S) (B := B) (U := U) (u := u) x _
  exact (e _).trans ((E_congr _ fun ρ => h x ρ).trans hU)
theorem pads_dealt (hU : U.mass = 1) (hi : i ∈ W ∧ B.cor i = false) (hj : j ∈ W ∧ B.cor j = false) (ne : j ≠ i)
    (hq : Q' (plainSum lab W)) (hb : B.adm [0] fun v => v 0) (ho : Opens S co B.cor W i Bs a c) (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ)
    (h : Realizes δ (padEngineAll S co B Q' (.pure 0) (dealerG S B.cor U (lateBorn Pt u))) σ ((gbox B Q').on (late Pt u))) :
    1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (created hU hu _ _ rfl (asks [(i, plainSum lab W)]) ((firstMsg i (plainSum lab W) 1).bind fun m =>
    (rowsOf a Bs).map (· + c * m)) (reveal i) fun x ρ => ?_) (gbox_hides_late B Q' σ hn _ (fun r v ⟨⟨k, x⟩, y⟩ => ?_) _ _ i)
  · intro E
    rw [show E.adv = _ from on_adv _ _, par_adv, par_adv]
    exact first_dealt hi hj ne hq hb ho x ρ _
  · cases List.mem_singleton.1 x
    cases List.mem_singleton.1 (y j hj.1 hj.2)
    exact absurd rfl ne
theorem pad_once_dealt {d : Dist K} (hd : d.mass = 1) (hU : U.mass = 1) (hi : i ∈ W ∧ B.cor i = false) (hj : j ∈ W ∧ B.cor j = false)
    (ne : j ≠ i) (hq : Q' (plainSum lab W) ∧ Q' (zeroSum lab W)) (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0)
    (ho : Opens S co B.cor W i Bs a c) (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ)
    (h : Realizes δ ((summers S co B Q').on (((dealerG S B.cor U (lateBorn Pt u)).par (tags B.cor _)).par
      (samePads B.cor d (plainSum lab W)))) σ ((gbox B Q').on (late Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (created hU hu _ _ rfl (asks [(i, plainSum lab W), (i, zeroSum lab W)]) ((twoMsgs i (plainSum lab W) (zeroSum lab W) 1).bind
    fun m => (rowsOf a Bs).map (· + c * m)) (reveal i) fun x ρ => ?_) (gbox_hides_late B Q' σ hn _ (fun r v ⟨⟨k, x⟩, y⟩ => ?_) _ _ i)
  · intro E
    rw [show E.adv = _ from on_adv _ _, par_adv, par_adv]
    exact reuse_dealt hd hi hj ne hq hb ho x ρ _
  · have : r.r.W = W := by simp only [List.mem_cons, List.not_mem_nil, or_false] at x; rcases x with x | x <;> cases x <;> rfl
    have := y j (this ▸ hj.1) hj.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ne, false_and, or_self] at this

section shamir
variable {f : Nat} {pt inv : Pt → K} {bad : List Pt} {B : BoxPar Pt K K} (h : Few f pt inv bad B.cor) (hn : bad.Nodup)
  (hf : bad.length = f) (hc : ∀ j ∈ bad, B.cor j = true) (hW : Big (f + 1) W)
include h hn hf hc hW
/-- The shares of f corrupt parties and the weighted share of some honest member determine the value. -/
theorem shamir_opens : ∃ i ∈ W, B.cor i = false ∧ ∃ Bs a c, Opens (sham f pt inv []) (coOf (sham f pt inv [])) B.cor W i Bs a c := by
  obtain ⟨-, -, k, hk, re⟩ := shamir_sums (L := Unit) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => f) (inv := inv)
    (bad := fun _ => bad) (fun i j e _ => h.dif i j e) (Q' := (· = plainSum () W))
    (fun x q => q ▸ ⟨rfl, hW.1, 0, fun _ _ => rfl, hW.2⟩) _ rfl
  obtain ⟨i, m, o, w⟩ := some_weight (B := B) (co := coOf (sham f pt inv bad)) h.hides hk re
  have w' : coOf (sham f pt inv []) W (i, i) ≠ 0 := fun z => w (by
    show coOf (sham f pt inv []) W (i, i) * _ + 0 = 0
    rw [z]; grind)
  obtain ⟨a, ha⟩ := shamir_recovers (com := fun _ => 0) (deg := fun _ => f) (pt := pt) (inv := inv) (bad := fun _ => []) 0
    (List.nodup_cons.2 ⟨fun x => (by rw [hc i x] at o; cases o), hn⟩ : (i :: bad).Nodup) (fun i _ j _ e => h.dif i j e)
    (by rw [List.length_cons, hf]; exact Nat.le_refl _)
  refine ⟨i, m, o, bad.map fun j => (j, j), a, a (i, i) * (coOf (sham f pt inv []) W (i, i))⁻¹, fun b x => ?_, fun x ρ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 x
    exact ⟨hc j hj, List.mem_singleton.2 rfl⟩
  · have e : a (i, i) * (sham f pt inv []).row 0 x ρ i + msum K (bad.map fun j => (j, j)) (fun b => a b * (sham f pt inv []).row 0 x ρ b.2) = x :=
      ha.row x ρ
    have := Field.mul_inv_cancel w'
    show _ + _ * (coOf (sham f pt inv []) W (i, i) * (sham f pt inv []).row 0 x ρ i + 0) = x
    grind
variable {a b : Pt} (ha : a ∈ W ∧ B.cor a = false) (hb : b ∈ W ∧ B.cor b = false) (ne : a ≠ b) {w : List K} (hw : w ≠ [])
  (hu : u.Nodup) (hu' : u ≠ [])
include ha hb ne hw hu hu'
omit h hn hf hc hW hw hu hu' in
theorem other (i : Pt) : ∃ j, (j ∈ W ∧ B.cor j = false) ∧ j ≠ i :=
  if e : a = i then ⟨b, hb, fun x => ne (e.trans x.symm)⟩ else ⟨a, ha, e⟩
/-- **Sums on the ordinary dealer need pads.** Shamir shares of degree f, f corrupt parties and two honest members in W: with pads
that are 0 the first honest message reveals the value. -/
theorem pads_needed_dealer (hq : Q' (plainSum lab W)) (adm : B.adm [0] fun v => v 0) {δ : Rat} (σ)
    (r : Realizes δ (padEngineAll (sham f pt inv []) (coOf (sham f pt inv [])) B Q' (.pure 0)
      (ordinary f pt inv B.cor w (lateBorn Pt u))) σ ((gbox B Q').on (late Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ :=
  let ⟨i, m, o, _, _, _, k⟩ := shamir_opens h hn hf hc hW
  let ⟨_, hj, nj⟩ := other ha hb ne i
  pads_dealt (coins_mass (mass_unif hw) f) ⟨m, o⟩ hj nj hq adm k hu hu' σ r
/-- **A pad serves one request, on the ordinary dealer.** If the pads of one request are given out again for another, the two
messages of one honest member reveal the value. -/
theorem pad_once_needed_dealer {d : Dist K} (hd : Flat K d) (hq : Q' (plainSum lab W) ∧ Q' (zeroSum lab W))
    (adm : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {δ : Rat} (σ)
    (r : Realizes δ ((summers (sham f pt inv []) (coOf (sham f pt inv [])) B Q').on
      (((ordinary f pt inv B.cor w (lateBorn Pt u)).par (tags B.cor _)).par (samePads B.cor d (plainSum lab W)))) σ
      ((gbox B Q').on (late Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ :=
  let ⟨i, m, o, _, _, _, k⟩ := shamir_opens h hn hf hc hW
  let ⟨_, hj, nj⟩ := other ha hb ne i
  pad_once_dealt hd.mass (coins_mass (mass_unif hw) f) ⟨m, o⟩ hj nj hq adm k hu hu' σ r
end shamir

end Frm.Mut
