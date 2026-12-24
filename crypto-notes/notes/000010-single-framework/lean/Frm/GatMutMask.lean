import Frm.GatMutPads
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum
set_option linter.unusedSectionVars false
variable {Pt K L M U : Type}

section read
variable {Pb X σ : Type} {st : SS σ Pt Pb X} {z : σ} {w : Nat → Pb × X}
def Has (w : Nat → Pb × X) (c : Cache Pb X) : Prop := ∀ g y, c g = some y → y = w g
theorem Has.keep {c : Cache Pb X} (h : Has w c) (g : Nat) : Has w (c.keep g (w g)) ∧ c.keep g (w g) g = some (w g) := by
  have t : Has w (c.keep g (w g)) := fun a y e => by
    unfold Cache.keep at e; split at e
    · exact h a y e
    · by_cases k : a = g
      · subst k; rw [put_self] at e; exact (Option.some.inj e).symm
      · rw [put_ne _ _ k] at e; exact h a y e
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (keep_some c g (w g))
  exact ⟨t, by rw [e, t g y e]⟩
theorem Has.read (hs : ∀ i g G, (st z (i, g)).E G = G (some (w g), z)) {c : Cache Pb X} (h : Has w c) (i : Pt) (g : Nat) (G) :
    ((read1 c i g).run st z).E G = G ((some (w g).1, c.keep g (w g)), z) := by
  simp only [read1, E_ask, hs, E_ret, (h.keep g).2, Option.map_some]
end read

variable [Field K] [Mod K M] {D : Dist U} {d : Dist K} (V : Cover K U M D d) (γ : GReq Pt L K K → Nat) (B : BoxPar Pt K K)
  (Q' : GReq Pt L K K → Prop)
/-- The sum among W that opens record 0 under the claim 0 = y. -/
def claimSum (lab : L) (W : List Pt) (y : K) : GReq Pt L K K := ⟨⟨lab, W, [0], fun v => v 0⟩, [(fun _ => 0, y)], true⟩
/-- The parties of gater, who do not remember the masks they have used. -/
noncomputable def forgetful : Proto (GH Pt L K K) (BB K K) Empty Empty (GH Pt (GReq Pt L K K × Bool) (K × M) K) (BB K K) :=
  { gater V γ B Q' with hon := fun _ q => (gater V γ B Q').hon (fun _ _ => none) q }
/-- The honest members of W ask for r. -/
def allAsk (r : GReq Pt L K K) : List (Pt × GReq Pt L K K) := (r.r.W.filter fun i => !B.cor i).map (·, r)
/-- Look at two sums and combine them by f. -/
def twoLooks (y y' : LReq Pt L K M K) (f : K → K → K) : Prog (CA Pt L K M K Empty) (CC Pt L K M K Empty) K :=
  .ask (.inr (.inl (.inr (.look y)))) fun a => .ask (.inr (.inl (.inr (.look y')))) fun a' => .ret (match a, a' with
    | .inr (.inl (.inr (.val (some s)))), .inr (.inl (.inr (.val (some s')))) => f s s' | _, _ => 0)

abbrev Us (Pt L K : Type) := Pt → Nat → Option (GReq Pt L K K)
variable {Q₂ : LReq Pt L K M K → Prop} {rs : Us Pt L K → Us Pt L K} {l0 : List (Pt × GReq Pt L K K)}
def From (l0 : List (Pt × GReq Pt L K K)) (s : Us Pt L K) : Prop := ∀ i g y, s i g = some y → (i, y) ∈ l0
theorem from_put {s : Us Pt L K} (f : From l0 s) {i r} (m : (i, r) ∈ l0) :
    From l0 (if r.gate = true ∧ s i (γ r) = none then put s i (put (s i) (γ r) (some r)) else s) := by
  split
  · intro j g y e
    by_cases k : j = i
    · subst k; rw [put_self] at e
      by_cases k' : g = γ r
      · subst k'; rw [put_self] at e; cases e; exact m
      · rw [put_ne _ _ k'] at e; exact f _ _ _ e
    · rw [put_ne _ _ k] at e; exact f _ _ _ e
  · exact f
theorem src_read (u : U) (x : K) (i : Pt) (g : Nat) (G) :
    (mH sH (em V) (u, x) (i, g)).E G = G (some (x, (x, V.cov u g)), (u, x)) := by
  simp only [mH, sH, if_true, E_map, E_pure, Option.map_some]
theorem run_gate (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b)) (hr : ∀ s, From l0 s → From l0 (rs s) ∧ ∀ e ∈ l0, Live γ (rs s e.1) e.2)
    (ho : ∀ e ∈ l0, (B.cor e.1 = false ∧ e.1 ∈ e.2.r.W ∧ Q' e.2 ∧ e.2.Ok B) ∧ e.2.r.G = [0]) (u : U) (x : K) :
    ∀ (l : List (Pt × GReq Pt L K K)), (∀ e ∈ l, e ∈ l0) → ∀ (s : Us Pt L K) (b : BSt Pt K (LL Pt L K K) (K × M) K) (gl : GL Pt (LL Pt L K K) (K × M) K),
    From l0 s → Has (fun g => (x, (x, V.cov u g))) b.c → ∃ s' b' gl', Has (fun g => (x, (x, V.cov u g))) b'.c ∧
      (l ≠ [] ∨ (b.c 0).isSome → (b'.c 0).isSome) ∧ (∀ y, y ∈ gl ∨ (∃ e ∈ l, y = (e.1, tr V γ e.2 true)) → y ∈ gl') ∧
      ∀ G, ((asks l).run (wrap (fun s q => gtH V γ B Q' (rs s) q) (wrap (gxH (bc V B) Q₂) (mH sH (em V)))) (s, ((b, gl), (u, x)))).E G =
        G ((), (s', ((b', gl'), (u, x))))
  | [], _, s, b, gl, _, h => ⟨s, b, gl, h, fun o => o.resolve_left fun n => n rfl, fun _ o => o.resolve_right nofun, fun _ => E_ret _ _ _ _⟩
  | (i, r) :: l, m, s, b, gl, f, h => by
    have m0 := m _ (List.mem_cons_self ..)
    obtain ⟨ok, g0⟩ := ho _ m0
    have lv : Live γ (rs s i) r := (hr s f).2 _ m0
    dsimp only at ok g0
    obtain ⟨s', b', gl', a1, a2, a3, a4⟩ := run_gate h2 hr ho u x l (fun e he => m e (List.mem_cons_of_mem _ he))
      (if r.gate = true ∧ rs s i (γ r) = none then put (rs s) i (put (rs s i) (γ r) (some r)) else rs s)
      { b with c := b.c.keep 0 (x, (x, V.cov u 0)) } ((i, tr V γ r true) :: gl) (from_put γ (hr s f).1 m0) (h.keep 0).1
    refine ⟨s', b', gl', a1, fun _ => a2 (.inr (keep_some _ _ _)), fun y o => a3 y ?_, fun G => ?_⟩
    · rcases o with o | ⟨e, he, rfl⟩
      · exact .inl (List.mem_cons_of_mem _ o)
      · rcases List.mem_cons.1 he with rfl | he
        · exact .inl (List.mem_cons_self ..)
        · exact .inr ⟨e, he, rfl⟩
    · have ok' : (bc V B).cor i = false ∧ i ∈ (tr V γ r true).r.W ∧ Q₂ (tr V γ r true) ∧ (tr V γ r true).Ok (bc V B) :=
        ⟨ok.1, ok.2.1, h2 _ _ ok.2.2.1 ok.2.2.2, trivial, nofun⟩
      simp only [asks, E_ask, E_wrap, gtH, gater, if_pos ok, decide_eq_true lv, E_run_map, E_call, gxH_r, if_pos ok',
        show (tr V γ r true).r.G = [0] from g0, readAll, E_run_bind, h.read (src_read V u x), Option.isSome_some, if_true, E_ret]
      exact a4 G
theorem mem_allAsk {r : GReq Pt L K K} {e} : e ∈ allAsk B r ↔ e.2 = r ∧ e.1 ∈ r.r.W ∧ B.cor e.1 = false := by
  simp only [allAsk, List.mem_map, List.mem_filter, Bool.not_eq_true']
  exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨rfl, h⟩, fun ⟨a, b⟩ => ⟨_, b, a ▸ rfl⟩⟩
variable {lab lab' : L} {W W' : List Pt} {y y' : K}
theorem two_run (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b))
    (hr : ∀ s, From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) s →
      From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) (rs s) ∧
      ∀ e ∈ allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'), Live γ (rs s e.1) e.2)
    (q : Q' (claimSum lab W y) ∧ γ (claimSum lab W y) = 0) (q' : Q' (claimSum lab' W' y') ∧ γ (claimSum lab' W' y') = 0)
    (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i i' : Pt} (hi : i ∈ W ∧ B.cor i = false) (hi' : i' ∈ W' ∧ B.cor i' = false)
    {f : K → K → K} (u : U) (x : K) (hf : f (x + V.mul (V.cov u 0) [0 + neg K y]) (x + V.mul (V.cov u 0) [0 + neg K y']) = x) :
    let lo := wrap (gxH (bc V B) Q₂) (mH sH (em V))
    ((asks (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'))).run (wrap (fun s q => gtH V γ B Q' (rs s) q) lo)
      (fun _ _ => none, ((⟨fun _ => none, [], []⟩, []), (u, x)))).E (fun r =>
      ((twoLooks (tr V γ (claimSum lab W y) true) (tr V γ (claimSum lab' W' y') true) f).run
        (onAdv gtN lo (onAdv (gxN (bc V B) Q₂) (mH sH (em V)) (mA sA))) r.2).E fun z =>
        ((reveal i).run (wrap (fun s q => gtH V γ B Q' (rs s) q) lo) z.2).E fun o => ind (decide (o.1 = some z.1))) = 1 := by
  intro lo
  have ok : ∀ {lab : L} {W y}, (claimSum lab W y).Ok B := ⟨hb.1, fun c m => by cases List.mem_singleton.1 m; exact hb.2⟩
  obtain ⟨s, b, gl, a1, a2, a3, a4⟩ := run_gate V γ B Q' h2 hr (fun e m => by
    rcases List.mem_append.1 m with m | m <;> obtain ⟨e1, e2, e3⟩ := (mem_allAsk B).1 m <;> rw [e1]
    · exact ⟨⟨e3, e2, q.1, ok⟩, rfl⟩
    · exact ⟨⟨e3, e2, q'.1, ok⟩, rfl⟩) u x _ (fun _ m => m) (fun _ _ => none) ⟨fun _ => none, [], []⟩ [] nofun nofun
  have m1 : ∀ j ∈ W, B.cor j = false → (j, tr V γ (claimSum lab W y) true) ∈ gl := fun j a c =>
    a3 _ (.inr ⟨(j, _), List.mem_append_left _ ((mem_allAsk B).2 ⟨rfl, a, c⟩), rfl⟩)
  have m2 : ∀ j ∈ W', B.cor j = false → (j, tr V γ (claimSum lab' W' y') true) ∈ gl := fun j a c =>
    a3 _ (.inr ⟨(j, _), List.mem_append_right _ ((mem_allAsk B).2 ⟨rfl, a, c⟩), rfl⟩)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (a2 (.inl (List.ne_nil_of_mem
    (List.mem_append_left _ ((mem_allAsk B (e := (i, _))).2 ⟨rfl, hi⟩)))))
  have v0 : b.c.val (bc V B).x0 0 = (x, V.cov u 0) := by simp only [Cache.val, hw, a1 0 w hw, Option.map_some, Option.getD_some]
  simp only [lo, a4, twoLooks, E_ask, onAdv, E_map, E_wrap, gxN_look, E_ret]
  rw [if_pos ⟨⟨⟨i, m1 i hi.1 hi.2⟩, m1⟩, nofun⟩, if_pos ⟨⟨⟨i', m2 i' hi'.1 hi'.2⟩, m2⟩, nofun⟩]
  simp only [reveal, E_ask, E_wrap, gtH, gater, E_run_map, E_call, gxH_l, bxH_info, a1.read (src_read V u x), E_ret, tr, if_true,
    q.2, q'.2, v0]
  exact congrArg ind (_root_.decide_eq_true (congrArg some (hf.symm.trans (by simp only [claimSum, errs, if_true, v0]; rfl))))
theorem false_claims (hy : y ≠ 0) (hy' : y' ≠ 0) (r : GReq Pt L K K) (v : Nat → K)
    (h : AllAsked B.cor (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) r) : r.gate = true ∧ ¬ Holds r.chk v := by
  obtain ⟨⟨j, m⟩, -⟩ := h
  rcases List.mem_append.1 m with m | m <;> obtain ⟨e, -⟩ := (mem_allAsk B).1 m <;> dsimp only at e <;> subst e
  · exact ⟨rfl, fun k => hy (k _ (List.mem_singleton.2 rfl)).symm⟩
  · exact ⟨rfl, fun k => hy' (k _ (List.mem_singleton.2 rfl)).symm⟩
noncomputable def gaterBy (rs : Us Pt L K → Us Pt L K) :
    Proto (GH Pt L K K) (BB K K) Empty Empty (GH Pt (GReq Pt L K K × Bool) (K × M) K) (BB K K) :=
  ⟨Us Pt L K, fun _ _ => none, fun s q => gtH V γ B Q' (rs s) q, gtN⟩
theorem gate_leak (hD : D.mass = 1) (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b))
    (hr : ∀ s, From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) s →
      From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) (rs s) ∧
      ∀ e ∈ allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'), Live γ (rs s e.1) e.2)
    (q : Q' (claimSum lab W y) ∧ γ (claimSum lab W y) = 0) (q' : Q' (claimSum lab' W' y') ∧ γ (claimSum lab' W' y') = 0)
    (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i i' : Pt} (hi : i ∈ W ∧ B.cor i = false) (hi' : i' ∈ W' ∧ B.cor i' = false)
    (hy : y ≠ 0) (hy' : y' ≠ 0) {f : K → K → K}
    (hf : ∀ m, D.Supp m → ∀ x, f (x + V.mul (V.cov m 0) [0 + neg K y]) (x + V.mul (V.cov m 0) [0 + neg K y']) = x)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ)
    (h : Realizes δ ((gaterBy V γ B Q' rs).on ((qbox B.cor (B.x0, V.m0) Q₂).on (covered V (secret Pt u)))) σ
      ((gbox B Q').on (secret Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine leak h (T := guessIn (asks (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')))
    (twoLooks (tr V γ (claimSum lab W y) true) (tr V γ (claimSum lab' W' y') true) f) (reveal i)) ?_
    (gbox_hides B Q' σ hn _ (false_claims B hy hy') _ i)
  rw [E_guess, on_init, on_init]
  refine (E_bind D _ _).trans ((E_congr_supp fun m hm => (E_map _ (secret Pt u).init _).trans (secret_one hu fun x => ?_)).trans hD)
  rw [on_adv, on_adv]
  exact two_run V γ B Q' h2 hr q q' hb hi hi' m x (hf m hm x)
theorem solve (hV : Bilinear (X := K) V) (h1 : y ≠ 1) (a : M) (x : K) :
    (1 - y)⁻¹ * ((x + V.mul a [0 + neg K y]) - y * (x + V.mul a [0 + neg K 1])) = x := by
  have z := V.zero a [0] fun _ m => List.mem_singleton.1 m
  have e' : V.mul a [0 + y * (0 + neg K 1)] = V.mul a [0] + y * V.mul a [0 + neg K 1] :=
    hV.2 [(fun _ => 0, 0)] a (fun _ => 0) (fun _ => 0 + neg K 1) y
  have n : (0 : K) + y * (0 + neg K 1) = 0 + neg K y := by show (0 : K) + y * (0 + -1 * 1) = 0 + -1 * y; grind
  rw [n, z] at e'
  have := Field.mul_inv_cancel (a := 1 - y) fun k => h1 (by grind)
  show (1 - y)⁻¹ * ((x + V.mul a [0 + neg K y]) - y * (x + V.mul a [0 + neg K 1])) = x
  rw [e']; show (1 - y)⁻¹ * ((x + (0 + y * V.mul a [0 + neg K 1])) - y * (x + V.mul a [0 + neg K 1])) = x
  grind
theorem apart (hW : ∀ j ∈ W, j ∈ W' → B.cor j = true) {s} (f : From (allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y')) s) :
    ∀ e ∈ allAsk B (claimSum lab W y) ++ allAsk B (claimSum lab' W' y'), Live γ (s e.1) e.2 := fun e m _ z k => by
  rcases List.mem_append.1 m with a | a <;> rcases List.mem_append.1 (f _ _ _ k) with b | b <;>
    obtain ⟨a1, a2, a3⟩ := (mem_allAsk B).1 a <;> obtain ⟨b1, b2, -⟩ := (mem_allAsk B).1 b
  · exact b1.trans a1.symm
  · rw [hW _ a2 b2] at a3; cases a3
  · rw [hW _ b2 a2] at a3; cases a3
  · exact b1.trans a1.symm
/-- **The mask has to be hidden.** With a fixed mask, a conditional sum reveals the value under a false claim: every simulator errs by at least 1 − 1/|u|. -/
theorem mask_hidden_needed {m : U} (V : Cover K U M (.pure m) d) {Q₂ : LReq Pt L K M K → Prop} (h2 : ∀ x b, Q' x → x.Ok B → Q₂ (tr V γ x b))
    (q : Q' (claimSum lab W y) ∧ γ (claimSum lab W y) = 0) (hb : B.adm [0] (fun v => v 0) ∧ B.adm [0] fun _ => 0) {i : Pt}
    (hi : i ∈ W ∧ B.cor i = false) (h0 : y ≠ 0) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ)
    (h : Realizes δ ((gater V γ B Q').on ((qbox B.cor (B.x0, V.m0) Q₂).on (covered V (secret Pt u)))) σ
      ((gbox B Q').on (secret Pt u))) : 1 - (u.length : Rat)⁻¹ ≤ δ :=
  gate_leak V γ B Q' (rs := id) (mass_pure m) h2 (fun s f => ⟨f, fun e m _ z k => by
      rcases List.mem_append.1 m with a | a <;> rcases List.mem_append.1 (f _ _ _ k) with b | b <;>
        exact ((mem_allAsk B).1 b).1.trans ((mem_allAsk B).1 a).1.symm⟩) q q hb hi hi h0 h0
    (f := fun s _ => s - V.mul (V.cov m 0) [0 + neg K y]) (fun _ k x => by cases supp_pure k; show x + _ - _ = x; grind) hn hu σ h

end Frm.Mut
