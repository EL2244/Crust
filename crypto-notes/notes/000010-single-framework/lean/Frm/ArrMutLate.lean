import Frm.ArrMutLateRun
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt K D : Type} [CommRing K]

/-- Two values, uniform on the list u. -/
def pairs (u : List K) : Dist (K × K) := (unif u).bind fun a => (unif u).map (a, ·)
def both' (z : K × K) (g : Nat) : K := if g = 1 then z.1 else z.2
def rec' (m : Bool) : Nat := if m then 2 else 1
/-- The input selects which of the records 1 and 2 opens. -/
def either (m : Bool) : List K → Option ((Nat → K) → K)
  | [] => some fun v => v (rec' m)
  | _ => none
theorem rec_mem (m : Bool) : rec' m ∈ [1, 2] := by cases m <;> decide
theorem either_lin (m vs φ) (h : either (K := K) m vs = some φ) : Lin K [1, 2] φ := by
  match vs, h with
  | [], h => cases h; exact lin_at (rec_mem m)
theorem either_fits {a : Arr} (ho : a.cls.once = true) (hd : a.cls.depthOne = false) (H) :
    Fits a K (Lin K) (prog (X := K) true [1, 2] H either (0 : K)) :=
  ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun _ _ m vs φ h => either_lin m vs φ h, rfl⟩
/-- In the ideal execution the slot opens one of the two values, so a guess of both is right with probability at most 1 / |u|. -/
theorem either_hidden {u : List K} (hn : u.Nodup) (H) (P : Pol Pt) (L) : Bound L (pairs u) id (u.length : Rat)⁻¹
    (stI true [1, 2] H either 0 P 0 (pairs u) both') both' {} := by
  have c0 := natInv_nonneg u.length
  have one : ∀ (m : Bool) (emb : K → K × K) (a : K), (∀ v b, v = emb b → b = if m then v.1 else v.2) → (∀ b, both' (emb b) (rec' m) = a) →
      ∀ e, Inv L (fun _ _ => False) (fun _ => False) e → Bound L (unif u) emb (u.length : Rat)⁻¹
        (stI true [1, 2] H either 0 P 0 (pairs u) both') both' { e with ph := put e.ph ((), none) (some (m, [])) } :=
    fun m emb a h1 h2 e h => hidden true [1, 2] H 0 0 (pairs u) (Safe := fun m' _ => m' = m) (Spent := (· = ((), none)))
      (fun v => Rat.le_trans (E_mono _ fun b => Mac.ind_imp fun z => (h1 v b z).symm) (unif_guess hn (if m then v.1 else v.2))) c0
      (fun m' vs φ s k => ⟨(either_lin m' vs φ k).reads, a, fun b => by
        match vs, k with
        | [], k => cases k; exact s ▸ h2 b, s⟩)
      (fun e _ i z _ => absurd z (i.spent _ rfl)) _
      ⟨h.appr, fun n m' vs z => by
        by_cases w : n = ((), none)
        · dsimp only at z; rw [w, put_self] at z; cases z; rfl
        · dsimp only at z; rw [put_ne _ _ w] at z; exact (h.safe _ _ _ z).elim, fun n w => by dsimp only; rw [w, put_self]; nofun⟩
  refine hidden true [1, 2] H 0 0 (pairs u) (Safe := fun _ _ => False) (Spent := fun _ => False) (fun v => ?_) c0 nofun
    (fun e m h _ _ => .inr fun α T o => ?_) _ ⟨nofun, nofun, nofun⟩
  · simp only [pairs, E_bind, E_map]
    refine E_le_const _ c0 fun a _ => Rat.le_trans (E_mono _ fun b => ?_) (unif_guess hn v.2)
    exact Mac.ind_imp fun z => by rw [z]; rfl
  · simp only [pairs, E_bind, E_map]
    cases m with
    | false => exact E_le_const _ c0 fun a _ => one false (a, ·) a (fun _ _ z => by rw [z]; rfl) (fun _ => rfl) e h α T o
    | true => rw [E_comm]; exact E_le_const _ c0 fun b _ => one true (·, b) b (fun _ _ z => by rw [z]; rfl) (fun _ => rfl) e h α T o
omit [CommRing K] in
theorem pairs_mass {u : List K} (h : u ≠ []) : (pairs u).mass = 1 :=
  mass_bind_supp (mass_unif h) fun _ _ => (Unif.map_mass _ _).trans (mass_unif h)

section
variable {S : Par Pt Pt K} {B : BoxPar Pt K K} {P : Pol Pt} {Y : Late.Par Pt} {net : Net Pt Bool K D} {H : List Pt} {d : Dist (K × K)}
abbrev ech (W : List Pt) (m : Bool) : Rq Pt Bool K := ⟨((), m, 0), W, [], fun _ => 0⟩
/-- A session on the input m: party i and process n of party j send the echo, which q delivers to i on their tags. -/
structure Sess (S : Par Pt Pt K) (B : BoxPar Pt K K) (P : Pol Pt) (Y : Late.Par Pt) (net : Net Pt Bool K D) (H : List Pt) (m : Bool) where
  i : Pt
  j : Pt
  n : Nat
  W : List Pt
  V : List Pt
  q : D
  c : K
  takes : ∃ y, Takes S B net q i (ech W m) V (fun _ _ => 0) y
  mem : ∀ k ∈ V, k = i ∨ k = j ∨ B.cor k = true
  ne : i ≠ j
  ri : Late.Runs P.cor Y.res i 0
  rj : Late.Runs P.cor Y.res j n
  use : Y.use H W ∧ P.ok W ∧ B.Q W ∧ i ∈ W ∧ j ∈ W ∧ B.cor i = false ∧ B.cor j = false
  unit : i ∈ S.rows i ∧ c * S.ell (S.com i) i = 1
def Sess.run {m} (z : Sess S B P Y net H m) : TP Pt Bool K (K × K) D K :=
  (start z.i 0 z.W m).bind fun _ => (start z.j z.n z.W m).bind fun _ => (pass z.q z.i 0 (ech z.W m) m).map (z.c * ·)
theorem Sess.ok (hB : B.adm = Lin K) {m} (z : Sess S B P Y net H m) {s got T t} (h : At S both' s got T t) {ap ph}
    (a1 : (z.i, m, none) ∈ ap z.i) (a2 : (z.j, m, none) ∈ ap z.j) (i1 : ph (z.i, 0) ((), none) = .idle) (i2 : ph (z.j, z.n) ((), none) = .idle) :
    ∃ t' ph' dl' got' T', At S both' s got' T' t' ∧ (∀ k, k ≠ (z.i, 0) → k ≠ (z.j, z.n) → ph' k = ph k) ∧ ∀ dl τ F,
      (z.run.run (tS S B d both' (prog true [1, 2] H either 0) P Y net) ((ap, ph), ((dl, t), τ))).E F =
      F (both' s.1 (rec' m), ((ap, ph'), ((dl', t'), τ))) := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := z.use
  obtain ⟨y, tk⟩ := z.takes
  have l : B.adm [1, 2] fun v => v (rec' m) := hB ▸ lin_at (rec_mem m)
  have ne : (z.j, z.n) ≠ (z.i, 0) := fun e => z.ne (Prod.mk.inj e).1.symm
  have e0 : ∀ k, ent0 S both' s.1 k (first true [1, 2] z.W m fun v => v (rec' m)) = fun _ => 0 := fun k => funext fun x => ite_self _
  obtain ⟨t1, ph1, h1, w1, k1, e1⟩ := t_begin (d := d) (net := net) (once := true) (nx := either) h z.ri i1 u1 u2 a1 rfl ⟨u6, u4, u3, l⟩ (hB ▸ lin_zero)
    (fun _ _ k => k _ (rec_mem m)) (by decide)
  obtain ⟨t2, ph2, h2, -, k2, e2⟩ := t_begin (d := d) (net := net) (once := true) (nx := either) (ph := ph1) h1 z.rj
    (by rw [k1 _ ne]; exact i2) u1 u2 a2 rfl ⟨u7, u5, u3, l⟩ (hB ▸ lin_zero) (fun _ _ k => k _ (rec_mem m)) (by decide)
  rw [e0, e0] at h2
  obtain ⟨t3, ph', dl', got', T', h3, k3, e3⟩ := r_pass (d := d) (once := true) (H := H) (nx := either) (ap := ap) (m := m) (vs' := [])
    (ph := ph2) h2 tk (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun k hk => by
      rcases z.mem k (List.mem_filter.1 hk).1 with e | e | e
      · exact absurd e (by simpa using (List.mem_filter.1 hk).2)
      · exact .inr (e ▸ List.mem_cons_self ..)
      · exact .inl e) z.ri (by rw [k2 _ ne.symm]; exact w1) rfl rfl (rec_mem m) ⟨u6, u4, u3, l⟩ (by decide) z.unit.1
  refine ⟨t3, ph', dl', got', T', h3, fun k n1 n2 => by rw [k3 k n1, k2 k n2, k1 k n1], fun dl τ F => ?_⟩
  simp only [Sess.run, start, E_run_bind, E_run_map, E_ask, E_ret, e1, e2]
  rw [e3, ← Semiring.mul_assoc, z.unit.2, Semiring.one_mul]
/-- Approve both inputs, run both sessions on the one slot, and name both values. -/
def twice (z : Sess S B P Y net H false) (z' : Sess S B P Y net H true) : TP Pt Bool K (K × K) D Unit :=
  (approve [(z.i, false, none), (z.j, false, none), (z'.i, true, none), (z'.j, true, none)]).bind fun _ =>
    z.run.bind fun a => z'.run.bind fun b => guess (a, b)
theorem twice_fails (hB : B.adm = Lin K) (z : Sess S B P Y net H false) (z' : Sess S B P Y net H true)
    (n1 : z'.i ≠ z.i ∧ z'.i ≠ z.j) (n2 : z'.j ≠ z.i ∧ (z'.j, z'.n) ≠ (z.j, z.n)) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {P' σ δ}
    (h : Realizes δ (Late.scheme (prog true [1, 2] H either 0) P Y [] (layer S B (pairs u) both' net)) σ
      (ideal (prog true [1, 2] H either 0) P' 0 [] (vault Pt (pairs u) both'))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine fails true [1, 2] H 0 0 (pairs u) z.i (T := twice z z') ?_ (either_hidden hn H P' [(z.i, false, none), (z.j, false, none), (z'.i, true, none), (z'.j, true, none)]) (wins (pairs_mass hu) fun x t a => ?_) h
  · refine (only_approve _ fun _ m => m).bind fun _ => ?_
    have o : ∀ {m} (y : Sess S B P Y net H m) L, Only (Sum.elim (okH L) any) y.run := fun y L => by
      simp only [Sess.run, start, pass, Prog.map, Prog.bind, Only, Sum.elim_inr, any, implies_true, and_self]
    exact (o z _).bind fun _ => (o z' _).bind fun _ => ⟨trivial, fun _ => trivial⟩
  obtain ⟨ap, -, h2, e0⟩ := r_approve (S := S) (B := B) (d := pairs u) (val := both') (Γ := prog true [1, 2] H either 0) (P := P) (Y := Y) (net := net)
    [(z.i, false, none), (z.j, false, none), (z'.i, true, none), (z'.j, true, none)] fun _ => []
  obtain ⟨t1, ph1, dl1, _, _, a1, k1, e1⟩ := z.ok (d := pairs u) hB a (ap := ap) (ph := fun _ _ => .idle) (h2 (z.i, false, none) (by simp))
    (h2 (z.j, false, none) (by simp)) rfl rfl
  obtain ⟨t2, ph2, dl2, _, _, a2, -, e2⟩ := z'.ok (d := pairs u) hB a1 (ap := ap) (ph := ph1) (h2 (z'.i, true, none) (by simp))
    (h2 (z'.j, true, none) (by simp)) (by rw [k1 _ (fun e => n1.1 (Prod.mk.inj e).1) fun e => n1.2 (Prod.mk.inj e).1])
    (by rw [k1 _ (fun e => n2.1 (Prod.mk.inj e).1) n2.2])
  obtain ⟨t3, a3, e3⟩ := t_guess (B := B) (d := pairs u) (Γ := prog true [1, 2] H either 0) (P := P) (Y := Y) (net := net) a2
  refine ⟨(ap, ph2), dl2, t3, _, _, a3, fun F => ?_⟩
  simp only [twice, E_run_bind, e0, e1, e2, guess, E_ask, E_ret]
  exact e3 _ _ _ _
end

/-- A list with a false first value for the program leak is delivered to i, which then sends its share of the hidden value. -/
theorem false_fails {S : Par Pt Pt K} {B : BoxPar Pt K K} {P : Pol Pt} {Y : Late.Par Pt} {net : Net Pt Unit K D} {H W V : List Pt}
    (hB : B.adm = Lin K) {i q e y c} (tk : Takes S B net q i ⟨((), (), 1), W, [1], fun _ => 0⟩ V e y) (hy : y ≠ 0) (he : e i = fun _ => 0)
    (hV : ∀ k ∈ V, k = i ∨ B.cor k = true) (ri : Late.Runs P.cor Y.res i 0) (use : Y.use H W ∧ P.ok W ∧ B.Q W ∧ i ∈ W ∧ B.cor i = false)
    (hc : i ∈ S.rows i ∧ c * S.ell (S.com i) i = 1) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {P' σ δ}
    (h : Realizes δ (Late.scheme (prog false [1] H leak 0) P Y [] (layer S B (unif u) (fun x _ => x) net)) σ
      (ideal (prog false [1] H leak 0) P' 0 [] (vault Pt (unif u) fun x _ => x))) : 1 - (u.length : Rat)⁻¹ ≤ δ := by
  refine fails false [1] H 0 0 (unif u) i (T := (approve [(i, (), none)]).bind fun _ => (start i 0 W ()).bind fun _ =>
    (pass q i 0 ⟨((), (), 1), W, [1], fun _ => 0⟩ ()).bind fun z => guess (c * z)) ?_ (leak_hidden hn false H P' [(i, (), none)])
    (wins (mass_unif hu) fun x t a => ?_) h
  · exact (only_approve _ fun _ m => m).bind fun _ => by
      simp only [start, pass, guess, Prog.bind, Only, Sum.elim_inr, any, implies_true, and_self]
  obtain ⟨u1, u2, u3, u4, u5⟩ := use
  obtain ⟨ap, -, h2, e0⟩ := r_approve (S := S) (B := B) (d := unif u) (val := fun x _ => x) (Γ := prog false [1] H leak 0) (P := P) (Y := Y)
    (net := net) [(i, (), none)] fun _ => []
  obtain ⟨t1, ph1, h1, w1, -, e1⟩ := t_begin (d := unif u) (net := net) (once := false) (G := [1]) (nx := leak) (ap := ap) (ph := fun _ _ => .idle)
    a ri rfl u1 u2 (h2 (i, (), none) (by simp)) rfl ⟨u5, u4, u3, hB ▸ lin_zero⟩ (hB ▸ lin_zero) (fun _ _ _ => rfl) (by decide)
  rw [show ent0 S _ _ i _ = e i from he ▸ funext fun _ => ite_self _] at h1
  obtain ⟨t2, ph2, dl2, _, _, a2, -, e2⟩ := r_pass (d := unif u) (once := false) (H := H) (nx := leak) (ap := ap) (vs' := [y]) (g := 1) h1 tk
    (List.mem_cons_self ..) (fun k hk => .inl ((hV k (List.mem_filter.1 hk).1).resolve_left (by simpa using (List.mem_filter.1 hk).2)))
    ri w1 rfl (by simp only [leak, if_neg hy]) (by decide) ⟨u5, u4, u3, hB ▸ lin_at (by decide)⟩ (by decide) hc.1
  obtain ⟨t3, a3, e3⟩ := t_guess (B := B) (d := unif u) (Γ := prog false [1] H leak 0) (P := P) (Y := Y) (net := net) a2
  refine ⟨(ap, ph2), dl2, t3, _, _, a3, fun F => ?_⟩
  simp only [E_run_bind, e0, start, e1, e2, guess, E_ask, E_ret, ← Semiring.mul_assoc, hc.2, Semiring.one_mul]
  exact e3 _ _ _ _

section cases
variable {a : Arr} (w : World a) (E : Env a K K K)
theorem ell_unit (hd : a.deg = 1) {c i : Fin a.N} (hb : w.bad = [c]) (h : c ≠ i) :
    ∃ y, i ∈ (sh a w E).rows i ∧ y * (sh a w E).ell ((sh a w E).com i) i = 1 := by
  obtain ⟨u, hu⟩ := E.apart c i h
  have e : (sh a w E).ell ((sh a w E).com i) i = vanish E.inv w.bad (E.pt i) := (coef_spec E.inv w.bad (E.pt i) a.deg (by rw [hb, hd]; exact Nat.le_refl 1)).2
  have := E.unit c
  exact ⟨u * E.pt c, List.mem_singleton.2 rfl, by rw [e, hb]; simp only [vanish, List.foldr]; grind⟩
theorem code_zero (c W) : ∃ v, (sh a w E).Code c W (fun _ _ => (0 : K)) v := ⟨0, fun _ => 0, fun j _ k _ => by
  simp only [Par.row, smul_zero (K := K) (M := K), msum_zero]; show (0 : K) = 0 + 0; grind⟩
/-- A session of the set [i, j, c] with c corrupt, on Shamir openings. -/
noncomputable def sessT (hd : a.deg = 1) (hT : a.T = 3) {H} (m : Bool) (i j c : Fin a.N) (n : Nat) (hb : w.bad = [c])
    (nd : [i, j, c].Nodup) (hH : Among a H [i, j, c]) (hn : j ∈ w.res ∨ n = 0) :
    Sess (sh a w E) (par a w K (Big a)) (pol a w) (late a w) (paN (sh a w E) (par a w K (Big a))) H m :=
  have ci : c ≠ i := fun e => by simp [e] at nd
  have k1 : cor a w i = false := by simp [cor, hb, ci.symm]
  have k2 : cor a w j = false := by simp only [cor, hb]; exact decide_eq_false fun e => by simp [List.mem_singleton.1 e] at nd
  have bg : Big a [i, j, c] := ⟨nd, Nat.le_of_eq hT⟩
  ⟨i, j, n, [i, j, c], [i, j, c], (i, ech [i, j, c] m, fun _ _ => 0), choose (ell_unit w E hd hb ci), ⟨_, takes_lss k1 (code_zero w E _ _)⟩,
    fun k hk => by simpa [par, cor, hb] using hk, fun e => by simp [e] at nd, ⟨k1, .inr rfl⟩, ⟨k2, hn.imp _root_.decide_eq_true id⟩,
    ⟨hH, bg, bg, by simp, by simp, k1, k2⟩, choose_spec (ell_unit w E hd hb ci)⟩
/-- A session of the set W with delivery on the tags of the quorum [i, j, c], with c corrupt. -/
noncomputable def sessQ (hd : a.deg = 1) {H W} (m : Bool) (i j c : Fin a.N) (hb : w.bad = [c]) (nd : [i, j, c].Nodup) (bg : Big a W)
    (hH : Among a H W) (sub : [i, j, c] ⊆ W) :
    Sess (sh a w E) (par a w K (Big a)) (pol a w) (quo a w 3) (Quo.take Unit (sh a w E) (par a w K (Big a)) (Quo.atLeast 3)) H m :=
  have ci : c ≠ i := fun e => by simp [e] at nd
  have k1 : cor a w i = false := by simp [cor, hb, ci.symm]
  have k2 : cor a w j = false := by simp only [cor, hb]; exact decide_eq_false fun e => by simp [List.mem_singleton.1 e] at nd
  ⟨i, j, 0, W, [i, j, c], (i, ech W m, [i, j, c], fun _ _ => 0), choose (ell_unit w E hd hb ci),
    ⟨_, takes_quo k1 ⟨by simp, sub, ⟨nd, sub, Nat.le_refl _⟩, code_zero w E _ _⟩⟩,
    fun k hk => by simpa [par, cor, hb] using hk, fun e => by simp [e] at nd, ⟨k1, .inr rfl⟩, ⟨k2, .inr rfl⟩,
    ⟨hH, bg, bg, sub (by simp), sub (by simp), k1, k2⟩, choose_spec (ell_unit w E hd hb ci)⟩
/-- Two points do not test a sharing of degree 1: the shares 0 and 1 fit one, whose value is not 0. -/
theorem two_points (hd : a.deg = 1) (h1 : (1 : K) ≠ 0) {i c : Fin a.N} (h : c ≠ i) :
    (∃ v, (sh a w E).Code 0 [i, c] (fun j _ => if j = i then (0 : K) else 1) v) ∧
      (sh a w E).value 0 [i, c] (fun j _ => if j = i then (0 : K) else 1) ≠ 0 := by
  have r : ∀ (v : K) ρ k, (sh a w E).row 0 v ρ k = v + E.pt k * ρ 0 := fun v ρ k => by
    simp only [Par.row, sh, shamir, hd, List.range_succ, List.range_zero, List.nil_append, msum, List.foldr]
    show 1 * v + (E.pt k ^ (0 + 1) * ρ 0 + 0) = _; grind
  obtain ⟨y, hy⟩ := E.apart c i h
  have ex : ∃ v, (sh a w E).Code 0 [i, c] (fun j _ => if j = i then (0 : K) else 1) v := ⟨-(E.pt i * y), fun _ => y, fun j m k hk => by
    obtain rfl := List.mem_singleton.1 hk
    rw [r]; dsimp only; split
    · next e => rw [e]; grind
    · next e => obtain rfl : k = c := by simpa [e] using m
                grind⟩
  refine ⟨ex, fun z => ?_⟩
  obtain ⟨ρ, hρ⟩ := choose_spec ex
  have a0 := hρ i (by simp) i (List.mem_singleton.2 rfl)
  have a1 := hρ c (by simp) c (List.mem_singleton.2 rfl)
  rw [Par.value, dif_pos ex] at z
  rw [r, z] at a0 a1
  have := E.unit i
  simp only [if_true, if_neg h] at a0 a1
  exact h1 (by grind)
end cases

def onceCls : Cls := ⟨true, false, false, true, true, false⟩
/-- Late signer sets of 3 among 5 holders, with one corrupt party. -/
abbrev wide : Arr := ⟨onceCls, .late, .tags, 5, 3, 1, 1, 0, 5, false⟩
/-- Late signer sets of 3 among 4 holders, with one corrupt and one resettable party. -/
abbrev reset : Arr := ⟨onceCls, .late, .tags, 5, 3, 1, 1, 1, 4, false⟩
/-- Quorums of 3 among 5 holders, with one corrupt party. -/
abbrev wideQ : Arr := ⟨onceCls, .quorum 3, .quorumTags, 5, 5, 1, 1, 0, 5, false⟩
/-- Quorums of 2 at degree 1 with one corrupt party, on reusable slots. -/
abbrev thinQ : Arr := ⟨⟨false, false, false, true, true, false⟩, .quorum 2, .quorumTags, 2, 2, 1, 1, 0, 2, false⟩
variable {u : List K} (hn : u.Nodup) (hu : u ≠ [])
include hn hu
/-- **The count for late signer sets is needed**: at 2T − n_h = f, one slot opens on two inputs. -/
theorem wide_breaks (E : Env wide K K K) : Breaks wide ⟨[4], [], by decide, by decide⟩ E (prog true [1, 2] [0, 1, 2, 3, 4] either 0) []
    (vault _ (pairs u) both') nofun (1 - (u.length : Rat)⁻¹) :=
  ⟨either_fits rfl rfl _, fun _ _ h => twice_fails rfl
    (sessT _ E rfl rfl false 0 1 4 0 rfl (by decide) ⟨by decide, by decide, by decide⟩ (.inr rfl))
    (sessT _ E rfl rfl true 2 3 4 0 rfl (by decide) ⟨by decide, by decide, by decide⟩ (.inr rfl)) (by simp only [sessT, sessQ]; decide) (by simp only [sessT, sessQ]; decide) hn hu h⟩
/-- **Resettable parties count**: at 2T − n_h = f + e, two sets share only the corrupt and the resettable party. -/
theorem reset_breaks (E : Env reset K K K) : Breaks reset ⟨[3], [2], by decide, by decide⟩ E (prog true [1, 2] [0, 1, 2, 3] either 0) []
    (vault _ (pairs u) both') nofun (1 - (u.length : Rat)⁻¹) :=
  ⟨either_fits rfl rfl _, fun _ _ h => twice_fails rfl
    (sessT _ E rfl rfl false 0 2 3 0 rfl (by decide) ⟨by decide, by decide, by decide⟩ (.inr rfl))
    (sessT _ E rfl rfl true 1 2 3 1 rfl (by decide) ⟨by decide, by decide, by decide⟩ (.inl (by decide))) (by simp only [sessT, sessQ]; decide) (by simp only [sessT, sessQ]; decide) hn hu h⟩
/-- **The count for quorums is needed**: at 2T' − n_h = f, two quorums of one set open the slot on two inputs. -/
theorem wideQ_breaks (E : Env wideQ K K K) : Breaks wideQ ⟨[4], [], by decide, by decide⟩ E (prog true [1, 2] [0, 1, 2, 3, 4] either 0) []
    (vault _ (pairs u) both') nofun (1 - (u.length : Rat)⁻¹) :=
  ⟨either_fits rfl rfl _, fun _ _ h => twice_fails rfl
    (sessQ (W := [0, 1, 2, 3, 4]) _ E rfl false 0 1 4 rfl (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide))
    (sessQ (W := [0, 1, 2, 3, 4]) _ E rfl true 2 3 4 rfl (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide))
    (by simp only [sessT, sessQ]; decide) (by simp only [sessT, sessQ]; decide) hn hu h⟩
/-- **Quorums need g + f + 1 members**: at T' = g + f, a false value is delivered. -/
theorem thinQ_breaks (h1 : (1 : K) ≠ 0) (E : Env thinQ K K K) : Breaks thinQ ⟨[1], [], by decide, by decide⟩ E (prog false [1] [0, 1] leak 0) []
    (vault _ (unif u) fun x _ => x) nofun (1 - (u.length : Rat)⁻¹) :=
  let w : World thinQ := ⟨[1], [], by decide, by decide⟩
  have k : cor thinQ w 0 = false := by simp [cor, w]
  have t := two_points w E rfl h1 (i := 0) (c := 1) (by decide)
  have bg : Big thinQ [0, 1] := ⟨by decide, by decide⟩
  ⟨leak_fits rfl _, fun _ _ h => false_fails (S := sh thinQ w E) (B := par thinQ w K (Big thinQ)) (P := pol thinQ w) (Y := quo thinQ w 2)
    (W := [0, 1]) (V := [0, 1]) (i := 0) (e := fun j _ => if j = 0 then 0 else 1) rfl
    (takes_quo (quo := Quo.atLeast 2) k ⟨List.mem_cons_self .., fun _ m => m, ⟨bg.1, fun _ m => m, Nat.le_refl 2⟩, t.1⟩) t.2 rfl
    (fun j _ => by simp only [par, cor, w]; revert j; decide) ⟨k, .inr rfl⟩ ⟨⟨fun _ m => m, by decide, by decide⟩, bg, bg, by decide, k⟩
    (choose_spec (ell_unit w E rfl (c := 1) rfl (by decide))) hn hu h⟩

end Frm.Arr.Mut
