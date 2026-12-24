import Frm.StdKeyBad
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical Unif Arith Lean.Grind
variable {Pt Pb In X K Out HX HY : Type} {δ : Rat} {uY : List HY}

theorem supp_unifT [FinT X] (x : X) : (unifT X).Supp x :=
  ⟨_, List.mem_map.2 ⟨x, mem_univ x, rfl⟩, Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem (mem_univ x)))⟩
/-- A uniform key that neither the public key nor the algorithm depends on. -/
noncomputable def blind (X : Type) [FinT X] (p : Pb) (e : In → Prog HX HY Out) : Alg X Pb In Out HX HY :=
  ⟨unifT X, fun _ => p, fun _ => e⟩
theorem blind_alike [FinT X] (x : X) (p : Pb) (e : In → Prog HX HY Out) : Alike (blind X p e) (univ X) :=
  ⟨nodup_univ, List.ne_nil_of_mem (mem_univ x), fun k _ => supp_unifT k, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- **The bound on the depth is needed.** Up to depth 0 the program that opens the key opens nothing (compare leak_fails). -/
theorem leak_depth (G : Prg Pt Pb In (List Pt) X X HX HY) (gen : Dist X) (pub : X → Pb) (sg : X → In → Out) (D mk) :
    OutSim (leak G) ⟨gen, pub, fun k m => .ret (sg k m)⟩ D mk (fun _ => none) 0 uY (fun _ _ _ _ => .ret []) 0 :=
  ⟨fun _ _ _ _ _ _ => Close.refl _, fun _ _ _ _ _ _ _ h => nomatch h⟩

variable [CommRing K] [FinT K]
/-- Slot a names the key x and the drawn record idx a. The program opens k + m · x, for the value k of the drawn record rd a. -/
def mask (HX HY : Type) (once : Bool) (idx rd : Bool → Nat) (W : List Pt) : Prg Pt Pb K Bool K K HX HY :=
  ⟨once, fun a => [0, idx a + 1], fun _ _ => some W,
    fun a _ m vs => .ret (match vs with | [] => some (fun v => v (rd a + 1) + m * v 0) | _ => none), 0⟩
/-- The single-party scheme outputs a uniform value. -/
noncomputable def noise (K : Type) [FinT K] (p : Pb) : Alg K Pb K K HX HY := blind K p fun _ => .coin (unifT K) .ret

/-- Approve 0 and 1, and load the key and two records for the party i. -/
def loadTwo {α : Type} (i : Pt) (W : List Pt) (T : Prog (Qu Pt K Bool HX) (Ans Pt Pb K K HY) α) : Prog (Qu Pt K Bool HX) (Ans Pt Pb K K HY) α :=
  .ask (.inl (.approve (i, 0, none))) fun _ => .ask (.inl (.approve (i, 1, none))) fun _ =>
  .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 W)))) fun _ => .ask (.inr (.inr (.inl (.new 1 W)))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inr (.inl (.hand 1 i)))) fun _ =>
  .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ => .ask (.inr (.inl (.hold i 2))) fun _ => T
/-- Open the slot false on 0 and the slot a on 1, and subtract. -/
def openTwice (a : Bool) : Prog (Qu Pt K Bool HX) (Ans Pt Pb K K HY) (Option K) :=
  .ask (.inr (.inl (.bind false 0))) fun _ => .ask (.inr (.inl (.opn false 0))) fun y =>
  .ask (.inr (.inl (.bind a 1))) fun _ => .ask (.inr (.inl (.opn a 1))) fun z => match y, z with
    | .inr (.inl (.val (some u))), .inr (.inl (.val (some v))) => .ret (some (v - u))
    | _, _ => .ret none
noncomputable def loaded (i : Pt) (W : List Pt) (p : Pb) (mk : List Pt → Pb) (k x y : K) : RS Pt Pb K Bool K K HX HY :=
  ({ c := put (put (put (fun _ => none) 0 (some (p, k))) 1 (some (mk W, x))) 2 (some (mk W, y)),
     appr := [(i, 1, none), (i, 0, none)], held := [(i, 2), (i, 1), (i, 0)] },
   { k := k, given := [i], slot := put (put (fun _ => none) 0 (some (W, x))) 1 (some (W, y)), handed := [(1, i), (0, i)] }, [])
theorem load_run {α : Type} (Γ : Prg Pt Pb K Bool K K HX HY) (P : Pol Pt) {i : Pt} {W : List Pt} (hi : i ∈ W) (p : Pb) (mk) (k : K)
    (T : Prog (Qu Pt K Bool HX) (Ans Pt Pb K K HY) α) (g : α → Rat) :
    ((loadTwo i W T).out (ideal Γ P 0 uY (stdSrc (.pure k) (fun _ => p) (fun _ => unifT K) mk 2)).sys).E g =
      (unifT K).E fun x => (unifT K).E fun y =>
        (T.run (rStep (.pure k) (fun _ => p) (fun _ => unifT K) mk 2 uY Γ P 0) (loaded i W p mk k x y)).E fun r => g r.1 := by
  have a : ∀ G : RS Pt Pb K Bool K K HX HY → Rat,
      ((ideal Γ P 0 uY (stdSrc (.pure k) (fun _ => p) (fun _ => unifT K) mk 2)).init.E fun s => ((loadTwo i W (.ret ())).run
        (rStep (.pure k) (fun _ => p) (fun _ => unifT K) mk 2 uY Γ P 0) s).E fun r => G r.2) =
      (unifT K).E fun x => (unifT K).E fun y => G (loaded i W p mk k x y) := fun G => by
    simp [loadTwo, loaded, rStep, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, stdSrc, inL,
      read1, put, Cache.keep, Dist.map, hi]
  exact (Comp.E_out _ _ _).trans ((E_congr _ fun s => E_run_bind _ (loadTwo i W (.ret ())) (fun _ => T) s _).trans
    (a fun s => (T.run (rStep (.pure k) (fun _ => p) (fun _ => unifT K) mk 2 uY Γ P 0) s).E fun r => g r.1))
section steps
variable {Sl O : Type} {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat} {Γ : Prg Pt Pb In Sl X O HX HY}
  {P : Pol Pt} {x0 : X} (e : ESt Pt Pb In Sl X O) (s : SSt Pt X) (τ : Table HX HY) (a : Sl) (m : In)
  (f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat)
theorem bind_step (h : e.ph (Γ.name a m) = none ∧ e.Ready Γ P a m) :
    (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inl (.bind a m)))).E f =
      f (.inr (.inl (.bit true)), ({ e with ph := put e.ph (Γ.name a m) (some (m, [])) }, (s, τ))) := by
  rw [r_net]; simp only [exec]; rw [if_pos h]; exact E_ret _ _ _ _
theorem opn_step {m' vs p φ} (h : e.ph (Γ.name a m) = some (m', vs)) (hp : pubs e.c (Γ.G a) = some p)
    (hφ : Γ.next a p m' vs = .ret (some φ)) : (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inl (.opn a m)))).E f =
      f (.inr (.inl (.val (some (φ (e.c.val x0))))),
        ({ e with ph := put e.ph (Γ.name a m) (some (m', vs ++ [φ (e.c.val x0)])) }, (s, τ))) := by
  rw [r_net]; simp only [exec, h, hp, hφ]; exact E_ret _ _ _ _
end steps
theorem twice_run (once : Bool) (idx rd : Bool → Nat) (a : Bool) (h1 : ∀ a, idx a ≤ 1) (ha : once = true → a = true)
    (r0 : rd false = 0) (r1 : rd a = 0) (h01 : (0 : K) ≠ 1) {P : Pol Pt} {i : Pt} (W : List Pt) (c : P.cor i = false)
    (s : ∀ m, m = 0 ∨ m = 1 → P.Signed once [(i, (1 : K), none), (i, 0, none)] m) (p : Pb) (mk) (k x y : K) (g : Option K → Rat) :
    ((openTwice a).run (rStep (.pure k) (fun _ => p) (fun _ => unifT K) mk 2 uY (mask HX HY once idx rd W) P 0)
      (loaded i W p mk k x y)).E (fun r => g r.1) = g (some k) := by
  have s0 := s 0 (.inl rfl)
  have s1 := s 1 (.inr rfl)
  have e : x + k - x = k := by grind
  have e0 : 0 * k = 0 := by grind
  have e1 : 1 * k = k := by grind
  have e2 : x + 0 = x := by grind
  have n : (once = true ∧ a = true) ∨ once = false := by cases once <;> simp_all
  have i0 : idx false = 0 ∨ idx false = 1 := by have := h1 false; omega
  have i1 : idx a = 0 ∨ idx a = 1 := by have := h1 a; omega
  simp only [openTwice, loaded, E_ask]
  rcases n with ⟨rfl, rfl⟩ | rfl <;> rcases i0 with i0 | i0 <;> rcases i1 with i1 | i1 <;>
  · rw [bind_step _ _ _ _ _ _ (by simp [mask, Prg.name, ESt.Ready, pubs, put, s0, c, i0]),
      opn_step _ _ _ _ _ _ (put_self _ _ _) (by simp [mask, pubs, put, i0]; rfl) rfl,
      bind_step _ _ _ _ _ _ (by simp [mask, Prg.name, ESt.Ready, pubs, put, s1, c, i1, h01, h01.symm]),
      opn_step _ _ _ _ _ _ (put_self _ _ _) (by simp [mask, pubs, put, i1]; rfl) rfl]
    simp [Cache.val, put, r0, r1, e, e0, e1, e2, Prog.run]
/-- **Each condition on slots is needed.** If two sessions open a map of one drawn record, each simulator errs by at least 1 − 1/|K| on some
key. The cases: a reusable slot with a record (once = false, a = false), two slots that name one record (idx = rd = 0), and a
map that reads the record of another slot (idx a ≠ rd a). -/
theorem mask_fails (once : Bool) (idx rd : Bool → Nat) (a : Bool) (h1 : ∀ a, idx a ≤ 1) (ha : once = true → a = true)
    (r0 : rd false = 0) (r1 : rd a = 0) (h01 : (0 : K) ≠ 1)
    {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W) (hc : ∀ j ∈ W, P.cor j = false ↔ j = i) (p : Pb) (mk) {σ}
    (r : ∀ k, Realizes δ (ideal (mask HX HY once idx rd W) P 0 uY (stdSrc (.pure k) (fun _ => p) (fun _ => unifT K) mk 2)) σ
      (((noise K p).at k).res P once uY)) : 1 - 1 / (card K : Rat) ≤ δ := by
  refine guess_bound nodup_univ (List.ne_nil_of_mem (mem_univ (0 : K))) ((σ.absorb (loadTwo i W (openTwice a))).out
    (Alg.res ⟨.pure (), fun _ => p, fun _ => (noise K p).eval 0⟩ P once uY).sys) id fun k _ => ?_
  have := r k _ (loadTwo i W (openTwice a)) _ (test_ind fun o => decide (o = some k))
  rw [out_absorb, ← at_eqv (noise K p) (k := k) (k0 := 0) ⟨rfl, rfl⟩] at this
  refine Rat.le_trans (le_of_eq' ?_) this
  have c := (hc i hi).2 rfl
  have s : ∀ m, m = 0 ∨ m = 1 → P.Signed once [(i, (1 : K), none), (i, 0, none)] m := fun m hm => ⟨W, hW, by
    have ap : Approved [(i, (1 : K), none), (i, 0, none)] i W m := .inl (by rcases hm with rfl | rfl <;> simp)
    cases once
    · exact ⟨i, hi, c, ap⟩
    · exact fun j hj e => (hc j hj).1 e ▸ ap⟩
  have z : (unifT K).E (fun _ => 1) = 1 := @unifT_mass K _ ⟨0⟩
  rw [load_run _ _ hi]
  simp only [twice_run once idx rd a h1 ha r0 r1 h01 W c s p mk k _ _ fun o => ind (decide (o = some k)), decide_true, ind_true, z]

end Frm.Std
