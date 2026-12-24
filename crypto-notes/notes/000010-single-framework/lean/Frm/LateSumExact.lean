import Frm.LateSumMain
import Frm.LateExact
namespace Frm.Late.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Arith Unif
open Frm.Ad.W (mbox)
open Frm.Late.Twice

variable {Pt K : Type} [FinT K] (H : List Pt) (z : K) (P : Pol Pt) (Z : Par Pt)
/-- The variant over verified sums, for the program that opens one half of a one-time key. -/
noncomputable def halves := scheme (prg H z) P Z [] ((mbox (fun _ => true) (par z P)).on (src Pt K))
abbrev TQ (Pt K : Type) := SH Pt Bool Empty ⊕ OutA Pt Bool Unit (Key K) K Empty Empty
abbrev TC (Pt K : Type) := SB (Option (Key K)) Empty ⊕ OutC Pt Bool Unit (Key K) K Empty Empty
def ask1 (W : List Pt) (m : Bool) : Rq Pt K := ⟨((), m, 1), W, [1], fun v => v 1 m⟩
def begins (W : List Pt) (m : Bool) (n : Pt → Nat) : List Pt → Prog (TQ Pt K) (TC Pt K) Unit
  | [] => .ret ()
  | j :: l => .ask (.inl (.approve (j, m, none))) fun _ => .ask (.inr (.inl (.act j (n j) (.begin () W m)))) fun _ => begins W m n l
/-- The members of W approve m and begin, and the sum is read. -/
def session (W : List Pt) (m : Bool) (n : Pt → Nat) : Prog (TQ Pt K) (TC Pt K) K :=
  (begins W m n W).bind fun _ => .ask (.inr (.inr (.inl (.inr (.inl (.look (ask1 W m))))))) fun a => .ret (match a with
    | .inr (.inr (.inl (.inr (.inl (.val (some v)))))) => v
    | _ => z)
def twice (W W' : List Pt) : Prog (TQ Pt K) (TC Pt K) (Key K) :=
  (session z W false fun _ => 0).bind fun a => (session z W' true fun j => if Z.res j then 1 else 0).map (half a)
noncomputable def stp : Step (St Pt K) (TQ Pt K) (TC Pt K) := (halves H z P Z).sys.step
theorem s_act (ap ps) (x : Lo Pt K) (i n a G) : (stp H z P Z ((ap, ps), x) (.inr (.inl (.act i n a)))).E G =
    if Runs P.cor Z.res i n then ((party (prg H z) P.ok Z i n (ap i) (ps (i, n)) a).run (low z P Z) x).E fun r =>
      G (.inr (.inl ()), ((ap, put ps (i, n) r.1), r.2)) else G (.inr (.inl ()), ((ap, ps), x)) := by
  have : (stp H z P Z ((ap, ps), x) (.inr (.inl (.act i n a)))).E G = (((run (prg H z) P Z).net (ap, ps) (.act i n a)).run (low z P Z) x).E
      fun r => G (.inr (.inl r.1.1), (r.1.2, r.2)) := (sys_inr (halves H z P Z) _ _ _).trans
    (on_advL ((proc.on ((mbox (fun _ => true) (par z P)).on (src Pt K))).par (oracle [])) (run (prg H z) P Z) (ap, ps) x _ _)
  rw [this]; simp only [run]; split
  · exact E_run_map _ _ _ _ _
  · exact E_ret _ _ _ _
theorem s_hon (y) (x : Lo Pt K) (q G) : (stp H z P Z (y, x) (.inl q)).E G =
    (((Late.run (prg H z) P Z).hon y q).run (low z P Z) x).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (sys_inl (halves H z P Z) _ _ _).trans (rhon (Γ := prg H z) (P := P) (Z := Z) (B := par z P) (uY := []) (S := src Pt K) y x _
    fun r => G (.inl r.1, r.2))
theorem s_look (y d) (b : BSt Pt (Option (Key K)) _ _ _) (s τ) (r : Rq Pt K) (h : Ad.All P.cor b.log r) (G) :
    (stp H z P Z (y, ((d, (b, s)), τ)) (.inr (.inr (.inl (.inr (.inl (.look r))))))).E G =
      G (.inr (.inr (.inl (.inr (.inl (.val (some (r.fn (b.c.val fun _ => z)))))))), (y, ((d, (b, s)), τ))) := by
  let M := (mbox (L := Lab Unit Bool) (fun _ => true) (par z P)).on (src Pt K)
  refine (sys_inr (halves H z P Z) _ _ _).trans ((on_advR ((proc.on M).par (oracle [])) (run (prg H z) P Z) y _ _ _).trans
    ((padv_l (proc.on M) (oracle []) _ τ _ _).trans ((on_advR M proc d (b, s) _ _).trans
      ((on_advL (src Pt K) (mbox (fun _ => true) (par z P)) b s _ _).trans ?_))))
  have : (mbox (fun _ => true) (par z P)).net b (.look r) = .ret (.val (some (r.fn (b.c.val fun _ => z))), b) :=
    congrArg (fun o => Prog.ret (Ad.VD.val o, b)) (if_pos h)
  exact (congrArg (fun p => (Prog.run (src Pt K).hon p s).E _) this).trans (E_ret _ _ _ _)

variable {W : List Pt} {m : Bool} {n : Pt → Nat}
def Waits (x : Key K) (W : List Pt) (m : Bool) (ps : Procs Pt (Option (Key K)) Bool Unit (Key K) K) (c : Cache (Option (Key K)) (Key K))
    (lg : List (Pt × Rq Pt K × K)) (j : Pt) (k : Nat) : Prop :=
  ps (j, k) ((), none) = .wait [none] m [] (ask1 W m) ∧ (j, ask1 W m, x m) ∈ lg ∧ c 1 = some (none, x)
theorem run_begins (hu : Z.use H W) (ho : P.ok W) (hr : ∀ j, Z.res j = true ∨ n j = 0) (x : Key K) (d al τ) :
    ∀ (l : List Pt) (ap ps c lg), l ⊆ W → Fine x c →
    (∀ j ∈ l, P.cor j = false → ps (j, n j) ((), none) = .idle ∨ Waits x W m ps c lg j (n j)) →
    ∃ ap' ps' c' lg', Fine x c' ∧ (∀ j k, Waits x W m ps c lg j k → Waits x W m ps' c' lg' j k) ∧
      (∀ j ∈ l, P.cor j = false → Waits x W m ps' c' lg' j (n j)) ∧ (∀ j k, j ∉ l ∨ k ≠ n j → ps' (j, k) = ps (j, k)) ∧ ∀ G,
      ((begins W m n l).run (stp H z P Z) ((ap, ps), ((d, (⟨c, lg, al⟩, (x, false))), τ))).E G =
        G ((), ((ap', ps'), ((d, (⟨c', lg', al⟩, (x, false))), τ)))
  | [], ap, ps, c, lg, _, f, _ => ⟨ap, ps, c, lg, f, fun _ _ h => h, nofun, fun _ _ _ => rfl, fun G => E_ret _ _ _ _⟩
  | j :: l, ap, ps, c, lg, sub, f, pre => by
    have nme : (prg H z).name () m = ((), none) := rfl
    have jW := sub List.mem_cons_self
    have one : ∃ ps1 c1 lg1, Fine x c1 ∧ (∀ j' k, Waits x W m ps c lg j' k → Waits x W m ps1 c1 lg1 j' k) ∧
        (P.cor j = false → Waits x W m ps1 c1 lg1 j (n j)) ∧ (∀ y, y ≠ (j, n j) → ps1 y = ps y) ∧ ∀ G,
        (stp H z P Z ((put ap j ((j, m, none) :: ap j), ps), ((d, (⟨c, lg, al⟩, (x, false))), τ)) (.inr (.inl (.act j (n j) (.begin () W m))))).E G =
          G (.inr (.inl ()), ((put ap j ((j, m, none) :: ap j), ps1), ((d, (⟨c1, lg1, al⟩, (x, false))), τ))) := by
      cases cj : P.cor j with
      | true => exact ⟨ps, c, lg, f, fun _ _ h => h, nofun, fun _ _ => rfl, fun G => by
          rw [s_act, if_neg fun h => by rw [h.1] at cj; cases cj]⟩
      | false =>
        rcases pre j List.mem_cons_self cj with id | w
        · refine ⟨put ps (j, n j) (put (ps (j, n j)) ((), none) (.wait [none] m [] (ask1 W m))), (c.keep 1 (none, x)).keep 1 (none, x),
            (j, ask1 W m, x m) :: lg, f.read.1.read.1, fun j' k w => ⟨?_, List.mem_cons_of_mem _ w.2.1, f.read.1.read.2⟩,
            fun _ => ⟨by rw [put_self, put_self], List.mem_cons_self, f.read.1.read.2⟩, fun y h => put_ne _ _ h, fun G => ?_⟩
          · rw [put_ne]; exact w.1
            rintro ⟨⟩; cases id.symm.trans w.1
          have c1 : (∃ H', (prg H z).W () [none] = some H' ∧ Z.use H' W) ∧ P.ok W ∧ j ∈ W ∧ Z.Approved ((j, m, none) :: ap j) j W m :=
            ⟨⟨H, rfl, hu⟩, ho, jW, .inl List.mem_cons_self⟩
          rw [s_act, if_pos ⟨cj, hr j⟩, put_self]
          simp only [party, nme, id, show (prg H z).G () = [1] from rfl, infos, E_run_bind, E_ask, l_info, Twice.ans, Nat.one_ne_zero, if_false,
            Frm.Sum.after, f.read.2, Option.map_some, E_run_map, E_ret, if_pos c1, advance,
            show ((prg H z).next () [none] m []).prog = .ret (some fun v => v 1 m) from rfl, inR, request]
          rw [l_opn _ _ _ _ _ _ _ _ _ _ _ ⟨cj, jW, ho, fun a b e => congrFun (e 1 List.mem_cons_self) m⟩]
          simp only [readAll, E_run_bind, E_rd, Twice.ans, Nat.one_ne_zero, if_false, Frm.Sum.after, f.read.1.read.2,
            Option.map_some, Option.isSome_some, if_true, E_ret, Cache.val, Option.getD_some]
          rfl
        · refine ⟨ps, c, lg, f, fun _ _ h => h, fun _ => w, fun _ _ => rfl, fun G => ?_⟩
          rw [s_act, if_pos ⟨cj, hr j⟩]
          simp only [party, nme, w.1, E_ret, put_id]
    obtain ⟨ps1, c1, lg1, f1, keep, w1, o1, e1⟩ := one
    obtain ⟨ap2, ps2, c2, lg2, f2, k2, w2, o2, e2⟩ := run_begins hu ho hr x d al τ l (put ap j ((j, m, none) :: ap j)) ps1 c1 lg1
      (fun _ h => sub (List.mem_cons_of_mem _ h)) f1 fun j' h cj => by
        by_cases e : j' = j
        · subst e; exact .inr (w1 cj)
        · exact (pre j' (List.mem_cons_of_mem _ h) cj).imp (fun y => by rw [o1 _ fun u => e (Prod.mk.inj u).1]; exact y) (keep _ _)
    refine ⟨ap2, ps2, c2, lg2, f2, fun _ _ w => k2 _ _ (keep _ _ w), fun j' h cj => ?_, fun j' k h => ?_, fun G => ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact k2 _ _ (w1 cj)
      · exact w2 j' h cj
    · rw [o2 j' k (h.imp (fun y u => y (List.mem_cons_of_mem _ u)) id), o1]
      rintro ⟨⟩; exact h.elim (fun y => y List.mem_cons_self) fun y => y rfl
    · rw [begins, E_ask, s_hon]
      simp only [Late.run, E_ret]
      rw [E_ask, e1, e2]
theorem run_session (hu : Z.use H W) (ho : P.ok W) {i} (hi : i ∈ W) (ci : P.cor i = false) (hr : ∀ j, Z.res j = true ∨ n j = 0)
    (x : Key K) (d al τ ap ps c lg) (f : Fine x c) (pre : ∀ j ∈ W, P.cor j = false → ps (j, n j) ((), none) = .idle) :
    ∃ ap' ps' c' lg', Fine x c' ∧ (∀ j k, j ∉ W ∨ k ≠ n j → ps' (j, k) = ps (j, k)) ∧ ∀ G,
      ((session z W m n).run (stp H z P Z) ((ap, ps), ((d, (⟨c, lg, al⟩, (x, false))), τ))).E G =
        G (x m, ((ap', ps'), ((d, (⟨c', lg', al⟩, (x, false))), τ))) := by
  obtain ⟨ap1, ps1, c1, lg1, f1, -, w1, o1, e1⟩ := run_begins H z P Z (m := m) hu ho hr x d al τ W ap ps c lg (fun _ h => h) f
    fun j a b => .inl (pre j a b)
  refine ⟨ap1, ps1, c1, lg1, f1, o1, fun G => ?_⟩
  rw [session, E_run_bind, e1, E_ask, s_look H z P Z _ _ _ _ _ _ ⟨fun j a b => ⟨_, (w1 j a b).2.1⟩, i, hi, ci⟩, E_ret]
  simp only [ask1, Cache.val, (w1 i hi ci).2.2, Option.map_some, Option.getD_some]

variable [Nonempty K]
/-- **The premise is needed.** If two sets share no honest party that cannot be reset, every simulator errs by at least 1 − 1/|K|. -/
theorem meets_needed (hq : Z.quo = whole) (h : ¬ Meets (prg H z) P Z) (P' : Pol Pt) {δ : Rat} (σ)
    (hσ : Realizes δ (halves H z P Z) σ (ideal (prg H z) P' (fun _ => z) [] (src Pt K))) : 1 - 1 / (card K : Nat) ≤ δ := by
  refine Classical.byContradiction fun no => h fun _ _ _ _ V V' e ⟨W, o, u, q, _, i, hi, ci⟩ ⟨W', o', u', q', _, i', hi', ci'⟩ => ?_
  cases e
  rw [hq] at q q'; cases q; cases q'
  refine Classical.byContradiction fun nn => no ?_
  have a : (((twice z Z V V').bind (check i)).out (halves H z P Z).sys).Pr id = 1 := by
    have k : ∀ c : Rat, (unifT K).E (fun _ => c) = c := fun c => by rw [E_const, unifT_mass, Rat.one_mul]
    refine ((E_out _ _ _).trans (rinit (Γ := prg H z) (P := P) (Z := Z) (B := par z P) (uY := []) (S := src Pt K)
      fun s => (((twice z Z V V').bind (check i)).run (stp H z P Z) s).E fun r => ind r.1)).trans ?_
    simp only [E_bind, E_map]
    rw [← k 1]; refine E_congr _ fun a => ?_
    rw [← k 1]; refine E_congr _ fun b => ?_
    obtain ⟨ap, ps, c, lg, f, w, e⟩ := run_session H z P Z (m := false) (n := fun _ => 0) u o hi ci (fun _ => .inr rfl)
      (half a b) [] [] [] (fun _ => []) (fun _ _ => .idle) (fun _ => none) [] ⟨fun _ => false, rfl, fun _ => rfl⟩ fun _ _ _ => rfl
    obtain ⟨_, _, c', _, ⟨g, g0, g1⟩, -, e'⟩ := run_session H z P Z (m := true) (n := fun j => if Z.res j then 1 else 0) u' o' hi' ci'
      (fun j => by cases Z.res j <;> simp) (half a b) [] [] [] ap ps c lg f fun j v cj => by
        rw [w j _ (by cases r : Z.res j; exact .inl (fun y => nn ⟨j, y, v, cj, r⟩); simp)]
    have c0 : c' 0 = none := by rw [g1 0, g0]; rfl
    rw [E_run_bind, twice, E_run_bind, e, E_run_map, e']
    show ((Prog.run (stp H z P Z) (check i (half a b)) _).E _) = _
    simp [check, E_ask, s_hon, Late.run, l_info, Twice.ans, Frm.Sum.after, Cache.keep, c0, put_self, E_ret]
  have b := hides H z P' i (twice z Z V V') σ
  have c := hσ Bool ((twice z Z V V').bind (check i)) _ (test_ind id)
  unfold Pr at a b; rw [a] at c; grind
/-- **The count is exact with a sum in place of the echo.** -/
theorem sum_exact {n T f : Nat} (e : Nat) (hf : f < T) (hT : T ≤ n) :
    let Γ := prg (List.range n) z; let P := pol T f; let Z := place f e whole true
    let I := ideal Γ P (fun _ => z) [] (src Nat K)
    (n + f + e < 2 * T → Realizes 0 (halves (List.range n) z P Z) (sim (fun _ => true) Γ P Z (par z P) _ _) I) ∧
    (2 * T ≤ n + f + e → ∀ δ σ, Realizes δ (halves (List.range n) z P Z) σ I → 1 - 1 / (card K : Nat) ≤ δ) :=
  ⟨fun h => sum_realizes _ _ (pol T f) (place f e whole true) (par z _) _ (fun _ _ _ => rfl) rfl (fun _ _ x => x) rfl
    (meets_place z (fun W V o (q : V = W) => q ▸ o) h) _,
   fun h _ σ => meets_needed _ z _ _ rfl (not_meets z (quo := whole) hf hT h fun V a b c => ⟨V, ⟨a, c⟩, b, rfl, fun _ x => x⟩) _ σ⟩

end Frm.Late.Sum
