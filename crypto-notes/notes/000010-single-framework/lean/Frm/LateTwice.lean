import Frm.LateKey
import Frm.LateCor
namespace Frm.Late.Twice
open Skel Skel.Prog Skel.Dist Comp Classical Arith Unif
variable {Pt K : Type} [FinT K] (H : List Pt) (z : K) (P : Pol Pt) (Z : Par Pt)

/-- F_open among the allowed sets, for maps that read the records of their request. -/
def par : BoxPar Pt (Key K) K := ⟨P.cor, P.ok, Rd, fun _ => z⟩
/-- The late variant over F_open with delivery by quorums. -/
noncomputable def real := scheme (prg H z) P Z [] ((qbox (par z P) Z.quo).on (src Pt K))
abbrev TQ (Pt K : Type) := SH Pt Bool Empty ⊕ OutA Pt Bool Unit (Key K) K Empty Empty
abbrev TC (Pt K : Type) := SB (Option (Key K)) Empty ⊕ OutC Pt Bool Unit (Key K) K Empty Empty
/-- Each party of the list approves m and begins in the process n of its own. -/
def begins (W : List Pt) (m : Bool) (nm : Option (List Pt)) (n : Pt → Nat) : List Pt → Prog (TQ Pt K) (TC Pt K) Unit
  | [] => .ret ()
  | j :: l => .ask (.inl (.approve (j, m, nm))) fun _ => .ask (.inr (.inl (.act j (n j) (.begin () W m)))) fun _ => begins W m nm n l
/-- The quorum V begins, the echo is delivered to i, and i asks for the first map, whose value is read from the log. -/
def session (W V : List Pt) (i : Pt) (m : Bool) (nm : Option (List Pt)) (n : Pt → Nat) : Prog (TQ Pt K) (TC Pt K) K :=
  (begins W m nm n V).bind fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inl (.allow i (echo (prg H z) () W m) V)))))) fun _ =>
  .ask (.inr (.inr (.inl (.inl [(i, n i, echo (prg H z) () W m)])))) fun _ =>
  .ask (.inr (.inl (.act i (n i) (.next () m)))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inl .log))))) fun a => .ret (match a with
    | .inr (.inr (.inl (.inr (.inl (.log (x :: _)))))) => x.2.2
    | _ => z)
/-- Two sessions on the one slot. In the second, resettable parties run a new process. -/
def twice (W V W' V' : List Pt) (i i' : Pt) : Prog (TQ Pt K) (TC Pt K) (Key K) :=
  (session H z W V i false none fun _ => 0).bind fun a =>
  (session H z W' V' i' true none fun j => if Z.res j then 1 else 0).map (half a)

abbrev St (Pt K : Type) := Late.LS Pt (Option (Key K)) Bool Unit (Key K) K Empty Empty (Key K × Bool)
abbrev Lo (Pt K : Type) := RS Pt (Option (Key K)) Bool Unit (Key K) K Empty Empty (Key K × Bool)
abbrev Rq (Pt K : Type) := Req Pt (Lab Unit Bool) (Key K) K
noncomputable def stp : Step (St Pt K) (TQ Pt K) (TC Pt K) := (real H z P Z).sys.step
noncomputable def low : Step (Lo Pt K) (LH Pt Bool Unit (Key K) K Empty) (BB (Option (Key K)) K ⊕ Empty) := rst Z (par z P) [] (src Pt K)
theorem s_act (ap ps) (x : Lo Pt K) (i n a G) : (stp H z P Z ((ap, ps), x) (.inr (.inl (.act i n a)))).E G =
    if Runs P.cor Z.res i n then ((party (prg H z) P.ok Z i n (ap i) (ps (i, n)) a).run (low z P Z) x).E fun r =>
      G (.inr (.inl ()), ((ap, put ps (i, n) r.1), r.2)) else G (.inr (.inl ()), ((ap, ps), x)) := by
  refine (sys_inr (real H z P Z) _ _ _).trans ((radv_ev (Γ := prg H z) (P := P) (Z := Z) (B := par z P) (uY := []) (S := src Pt K) (ap, ps)
    (fun r => G (.inr r.1, r.2)) x _).trans ?_)
  simp only [Late.run]; split
  · exact E_run_map _ _ _ _ _
  · exact E_ret _ _ _ _
theorem s_allow (y d) (b : BSt Pt (Option (Key K)) _ _ _) (s τ i) (r : Rq Pt K) (V) (h : Arrives P.cor Z.quo b i r V) (G) :
    (stp H z P Z (y, ((d, (b, s)), τ)) (.inr (.inr (.inl (.inr (.inl (.allow i r V))))))).E G =
      G (.inr (.inr (.inl (.inr (.inl (.bit true))))), (y, ((d, ({ b with allowed := (i, r) :: b.allowed }, s)), τ))) := by
  refine (sys_inr (real H z P Z) _ _ _).trans ((radv_q (S := src Pt K) s τ y d _ _ _).trans ?_)
  have : (qbox (par z P) Z.quo).net b (.allow i r V) = .ret (.bit true, { b with allowed := (i, r) :: b.allowed }) := if_pos h
  exact (congrArg (fun p => (Prog.run (src Pt K).hon p s).E _) this).trans (E_ret _ _ _ _)
theorem s_dl (y d b s τ l G) : (stp H z P Z (y, ((d, (b, s)), τ)) (.inr (.inr (.inl (.inl l))))).E G =
    G (.inr (.inr (.inl (.inl ()))), (y, ((l, (b, s)), τ))) := (sys_inr (real H z P Z) _ _ _).trans (radv_dl (S := src Pt K) s τ y d b _ l)
theorem s_log (y d b s τ G) : (stp H z P Z (y, ((d, (b, s)), τ)) (.inr (.inr (.inl (.inr (.inl .log)))))).E G =
    G (.inr (.inr (.inl (.inr (.inl (.log b.log))))), (y, ((d, (b, s)), τ))) :=
  (sys_inr (real H z P Z) _ _ _).trans ((radv_q (S := src Pt K) s τ y d b _ _).trans (E_ret _ _ _ _))
theorem s_hon (y) (x : Lo Pt K) (q G) : (stp H z P Z (y, x) (.inl q)).E G =
    (((Late.run (prg H z) P Z).hon y q).run (low z P Z) x).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (sys_inl (real H z P Z) _ _ _).trans (rhon (Γ := prg H z) (P := P) (Z := Z) (B := par z P) (uY := []) (S := src Pt K) y x _
    fun r => G (.inl r.1, r.2))
omit [FinT K] in
theorem E_rd (c) (s : Key K × Bool) (i g G) : ((read1 c i g).run (srcH Pt K) s).E G = G (Sum.after c g (ans s g).1, (ans s g).2) := by
  rw [read1, E_ask]; refine (E_pure _ _).trans ?_
  cases (ans s g).1 <;> exact E_ret _ _ _ _
theorem l_info (d c lg al s τ i g G) : (low z P Z ((d, (⟨c, lg, al⟩, s)), τ) (.inl (.info i g))).E G =
    G (.inl (.pub (Sum.after c g (ans s g).1).1), ((d, (⟨(Sum.after c g (ans s g).1).2, lg, al⟩, (ans s g).2)), τ)) := by
  refine (rst_box (S := src Pt K) d _ s τ (.info i g) (.info i g) rfl G).trans ?_
  simp only [box, E_run_map, E_rd]
theorem l_opn (d c lg al s τ i) (r : Rq Pt K) (h : P.cor i = false ∧ i ∈ r.W ∧ P.ok r.W ∧ Rd r.G r.fn) (G) :
    (low z P Z ((d, (⟨c, lg, al⟩, s)), τ) (.inl (.opn i r))).E G = ((readAll i r.G c).run (srcH Pt K) s).E fun x =>
      G (.inl (.bit x.1.1), ((d, (⟨x.1.2, if x.1.1 then (i, r, r.fn (x.1.2.val fun _ => z)) :: lg else lg, al⟩, x.2)), τ)) := by
  refine (rst_box (S := src Pt K) d _ s τ (.opn i r) (.opn i r) rfl G).trans ?_
  simp only [box, par, h, and_self, if_true, E_run_map]
theorem l_get (d c lg al s τ i n) (r : Rq Pt K) (G) : (low z P Z (((i, n, r) :: d, (⟨c, lg, (i, r) :: al⟩, s)), τ) (.inl (.get i n r))).E G =
    G (.inl (.val (some (r.fn (c.val fun _ => z)))), (((i, n, r) :: d, (⟨c, lg, (i, r) :: al⟩, s)), τ)) := by
  refine (rst_box (S := src Pt K) _ _ s τ (.get i n r) (.get i r) (if_pos List.mem_cons_self) G).trans ?_
  simp only [box, par, List.mem_cons_self, if_true, E_ret]

def Fine (x : Key K) (c : Cache (Option (Key K)) (Key K)) : Prop := ∃ h : Nat → Bool, h 0 = false ∧ Shape x c h
omit [FinT K] in
theorem Fine.read {x : Key K} {c} (h : Fine x c) : Fine x (c.keep 1 (none, x)) ∧ c.keep 1 (none, x) 1 = some (none, x) :=
  let ⟨k, a, b⟩ := h; ⟨⟨_, (put_ne _ _ (by decide)).trans a, b.keep 1⟩, by rw [b.keep 1 1, put_self]; rfl⟩
variable {W V : List Pt} {m : Bool} {nm : Option (List Pt)} {n : Pt → Nat}
def Waits (W : List Pt) (m : Bool) (ps : Procs Pt (Option (Key K)) Bool Unit (Key K) K) (lg : List (Pt × Rq Pt K × K)) (j : Pt) (k : Nat) : Prop :=
  ps (j, k) ((), none) = .wait [none] m [] (echo (prg H z) () W m) ∧ (j, echo (prg H z) () W m, z) ∈ lg
theorem run_begins (hu : Z.use H W) (ho : P.ok W) (hn : nm = none ∨ (Z.named = true ∧ nm = some W)) (hr : ∀ j, Z.res j = true ∨ n j = 0)
    (x : Key K) (d al τ) : ∀ (l : List Pt) (ap ps c lg), l ⊆ W → Fine x c →
    (∀ j ∈ l, P.cor j = false → ps (j, n j) ((), none) = .idle ∨ Waits H z W m ps lg j (n j)) →
    ∃ ap' ps' c' lg', Fine x c' ∧ lg ⊆ lg' ∧ (∀ j k, Waits H z W m ps lg j k → Waits H z W m ps' lg' j k) ∧
      (∀ j ∈ l, P.cor j = false → Waits H z W m ps' lg' j (n j)) ∧ (∀ j k, j ∉ l ∨ k ≠ n j → ps' (j, k) = ps (j, k)) ∧ ∀ G,
      ((begins W m nm n l).run (stp H z P Z) ((ap, ps), ((d, (⟨c, lg, al⟩, (x, false))), τ))).E G =
        G ((), ((ap', ps'), ((d, (⟨c', lg', al⟩, (x, false))), τ)))
  | [], ap, ps, c, lg, _, f, _ => ⟨ap, ps, c, lg, f, fun _ h => h, fun _ _ h => h, nofun, fun _ _ _ => rfl, fun G => E_ret _ _ _ _⟩
  | j :: l, ap, ps, c, lg, sub, f, pre => by
    have nme : (prg H z).name () m = ((), none) := rfl
    have jW := sub List.mem_cons_self
    have one : ∃ ps1 c1 lg1, Fine x c1 ∧ lg ⊆ lg1 ∧ (P.cor j = false → Waits H z W m ps1 lg1 j (n j)) ∧
        (∀ y, y ≠ (j, n j) → ps1 y = ps y) ∧ (Waits H z W m ps lg j (n j) → ps1 (j, n j) = ps (j, n j)) ∧ ∀ G,
        (stp H z P Z ((put ap j ((j, m, nm) :: ap j), ps), ((d, (⟨c, lg, al⟩, (x, false))), τ)) (.inr (.inl (.act j (n j) (.begin () W m))))).E G =
          G (.inr (.inl ()), ((put ap j ((j, m, nm) :: ap j), ps1), ((d, (⟨c1, lg1, al⟩, (x, false))), τ))) := by
      cases cj : P.cor j with
      | true => exact ⟨ps, c, lg, f, fun _ h => h, nofun, fun _ _ => rfl, fun _ => rfl, fun G => by
          rw [s_act, if_neg fun h => by rw [h.1] at cj; cases cj]⟩
      | false =>
        rcases pre j List.mem_cons_self cj with id | w
        · refine ⟨put ps (j, n j) (put (ps (j, n j)) ((), none) (.wait [none] m [] (echo (prg H z) () W m))), c.keep 1 (none, x),
            (j, echo (prg H z) () W m, z) :: lg, f.read.1, fun _ h => List.mem_cons_of_mem _ h,
            fun _ => ⟨by rw [put_self, put_self], List.mem_cons_self⟩, fun y h => put_ne _ _ h,
            (fun w => by have := w.1; rw [id] at this; cases this), fun G => ?_⟩
          have c1 : (∃ H', (prg H z).W () [none] = some H' ∧ Z.use H' W) ∧ P.ok W ∧ j ∈ W ∧ Z.Approved ((j, m, nm) :: ap j) j W m :=
            ⟨⟨H, rfl, hu⟩, ho, jW, by
              rcases hn with rfl | ⟨a, rfl⟩
              · exact .inl List.mem_cons_self
              · exact .inr ⟨a, List.mem_cons_self⟩⟩
          rw [s_act, if_pos ⟨cj, hr j⟩, put_self]
          simp only [party, nme, id, show (prg H z).G () = [1] from rfl, infos, E_run_bind, E_ask, l_info, ans, Nat.one_ne_zero, if_false,
            Sum.after, f.read.2, Option.map_some, E_run_map, E_ret, if_pos c1, show (prg H z).once = true from rfl, if_true, request]
          rw [l_opn _ _ _ _ _ _ _ _ _ _ _ ⟨cj, jW, ho, fun _ _ _ => rfl⟩]
          exact E_ret _ _ _ _
        · refine ⟨put ps (j, n j) (ps (j, n j)), c, lg, f, fun _ h => h, fun _ => ⟨by rw [put_self]; exact w.1, w.2⟩, fun y h => put_ne _ _ h,
            fun _ => put_self _ _ _, fun G => ?_⟩
          rw [s_act, if_pos ⟨cj, hr j⟩]
          simp only [party, nme, w.1, E_ret]
    obtain ⟨ps1, c1, lg1, f1, s1, w1, o1, k1, e1⟩ := one
    have keep : ∀ j' k, Waits H z W m ps lg j' k → Waits H z W m ps1 lg1 j' k := fun j' k w => by
      by_cases e : (j', k) = (j, n j)
      · cases e; exact ⟨by rw [k1 w]; exact w.1, s1 w.2⟩
      · exact ⟨by rw [o1 _ e]; exact w.1, s1 w.2⟩
    obtain ⟨ap2, ps2, c2, lg2, f2, s2, k2, w2, o2, e2⟩ := run_begins hu ho hn hr x d al τ l (put ap j ((j, m, nm) :: ap j)) ps1 c1 lg1
      (fun _ h => sub (List.mem_cons_of_mem _ h)) f1 fun j' h cj => by
        by_cases e : j' = j
        · subst e; exact .inr (w1 cj)
        · exact (pre j' (List.mem_cons_of_mem _ h) cj).imp (fun y => by rw [o1 _ fun u => e (Prod.mk.inj u).1]; exact y) (keep _ _)
    refine ⟨ap2, ps2, c2, lg2, f2, fun _ h => s2 (s1 h), fun _ _ w => k2 _ _ (keep _ _ w), fun j' h cj => ?_, fun j' k h => ?_, fun G => ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact k2 _ _ (w1 cj)
      · exact w2 j' h cj
    · rw [o2 j' k (h.imp (fun y u => y (List.mem_cons_of_mem _ u)) id), o1]
      rintro ⟨⟩; exact h.elim (fun y => y List.mem_cons_self) fun y => y rfl
    · rw [begins, E_ask, s_hon]
      simp only [Late.run, E_ret]
      rw [E_ask, e1, e2]
theorem run_session (hu : Z.use H W) (ho : P.ok W) (hq : Z.quo W V) (hs : V ⊆ W) {i} (hi : i ∈ V) (ci : P.cor i = false)
    (hn : nm = none ∨ (Z.named = true ∧ nm = some W)) (hr : ∀ j, Z.res j = true ∨ n j = 0) (x : Key K) (d al τ ap ps c lg) (f : Fine x c)
    (pre : ∀ j ∈ V, P.cor j = false → ps (j, n j) ((), none) = .idle) :
    ∃ ap' ps' d' c' lg' al', Fine x c' ∧ (∀ j k, j ∉ V ∨ k ≠ n j → ps' (j, k) = ps (j, k)) ∧ ∀ G,
      ((session H z W V i m nm n).run (stp H z P Z) ((ap, ps), ((d, (⟨c, lg, al⟩, (x, false))), τ))).E G =
        G (x m, ((ap', ps'), ((d', (⟨c', lg', al'⟩, (x, false))), τ))) := by
  obtain ⟨ap1, ps1, c1, lg1, f1, -, -, w1, o1, e1⟩ := run_begins H z P Z (m := m) hu ho hn hr x d al τ V ap ps c lg hs f fun j a b => .inl (pre j a b)
  let r : Rq Pt K := ⟨((), m, 1), W, [1], fun v => v 1 m⟩
  refine ⟨ap1, put ps1 (i, n i) (put (ps1 (i, n i)) ((), none) (.wait [none] m [] r)), [(i, n i, echo (prg H z) () W m)],
    c1.keep 1 (none, x), (i, r, x m) :: lg1, (i, echo (prg H z) () W m) :: al, f1.read.1, fun j k h => ?_, fun G => ?_⟩
  · rw [put_ne, o1 j k h]; rintro ⟨⟩; exact h.elim (fun y => y hi) fun y => y rfl
  have nme : (prg H z).name () m = ((), none) := rfl
  rw [session, E_run_bind, e1, E_ask, s_allow H z P Z _ _ _ _ _ _ _ _ ⟨⟨_, (w1 i hi ci).2⟩, hi, hs, hq, fun j a b => ⟨_, (w1 j a b).2⟩⟩,
    E_ask, s_dl, E_ask, s_act, if_pos ⟨ci, hr i⟩]
  simp only [party, nme, (w1 i hi ci).1, E_ask, l_get, show (echo (prg H z) () W m).lab.2.2 = 0 from rfl, if_true, advance,
    show ((prg H z).next () [none] m []).prog = .ret (some fun v => v 1 m) from rfl, inR, Prog.bind, request, E_run_map]
  rw [l_opn _ _ _ _ _ _ _ _ _ _ _ ⟨ci, hs hi, ho, fun a b e => congrFun (e 1 List.mem_cons_self) m⟩]
  simp only [show (prg H z).G () = [1] from rfl, readAll, E_run_bind, E_rd, ans, Nat.one_ne_zero, if_false, Sum.after, f1.read.2,
    Option.map_some, Option.isSome_some, if_true, E_ret, s_log, Cache.val, Option.getD_some]
  rfl
theorem run_check (x : Key K) (y d c lg al τ i) (f : Fine x c) :
    (((check i x).run (stp H z P Z) (y, ((d, (⟨c, lg, al⟩, (x, false))), τ))).E fun r => ind r.1) = 1 := by
  obtain ⟨h, a, b⟩ := f
  have c0 : c 0 = none := by rw [b 0, a]; rfl
  simp [check, E_ask, s_hon, Late.run, l_info, ans, Sum.after, Cache.keep, c0, put_self, E_ret]
theorem E_real (T : Prog (TQ Pt K) (TC Pt K) Bool) : (T.out (real H z P Z).sys).Pr id = (unifT K).E fun a => (unifT K).E fun b =>
    (T.run (stp H z P Z) ((fun _ => [], fun _ _ => .idle), (([], (⟨fun _ => none, [], []⟩, (half a b, false))), []))).E fun r => ind r.1 :=
  (E_out _ _ _).trans ((rinit (S := src Pt K) fun s => (T.run (stp H z P Z) s).E fun r => ind r.1).trans
    (by simp only [E_bind, E_map]))

variable {W' V' : List Pt} {i i' : Pt} [Nonempty K]
/-- **Two quorums with no common honest party that cannot be reset open the slot on both inputs**, so the adversary learns the key. -/
theorem both (hu : Z.use H W) (ho : P.ok W) (hq : Z.quo W V) (hs : V ⊆ W) (hi : i ∈ V) (ci : P.cor i = false)
    (hu' : Z.use H W') (ho' : P.ok W') (hq' : Z.quo W' V') (hs' : V' ⊆ W') (hi' : i' ∈ V') (ci' : P.cor i' = false)
    (h : ∀ j ∈ V, j ∈ V' → P.cor j = false → Z.res j = true) :
    (((twice H z Z W V W' V' i i').bind (check i)).out (real H z P Z).sys).Pr id = 1 := by
  have k : ∀ c : Rat, (unifT K).E (fun _ => c) = c := fun c => by rw [E_const, unifT_mass, Rat.one_mul]
  rw [E_real, ← k 1]; refine E_congr _ fun a => ?_
  rw [← k 1]; refine E_congr _ fun b => ?_
  obtain ⟨ap, ps, d, c, lg, al, f, o, e⟩ := run_session H z P Z (m := false) (n := fun _ => 0) hu ho hq hs hi ci (.inl rfl) (fun _ => .inr rfl)
    (half a b) [] [] [] (fun _ => []) (fun _ _ => .idle) (fun _ => none) [] ⟨fun _ => false, rfl, fun _ => rfl⟩ fun _ _ _ => rfl
  obtain ⟨_, _, _, _, _, _, f', -, e'⟩ := run_session H z P Z (m := true) (n := fun j => if Z.res j then 1 else 0) hu' ho' hq' hs' hi' ci'
    (.inl rfl) (fun j => by cases Z.res j <;> simp) (half a b) d al [] ap ps c lg f fun j v cj => by
      rw [o j _ (by cases r : Z.res j; exact .inl (fun u => by simp [h j u v cj] at r); simp)]
  rw [E_run_bind, twice, E_run_bind, e, E_run_map, e']
  exact run_check H z P Z _ _ _ _ _ _ _ _ f'

/-- **The premise is needed.** If it fails, every simulator errs by at least 1 − 1/|K|, for every policy of the ideal execution. -/
theorem meets_needed (h : ¬ Meets (prg H z) P Z) (P' : Pol Pt) {δ : Rat} (σ)
    (hσ : Realizes δ (real H z P Z) σ (ideal (prg H z) P' (fun _ => z) [] (src Pt K))) : 1 - 1 / (card K : Nat) ≤ δ := by
  refine Classical.byContradiction fun no => h fun _ _ _ _ V V' e ⟨W, o, u, q, s, i, hi, ci⟩ ⟨W', o', u', q', s', i', hi', ci'⟩ => ?_
  cases e
  refine Classical.byContradiction fun nn => no ?_
  have a := both H z P Z u o q s hi ci u' o' q' s' hi' ci' fun j x y c => by
    cases r : Z.res j; exact absurd ⟨j, x, y, c, r⟩ nn; rfl
  have b := hides H z P' i (twice H z Z W V W' V' i i') σ
  have c := hσ Bool ((twice H z Z W V W' V' i i').bind (check i)) _ (test_ind id)
  unfold Pr at a b; rw [a] at c; grind

end Frm.Late.Twice
