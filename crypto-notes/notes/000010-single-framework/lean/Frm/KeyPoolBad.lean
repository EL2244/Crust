import Frm.KeyPoolRun
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY A C J α : Type}

def approveEach : List (Appr Pt In) → Prog (SH Pt In HX) (SB Pb HY) (SB Pb HY)
  | [] => .ret .unit
  | a :: l => .ask (.approve a) fun _ => approveEach l
/-- R with approvals that do not name the key: an approval of (j, m) counts for m under each key in u. -/
@[reducible] def anyKey (u : List J) (R : Res (SH Pt (J × In) HX) (SB Pb HY) A C) : Res (SH Pt (J × In) HX) (SB Pb HY) A C where
  σ := R.σ
  init := R.init
  hon s q := match q with
    | .approve a => (approveEach (u.map fun j => (a.1, (j, a.2.1.2), a.2.2))).run R.hon s
    | q => R.hon s q
  adv := R.adv

theorem each_eq {σ : Type} {st : Step σ (SH Pt In HX) (SB Pb HY)} (φ : List (Appr Pt In) → σ)
    (h : ∀ l a f, (st (φ l) (.approve a)).E f = f (.unit, φ (a :: l))) (f) :
    ∀ L l, ((approveEach L).run st (φ l)).E f = f (.unit, φ (L.reverse ++ l))
  | [], _ => E_ret _ _ _ _
  | a :: L, l => by rw [approveEach, E_ask, h, each_eq φ h f L, List.reverse_cons, List.append_assoc]; rfl
theorem any_viaHash (u : List J) (R : Res (SH Pt (J × In) HX) (SB Pb HY) A C) (U : Prog HX HY α) : ∀ s f,
    ((viaHash U).run (anyKey u R).sys.step s).E f = ((viaHash U).run R.sys.step s).E f := by
  induction U with
  | ret x => intro s f; rfl
  | ask x k ih =>
    intro s f; simp only [viaHash, E_ask]
    exact E_congr _ fun r => by obtain ⟨(_ | _ | _) | _, t⟩ := r <;> first | exact ih _ _ _ | rfl
  | coin d k ih => intro s f; simp only [viaHash, E_coin, ih]
theorem other_key {P : Pol Pt} (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {j j' : J} (h : j' ≠ j) (once : Bool) (m : In) (V : List Pt) :
    ¬ P.Signed once (V.map (·, (j, m), none)) (j', m) := by
  have no : ∀ i W, ¬ Approved (V.map (·, (j, m), none)) i W (j', m) := fun i W a => by
    rcases a with a | a <;> simp [h.symm] at a
  rintro ⟨W, o, g⟩
  cases once
  · obtain ⟨i, _, _, a⟩ := g; exact no i W a
  · obtain ⟨i, a, b⟩ := hP W o; exact no i W (g i a b)

/-- The states of the parties after the approvals l. -/
noncomputable def psOf : List (Appr Pt In) → Pt → PSt Pt Pb In Sl X O
  | [] => fun _ => {}
  | a :: l => put (psOf l) a.1 { psOf l a.1 with appr := a :: (psOf l a.1).appr }
theorem psOf_ph (l : List (Appr Pt In)) (i : Pt) : (psOf l i : PSt Pt Pb In Sl X O).ph = fun _ => .idle := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : i = a.1 <;> simp [psOf, put, e, ← ih]
theorem psOf_appr {l : List (Appr Pt In)} {a} (h : a ∈ l) : a ∈ (psOf l a.1 : PSt Pt Pb In Sl X O).appr := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [psOf, put]
    · have := ih h
      by_cases e : a.1 = b.1
      · simp only [psOf, put, if_pos e]; exact List.mem_cons_of_mem _ (e ▸ this)
      · simp only [psOf, put, if_neg e]; exact this

/-- The parties of W approve m under the key j. The adversary runs a session on m under the key j' and outputs the result. -/
def otherKey (out : List O → Out) (j j' : J) (m : In) (i : Pt) (W : List Pt) (g : Nat) (a : Sl) (d : Nat) :
    TP Pt (J → Pb) (J × In) HX HY (IA Pt (J × In) Sl HX (SA Pt)) (IC Pt (J → Pb) (J × In) O HY ((J → Pb) ⊕ Bool)) (Pt × (J × In) × Out) :=
  approveAll (j, m) ((inR (session i W g a (j', m) d)).map fun vs => (i, (j', m), out vs)) W

variable {mk : List Pt → Pb} {n : Nat} {uY : List HY} {P : Pol Pt} (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
  {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) {j j' : J} (hj : j' ≠ j) (m : In) {i : Pt} {W : List Pt} (ok : P.ok W) (hi : P.cor i = false)
  (hW : i ∈ W)
include hP hu hj ok hi hW
/-- **Approvals have to name the key.** If they do not, approvals under j give a forgery under j' whenever the output of an honest
session verifies. -/
theorem key_needed {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {idx d} (hs : Shape Γ idx d) (x0 : X)
    {g a} (hg : g < n) (ha : idx a = some g) (hw : ∀ p, (Γ.W a [p, mk W]).isSome) (vf : Pb → In → Out → Prog HX HY Bool)
    (out : List O → Out) :
    forge P Γ.once (fun p m o => vf (p m.1) m.2 o) (anyKey u (ideal (pool Γ j0) P (fun _ => x0) uY (poolSrc F x0 u D mk n)))
      (otherKey out j j' m i W g a d) =
      (many F x0 u).gen.E fun k => D.E fun x => (((trace Γ a [F.pub (k j'), mk W] m (two (k j') x) d []).prog.bind fun vs =>
        vf (F.pub (k j')) m (out vs)).run (lazy uY) []).E fun r => ind r.1 := by
  let I := ideal (pool Γ j0) P (fun _ => x0) uY (poolSrc F x0 u D mk n)
  unfold forge Pr
  rw [E_out, Ev.game_last]
  refine (E_map _ _ _).trans ((E_bind ((many F x0 u).gen.map fun k => ({ k := k } : SSt Pt (J → X)))
    (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans ((E_map _ _ _).trans (E_congr _ fun k =>
      (E_map (fun t => (({ k := k } : SSt Pt (J → X)), t)) (Dist.pure ([] : Table HX HY)) _).trans ((E_pure _ _).trans ?_))))
  obtain ⟨W', hw⟩ := Option.isSome_iff_exists.1 (hw (F.pub (k j0)))
  let φ : List (Appr Pt (J × In)) → I.σ := fun l => ({ appr := l }, ({ k := k }, []))
  let all : List Pt → List (Appr Pt (J × In)) := fun V => V.flatMap fun i => (u.map fun j => (i, (j, m), none)).reverse
  refine (E_run_bind (anyKey u I).sys.step _ _ (φ []) _).trans ?_
  refine (E_run_via note (anyKey u I).sys.step _ [] (φ []) fun r => ((Ev.last P Γ.once _ (r.1, r.2.1)).run
    (anyKey u I).sys.step r.2.2).E fun x => ind (id x.1)).trans ?_
  refine (approveAll_eq (fun V => (V.map (·, (j, m), none), φ (all V))) (fun V i f => ?_) _ _ W []).trans ?_
  · refine (Ev.E_note _ _ _ _ _).trans ?_
    refine (sys_inl (anyKey u I) _ _ _).trans ?_
    exact each_eq (st := I.hon) φ (fun l a f => (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)) _ (u.map fun j => (i, (j, m), none)) (all V)
  refine (E_run_map _ _ _ _ _).trans ?_
  refine (Ev.E_note_inR (anyKey u I) _ _ _ _).trans ((session_eq (pub := (many F x0 u).pub) (mk := fun W _ => mk W)
    (pool_shape hs j0) hi hW hg ha hw (signed_of ok hi hW (fun i hi => by simpa [all] using ⟨hi, hu _⟩) _) [] _
    (fun vs τ => ((vf (F.pub (k j')) m (out vs)).run (lazy uY) τ).E fun r => ind r.1) fun vs e s τ _ c ek h => ?_).trans ?_)
  · subst ek
    refine (E_ask _ _ _ _ _).trans ((r_key c h _).trans ?_)
    dsimp only; rw [if_neg (other_key hP hj _ m _)]
    exact (any_viaHash u I _ (e, (s, τ)) _).trans (r_viaHash _ _ _ _ ind)
  · simp only [E_map, trace_pool, two_at, E_run_bind]; rfl

open Frm.Sig in
/-- For Schnorr signatures the forgery succeeds with probability 1. -/
theorem key_needed_schnorr {K Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (hg : S.gen.mass = 1)
    (hX : S.uX ≠ []) (hY : uY ≠ []) {g} (hn : g < n) :
    forge P true (fun p m o => S.vf (p m.1) m.2 o)
      (anyKey u (ideal (pool (late S) j0) P (fun _ => 0) uY (poolSrc S.alg 0 u (unif S.uX) mkSlot n)))
      (otherKey (sigOf (K := K)) j j' m i W g g 2) = 1 := by
  refine (key_needed (F := S.alg) (mk := mkSlot) hP hu j0 hj m ok hi hW (late_shape S) 0 hn rfl (fun _ => rfl) S.vf _).trans ?_
  refine Eq.trans (E_congr _ fun k => ?_) (prodF_mass (k := fun _ => S.gen) (fun _ => 0) (fun _ => hg) u)
  exact (E_congr _ fun x => late_valid (Pt := Pt) S hY g W m (k j') x).trans (mass_unif hX)

section bls
variable {Nm K G Gt : Type} [CommRing K] [Mod K G] {mk : List Pt → G} {uY : List G}
/-- The party i approves m under the key j and begins a session on m under the key j'. The adversary reads the value in the log. -/
def beginOther (a : Nm) (j j' : J) (m : In) (i : Pt) (W : List Pt) : TP Pt (J → G) (J × In) HX G
    ((Pt × Act (Nm × List Pt) (J × In)) ⊕ ((BN Pt (Lab (Nm × List Pt) (J × In)) (J → K) G ⊕ SA Pt) ⊕ HX))
    (Unit ⊕ ((BD Pt (Lab (Nm × List Pt) (J × In)) (J → K) G ⊕ ((J → G) ⊕ Bool)) ⊕ G)) (Pt × (J × In) × Option G) :=
  .ask (.inl (.approve (i, (j, m), none))) fun _ => inR <| .ask (.inr (.inl (.inr (.give i)))) fun _ =>
    .ask (.inl (i, .begin (a, W) (j', m))) fun _ => .ask (.inr (.inl (.inl .log))) fun b => match b with
      | .inr (.inl (.inl (.log l))) => .ret (i, (j', m), l.head?.map (·.2.2))
      | _ => Prog.fail
/-- The same against the parties over F_open, for BLS signatures: one approval under j gives a forgery under j'. -/
theorem key_needed_bls (gen : Dist K) (g : G) (enc : G → In → HX) (e : G → G → Gt)
    (he : ∀ (x : K) h, e (Mod.smul x h) g = e h (Mod.smul x g)) (hg : gen.mass = 1) (hY : uY ≠ []) {Q : List Pt → Prop} (hQ : Q W) (a : Nm) :
    forge P false (fun p m o => Ev.blsVf g enc e (p m.1) m.2 o) (anyKey u (scheme (pool ((Ev.bls gen g enc).prg false 0) j0) P uY
      ((box (linBox K P.cor Q)).on (poolSrc (Ev.bls (G₁ := G) gen g enc).alg 0 u (.pure 0) mk 0)))) (beginOther a j j' m i W) = 1 := by
  let S := poolSrc (Ev.bls (G₁ := G) gen g enc).alg 0 u (.pure 0) mk 0
  let I := scheme (pool ((Ev.bls gen g enc).prg (Nm := Nm) false 0) j0) P uY ((box (linBox K P.cor Q)).on S)
  unfold forge Pr
  rw [E_out, Ev.game_last]
  refine (E_map _ _ _).trans ((E_bind ((box (linBox K P.cor Q)).on S).init
    (fun s => (Dist.pure ([] : Table HX G)).map fun t => (s, t)) _).trans ((E_map _ S.init _).trans
    ((E_map (fun k => ({ k := k } : SSt Pt (J → K))) _ _).trans (Eq.trans (E_congr _ fun k => ?_)
      (prodF_mass (k := fun _ => gen) (fun _ => 0) (fun _ => hg) u)))))
  let φ : List (Appr Pt (J × In)) → I.σ := fun l => (psOf l, ((⟨fun _ => none, [], []⟩, { k := k }), []))
  refine (E_map (fun t => ((φ []).2.1, t)) (Dist.pure ([] : Table HX G)) _).trans ((E_pure _ _).trans ?_)
  refine (E_run_bind (anyKey u I).sys.step _ _ (φ []) _).trans ?_
  refine (E_run_via note (anyKey u I).sys.step _ [] (φ []) fun r => ((Ev.last P false _ (r.1, r.2.1)).run
    (anyKey u I).sys.step r.2.2).E fun x => ind (id x.1)).trans ?_
  refine (E_ask _ _ _ _ _).trans ((Ev.E_note _ _ _ _ _).trans ((sys_inl (anyKey u I) _ _ _).trans
    ((each_eq (st := I.hon) φ (fun l a f => (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)) _ (u.map fun j => (i, (j, m), none)) []).trans
      ((Ev.E_note_inR (anyKey u I) _ _ _ _).trans ?_))))
  have ap : Approved (psOf (Pb := J → G) (Sl := Nm × List Pt) (X := J → K) (O := G)
      ((u.map fun j => (i, (j, m), none)).reverse ++ []) i).appr i W (j', m) :=
    .inl (psOf_appr (a := (i, (j', m), none)) (by simp [hu]))
  have ph := psOf_ph (Pb := J → G) (Sl := Nm × List Pt) (X := J → K) (O := G) ((u.map fun j => (i, (j, m), none)).reverse ++ []) i
  have ns : ¬ P.Signed false [(i, (j, m), none)] (j', m) := other_key hP hj false m [i]
  have li : ∀ h : G, Lin K [0] fun v : Nat → J → K => Mod.smul (v 0 j') h := fun h =>
    ⟨fun x y r => Ev.smul_lin h _ _ r, fun _ _ z => by rw [z 0 (by simp)]⟩
  simp only [φ, id]
  generalize psOf _ = ps at ap ph
  simp [I, S, scheme, poolSrc, stdSrc, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, infos, opn, advance, inR, HP.prog,
    read1, readAll, Prg.name, put, Cache.keep, Cache.val, Dist.map, pool, Ev.Lev.prg, Ev.bls, hbind, HP.map, hi, ph, ok, hW, ap, linBox, hQ, li,
    Ev.last, lazy, look, many, Ev.Lev.alg, Ev.noted, call, ns, Ev.blsVf, viaHash, he]
  exact mass_unif hY
end bls
end Frm.Key
