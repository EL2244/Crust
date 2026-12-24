import Frm.KeyPoolInst
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY A C J α : Type}

section live
variable {F : Alg X Pb In Out HX HY} {D : Dist X} (hg : F.gen.mass = 1) (hD : D.mass = 1) (x0 : X) (u : List J) (mk : List Pt → Pb) (n : Nat)
include hg hD
theorem poolSrc_live : Live (poolSrc F x0 u D mk n) any anyA any (fun _ => 0) 0 :=
  Live.plain ((Unif.map_mass _ _).trans (prodF_mass _ (fun _ => hg) u)) (fun _ _ => mass_pure _) (fun s q => by
    cases q <;> simp only [poolSrc, stdSrc]
    · exact mass_pure _
    · exact mass_pure _
    · split
      · exact (Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans hD)
      · exact mass_pure _
    · split <;> exact mass_pure _) 0
/-- **A pool does not stop**: the parties over F_open, and the ideal execution. -/
theorem pool_live (Γ : Prg Pt Pb In Sl X O HX HY) (j0 : J) (P : Pol Pt) (B : BoxPar Pt (J → X) O) {uY : List HY} (hY : uY ≠ []) :
    Live (scheme (pool Γ j0) P uY ((box B).on (poolSrc F x0 u D mk n))) any anyA
      (Sum.elim any (Sum.elim (Sum.elim any any) any)) (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 0) fun _ => 0)) 0 ∧
    ∀ T : Prog _ _ α, Full T → (T.out (ideal (pool Γ j0) P B.x0 uY (poolSrc F x0 u D mk n)).sys).mass = 1 :=
  ⟨scheme_live _ P hY (box_live B (poolSrc_live hg hD x0 u mk n)), fun _ hT =>
    ideal_total _ P _ n hY (prodF_mass _ (fun _ => hg) u) (fun _ => (Unif.map_mass _ _).trans hD) _ hT⟩
end live

abbrev AP (Pt Pb In Sl O HX HY α : Type) := IP Pt Pb In Sl O HX HY (SA Pt) (Pb ⊕ Bool) α
/-- Call Open up to j times, until it returns nothing. -/
def opens (a : Sl) (m : In) : Nat → List O → AP Pt Pb In Sl O HX HY (List O)
  | 0, vs => .ret vs
  | j + 1, vs => .ask (.inl (.opn a m)) fun b => match b with
    | .inl (.val (some v)) => opens a m j (vs ++ [v])
    | _ => .ret vs
/-- The adversary's calls for one session: the party i gets the key and the record g + 1, loads both, and m is bound and opened. -/
def session (i : Pt) (W : List Pt) (g : Nat) (a : Sl) (m : In) (d : Nat) : AP Pt Pb In Sl O HX HY (List O) :=
  .ask (.inr (.inl (.give i))) fun _ => .ask (.inr (.inl (.new g W))) fun _ => .ask (.inr (.inl (.hand g i))) fun _ =>
  .ask (.inl (.hold i 0)) fun _ => .ask (.inl (.hold i (g + 1))) fun _ => .ask (.inl (.bind a m)) fun _ => opens a m d []

variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n : Nat} {uY : List HY}
  {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {x0 : X}
variable (gen pub D mk n uY Γ P x0) in
noncomputable def aStep : Step (Std.RS Pt Pb In Sl X O HX HY) (IA Pt In Sl HX (SA Pt)) (IC Pt Pb In O HY (Pb ⊕ Bool)) :=
  (ideal Γ P x0 uY (stdSrc gen pub D mk n)).adv
theorem a_net (e s τ q f) : (aStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inl q)).E f =
    (((exec Γ P x0).net e q).run (lowH gen pub D mk n uY) (s, τ)).E fun r => f (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem a_src (e s τ q f) : (aStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inl q))).E f =
    ((stdSrc gen pub D mk n).adv s q).E fun r => f (.inr (.inl r.1), (e, (r.2, τ))) :=
  (E_map _ _ _).trans (padv_l (stdSrc gen pub D mk n) (oracle uY) s τ q _)

theorem opens_eq {a m m' p} (s) (G : List O → Table HX HY → Rat) (j : Nat) : ∀ vs (e : ESt Pt Pb In Sl X O) τ
    (f : List O × Std.RS Pt Pb In Sl X O HX HY → Rat), e.ph (Γ.name a m) = some (m', vs) → pubs e.c (Γ.G a) = some p →
    (∀ l ph τ', (∀ x, x ≠ Γ.name a m → ph x = e.ph x) → f (l, ({ e with ph := ph }, (s, τ'))) = G l τ') →
    ((opens a m j vs).run (aStep gen pub D mk n uY Γ P x0) (e, (s, τ))).E f =
      ((trace Γ a p m' (e.c.val x0) j vs).prog.run (lazy uY) τ).E fun r => G r.1 r.2 := by
  induction j with
  | zero => intro vs e τ f _ _ h; exact (E_ret _ _ _ _).trans ((h vs e.ph τ fun _ _ => rfl).trans (E_ret (lazy uY) vs _ fun r => G r.1 r.2).symm)
  | succ j ih =>
    intro vs e τ f h1 h2 h
    simp only [opens, trace, E_ask, a_net, exec, h1, h2, E_run_map, E_H, prog_hbind, E_run_bind]
    refine E_congr _ fun r => ?_
    obtain ⟨_ | φ, τ'⟩ := r
    · exact (E_ret _ _ _ _).trans ((h vs e.ph τ' fun _ _ => rfl).trans (E_ret (lazy uY) vs _ fun r => G r.1 r.2).symm)
    · exact ih _ { e with ph := _ } τ' f (put_self _ _ _) h2 fun l ph t k => h l ph t fun x y => (k x y).trans (put_ne _ _ y)

/-- One session from the start, with the approvals l: the values are those of the program on the key and a fresh record. -/
theorem session_eq {idx d} (hs : Shape Γ idx d) {i W W' g a m l k} (hi : P.cor i = false) (hW : i ∈ W) (hg : g < n) (ha : idx a = some g)
    (hw : Γ.W a [pub k, mk W] = some W') (hm : P.Signed Γ.once l m) (τ) (f : List O × Std.RS Pt Pb In Sl X O HX HY → Rat)
    (G : List O → Table HX HY → Rat)
    (h : ∀ vs e s τ', e.appr = l → e.c 0 = some (pub k, k) → s.k = k → i ∈ s.given → f (vs, (e, (s, τ'))) = G vs τ') :
    ((session i W g a m d).run (aStep gen pub D mk n uY Γ P x0) ({ appr := l }, ({ k := k }, τ))).E f =
      (D k).E fun x => ((trace Γ a [pub k, mk W] m (two k x) d []).prog.run (lazy uY) τ).E fun r => G r.1 r.2 := by
  have eG : Γ.G a = [0, g + 1] := by rw [hs.groups, ha]; rfl
  simp only [session, E_ask, a_src, stdSrc, E_pure, hg, and_self, if_true, E_map]
  refine E_congr _ fun x => ?_
  rw [if_pos ⟨_, put_self _ _ _, hW⟩]
  simp only [E_pure, a_net, exec, E_run_map, E_read, srcAns, List.mem_singleton, if_true, put_self, Option.map_some, look1]
  generalize hc : (Cache.keep (Cache.keep (fun _ => none) 0 (pub k, k)) (g + 1) (mk W, x) : Cache Pb X) = c
  have c0 : c 0 = some (pub k, k) := by simp [← hc, Cache.keep, put]
  have c1 : c (g + 1) = some (mk W, x) := by simp [← hc, Cache.keep, put]
  have k0 : (Cache.keep (fun _ => none) 0 (pub k, k) : Cache Pb X) 0 = some (pub k, k) := by simp [Cache.keep, put]
  have pb : pubs c (Γ.G a) = some [pub k, mk W] := by simp [eG, pubs, c0, c1]
  simp only [k0, c1, Option.map_some, Option.isSome_some, if_true]
  rw [if_pos ⟨trivial, _, W', pb, hw, hm, i, hi, by simp [eG]⟩, E_ret]
  refine (opens_eq (m' := m) _ G d [] _ τ f (by simp [put]) pb fun vs ph t _ => h _ _ _ _ rfl c0 rfl (by simp)).trans ?_
  rw [trace_reads (v' := two k x) hs fun y hy => ?_]
  rw [eG] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> simp [Cache.val, c0, c1, two]

abbrev TP (Pt Pb In HX HY A C α : Type) := Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α
/-- The parties of W approve m for all sets, and T goes on. -/
def approveAll (m : In) (T : TP Pt Pb In HX HY A C α) : List Pt → TP Pt Pb In HX HY A C α
  | [] => T
  | i :: W => .ask (.inl (.approve (i, m, none))) fun _ => approveAll m T W
theorem approveAll_eq {σ : Type} {st : Step σ (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C)} {m : In} (φ : List Pt → σ)
    (h : ∀ V i f, (st (φ V) (.inl (.approve (i, m, none)))).E f = f (.inl .unit, φ (i :: V))) (T : TP Pt Pb In HX HY A C α) (f) :
    ∀ W V, ((approveAll m T W).run st (φ V)).E f = (T.run st (φ (W.reverse ++ V))).E f
  | [], _ => rfl
  | i :: W, V => by rw [approveAll, E_ask, h, approveAll_eq φ h T f W, List.reverse_cons, List.append_assoc]; rfl
theorem signed_of {W : List Pt} {l} {m : In} (ok : P.ok W) {i} (hi : P.cor i = false) (hW : i ∈ W) (h : ∀ j ∈ W, (j, m, none) ∈ l) (once : Bool) :
    P.Signed once l m := ⟨W, ok, by
  cases once
  · exact ⟨i, hW, hi, .inl (h i hW)⟩
  · exact fun j hj _ => .inl (h j hj)⟩
theorem ideal_out (T : TP Pt Pb In HX HY _ _ α) (g) : (T.out (ideal Γ P x0 uY (stdSrc gen pub D mk n)).sys).E g =
    gen.E fun k => (T.run (rStep gen pub D mk n uY Γ P x0) ({}, ({ k := k }, []))).E fun r => g r.1 :=
  (E_out _ _ _).trans ((E_map _ _ _).trans ((E_bind (gen.map fun k => ({ k := k } : SSt Pt X))
    (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans ((E_map _ _ _).trans (E_congr _ fun k =>
      (E_map (fun t => (({ k := k } : SSt Pt X), t)) (Dist.pure ([] : Table HX HY)) _).trans (E_pure _ _)))))
theorem r_viaHash (U : Prog HX HY α) (e s) : ∀ τ (g : α → Rat), ((viaHash U).run (rStep gen pub D mk n uY Γ P x0) (e, (s, τ))).E (fun r => g r.1) =
    (U.run (lazy uY) τ).E fun r => g r.1 := by
  induction U with
  | ret x => intro τ g; simp only [viaHash, E_ret]
  | ask x k ih => intro τ g; simp only [viaHash, E_ask, r_hon, exec, E_run_map, E_H, E_call, ih]
  | coin d k ih => intro τ g; simp only [viaHash, E_coin, ih]
theorem r_key {e : ESt Pt Pb In Sl X O} {s τ i} (c : e.c 0 = some (pub s.k, s.k)) (h : i ∈ s.given) (f) :
    (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inl (.key i))).E f = f (.inl (.key (some (pub s.k))), (e, (s, τ))) := by
  have k : e.c.keep 0 (pub s.k, s.k) = e.c := by simp [Cache.keep, c]
  simp only [r_hon, exec, E_run_map, E_read, srcAns, if_pos h, look1, k, c, Option.map_some]

/-- After a session, the party i outputs its public data p, and V runs on p and the opened values. -/
def thenKey (i : Pt) (V : Pb → List O → Prog HX HY α) (vs : List O) : TP Pt Pb In HX HY A C α :=
  .ask (.inl (.key i)) fun b => match b with | .inl (.key (some p)) => viaHash (V p vs) | _ => Prog.fail
/-- **A session of a standard program on the ideal execution runs to its end**: if an allowed set W with an honest member i
approves m, the calls of session return all values of the program on the key and a fresh record. -/
theorem session_runs {idx d} (hs : Shape Γ idx d) {i W g a} (m : In) (ok : P.ok W) (hi : P.cor i = false) (hW : i ∈ W) (hg : g < n)
    (ha : idx a = some g) (hw : ∀ k, (Γ.W a [pub k, mk W]).isSome) (V : Pb → List O → Prog HX HY α) (G : α → Rat) :
    ((approveAll m ((inR (session i W g a m d)).bind (thenKey i V)) W).out (ideal Γ P x0 uY (stdSrc gen pub D mk n)).sys).E G =
      gen.E fun k => (D k).E fun x =>
        (((trace Γ a [pub k, mk W] m (two k x) d []).prog.bind (V (pub k))).run (lazy uY) []).E fun r => G r.1 := by
  rw [ideal_out]
  refine E_congr _ fun k => ?_
  obtain ⟨W', hw⟩ := Option.isSome_iff_exists.1 (hw k)
  refine (approveAll_eq (fun V => (({ appr := V.map (·, m, none) } : ESt Pt Pb In Sl X O), (({ k := k } : SSt Pt X), [])))
    (fun V j f => (r_hon ..).trans (E_ret _ _ _ _)) _ _ W []).trans ?_
  rw [E_run_bind]
  refine (run_inR (ideal Γ P x0 uY (stdSrc gen pub D mk n)) _ _ _).trans ((session_eq hs hi hW hg ha hw
    (signed_of ok hi hW (fun j hj => by simpa using hj) _) [] _ (fun vs τ => ((V (pub k) vs).run (lazy uY) τ).E fun r => G r.1)
    fun vs e s τ _ c ek h => ?_).trans (by simp only [E_run_bind]))
  subst ek
  exact (E_ask _ _ _ _ _).trans ((r_key c h _).trans (r_viaHash _ _ _ _ _))

/-- **A session on a pool opens the values of Γ under the key j that the input names.** -/
theorem pool_runs {F : Alg X Pb In Out HX HY} {D : Dist X} {idx d} (hs : Shape Γ idx d) (u : List J) (j0 j : J) {i W g a} (m : In)
    (ok : P.ok W) (hi : P.cor i = false) (hW : i ∈ W) (hg : g < n) (ha : idx a = some g) (hw : ∀ p, (Γ.W a [p, mk W]).isSome)
    (V : (J → Pb) → List O → Prog HX HY α) (G : α → Rat) :
    ((approveAll (j, m) ((inR (session i W g a (j, m) d)).bind (thenKey i V)) W).out
      (ideal (pool Γ j0) P (fun _ => x0) uY (poolSrc F x0 u D mk n)).sys).E G =
      (many F x0 u).gen.E fun k => D.E fun x => (((trace Γ a [F.pub (k j), mk W] m (two (k j) x) d []).prog.bind
        (V fun j => F.pub (k j))).run (lazy uY) []).E fun r => G r.1 := by
  refine (session_runs (pub := (many F x0 u).pub) (mk := fun W _ => mk W) (pool_shape hs j0) (j, m) ok hi hW hg ha
    (fun k => hw (F.pub (k j0))) V G).trans ?_
  simp only [E_map, trace_pool, two_at]; rfl

section schnorr
open Frm.Sig
variable {K Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- The signature (R, z) from the two opened values. -/
def sigOf : List (Y × X) → Y × X | [a, b] => (a.1, b.2) | _ => (0, 0)
theorem late_valid {uY : List HY} (hY : uY ≠ []) (a : Nat) (W : List Pt) (m : In) (x k : X) :
    ((((trace (late S) a [.key (S.φ x), mkSlot W] m (two x k) 2 []).prog.bind fun vs =>
      S.vf (Pt := Pt) (.key (S.φ x)) m (sigOf (K := K) vs)).run (lazy uY) []).E fun r => ind r.1) = 1 := by
  simp only [trace, late, hbind, HP.prog, two, Prog.bind, List.nil_append, List.cons_append, sigOf, Sigma.vf, E_ask]
  rw [E_lazy_none rfl]
  refine (E_congr _ fun y => ?_).trans (mass_unif hY)
  rw [E_lazy_some (y := y) (by simp [look]), E_ret]
  simp [S.lin]
/-- **Schnorr on a pool signs**: the values opened for the input (j, m) form a signature that verifies under the key j. -/
theorem pool_signs (hg : S.gen.mass = 1) (hX : S.uX ≠ []) (hY : uY ≠ []) {u : List J} (j0 j : J) {i W g} (m : In) (ok : P.ok W)
    (hi : P.cor i = false) (hW : i ∈ W) (hn : g < n) :
    ((approveAll (j, m) ((inR (session i W g g (j, m) 2)).bind (thenKey i fun p vs => S.vf (p j) m (sigOf (K := K) vs))) W).out
      (ideal (pool (late S) j0) P (fun _ => 0) uY (poolSrc S.alg 0 u (unif S.uX) mkSlot n)).sys).Pr id = 1 := by
  refine (pool_runs (F := S.alg) (mk := mkSlot) (late_shape S) u j0 j m ok hi hW hn rfl (fun _ => rfl) _ _).trans ?_
  refine Eq.trans (E_congr _ fun k => ?_) (prodF_mass (k := fun _ => S.gen) (fun _ => 0) (fun _ => hg) u)
  exact (E_congr _ fun x => late_valid (Pt := Pt) S hY g W m (k j) x).trans (mass_unif hX)
end schnorr
end Frm.Key
