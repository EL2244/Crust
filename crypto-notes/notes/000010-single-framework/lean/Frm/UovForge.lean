import Frm.UovMore
import Frm.StdKeyShape
namespace Frm.Oil
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Key Arith
attribute [local instance 5000] Classical.propDecidable
variable {K Key Pk Sa Vn U V J Pt In : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]

abbrev FP (K Pk Sa V J Pt In α : Type) := Prog (Qu Pt In Nat (In × Sa)) (Ans Pt (Pk ⊕ List Pt) In (Sa × V) (J → K)) α
/-- Run slot 0 on each message of the list and keep targets and signatures. Then take the target t of m and output the sum of the
signatures with the weights w ts t, a function of the targets alone. -/
def combine (w : List (J → K) → (J → K) → List K) (i : Pt) (m : In) :
    List In → List (J → K) → List V → FP K Pk Sa V J Pt In (Pt × In × Sa × V)
  | [], ts, σs => .ask (.inr (.inr (.inr (m, 0)))) fun a => match a with
    | .inr (.inr (.inr t)) => .ret (i, m, 0, comb ((w ts t).zip σs)) | _ => Prog.fail
  | m' :: l, ts, σs => .ask (.inl (.approve (i, m', none))) fun _ => .ask (.inr (.inl (.bind 0 m'))) fun _ =>
    .ask (.inr (.inl (.opn 0 m'))) fun a => .ask (.inr (.inl (.opn 0 m'))) fun b => match a, b with
    | .inr (.inl (.val (some s))), .inr (.inl (.val (some σ))) => .ask (.inr (.inr (.inr (m', s.1)))) fun c => match c with
      | .inr (.inr (.inr t)) => combine w i m l (ts ++ [t]) (σs ++ [σ.2]) | _ => Prog.fail
    | _, _ => Prog.fail
/-- Load the key and slot 0 for the party i, then combine. -/
def forger (w : List (J → K) → (J → K) → List K) (i : Pt) (W : List Pt) (m : In) (l : List In) :
    FP K Pk Sa V J Pt In (Pt × In × Sa × V) :=
  .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 W)))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ =>
  combine w i m l [] []
/-- The weights add up to 1 and combine the targets ts to t. -/
def Hits (w : List (J → K) → (J → K) → List K) (ts : List (J → K)) (t : J → K) : Prop :=
  Arith.lsum ((w ts t).zip ts) (·.1) = 1 ∧ comb ((w ts t).zip ts) = t

variable {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col : Key → V → J → U} (hc : S.Inv col) (w : List (J → K) → (J → K) → List K)
  {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W) (hP : P.cor i = false) {m : In} {uY : List (J → K)} (k : Key)
noncomputable def fStep (S : Oil K Key Pk Sa Vn U V J) (In : Type) (col : Key → V → J → U) (P : Pol Pt) (uY : List (J → K)) (k : Key) :=
  rStep ((S.fix k).alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr 1 uY
    { (S.mayo col).prog K (In := In) with once := false } P 0
include h hc hW hi hP
theorem combine_run {x} (hx : ((S.mayo col).slot K (S.record k)).Supp x) (l : List In) (nd : (m :: l).Nodup) (ts) (ap e s τ)
    (c0 : e.c 0 = some (.inl (S.pub k), S.record k)) (c1 : e.c 1 = some (.inr W, x)) (h0 : (i, 0) ∈ e.held) (h1 : (i, 1) ∈ e.held)
    (hg : i ∈ s.given) (ha : ∀ a ∈ ap, a.2.1 ≠ m) (hp : ∀ m' ∈ l, e.ph (0, some m') = none)
    (hτ : ∀ m' ∈ m :: l, ∀ z, look τ (m', z) = none) :
    (iid (unif uY) l.length).E (fun us => (unif uY).Pr fun t => decide (Hits w (ts ++ us) t)) ≤
      ((combine w i m l ts (ts.map fun t => x.2.2.1 + app x.2.1 t)).run (wrap note (fStep S In col P uY k)) (ap, (e, (s, τ)))).E
        fun r => ((Ev.last P false S.vf (r.1, r.2.1)).run (fStep S In col P uY k) r.2.2).E fun z => ind z.1 := by
  induction l generalizing ts ap e τ with
  | nil =>
    have ns : ¬ P.Signed false ap m := fun a => let ⟨_, _, _, a⟩ := Ev.signed_free P a; ha _ a rfl
    simp only [iid, List.length_nil, E_pure, List.append_nil, combine, E_ask, Ev.E_note, fStep, r_hash, E_ret, Ev.noted,
      E_lazy_none (hτ m List.mem_cons_self 0), Ev.last, r_hon, exec, E_run_map, E_read, look1, srcAns, hg, if_true, Cache.keep, c0,
      Option.isSome_some, Option.map_some, ns, if_false, vf, viaHash, E_H, E_call]
    refine E_mono _ fun t => ?_
    rw [E_lazy_some (y := t) (by simp [look])]
    dsimp only
    by_cases g : Hits w ts t
    · have := reuse_span h hc _ hx _ g.1
      rw [g.2] at this
      rw [decide_eq_true g, _root_.decide_eq_true (p := _ = t) (by rw [List.zip_map_right]; exact this)]; exact Rat.le_refl
    · rw [decide_eq_false g]; exact ind_nonneg _
  | cons m' l ih =>
    have nd' := List.nodup_cons.1 nd
    have nd2 := List.nodup_cons.1 nd'.2
    have pb : ∀ e' : ESt Pt (Pk ⊕ List Pt) In Nat (MX Sa (J → V) V Key) (Sa × V), e'.c = e.c →
        pubs e'.c [0, 0 + 1] = some [.inl (S.pub k), .inr W] := fun e' q => by simp [pubs, q, c0, c1]
    simp only [iid, List.length_cons, E_bind, E_map, combine, E_ask, Ev.E_note, fStep, Ev.noted]
    rw [r_hon]; simp only [exec, E_ret]
    rw [bind_step (h := ?b)]
    case b => exact ⟨hp m' List.mem_cons_self, _, W, pb _ rfl, rfl, ⟨W, hW, i, hi, hP, .inl List.mem_cons_self⟩, i, hP,
      by simp [Mayo.prog, h0, h1]⟩
    rw [opn_step (m' := m') (vs := []) (p := [.inl (S.pub k), .inr W]) (φ := fun v => ((v 1).1, 0)) (h := ?a) (hp := ?b) (hφ := ?c)]
    case a => exact if_pos rfl
    case b => exact pb _ rfl
    case c => rfl
    rw [r_net]
    simp only [exec, put, if_true, Mayo.prog, pb _ rfl, List.nil_append, HP.prog, E_run_map, E_H, E_ask, E_ret, Cache.val, c1,
      Option.map_some, Option.getD_some, E_lazy_none (hτ m' (by simp) _), Ev.E_note, r_hash, Ev.noted]
    refine E_mono _ fun t => ?_
    rw [E_lazy_some (y := t) (by simp [look])]
    have := ih (List.nodup_cons.2 ⟨fun a => nd'.1 (List.mem_cons_of_mem _ a), nd2.2⟩) (ts ++ [t]) ((i, m', none) :: ap)
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons, List.map_nil, fStep] at this
    refine this _ _ c0 c1 h0 h1 ?_ ?_ ?_
    · intro a q; rcases List.mem_cons.1 q with rfl | q
      · exact fun z => nd'.1 (z ▸ List.mem_cons_self)
      · exact ha a q
    · intro a q
      have : a ≠ m' := fun z => nd2.1 (z ▸ q)
      simp [put, Prg.name, this, hp a (List.mem_cons_of_mem _ q)]
    · intro a q z
      have : m' ≠ a := fun y => by
        rcases List.mem_cons.1 q with rfl | q
        · exact nd'.1 (y ▸ List.mem_cons_self)
        · exact nd2.1 (y ▸ q)
      simp only [look, Prod.mk.injEq, this, false_and, if_false]
      exact hτ a (by rcases List.mem_cons.1 q with rfl | q <;> simp [*]) z

/-- **A reusable slot is forged**, for each key with some system of full rank: the forger wins on m whenever its weights write the
target of m as an affine combination of the targets of the other messages. -/
theorem reuse_forged (hs : S.salt.mass = 1) (f : ∃ v, S.Full k (S.vin v)) (l : List In) (nd : (m :: l).Nodup) :
    (iid (unif uY) l.length).E (fun ts => (unif uY).Pr fun t => decide (Hits w ts t)) ≤
      forge P false S.vf (S.reusable In col P uY k) (forger w i W m l) := by
  have a : ∀ G : _ → Rat, ((S.reusable In col P uY k).init.E fun s => ((forger w i W m l).run
      (wrap note (fStep S In col P uY k)) ([], s)).E G) = ((S.mayo col).slot K (S.record k)).E fun x =>
      ((combine w i m l [] []).run (wrap note (fStep S In col P uY k))
        ([], ({ c := put (put (fun _ => none) 0 (some (.inl (S.pub k), S.record k))) 1 (some (.inr W, x)), held := [(i, 1), (i, 0)] },
          ({ k := S.record k, given := [i], slot := put (fun _ => none) 0 (some (W, x)), handed := [(0, i)] }, [])))).E G := fun G => by
    unfold forger
    generalize combine (Pk := Pk) (Sa := Sa) (V := V) w i m l [] [] = T
    have b : ∀ F : RS Pt (Pk ⊕ List Pt) In Nat (MX Sa (J → V) V Key) (Sa × V) (In × Sa) (J → K) → Rat,
        (S.reusable In col P uY k).init.E F = F ({}, ({ k := S.record k }, [])) := fun F => by
      refine (E_map _ _ _).trans ?_
      dsimp only [Res.par, stdSrc, oracle, alg, fix]
      simp only [E_bind, E_map, E_pure]; rfl
    refine (b _).trans ?_
    generalize e : T.run (wrap note (fStep S In col P uY k)) = F
    simp only [E_ask, Ev.E_note, Ev.noted, e]
    simp [-Prod.exists, fStep, r_src, r_net, stdSrc, exec, E_run_map, E_read, look1, srcAns, put, Cache.keep, hi, alg, fix, record]
  unfold forge Pr
  rw [Comp.E_out, Ev.game_last]
  refine Rat.le_trans ?_ (le_of_eq' (E_congr _ fun s => (E_run_bind _ _ _ _ _).trans (E_run_via note (fStep S In col P uY k) _ [] s fun r =>
    ((Ev.last P false S.vf (r.1, r.2.1)).run (fStep S In col P uY k) r.2.2).E fun z => ind z.1)).symm)
  refine Rat.le_trans ?_ (le_of_eq' (a _).symm)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, slot_mass h hs col (S.record k) f, Rat.one_mul])) (E_mono_supp
    (f := fun _ => (iid (unif uY) l.length).E fun ts => (unif uY).E fun t => ind (decide (Hits w ts t))) fun x hx => ?_)
  exact combine_run h hc w hW hi hP k hx l nd [] [] _ _ [] (by simp [put]) (by simp [put]) (by simp) (by simp) (by simp) nofun
    (fun _ _ => rfl) fun _ _ _ => rfl
end Frm.Oil
