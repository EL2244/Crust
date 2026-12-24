import Sylvanite.Witness.OmuProber
import Sylvanite.Witness.Live
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Spec.Final.Claims
/-!
The forger of Witness/OmuProber.lean when each request is first completed by a program, against a
server that answers the completed request as another server answers the bare one.
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Cheat
open Final Final.Model Final.Scheme Privacy Prober
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (M : Model Q R) (t : Bytes)
  (mk : Bytes → Bytes → Bytes → Comp Q R (Option Bytes))

/-- `prober`, where request `r` is sent as `mk pk ref r`. -/
def dressed (rs : List Bytes) (F : Bytes → Bytes → List (Option Bytes) → Bytes → Comp Q R Bytes)
    (xs : List Bytes) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let some (pk, ref) := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure (0, t, [])
  let as ← each (fun r => alone (hon (mk pk ref r)) >>= fun o =>
    Prod.snd <$> call (RG := Srv.Ans Leak) (.eval 0 t (o.getD r))) rs
  let ps ← alone (hon (each (fun x => (x, ·) <$> F pk ref as x) (xs.take (need S t rs))))
  pure (0, t, ps)

/-- KeyGen succeeds and `mk` fails on `r`. -/
noncomputable def misses (r : Bytes) : Comp Q R Bool :=
  Prober.fresh S >>= fun k => k.elim (pure false) fun k => Option.isNone <$> mk k.2 (S.ref k.1) r

/-- The same scheme with another BlindEvaluate. -/
abbrev serving (B : S.SK → Bytes → Bytes → Comp Q R (Leak × Option Bytes)) : Scheme Q R Leak :=
  { S with blindEval := B }

/-- The replies and the book after the requests `g r`. -/
def asked (sk : S.SK) (g : Bytes → Comp Q R (Option Bytes)) :
    List Bytes → Book → Comp Q R (List (Option Bytes) × Book)
  | [], b => pure ([], b)
  | r :: rs, b => do
    let o ← g r
    let a ← Prod.snd <$> S.blindEval sk t (o.getD r)
    Prod.map (a :: ·) id <$> asked sk g rs (if a.isSome then b.answer (0, t, S.reqId (o.getD r)) else b)

variable {S M t mk}

theorem serve_asked {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk))) (g rs b) :
    serve (M := M) S.servers (wrap S.noted (each (fun r => alone (hon (g r)) >>= fun o =>
      Prod.snd <$> call (RG := Srv.Ans Leak) (.eval 0 t (o.getD r))) rs) b) s =
      (·, s) <$> hon (asked S t sk g rs b) := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    simp only [each, asked, wrap_bind, wrap_map, wrap_call, wrap_alone, noted, serve_bind, serve_map,
      serve_call, serve_alone, servers, Scheme.onKey, hs, Prober.hon_bind, Prober.hon_map, map_bind,
      bind_map_left, Functor.map_map, ih, note, bind_assoc]
    rfl

open Classical in
/-- What follows the requests. -/
noncomputable def ending (S : Scheme Q R Leak) (t : Bytes) (sk : S.SK) (n : ℕ)
    (F : List (Option Bytes) → Bytes → Comp Q R Bytes) (xs : List Bytes)
    (o : List (Option Bytes) × Book) : Comp Q R Bool := do
  let ps ← each (fun x => (x, ·) <$> F o.1 x) (xs.take n)
  if S.OneMore o.2 (0, t, ps) then
    every (ps.map fun io => Prod.snd <$> S.verify sk t io.1 io.2) else pure false

theorem dressed_eq (rs F xs) :
    Prod.fst <$> serve S.servers (S.omu (dressed S M t mk rs F xs)) {} =
      hon (Prober.fresh S >>= fun k => k.elim (pure false) fun k =>
        asked S t k.1 (mk k.2 (S.ref k.1)) rs { keys := 1 } >>=
          ending S t k.1 (need S t rs) (F k.2 (S.ref k.1)) xs) := by
  classical
  simp only [Prober.fresh, omu, dressed, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call,
    servers, newSeed, Prober.hon_bind, Prober.hon_map, map_bind, bind_map_left, bind_assoc, pure_def,
    Prober.hon_pure, pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · simp [OneMore]; rfl
  simp only [note, Option.map_some, wrap_bind, serve_bind, Prober.hon_bind, bind_assoc, Option.elim]
  rw [serve_asked (sk := sk) (pk := pk) rfl]
  simp only [bind_map_left, wrap_alone, serve_map, serve_alone, Functor.map_map, pure_def,
    wrap_pure, serve_pure, pure_bind', ending, Prober.hon_bind]
  congr 1; funext as; congr 1; funext ps
  split_ifs
  · rw [serve_every (sk := sk) (pk := pk) rfl]; simp
  · rfl

theorem dressed_plain (rs F xs) :
    dressed S M t (fun _ _ _ => pure none) rs F xs = prober S M t rs F xs := rfl

theorem asked_le {H : ∀ q, R q} {B sk g} (k : List (Option Bytes) × Book → Comp Q R Bool) (rs b)
    (h : ∀ r ∈ rs, ∀ r', May H (g r) (some r') → S.reqId r' = S.reqId r ∧
      (Prod.snd <$> B sk t r').eval H = (Prod.snd <$> S.blindEval sk t r).eval H) :
    Pr ((asked (serving S B) t sk g rs b >>= k).eval H) (· = false) ≤
      Pr ((asked S t sk (fun _ => pure none) rs b >>= k).eval H) (· = false) +
        (rs.map fun r => Pr ((g r).eval H) (· = none)).sum := by
  induction rs generalizing b k with
  | nil => exact le_self_add
  | cons r rs ih =>
    simp only [asked, bind_assoc, pure_bind, List.map_cons, List.sum_cons, Option.getD_none]
    rw [eval_bind, pr_bind_ex, add_comm (Pr _ (· = none)), ← add_assoc, pr_eq_ex (p := (g r).eval H),
      add_comm]
    refine ex_le_add _ ?_
    rintro (_ | r') hr
    · exact le_add_right ((Pr_le_one ..).trans (by simp))
    obtain ⟨e1, e2⟩ := h r (by simp) r' hr
    refine le_add_left ?_
    simp only [Option.getD_some]
    rw [eval_bind, eval_bind, e2, pr_bind_ex, pr_bind_ex]
    refine ex_le_add _ fun a _ => ?_
    simp only [bind_map_left]
    rw [show (serving S B).reqId r' = S.reqId r from e1]
    exact ih _ _ fun r hr => h r (by simp [hr])

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem true_eq (p : PMF Bool) : p true = 1 - Pr p (· = false) := by
  rw [← pr_true_eq, ← Pr_add_not p (· = true)]
  simp only [Bool.not_eq_true]
  exact (ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top one_ne_top (Pr_le_one ..))).symm

/-- The forger loses no more than the failures of `mk`. -/
theorem dressed_ge {B rs F xs} {ε δ : ℝ≥0∞}
    (h : ∀ H sk pk, May H (Prober.fresh S) (some (sk, pk)) → ∀ r ∈ rs, ∀ r',
      May H (mk pk (S.ref sk) r) (some r') → S.reqId r' = S.reqId r ∧
      (Prod.snd <$> B sk t r').eval H = (Prod.snd <$> S.blindEval sk t r).eval H)
    (he : ∀ r ∈ rs, Pr (out (unif R) (misses S mk r) []) (· = true) ≤ ε)
    (h₀ : 1 - δ ≤ S.omuAdv (prober S (rom Q R) t rs F xs)) :
    1 - (δ + rs.length * ε) ≤
      (serving S B).omuAdv (dressed (serving S B) (rom Q R) t mk rs F xs) := by
  rw [← dressed_plain, omuAdv, real, dressed_eq, true_eq] at h₀
  rw [omuAdv, real, dressed_eq, true_eq]
  refine tsub_le_tsub_left ?_ _
  replace h₀ := (ENNReal.sub_le_sub_iff_left (Pr_le_one ..) one_ne_top).1 h₀
  refine le_trans ?_ (add_le_add h₀ le_rfl)
  refine (Pointwise.rom.pr_le_sum (Finset.univ : Finset (Option (Fin rs.length))) (a := fun _ => 1)
    (ε := 0) (B := fun _ => Bool)
    (d := fun i => i.elim (hon (Prober.fresh S >>= fun k => k.elim (pure false) fun k =>
        asked S t k.1 (fun _ => pure none) rs { keys := 1 } >>=
          ending S t k.1 (need S t rs) (F k.2 (S.ref k.1)) xs)) fun i => hon (misses S mk rs[i.val]))
    (F := fun i b => b = i.isSome) fun H _ τ e u => ?_).trans ?_
  swap
  · simp only [Fintype.sum_option, one_mul, add_zero, Option.elim, Option.isSome, rom_hon]
    exact add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ ε fun i _ => he _ (by simp)).trans (by simp))
  simp only [Fintype.sum_option, one_mul, add_zero, Option.elim_none, Option.elim_some,
    Option.isSome_none, Option.isSome_some, at_run_hon]
  rw [Fin.sum_univ_fun_getElem rs fun r => Pr ((misses S mk r).eval H) (· = true)]
  simp only [misses, eval_bind (c := Prober.fresh _), pr_bind_ex, ← Live.ex_list_sum, ← ex_add]
  refine ex_mono _ ?_
  rintro (_ | ⟨sk, pk⟩) hk
  · exact le_self_add
  refine (asked_le _ rs _ (h H sk pk hk)).trans (le_of_eq ?_)
  simp only [Option.elim_some, eval_map, Pr_map, Option.isNone_iff_eq_none]
  rfl

/-- `h` hash calls, one key and `e` requests. -/
def oneKey (h e : ℕ) : Count := ⟨h, 1, 0, e, 0, 0, 0, 0, 0, 0, 0⟩

theorem dressed_at {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {mk rs F xs a b}
    (ha : ∀ pk ref r, (mk pk ref r).QBound a) (hb : ∀ pk ref as x, (F pk ref as x).QBound b) :
    AtServers (dressed S Rom t mk rs F xs) (oneKey (rs.length * a + xs.length * b) rs.length) := by
  have z : ∀ (h : ℕ) (w : Srv → ℕ) (e : ℕ), (∀ r, w (.eval 0 t r) ≤ e) →
      (dressed S Rom t mk rs F xs).Cost (Sum.elim (Sum.elim Empty.elim fun _ => h) w)
        (w (.key none) + (rs.length * (h * a + e) + h * (xs.length * b))) := fun h w e he => by
    have al : ∀ {α} {c : Comp Bytes (Bridge.RB Bytes Block) α} {n}, c.QBound n →
        (alone (M := Rom) (RG := Srv.Ans Leak) (hon c)).Cost
          (Sum.elim (Sum.elim Empty.elim fun _ => h) w) (h * n) := fun hc =>
      Cost.subst (w := Sum.elim Empty.elim fun _ => h) (fun q => Cost.ask (Sum.inl q))
        (Cost.subst (w := fun _ => h * 1) (fun q => (Cost.ask (Sum.inr q)).mono (Nat.mul_one h).ge) (hc.smul h))
    refine Cost.bind (Cost.ask (Sum.inr _)) fun ⟨_, o⟩ => ?_
    rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
    refine Cost.bind (each_cost (fun r => (al (ha pk ref r)).bind fun o =>
      ((Cost.ask (Sum.inr (Srv.eval 0 t _))).map _).mono (he _)) rs) fun as => ?_
    refine Cost.bind' (m := 0) (al (each_cost (fun x => (hb pk ref as x).map _) _))
      (fun _ => .pure _ _) ?_
    simpa using Nat.mul_le_mul_left h (Nat.mul_le_mul_right b (List.length_take_le' ..))
  have y : ∀ (w : Srv → ℕ) (e n : ℕ), (∀ r, w (.eval 0 t r) ≤ e) → w (.key none) + rs.length * e ≤ n →
      Calls (dressed S Rom t mk rs F xs) w n := fun w e n he hn =>
    ((z 0 w e he).mono (by simpa using hn)).mono_weight fun q => by
      rcases q with (q | q) | q
      exacts [q.elim, le_rfl, le_rfl]
  refine ⟨((z 1 (fun _ => 0) 0 fun _ => le_rfl).mono (by simp [oneKey])).mono_weight fun q => ?_,
    y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_, y _ 1 _ ?_ ?_, y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_,
    y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_, y _ 0 _ ?_ ?_⟩
  · rcases q with (q | q) | q
    exacts [q.elim, le_rfl, le_rfl]
  all_goals simp [oneKey, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession,
    Srv.wFinish]

end Sylvanite.Witness.Cheat
