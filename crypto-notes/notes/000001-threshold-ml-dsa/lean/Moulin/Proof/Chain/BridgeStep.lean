import Moulin.Proof.Chain.BridgeCode
import Moulin.Proof.Chain.BridgeFill
import Moulin.Proof.Chain.BridgeUnits
import Moulin.Proof.Gauss.Core.Base
open Common Shared.Games.Lifted
noncomputable section
namespace Moulin.Proof.Trees
open Classical Function Moulin.Proof.Renyi.Ad Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Gauss.Core (avg_map avg_bind' avg_const avg_prod coin_true)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair coin)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (cls : Class) (rho : Key) (set : Cover) (Smax : ℝ)

def mode : Bool → Mode | true => .split | false => .sim
def world : Bool → Acts layout (Fp × Chal) | true => acts cls.row s Smax | false => (acts cls.row s Smax).sim
def host (w : Bool) (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) :=
  fixed g ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2)
def named (t : Attempts) : Pair × State := (s, ⟨A, T, some (cls, rho), t, set⟩)
variable {C g s A T cls rho set Smax}
theorem mode_ne (w : Bool) : mode w ≠ .set := by cases w <;> exact fun h => nomatch h
theorem host_use {w u t} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) = (fun x => some (v x, t' x, set)) <$> p) (F) :
    avg (host C g w (.use u) (named s A T cls rho set t)) F =
      avg (fixed g p) fun x => F (some (v x), named s A T cls rho set (t' x)) := by
  have e : code C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h, fixed_map', avg_map]
theorem host_none {w u t} (h : late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) = pure none) :
    host C g w (.use u) (named s A T cls rho set t) = .pure (none, named s A T cls rho set t) := by
  have e : code C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h]; rfl
theorem avg_bool {p : PMF Bool} {x : ℝ} (h : p true = .ofReal x) (h0 : 0 ≤ x) (G : Bool → ℝ≥0∞) :
    avg p G = .ofReal x * G true + .ofReal (1 - x) * G false := by
  have e : p false + p true = 1 := by rw [← tsum_bool, p.tsum_coe]
  rw [avg, tsum_bool, add_comm, ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ← h,
    ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) e]

variable {t : Attempts} {K : Finset (Fin C.blocks)} {U : Finset (Fin C.blocks × Fin 4)}
variable (g s A T cls rho set Smax) in
abbrev Is (x : Ask) (t : Attempts) (K : Finset (Fin C.blocks)) (U : Finset (Fin C.blocks × Fin 4)) : Prop :=
  Kind Nonce.rho source.x (world s cls Smax) (host C g) (fun ξ t => named s A T cls rho set (fill ξ t)) (Inv C.opens) x t K U
theorem is_none (inv : Inv C.opens t K U) {u}
    (h : ∀ w (ξ : Fin C.blocks → Block), late C (mode w) s cls.row ⟨rho, A, high T⟩ T u (fill ξ t, set) = pure none) :
    Is g s A T cls rho set Smax (.use u) t K U :=
  .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w ξ F => by
    rw [host_none (h w ξ), avg_pure, avg_pure]
theorem of_get_fill {ξ : Fin C.blocks → Block} {no i τ'} (h : (fill ξ t).get no i = some τ') :
    ∃ τ, t.get no i = some τ ∧ τ.stage = τ'.stage := by
  obtain ⟨τ, e, rfl⟩ := Option.map_eq_some_iff.1 ((get_fill ξ t no i).symm.trans h)
  exact ⟨τ, e, rfl⟩
theorem get_fill_of (ξ : Fin C.blocks → Block) {no i τ} (h : t.get no i = some τ) :
    (fill ξ t).get no i = some (fillTry ξ i τ) := by rw [get_fill, h]; rfl

theorem is_next1 (inv : Inv C.opens t K U) (no i msg aw sh) :
    Is g s A T cls rho set Smax (.use (.commit no i msg aw sh)) t K U := by
  by_cases ok : ∃ τ, t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (opening cls.row ⟨rho, A, high T⟩ set msg aw sh)).map fun x => (some x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened h st room (leaves_fixed' g (opening_picked msg aw sh) x hx)
    · rw [host_use (late_next1 (mode_ne w) (get_fill_of ξ h) st room msg aw sh), avg_map]
      refine congrArg _ (funext fun x => congrArg (fun b => F (_, named s A T cls rho set ⟨b, _⟩)) ?_)
      exact congrArg Attempts.blocks (put_fill ξ t no i { τ with stage := .opened x.1 x.2.1 x.2.2 })
  · refine is_none inv fun w ξ => late_next1_none fun τ' h st room => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, e, e'.trans st, room⟩
theorem is_next2 (inv : Inv C.opens t K U) (no i c) : Is g s A T cls rho set Smax (.use (.test no i c)) t K U := by
  by_cases ok : ∃ τ mu w p, t.get no i = some τ ∧ τ.stage = .opened mu w p
  · obtain ⟨τ, mu, v, p, h, st⟩ := ok
    refine .idle ((unif Fp).map fun gv => (some gv, t.put no i { τ with stage := .gated mu v p c gv }))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.gated h st c x
    · rw [host_use (late_next2 (get_fill_of ξ h) st c), avg_map, fixed_sample']
      exact congrArg _ (funext fun gv => congrArg (fun b => F (_, named s A T cls rho set b))
        (put_fill ξ t no i { τ with stage := .gated mu v p c gv }))
  · refine is_none inv fun w ξ => late_next2_none fun τ' h mu v p st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem is_block (inv : Inv C.opens t K U) (no a) : Is g s A T cls rho set Smax (.use (.block no a)) t K U := by
  by_cases ok : t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · obtain ⟨new, keep, same⟩ := inv.made (no := no) ⟨_, ok.2⟩ rfl
    let blank (e : Fin 4 → Both Fp) (i : Fin 4) : Attempt :=
      ⟨0, t.blocks.length, 0, a i, (fun k => ((e i).1 k).valMinAbs, fun k => ((e i).2 k).valMinAbs), 0, .made⟩
    refine .make _ new ((unif _).map fun e => (some fun i => (blank e i).e, { t with blocks := t.blocks ++ [(no, blank e)] }))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep _ fun _ => ⟨rfl, rfl⟩
    · rw [host_use ((late_block a).trans (if_pos ⟨by rw [lookup_fill, ok.1]; rfl, (length_fill ξ t).trans_lt ok.2⟩)),
        fixed_sample', made, avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [avg_map]
      refine congrArg _ (funext fun e => congrArg (fun l => F (_, named s A T cls rho set ⟨l, _⟩)) ?_)
      refine .trans ?_ (List.map_append ..).symm
      refine congrArg₂ _ (congrArg Attempts.blocks (same ξ b).symm) (congrArg (fun f => [(no, f)]) (funext fun i => ?_))
      have : atPlace (update ξ ⟨_, ok.2⟩ b) t.blocks.length = b := (atPlace_val _ ⟨_, ok.2⟩).trans (update_self ..)
      simp only [fillTry, blank, this]
  · refine is_none inv fun w ξ => (late_block a).trans (if_neg fun h => ok ⟨?_, (length_fill ξ t).symm.trans_lt h.2⟩)
    exact Option.map_eq_none_iff.1 ((lookup_fill ξ t no).symm.trans h.1)
theorem is_next3 (ch : ∀ w, Chances (world s cls Smax w)) (inv : Inv C.opens t K U) (no i) :
    Is g s A T cls rho set Smax (.use (.release no i)) t K U := by
  by_cases ok : ∃ τ mu w p gv, t.get no i = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, gn, free, picked, keep⟩ := inv.done h st
    refine .use B i (gv, p.c) old free Pair _
      (meas_seen cls.row A i (centre cls.row { τ with x := 0 }) (v + scale p.c T))
      (fun o => some (o.map fun Z => modq Z.1)) _ keep fun w ξ F => ?_
    have x : (fillTry ξ i τ).x = slice (Block.nonce (ξ B)) i := by simp only [fillTry, gn, atPlace_val]
    have put := put_fill ξ t no i { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late C (mode w) s cls.row ⟨rho, A, high T⟩ T (.release no i)
        (fill ξ t, set) = sample pa >>= fun acc => sample pz >>= fun Z =>
          pure (some (if acc then some (modq Z.1) else none, t', set))) {y : ℝ} (hy : pa true = .ofReal y) (h0 : 0 ≤ y) :
        avg (host C g w (.use (.release no i)) (named s A T cls rho set (fill ξ t))) F =
          .ofReal y * avg pz (fun Z => F (some (some (modq Z.1)), named s A T cls rho set t')) +
          .ofReal (1 - y) * F (some none, named s A T cls rho set t') := by
      rw [host_use (p := sample pa >>= fun acc => sample pz >>= fun Z => pure (acc, Z))
        (v := fun x => if x.1 then some (modq x.2.1) else none) (t' := fun _ => t') (e.trans (by
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))]
      simp only [fixed_bind', fixed_sample', fixed_pure', avg_bind']
      rw [avg_bool hy h0]
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, avg_const]
    have c := ch w i (gv, p.c) (source.x (ξ B))
    rw [law _ _ _ (late_next3 (get_fill_of ξ h) st) (y := (world s cls Smax w).p i (gv, p.c) (source.x (ξ B))) ?_ c.1,
      blur_eq _ _ _ _ (ξ B) x _ _ (world s cls Smax w) (gv, p.c) ?_, ← put]
    · rfl
    · cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · exact (shift_real cls s Smax i gv picked).trans (if_pos rfl).symm
    · cases w
      · rw [if_neg fun h => nomatch h]; exact coin_true c.2
      · rw [if_pos (show mode true = .split from rfl), x]; exact gate_real _ s Smax i gv picked (ξ B)
  · refine is_none inv fun w ξ => late_next3_none fun τ' h mu v p gv st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem is_kind (ch : ∀ w, Chances (world s cls Smax w)) (x : Ask) (inv : Inv C.opens t K U) :
    Is g s A T cls rho set Smax x t K U := by
  rcases x with y | ⟨c, k⟩ | u
  · refine .idle ((fixed g (Proof.Chain.read set y)).map (·, t)) (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [host, named, reply, fixed_map', avg_map]
  · exact .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w ξ F =>
      (avg_pure _ _).trans (avg_pure (none, t) fun r => F (r.1, named s A T cls rho set (fill ξ r.2))).symm
  · cases u
    exacts [is_block inv .., is_next1 inv .., is_next2 inv .., is_next3 ch inv ..]
end Moulin.Proof.Trees
