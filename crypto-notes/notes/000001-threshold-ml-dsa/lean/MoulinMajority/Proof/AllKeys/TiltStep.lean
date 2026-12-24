import Moulin.Proof.Chain.BridgeStep
import MoulinMajority.Proof.AllKeys.TiltFill
import MoulinMajority.Proof.AllKeys.TiltGate
import MoulinMajority.Proof.Reduction.BridgeCode
open Shared.Games.Lifted Moulin Moulin.Proof Moulin.Proof.Trees MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Tilt
open Classical Function Shared.Games Common Moulin.Proof Moulin.Proof.Trees MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Renyi.Ad
open Moulin.Proof.Chain (Cover layout centre made Good)
open Shared.Gauss.Core (avg_map avg_bind' avg_const avg_prod coin_true)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (cls : Proof.Class) (m : Proof.Class → Chain.Mode) (Smax : ℝ)

def actions : Bool → Acts layout (Action cls) | true => pooledActs cls Smax | false => (pooledActs cls Smax).sim
def answers (w : Bool) (x : Ask) (σ : Store) : PMF (x.Reply × Store) := fixed g (reply C (update m cls (Trees.mode w)) x σ)
abbrev Sorted (x : Ask) (σ : Store) (K : Finset (Fin C.blocks)) (U : Finset (Fin C.blocks × Fin 4)) : Prop :=
  Kind Nonce.rho source.x (actions cls Smax) (answers C g cls m) (fillAll cls) (fun σ => Pool cls C.opens σ.1) x σ K U
variable {C g cls m Smax} {l : List Kept} {set : Cover} {i : ℕ} {k : Kept} {K : Finset (Fin C.blocks)}
  {U : Finset (Fin C.blocks × Fin 4)} {ξ : Fin C.blocks → Block}

theorem answers_code (hk : l[i]? = some k) (w u F) : avg (answers C g cls m w (.use i u) (fillAll cls ξ (l, set))) F =
    avg (fixed g (code (share C l i) (update m cls (Trees.mode w) k.cls) k.s k.cls.row k.pk k.T u ((fillKey cls ξ k).tries, set)))
      fun o => F (o.elim (none, fillAll cls ξ (l, set)) fun x =>
        (some x.1, (l.map (fillKey cls ξ)).set i { k with tries := x.2.1 }, x.2.2)) := by
  have e : (l.map (fillKey cls ξ))[i]? = some (fillKey cls ξ k) := by rw [List.getElem?_map, hk]; rfl
  simp only [answers, reply, fillAll, e, share_fill, fixed_map', avg_map]
  exact congrArg _ (funext fun o => by cases o <;> rfl)
theorem answers_late (hk : l[i]? = some k) (w u F) : avg (answers C g k.cls m w (.use i u) (fillAll k.cls ξ (l, set))) F =
    avg (fixed g (late (share C l i) (Trees.mode w) k.s k.cls.row k.pk k.T u (Trees.fill ξ k.tries, set)))
      fun o => F (o.elim (none, fillAll k.cls ξ (l, set)) fun x =>
        (some x.1, (l.map (fillKey k.cls ξ)).set i { k with tries := x.2.1 }, x.2.2)) := by
  rw [answers_code hk, update_self, show (fillKey k.cls ξ k).tries = Trees.fill ξ k.tries from if_pos rfl]
  cases w <;> rfl
theorem set_fill (t : Attempts) : ((l.map (fillKey k.cls ξ)).set i { k with tries := Trees.fill ξ t }, set) =
    fillAll k.cls ξ (l.set i { k with tries := t }, set) := by
  simp only [fillAll, List.map_set, fillKey, if_true]
theorem answers_use (hk : l[i]? = some k) {w u} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late (share C l i) (Trees.mode w) k.s k.cls.row k.pk k.T u (Trees.fill ξ k.tries, set) = (fun x => some (v x, t' x, set)) <$> p)
    (F) : avg (answers C g k.cls m w (.use i u) (fillAll k.cls ξ (l, set))) F = avg (fixed g p) fun x =>
      F (some (v x), (l.map (fillKey k.cls ξ)).set i { k with tries := t' x }, set) := by
  rw [answers_late hk, h, fixed_map', avg_map]; rfl
theorem sorted_none (inv : Pool k.cls C.opens l K U) (hk : l[i]? = some k) {u} (h : ∀ w (ξ : Fin C.blocks → Block),
    late (share C l i) (Trees.mode w) k.s k.cls.row k.pk k.T u (Trees.fill ξ k.tries, set) = pure none) :
    Sorted C g k.cls m Smax (.use i u) (l, set) K U :=
  .idle (.pure (none, l, set)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w ξ F => by
    rw [answers_late hk, h, avg_pure]; exact avg_pure ..

theorem sorted_next1 (inv : Pool k.cls C.opens l K U) (hk : l[i]? = some k) (no j msg Wq) :
    Sorted C g k.cls m Smax (.use i (.commit no j msg Wq)) (l, set) K U := by
  by_cases ok : ∃ τ, k.tries.get no j = some τ ∧ τ.stage = .made ∧ k.tries.mus.length < (share C l i).opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (Bridge.opening k.cls.row k.pk set msg Wq)).map fun x => (some x.2.1, l.set i { k with
      tries := ⟨(k.tries.put no j { τ with stage := .opened x.1 x.2.1 x.2.2 }).blocks, x.1 :: k.tries.mus⟩ }, set))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened hk rfl h st room (leaves_fixed' g (Bridge.opening_picked msg Wq) x hx)
    · rw [answers_use hk (Bridge.late_next1 (mode_ne w) (get_fill_of ξ h) st room msg Wq), avg_map]
      refine congrArg _ (funext fun x => congrArg (fun σ => F (_, σ)) (.trans ?_ (set_fill _)))
      exact congrArg (fun b => ((l.map (fillKey k.cls ξ)).set i { k with tries := ⟨b, _⟩ }, set))
        (congrArg Attempts.blocks (put_fill ξ k.tries no j { τ with stage := .opened x.1 x.2.1 x.2.2 }))
  · refine sorted_none inv hk fun w ξ => Bridge.late_next1_none fun τ' h st room => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, e, e'.trans st, room⟩
theorem sorted_next2 (inv : Pool k.cls C.opens l K U) (hk : l[i]? = some k) (no j c) :
    Sorted C g k.cls m Smax (.use i (.test no j c)) (l, set) K U := by
  by_cases ok : ∃ τ mu w p, k.tries.get no j = some τ ∧ τ.stage = .opened mu w p
  · obtain ⟨τ, mu, v, p, h, st⟩ := ok
    refine .idle ((unif Fp).map fun gv => (some gv,
      l.set i { k with tries := k.tries.put no j { τ with stage := .gated mu v p c gv } }, set))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.gated hk rfl h st c x
    · rw [answers_use hk (Bridge.late_next2 (get_fill_of ξ h) st c), avg_map, fixed_sample']
      refine congrArg _ (funext fun gv => congrArg (fun σ => F (_, σ)) (.trans ?_ (set_fill _)))
      exact congrArg (fun t => ((l.map (fillKey k.cls ξ)).set i { k with tries := t }, set))
        (put_fill ξ k.tries no j { τ with stage := .gated mu v p c gv })
  · refine sorted_none inv hk fun w ξ => Bridge.late_next2_none fun τ' h mu v p st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem sorted_block (inv : Pool k.cls C.opens l K U) (hk : l[i]? = some k) (no a) :
    Sorted C g k.cls m Smax (.use i (.block no a)) (l, set) K U := by
  by_cases ok : k.tries.blocks.lookup no = none ∧ k.tries.blocks.length < (share C l i).blocks
  · obtain ⟨B, new, keep, same⟩ := inv.made (no := no) hk rfl ok.2
    let blank (e : Fin 4 → Both Fp) (j : Fin 4) : Attempt :=
      ⟨0, B, 0, a j, (fun k => ((e j).1 k).valMinAbs, fun k => ((e j).2 k).valMinAbs), 0, .made⟩
    refine .make B new ((unif _).map fun e => (some fun j => (blank e j).e,
      l.set i { k with tries := ⟨k.tries.blocks ++ [(no, blank e)], k.tries.mus⟩ }, set))
      (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep _ fun _ => ⟨rfl, rfl⟩
    · rw [answers_use hk ((Bridge.late_block a).trans
        (if_pos ⟨by rw [lookup_fill, ok.1]; rfl, (length_fill ξ _).trans_lt ok.2⟩)), fixed_sample', made, avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [avg_map]
      refine congrArg _ (funext fun e => congrArg (fun σ => F (_, σ)) (.trans ?_ (set_fill _)))
      rw [List.map_congr_left (same ξ b)]
      refine congrArg (fun z => ((l.map (fillKey k.cls ξ)).set i { k with tries := ⟨z, _⟩ }, set)) ?_
      refine .trans ?_ (List.map_append ..).symm
      have old : Trees.fill (update ξ B b) k.tries = Trees.fill ξ k.tries :=
        (if_pos rfl).symm.trans ((congrArg Kept.tries (same ξ b k (List.mem_of_getElem? hk))).trans (if_pos rfl))
      refine congrArg₂ _ (congrArg Attempts.blocks old.symm) (congrArg (fun f => [(no, f)]) (funext fun j => ?_))
      have : atPlace (update ξ B b) B = b := (atPlace_val _ B).trans (update_self ..)
      simp only [fillTry, blank, this]
  · refine sorted_none inv hk fun w ξ => (Bridge.late_block a).trans
      (if_neg fun h => ok ⟨?_, (length_fill ξ _).symm.trans_lt h.2⟩)
    exact Option.map_eq_none_iff.1 ((lookup_fill ξ _ no).symm.trans h.1)
theorem sorted_next3 (ch : ∀ w, Chances (actions k.cls Smax w)) (inv : Pool k.cls C.opens l K U) (hk : l[i]? = some k)
    (no j) : Sorted C g k.cls m Smax (.use i (.release no j)) (l, set) K U := by
  by_cases ok : ∃ τ mu w p gv, k.tries.get no j = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, gn, free, picked, keep⟩ := inv.done hk rfl h st
    let a : Action k.cls := (⟨k.s, inv.passes hk rfl⟩, gv, p.c)
    refine .use B j a old free Pair _
      (meas_seen k.cls.row k.A j (centre k.cls.row { τ with x := 0 }) (v + scale p.c k.T))
      (fun o => some (o.map fun Z => modq Z.1)) (_, set) keep fun w ξ F => ?_
    have x : (fillTry ξ j τ).x = slice (Block.nonce (ξ B)) j := by simp only [fillTry, gn, atPlace_val]
    have put := put_fill ξ k.tries no j { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late (share C l i) (Trees.mode w) k.s k.cls.row k.pk k.T
        (.release no j) (Trees.fill ξ k.tries, set) = sample pa >>= fun acc => sample pz >>= fun Z =>
          pure (some (if acc then some (modq Z.1) else none, t', set))) {y : ℝ} (hy : pa true = .ofReal y) (h0 : 0 ≤ y) :
        avg (answers C g k.cls m w (.use i (.release no j)) (fillAll k.cls ξ (l, set))) F =
          .ofReal y * avg pz (fun Z => F (some (some (modq Z.1)),
            (l.map (fillKey k.cls ξ)).set i { k with tries := t' }, set)) +
          .ofReal (1 - y) * F (some none, (l.map (fillKey k.cls ξ)).set i { k with tries := t' }, set) := by
      rw [answers_use hk (p := sample pa >>= fun acc => sample pz >>= fun Z => pure (acc, Z))
        (v := fun x => if x.1 then some (modq x.2.1) else none) (t' := fun _ => t') (e.trans (by
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))]
      simp only [fixed_bind', fixed_sample', fixed_pure', avg_bind']
      rw [avg_bool hy h0]
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, avg_const]
    have c := ch w j a (source.x (ξ B))
    rw [law _ _ _ (Bridge.late_next3 (get_fill_of ξ h) st) (y := (actions k.cls Smax w).p j a (source.x (ξ B))) ?_ c.1,
      blur_eq _ _ _ _ (ξ B) x _ _ (actions k.cls Smax w) a ?_, ← set_fill, ← put]
    · rfl
    · cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · exact (shift_real k.cls k.s Smax j gv picked).trans (if_pos rfl).symm
    · cases w
      · rw [if_neg fun h => nomatch h]; exact coin_true c.2
      · rw [if_pos (show Trees.mode true = .split from rfl), x]; exact gate_real _ k.s Smax j gv picked (ξ B)
  · refine sorted_none inv hk fun w ξ => Bridge.late_next3_none fun τ' h mu v p gv st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem sorted_other (inv : Pool cls C.opens l K U) (hk : l[i]? = some k) (hc : k.cls ≠ cls) (u) :
    Sorted C g cls m Smax (.use i u) (l, set) K U := by
  refine .idle ((fixed g (code (share C l i) (m k.cls) k.s k.cls.row k.pk k.T u (k.tries, set))).map fun o =>
    o.elim (none, l, set) fun x => (some x.1, l.set i { k with tries := x.2.1 }, x.2.2)) (fun r hr => ?_) fun w ξ F => ?_
  · obtain ⟨_ | x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exacts [inv, inv.other hk hc _]
  · rw [answers_code hk, update_of_ne hc, show (fillKey cls ξ k).tries = k.tries from if_neg hc, avg_map]
    refine congrArg _ (funext fun o => ?_)
    cases o
    · rfl
    · simp only [Option.elim, fillAll, List.map_set, fillKey, if_neg hc]
theorem sorted (ch : ∀ w, Chances (actions cls Smax w)) (x : Ask) (σ : Store) (inv : Pool cls C.opens σ.1 K U) :
    Sorted C g cls m Smax x σ K U := by
  obtain ⟨l, set⟩ := σ
  rcases x with y | ⟨c, rho, A, s⟩ | ⟨i, u⟩
  · refine .idle ((fixed g (Chain.read set y)).map (·, l, set)) (fun r hr => ?_) fun w ξ F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [answers, fillAll, reply, fixed_map', avg_map]
  · by_cases ok : Passes c.row s ∧ Good c A
    · refine .idle (.pure (true, l ++ [⟨c, rho, A, s, ⟨[], []⟩⟩], set))
        (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv.joined ok.1 ..) fun w ξ F => ?_
      have e : fillKey cls ξ ⟨c, rho, A, s, ⟨[], []⟩⟩ = ⟨c, rho, A, s, ⟨[], []⟩⟩ := by
        unfold fillKey; split_ifs <;> rfl
      simp only [answers, fillAll, reply, if_pos ok, fixed_pure', avg_pure, List.map_append, List.map_singleton, e]
      exact avg_pure ..
    · refine .idle (.pure (false, l, set)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv)
        fun w ξ F => ?_
      simp only [answers, reply, if_neg ok, fixed_pure', avg_pure]
      exact avg_pure ..
  · rcases hk : l[i]? with _ | k
    · refine .idle (.pure (none, l, set)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv)
        fun w ξ F => ?_
      simp only [answers, fillAll, reply, List.getElem?_map, hk, Option.map_none, fixed_pure', avg_pure]
      exact avg_pure ..
    · by_cases hc : k.cls = cls
      · subst hc
        cases u
        exacts [sorted_block inv hk .., sorted_next1 inv hk .., sorted_next2 inv hk .., sorted_next3 ch inv hk ..]
      · exact sorted_other inv hk hc u
end MoulinMajority.AllKeys.Tilt
