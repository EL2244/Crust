import Refine.GyreHelped.Statement.Hides
import Refine.GyreHelped.Proof.HandsOff
import Refine.GyreHelped.Proof.HandOff
import Refine.GyreHelped.Proof.GameInv
import Refine.GyreHelped.Proof.Hash
import Refine.GyreHelped.Proof.HidesTwin
import Refine.GyreHelped.Proof.SignRounds
import GyreHelped.Proof.HandoffPrivate
/-! # What a hand-off on the code shows -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP Hand
attribute [-simp] List.ofFn_succ

/-! ## Independent draws -/
theorem each_map_pmf {α β : Type} : ∀ {n : ℕ} (f : Fin n → PMF α) (g : Fin n → α → β),
    (each n f).map (fun v i => g i (v i)) = each n fun i => (f i).map (g i)
  | 0, _, _ => by
    show (PMF.pure _).map _ = PMF.pure _
    rw [PMF.pure_map]; exact congrArg _ (funext fun i => i.elim0)
  | n + 1, f, g => by
    show ((f 0).bind fun a => (each n fun i => f i.succ).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α)).map _ =
      ((f 0).map (g 0)).bind fun a => (each n fun i => (f i.succ).map (g i.succ)).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → β)
    rw [← each_map_pmf (fun i => f i.succ) fun i => g i.succ]
    simp only [PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_)))
    exact Fin.cases rfl (fun _ => rfl) i

variable {O : Oracles} {P : Setting} {B : Batch P}

/-! ## The streams stand at their inputs -/
theorem input_injective (hB : B.Honest) : Function.Injective (B.input O) := by
  rintro ⟨g, a, j⟩ ⟨g', a', j'⟩ e
  simp only [Batch.input, List.cons.injEq, and_true] at e
  obtain ⟨-, e1, e2, -, e3⟩ := e
  have hm := P.helpers
  have hN := P.signers
  have small (x : Fq) : x.val < 256 ^ 4 := x.val_lt.trans (by norm_num [q])
  have t1 := le_inj (by have := a.2; omega) (by have := a'.2; omega) e1
  have t2 := le_inj (by have := (B.r.S P)[j].2; omega) (by have := (B.r.S P)[j'].2; omega) e2
  have t3 := ZMod.val_injective q (le_inj (small _) (small _) e3)
  exact Prod.ext (Fin.ext ((hB.rules.2.1.getElem_inj_iff).1 t3))
    (Prod.ext (Fin.ext t1) (Fin.ext ((hB.rules.facts.2.2.2.2.1.getElem_inj_iff).1 (Fin.ext t2))))
theorem masks_placed (hB : B.Honest) (ρ μ) (g : Fin B.r.groups.length) (c : Fin P.width) (a : Fin P.m) (j : Fin (B.r.S P).length) :
    masks (B.placed O ρ μ) ((B.signer (B.r.S P)[j]).key.helper a) a (B.r.S P)[j] (labelIn (B.placed O ρ μ) B) B.r.groups[g] c =
      ρ g c a j := by
  obtain ⟨x, e, hx⟩ := some?_exists (R := (B.input O · = B.input O (g, a, j))) ⟨_, rfl⟩
  obtain rfl := input_injective hB hx
  show (match some? (B.input O · = B.input O (g, a, j)) with
    | some x => if h : label "hand-off" = label "hand-off" ∧ c.val < P.width then ρ x.1 ⟨c, h.2⟩ x.2.1 x.2.2 else _
    | none => _) = _
  rw [e]
  exact dif_pos ⟨rfl, c.2⟩
theorem macInput_injective (hB : B.Honest) : Function.Injective (B.macInput O) := by
  rintro ⟨a, j⟩ ⟨a', j'⟩ e
  simp only [Batch.macInput, List.cons.injEq, and_true] at e
  obtain ⟨-, e1, e2⟩ := e
  have hm := P.helpers
  have hN := P.signers
  have t1 := le_inj (by have := a.2; omega) (by have := a'.2; omega) e1
  have t2 := le_inj (by have := (B.r.S P)[j].2; omega) (by have := (B.r.S P)[j'].2; omega) e2
  exact Prod.ext (Fin.ext t1) (Fin.ext ((hB.rules.facts.2.2.2.2.1.getElem_inj_iff).1 (Fin.ext t2)))
theorem mac_placed (hB : B.Honest) (ρ μ) (a : Fin P.m) (j : Fin (B.r.S P).length) :
    mac (B.placed O ρ μ) ((B.signer (B.r.S P)[j]).key.helper a) a (B.r.S P)[j] (labelIn (B.placed O ρ μ) B) = ofFn (μ a j) := by
  obtain ⟨x, e, hx⟩ := some?_exists (R := (B.macInput O · = B.macInput O (a, j))) ⟨_, rfl⟩
  obtain rfl := macInput_injective hB hx
  show ofFn (match some? (B.macInput O · = B.macInput O (a, j)) with
    | some x => if label "mac" = label "mac" then μ x.1 x.2 else _
    | none => _) = _
  rw [e]
  exact congrArg ofFn (if_pos rfl)

/-! ## The run on the code is the run of the specification -/
theorem mapM_option {α β γ : Type} {f : α → Option β} {h : β → γ} {g : α → γ} : ∀ {l : List α},
    (∀ a ∈ l, ∃ v, f a = some v ∧ h v = g a) → ∃ V, l.mapM f = some V ∧ V.map h = l.map g
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, k => by
    obtain ⟨v, e1, e2⟩ := k a List.mem_cons_self
    obtain ⟨V, e3, e4⟩ := mapM_option fun b hb => k b (List.mem_cons_of_mem _ hb)
    exact ⟨v :: V, by rw [List.mapM_cons, e1, e3]; rfl, by rw [List.map_cons, List.map_cons, e2, e4]⟩
theorem gives_ok {α β : Type} {R : α → β → Prop} {r y} (h : Gives R r (.ok y)) : ∃ x, r = .Ok x ∧ R x y := by
  cases r with
  | Ok x => exact ⟨x, rfl, h⟩
  | Err _ => exact h.elim
/-- A share as the run lists it. -/
def Attempt.taken (y : Attempt P) : Taken := (y.id.2.1.val, y.id.2.2.val, (y.share.flat y.S).map ZMod.val)

theorem run_eq [Wide] {X : Ext} (hX : Plays X O) {C : Code P} (hB : B.Honest) (hC : C.Holds B) :
    C.run B X = some ((B.r.A P).map (replyOf O B), fun j => (takenBy O B (B.r.S P)[j]).map Attempt.taken) := by
  have wide := Wide.max
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hB.rules.facts
  have hN := P.signers
  have hm := P.helpers
  have lb := Request.bytes_length hB.fits
  have sb : Small C.request.val := by rw [Small, ← bytes_length, hC.request]; omega
  have big : B.r.groups.length * P.width ≤ 1024 * 20000 := Nat.mul_le_mul hB.fits.1 (by unfold Setting.width; omega)
  have ls : B.shown.length ≤ 1024 * 128 * 3073 := by
    rw [shown_eq, shownBytes_length]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hB.fits.1 (by omega))
  obtain ⟨V, e1, eV⟩ := mapM_option (l := B.r.A P) (h := fun v : alloc.vec.Vec U8 => bytes v.val) (g := replyOf O B)
    (f := fun a => some? fun v => ∃ y, @hand_off.Sender.hand_off X (C.sender a) C.p C.request = ok (.Ok v, y)) fun a ha => by
      obtain ⟨⟨u, y⟩, e, g, -⟩ := spec_imp_exists (((@sends _ X O P C.p hX hC.p).2.2 _ _ (hC.sender a ha)).2 C.request sb)
      rw [hC.request, handOff_eq O hB ha] at g
      obtain ⟨v, rfl, hv⟩ := gives_ok g
      obtain ⟨w, e', y', hw⟩ := some?_exists (R := fun v => ∃ y, @hand_off.Sender.hand_off X (C.sender a) C.p C.request = ok (.Ok v, y)) ⟨v, y, e⟩
      have : w = v := by have := hw.symm.trans e; simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at this; exact this.1
      exact ⟨w, e', this ▸ hv⟩
  have lV : V.length ≤ Usize.max := by
    have := congrArg List.length eV
    have := hB.fits.2.2.1
    simp only [List.length_map] at *; omega
  obtain ⟨rs, e2, hrs⟩ := some?_exists (R := fun s : Slice (alloc.vec.Vec U8) => s.val = V) ⟨.from V lV, by simp⟩
  have own : owned rs.val = (B.r.A P).map (replyOf O B) := by rw [hrs]; exact eV
  obtain ⟨u, e3, g⟩ := spec_imp_exists (@collects _ X O P C.p C.rid C.shown C.request rs hX hC.p
    (by rw [Small, ← bytes_length, hC.shown]; omega) sb fun v hv => by
      have mem : bytes v.val ∈ owned rs.val := List.mem_map_of_mem hv
      rw [own] at mem
      obtain ⟨a, -, e⟩ := List.mem_map.1 mem
      rw [Small, ← bytes_length, ← e, replyOf, List.length_append, wire_length, values_length,
        flatMap_length (w := 32) _ _ fun _ _ => mac_length ..]
      omega)
  rw [hC.rid, hC.shown, hC.request, own, collect_eq O hB] at g
  obtain ⟨h, rfl, hh⟩ := gives_ok g
  have e4 : (some? fun h => @hand_off.collect X C.p C.rid C.shown C.request rs = ok (.Ok h)) = some h := by
    obtain ⟨w, e', hw⟩ := some?_exists (R := fun h => @hand_off.collect X C.p C.rid C.shown C.request rs = ok (.Ok h)) ⟨h, e3⟩
    rw [e', (by simpa using hw.symm.trans e3 : w = h)]
  have one (j : Fin (B.r.S P).length) : ∃ t, h.takes.val[j.val]? = some t ∧ ∃ v n,
      @hand_off.accept X C.p (C.key (B.r.S P)[j]) (C.nonces (B.r.S P)[j]) t.deref = ok (.Ok v, n) ∧
        List.Forall₂ IsShare v.val (takenBy O B (B.r.S P)[j]) := by
    have hj : (B.r.S P)[j] ∈ B.r.S P := List.getElem_mem _
    have lt : j.val < P.T := f3 ▸ j.2
    have lj : j.val < h.takes.val.length := by
      have := congrArg List.length hh.takes
      rw [owned, List.length_map, handedOf, List.length_ofFn] at this
      omega
    have idx : (B.r.S P).idxOf (B.r.S P)[j] = j.val := f5.idxOf_getElem _ _
    have et : bytes h.takes.val[j.val].deref.val = (handedOf O B).takes.getD ((B.r.S P).idxOf (B.r.S P)[j]) [] := by
      rw [idx, ← hh.takes, deref_val]; simp [owned, lj]
    have st : Small h.takes.val[j.val].deref.val := by
      rw [Small, ← bytes_length, et, idx, handedOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos lt, Option.getD_some,
        List.length_append, List.length_append, List.length_append, hB.rid, show (xorAll _).length = 32 from
          foldl_xor2_length _ _ (by simp) fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact List.length_ofFn]
      omega
    obtain ⟨⟨u, n⟩, e, g, -⟩ := spec_imp_exists (@accepts' _ X O P C.p _ _ _ _ _ hX hC.p (hC.signer _ hj).1 (hC.signer _ hj).2 st)
    rw [et, accept_eq O hB hj] at g
    obtain ⟨v, rfl, hv⟩ := gives_ok g
    exact ⟨_, List.getElem?_eq_getElem lj, v, n, e, hv⟩
  choose t ht v n hv hs using one
  obtain ⟨got, e5, hg⟩ := some?_exists (R := fun got : Fin (B.r.S P).length → alloc.vec.Vec hand_off.Share => ∀ j, ∃ t ∈ h.takes.val[j.val]?, ∃ n,
    @hand_off.accept X C.p (C.key (B.r.S P)[j]) (C.nonces (B.r.S P)[j]) t.deref = ok (.Ok (got j), n)) ⟨v, fun j => ⟨t j, ht j, n j, hv j⟩⟩
  simp only [Code.run, e1, e2, e4, e5, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  refine ⟨eV, funext fun j => ?_⟩
  obtain ⟨t', ht', n', e⟩ := hg j
  obtain rfl : t' = t j := Option.some.inj (ht'.symm.trans (ht j))
  have : got j = v j := by
    have := e.symm.trans (hv j); simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at this; exact this.1
  rw [this]
  have := hs j
  generalize (v j).val = l at this
  generalize takenBy O B _ = l' at this
  induction this with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, Attempt.taken, r.id.2.1, r.id.2.2, ← r.share]

/-- The model's hand-off on the streams `r`. -/
def realOf {m k T : ℕ} (Q : Handoff.Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T)) (v : Fin m → Fq) (r : Fin m → Fin T → Fq) :
    Handoff.View m T × (Fin T → Fin k → Fq) :=
  ((fun a => if a ∈ H' then Handoff.message v r a else 0, fun a j => if a ∈ Hc ∨ j ∈ Sc then r a j else 0),
    fun j s => if j ∈ Sc then 0 else Handoff.signerShare Q H' r j s)

theorem seen_eq [Wide] {C : Code P} (hB : B.Honest) (hC : C.Holds B) (Hc Sc ρ μ) : C.seen O B Hc Sc ρ μ =
    some (B.written Sc (fun g c => realOf P.points (B.r.H' P) Hc Sc (B.point g c) (ρ g c)) μ) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hB.rules.facts
  rw [Code.seen, run_eq (plays_ext _) hB hC, Option.map_some, Batch.written]
  refine congrArg some (Prod.ext (List.map_congr_left fun a ha => ?_) (Prod.ext rfl (funext fun j => ?_)))
  · obtain ⟨h1, -, h3, -, h5⟩ := hB.senders a ha
    refine congrArg₂ (· ++ ·) (congrArg wire ?_) ?_
    swap
    · rw [List.flatMap_def]
      conv_lhs => rw [← ofFn_at (l := B.r.S P) rfl, List.map_ofFn]
      refine congrArg (fun f => (ofFn f).flatten) (funext fun j => ?_)
      rw [Function.comp, h5 _ (List.getElem_mem _)]
      exact mac_placed hB ρ μ a j
    rw [valuesOf, List.flatMap_def]
    conv_lhs => rw [← ofFn_at (l := B.r.groups) rfl, List.map_ofFn]
    refine congrArg (fun f => (ofFn f).flatten) (funext fun g => ?_)
    rw [Function.comp, Sender.sent, range_map_ofFn]
    refine congrArg ofFn (funext fun c => ?_)
    have hK : (B.sender a).key.K = fun i => evalAt (B.cK i) (P.points.helper a) := funext h3
    simp only [realOf, Handoff.message, h1, hK, Batch.point]
    have : ∑ j : Fin (B.r.S P).length, masks (B.placed O ρ μ) ((B.sender a).key.holder (B.r.S P)[j]) a (B.r.S P)[j]
        (labelIn (B.placed O ρ μ) B) B.r.groups[g] c = ∑ j, ρ g c a j := sum_congr rfl fun j _ => by
      rw [h5 (B.r.S P)[j] (List.getElem_mem _)]; exact masks_placed hB ρ μ g c a j
    have mem : a ∈ B.r.H' P := List.mem_toFinset.2 ha
    rw [if_pos mem, ← this]; rfl
  · dsimp only
    split_ifs with c
    · rfl
    have me := (hB.signers _ (List.getElem_mem j.2)).1
    rw [takenBy, List.map_flatMap]
    refine List.flatMap_congr fun g _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    have hm := P.helpers
    have := s.2
    refine Prod.ext (Nat.mod_eq_of_lt (B.r.groups[g].val_lt.trans (by norm_num [q]))) (Prod.ext (Nat.mod_eq_of_lt (by omega)) ?_)
    simp only [Function.comp, Attempt.taken, attemptOf]
    rw [Share.flat_of f5, show 3764 + 11 * (B.r.S P).length = P.width by rw [f3]; rfl, List.map_map]
    refine (range_map_ofFn P.width _).trans (congrArg ofFn (funext fun x => congrArg ZMod.val ?_))
    simp only [realOf, if_neg c, Handoff.signerShare]
    refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    rw [show (B.signer (B.r.S P)[j]).key.me = (B.r.S P)[j] from me]
    exact masks_placed hB ρ μ g x a j

theorem ideal_congr {m k T : ℕ} (Q : Handoff.Points m k) {H' Hc : Finset (Fin m)} (Sc : Finset (Fin T)) {v v' : Fin m → Fq} (l)
    (h : ∀ a ∈ Hc, v a = v' a) : Handoff.ideal Q H' Hc Sc v l = Handoff.ideal Q H' Hc Sc v' l := by
  have : ∀ (msgs : Fin m → Fq) (rc : Fin m → Fin T → Fq), (fun a => if a ∈ H' then (if a ∈ Hc then v a - ∑ j, rc a j else msgs a) else 0) =
      fun a => if a ∈ H' then (if a ∈ Hc then v' a - ∑ j, rc a j else msgs a) else 0 := fun _ _ => funext fun a => by
    split_ifs with _ c
    exacts [by rw [h a c], rfl, rfl]
  simp only [Handoff.ideal, this]

theorem ideal_view {m k T : ℕ} (Q : Handoff.Points m k) (H' Hc : Finset (Fin m)) (Sc : Finset (Fin T)) (v : Fin m → Fq) (l l') :
    (Handoff.ideal Q H' Hc Sc v l).map Prod.fst = (Handoff.ideal Q H' Hc Sc v l').map Prod.fst := by
  simp only [Handoff.ideal, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
theorem simulator_view (Hc Sc L L') : (B.simulator Hc Sc L).map (fun z g c => (z g c).1) =
    (B.simulator Hc Sc L').map fun z g c => (z g c).1 := by
  simp only [Batch.simulator]
  rw [each_map_pmf _ fun _ (y : Fin P.width → _ × _) c => (y c).1, each_map_pmf _ fun _ (y : Fin P.width → _ × _) c => (y c).1]
  refine congrArg _ (funext fun g => ?_)
  rw [each_map_pmf _ fun _ => Prod.fst, each_map_pmf _ fun _ => Prod.fst]
  exact congrArg _ (funext fun c => ideal_view ..)

theorem joint [Wide] {C : Code P} {Hc Sc} (hB : B.Honest) (hC : C.Holds B) (hh : Hc.card ≤ P.h) {j0} (hj : j0 ∉ Sc) :
    C.law O B Hc Sc = B.simulated Hc Sc B.lanes := by
  obtain ⟨-, -, f3, f4, f5, f6⟩ := hB.rules.facts
  have card : (B.r.H' P).card = B.r.senders.length := by rw [Request.H', List.toFinset_card_of_nodup f6, f4]
  have deg := hB.rules.2.2.2.2.2.2.2.2.2.1
  have one (g : Fin B.r.groups.length) (c : Fin P.width) : (unif B.Stream).map (realOf P.points (B.r.H' P) Hc Sc (B.point g c)) =
      Handoff.ideal P.points (B.r.H' P) Hc Sc (fun a => if a ∈ Hc then B.point g c a else 0) (B.lanes g c) := by
    obtain ⟨co, hco⟩ := (outputs_deg B (B.r.S P) B.r.groups[g] c (d := (B.r.H' P).card) (card ▸ deg)).coef
    have e1 : B.point g c = fun a => Handoff.evalAt co (P.points.helper a) := funext fun a => hco _
    have e2 : B.lanes g c = fun s => Handoff.evalAt co (P.points.lane s) := funext fun s => by
      rw [← hco]; simp only [hB.levels]; rfl
    rw [ideal_congr (v' := B.point g c) _ _ _ fun a ha => if_pos ha, e1, e2]
    refine Eq.trans rfl (Handoff.private_law _ _ _ _ P.points (B.r.H' P) Hc Sc co le_rfl ?_ ⟨j0, by simp [hj]⟩)
    have := le_card_sdiff Hc (B.r.H' P)
    have := P.helpers
    omega
  rw [Code.law, funext fun ρ => congrArg (PMF.map · _) (funext (seen_eq (O := O) hB hC Hc Sc ρ)), Batch.simulated, Batch.simulator]
  simp only [← one]
  rw [show (fun g => each P.width fun c => (unif B.Stream).map (realOf P.points (B.r.H' P) Hc Sc (B.point g c))) =
      fun g => (unif (Fin P.width → B.Stream)).map fun v c => realOf P.points (B.r.H' P) Hc Sc (B.point g c) (v c) from
    funext fun g => by rw [unif_pi (n := P.width), each_map_pmf], ← each_map_pmf, ← unif_pi (n := B.r.groups.length), PMF.bind_map]
  rfl

/-- The simulated view does not depend on the values of the lanes. -/
theorem simulated_view (Hc Sc L L') : (B.simulated Hc Sc L).map B.view = (B.simulated Hc Sc L').map B.view := by
  have v := congrArg (PMF.bind · fun y : B.Values (Handoff.View P.m (B.r.S P).length) => (unif B.Macs).map fun μ =>
    some ((B.written Sc (fun g c => (y g c, 0)) μ).1, fun g c => (y g c).2)) (simulator_view Hc Sc L L')
  simp only [PMF.bind_map] at v
  simp only [Batch.simulated, PMF.map_bind, PMF.map_comp]
  exact v
theorem twin_view [Wide] {C C' : Code P} {Hc Sc} (O' : Oracles) {D : Batch P} (hB : B.Honest) (hC : C.Holds B) (hD : (B.twin D).Honest)
    (hC' : C'.Holds (B.twin D)) (hh : Hc.card ≤ P.h) {j0} (hj : j0 ∉ Sc) (e : ∀ g c, ∀ a ∈ Hc, (B.twin D).point g c a = B.point g c a) :
    (C'.law O' (B.twin D) Hc Sc).map B.view = (C.law O B Hc Sc).map B.view := by
  rw [joint hB hC hh hj, joint hD hC' hh hj, simulated_view Hc Sc B.lanes (B.twin D).lanes]
  have : (B.twin D).simulator Hc Sc (B.twin D).lanes = B.simulator Hc Sc (B.twin D).lanes :=
    congrArg (each _) (funext fun g => congrArg (each _) (funext fun c => ideal_congr _ _ _ fun a ha => by
      rw [if_pos ha, if_pos ha, e g c a ha]))
  rw [Batch.simulated, Batch.simulated, this]
  simp only [PMF.map_bind, PMF.map_comp]
  rfl

theorem hides [Wide] : Hides := by
  intro O P B C Hc Sc hB hC hh ⟨j0, hj⟩
  refine ⟨joint hB hC hh hj, fun O' D C' hD hC' e => twin_view O' hB hC hD hC' hh hj e, fun K V agree => ?_⟩
  obtain ⟨D, s, hD, hs, same, lane, hK, hV, e⟩ := exists_twin (Hc := Hc) hB hC hh K V
  let E : Batch P := { D with signer := fun j => { D.signer j with key := { (D.signer j).key with K := K j } } }
  have made (j : Fin P.N) : ∃ x, (j ∈ B.r.S P → IsHolderKey x (E.signer j).key) ∧ (K j = (B.signer j).key.K → x = C.key j) := by
    by_cases m : j ∈ B.r.S P
    · have k := (hs.signer j m).1
      by_cases t : K j = (B.signer j).key.K
      · exact ⟨C.key j, fun _ => ⟨k.me, k.s1, k.sigma, (by show HoldsF _ (ofFn (K j)); rw [t]; exact (hC.signer j m).1.K), k.holder, k.helper, k.kid, k.pin⟩, fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := exists_holderKey (E.signer j).key k.holder.length_at k.helper.length_at
        exact ⟨x, fun _ => hx, fun u => absurd u t⟩
    · exact ⟨C.key j, fun u => absurd u m, fun _ => rfl⟩
  choose key k1 k2 using made
  have hE : (B.twin E).Honest := ⟨hD.fits, hD.rules, hD.rid, hD.levels, hD.senders, hD.signers, hD.kid⟩
  have hC' : Code.Holds (B.twin E) { C with sender := s, key := key } :=
    ⟨hs.p, hs.sender, fun j m => ⟨k1 j m, (hs.signer j m).2⟩, hs.request, hs.shown, hs.rid⟩
  exact ⟨E, s, key, hE, hC', same, fun j h => k2 _ (agree j h), e, lane, hK, fun _ _ => rfl, hV,
    twin_view O hB hC hE hC' hh hj e⟩
end Refine.GyreHelped
