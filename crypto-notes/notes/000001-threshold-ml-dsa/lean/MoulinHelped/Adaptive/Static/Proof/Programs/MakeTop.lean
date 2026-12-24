-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.MakeTop`.
import MoulinHelped.Adaptive.Static.Proof.Fast.EngProgSpare
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpLaw
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeReads
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeVal
open Moulin.Proof MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Common
variable {G : Setup}

def makeQ (u : ℕ → Fq) : Output → ℕ → Fq
  | .tieMask => below 1301 u | .macKeys => below 1328 (after 1301 u) | .tagTest => below 112 (after 2629 u) | _ => 0
def makeTail (H : Output → ℕ → Moulin.Fp) : PMF OutputShares := (unif (Fin 2741 → Fq)).map fun u X k => (H X k, makeQ (nth u) X k)
def makeFirst (r : Row) : PMF (Output → ℕ → Moulin.Fp) := (idealFirst r).bind fun φ => (unif (Fin 3024 → Moulin.Fp)).map fun g => withSpare 2968 (nth g) φ

def idealOf (r : Row) (s : Pair) (qm : Moulin.Proof.Quotient) (ω : Omega) (m x y : ℕ → Twin) : OutputShares := fun
  | .key => cut (2944, 0) (keyAndGram r s) | .quotient => ofP (nth fun c => ((qm c).val : Moulin.Fp)) | .seedCoin => ofP (nth ω)
  | .testBits => ofP (nth ![(bits r s).1.toNat, (bits r s).2.toNat]) | .tieMask => m | .macKeys => x | .tagTest => y | _ => 0
def makeHalves : ((Fin 1301 → Twin) × (Fin 2968 → Twin) × (Fin 112 → Twin)) →+ (Fin 21 → Moulin.Fp) × (Fin 3024 → Moulin.Fp) × (Fin 2741 → Fq) where
  toFun z := (fun i => (nth z.1 i).1, fun i => if i.val < 2968 then (nth z.2.1 i).1 else (nth z.2.2 (i - 2968)).1,
    fun i => if i.val < 1301 then (nth z.1 i).2 else if i.val < 2629 then (nth z.2.1 (i - 1301)).2 else (nth z.2.2 (i - 2629)).2)
  map_zero' := by
    have z {n : ℕ} (i : ℕ) : nth (0 : Fin n → Twin) i = 0 := by unfold nth; split_ifs <;> rfl
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [Prod.fst_zero, Prod.snd_zero, z, ite_self, Pi.zero_apply]
  map_add' u v := by
    have z {n : ℕ} (f g : Fin n → Twin) (i : ℕ) : nth (f + g) i = nth f i + nth g i := by unfold nth; split_ifs <;> simp
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add, z, Pi.add_apply] <;> split_ifs <;> rfl
theorem nth_fn {V : Type} [Zero V] {n : ℕ} (f : ℕ → V) (i : ℕ) : nth (fun j : Fin n => f j) i = if i < n then f i else 0 := by
  unfold nth; split_ifs <;> rfl
theorem makeHalves_onto : Function.Surjective makeHalves := fun c =>
  ⟨(fun i => (nth c.1 i, nth c.2.2 i), fun i => (nth c.2.1 i, nth c.2.2 (1301 + i)), fun i => (nth c.2.1 (2968 + i), nth c.2.2 (2629 + i))), by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · show (nth (fun j : Fin 1301 => ((nth c.1 j, nth c.2.2 j) : Twin)) i).1 = _
      rw [nth_fn fun j => ((nth c.1 j, nth c.2.2 j) : Twin), if_pos (by omega)]; exact dif_pos i.2
    · show (if i.val < 2968 then (nth (fun j : Fin 2968 => ((nth c.2.1 j, nth c.2.2 (1301 + j)) : Twin)) i).1 else
        (nth (fun j : Fin 112 => ((nth c.2.1 (2968 + j), nth c.2.2 (2629 + j)) : Twin)) (i - 2968)).1) = _
      rw [nth_fn fun j => ((nth c.2.1 j, nth c.2.2 (1301 + j)) : Twin), nth_fn fun j => ((nth c.2.1 (2968 + j), nth c.2.2 (2629 + j)) : Twin)]
      have := i.2
      split_ifs with h h'
      · exact dif_pos i.2
      · dsimp only; rw [show 2968 + (i.val - 2968) = i by omega]; exact dif_pos i.2
      · omega
    · show (if i.val < 1301 then (nth (fun j : Fin 1301 => ((nth c.1 j, nth c.2.2 j) : Twin)) i).2 else if i.val < 2629 then
        (nth (fun j : Fin 2968 => ((nth c.2.1 j, nth c.2.2 (1301 + j)) : Twin)) (i - 1301)).2 else
        (nth (fun j : Fin 112 => ((nth c.2.1 (2968 + j), nth c.2.2 (2629 + j)) : Twin)) (i - 2629)).2) = _
      rw [nth_fn fun j => ((nth c.1 j, nth c.2.2 j) : Twin), nth_fn fun j => ((nth c.2.1 j, nth c.2.2 (1301 + j)) : Twin),
        nth_fn fun j => ((nth c.2.1 (2968 + j), nth c.2.2 (2629 + j)) : Twin)]
      have := i.2
      split_ifs with h h' h'' h'''
      · exact dif_pos i.2
      · dsimp only; rw [show 1301 + (i.val - 1301) = i by omega]; exact dif_pos i.2
      · omega
      · dsimp only; rw [show 2629 + (i.val - 2629) = i by omega]; exact dif_pos i.2
      · omega⟩
theorem make_ideal (w : World G) (a : PrepRun G) (κ : PrepResult G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) :
    w.ideal a κ = (makeFirst a.transcript.task.row).bind makeTail := by
  obtain ⟨seat, ⟨t, past⟩, own, log, wait, kept⟩ := a
  simp only at ht
  subst ht
  have hL : w.ideal ⟨seat, ⟨.keygen ρ, past⟩, own, log, wait, kept⟩ κ = (do
      let s ← keyLaw; let qm ← unif Moulin.Proof.Quotient; let ω ← unif Omega; let u ← unif (Fin 1301 → Twin)
      let x ← unif ((Fin 2968 → Twin) × (Fin 112 → Twin))
      pure (idealOf (Task.keygen (G := G) ρ).row s qm ω (cut (21, 1301) (nth u)) (cut (2968, 1328) (nth x.1)) (cut (56, 112) (nth x.2)))) := rfl
  rw [hL]
  refine Up.ext_mean fun g => ?_
  simp only [makeFirst, idealFirst, makeTail, Up.mean_bind, Up.mean_bind', Up.mean_map, Up.mean_pure']
  refine congrArg _ (funext fun s => congrArg _ (funext fun qm => congrArg _ (funext fun ω => ?_)))
  let Φ (c : (Fin 21 → Moulin.Fp) × (Fin 3024 → Moulin.Fp) × (Fin 2741 → Fq)) := g (idealOf (Task.keygen (G := G) ρ).row s qm ω
    (fun k => (nth c.1 k, below 1301 (nth c.2.2) k)) (fun k => (below 2968 (nth c.2.1) k, below 1328 (after 1301 (nth c.2.2)) k))
    fun k => (after 2968 (nth c.2.1) k, below 112 (after 2629 (nth c.2.2)) k))
  refine Eq.trans ?_ (((Up.mean_unif_onto makeHalves makeHalves_onto Φ).trans (Up.mean_unif_prod Φ)).trans ?_)
  · rw [Up.mean_unif_prod]
    refine congrArg _ (funext fun u => congrArg _ (funext fun x => congrArg g ?_))
    congr 1 <;> funext k <;> simp only [cut, below, after, makeHalves, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    · rw [nth_fn fun i => (nth u i).1, nth_fn fun i => if i < 1301 then (nth u i).2 else if i < 2629 then (nth x.1 (i - 1301)).2
        else (nth x.2 (i - 2629)).2]
      refine Prod.ext rfl ?_
      dsimp only
      split_ifs <;> first | rfl | omega
    · rw [nth_fn fun i => if i < 2968 then (nth x.1 i).1 else (nth x.2 (i - 2968)).1, nth_fn fun i => if i < 1301 then (nth u i).2
        else if i < 2629 then (nth x.1 (i - 1301)).2 else (nth x.2 (i - 2629)).2, Nat.add_sub_cancel_left]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | omega | rfl
    · rw [nth_fn fun i => if i < 2968 then (nth x.1 i).1 else (nth x.2 (i - 2968)).1, nth_fn fun i => if i < 1301 then (nth u i).2
        else if i < 2629 then (nth x.1 (i - 1301)).2 else (nth x.2 (i - 2629)).2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | omega | rfl
  · refine congrArg _ (funext fun u₁ => (Up.mean_unif_prod _).trans (congrArg _ (funext fun x => congrArg _ (funext fun u₂ =>
      congrArg g (funext fun X => funext fun k => ?_)))))
    cases X <;> first | rfl | (simp [idealOf, withSpare, makeQ, cut, ofP] <;> rfl)
theorem make_redraw (w : World G) (a : PrepRun G) (κ : PrepResult G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) (out : Outputs Affine)
    (seen : List OpenedRelation) (γ : List (Broadcast G)) (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ))
    (hto : ∀ τ, out.revealed τ = none) (h : Party G) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) :
    w.redraw Task.plan a κ = (given (unif Fresh) fun x => Met (w.merge Task.plan a.transcript x) seen).bind
      fun x => makeTail fun X k => out.shared X k (w.merge Task.plan a.transcript x) := by
  have hnew : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have htries : a.transcript.task.attempts = 0 := by rw [ht]; rfl
  have hk : a.transcript.task.slots = 0 := by rw [ht]; rfl
  unfold World.redraw
  simp only [hk, hnew, ne_eq, not_true_eq_false, if_false, htr, hh]
  refine congrArg (PMF.bind _) (funext fun x => Up.ext_mean fun g => ?_)
  simp only [makeTail, Up.mean_bind', Up.mean_map, Up.mean_pure', hto, Option.isSome_none, Bool.false_eq_true, if_false,
    Up.mean_const]
  rw [← Up.mean_unif_onto (firstQ 2741 (2 ^ 16)) (firstQ_onto (by norm_num))]
  refine congrArg _ (funext fun u => congrArg g (funext fun X => funext fun k => Prod.ext rfl ?_))
  have e (i : ℕ) (hi : i < 2741) : nth (firstQ 2741 (2 ^ 16) u) i = nth u i := (nth_fn (nth u) i).trans (if_pos hi)
  cases X <;> simp only [Task.spare, makeQ, htries, true_and, if_true, below, after, Pi.zero_apply] <;> split_ifs <;>
    first | rfl | exact (e _ (by omega)).symm

theorem make_walk (a : PrepRun G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) {out : Outputs Affine} {seen : List OpenedRelation}
    {γ : List (Broadcast G)} (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ)) :
    walk (keygenProgram a.transcript.task.row (cell true) (signsOf (a.transcript.reply 3).sum)) (fun b => if b then 5665 else 30984)
      ((List.range 30984).map fun n => (([(cell false n, cell false n)], 0), ((a.transcript.reply 3).sum n).1))
      (a.transcript.past.reverse.drop 3) = some (out, seen, γ) := by
  have e : Task.plan a.transcript.task = ⟨30984, 6151, 13171, 2741, 44305, 5665, fun e _ => keygenProgram a.transcript.task.row (cell true) e⟩ := by
    rw [ht]; rfl
  rw [e] at htr
  unfold Plan.trace at htr
  split_ifs at htr with h3
  exact htr
attribute [local irreducible] Num.less keygenProgram in
theorem make_sound (w : World G) (a : PrepRun G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) (out : Outputs Affine) (seen : List OpenedRelation)
    (γ : List (Broadcast G)) (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ)) (hs : w.Sound Task.plan a.transcript) :
    (∃ x, Met (w.merge Task.plan a.transcript x) seen) ∧ ∀ τ, out.revealed τ = none := by
  have hnew : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have hmet : Met (fun b n => (w.dealt Task.plan a.transcript b n).1) seen := (hs.1 (by rw [ht]; rfl) hnew).2 (out, seen, γ) (Option.mem_def.2 htr)
  refine ⟨⟨fun b i => (w.dealt Task.plan a.transcript b i).1, ?_⟩, ?_⟩
  · have : w.merge Task.plan a.transcript (fun b i => (w.dealt Task.plan a.transcript b i).1) = fun b n => (w.dealt Task.plan a.transcript b n).1 := by
      funext b n
      unfold World.merge
      split_ifs with hf
      · have hn : n < 4194304 := by
          rw [ht] at hf
          cases b <;> simp [Plan.Free, Task.plan, Task.attempts] at hf <;> omega
        simp only [nth]
        rw [dif_pos (by norm_num; omega)]
      · rfl
    rw [this]; exact hmet
  · have hsem := semMake (G.params a.transcript.task.committee) (a.transcript.reply 3).sum (fun b n => (w.dealt Task.plan a.transcript b n).1)
    obtain ⟨ys, P, -, h1, -⟩ := walk_sem (make_walk a ρ ht htr) hmet hsem
    exact h1

theorem dataSub_le_belowSub (n : Bool → ℕ) : dataSub n ≤ belowSub n := by
  refine Submodule.span_le.2 fun x hx => ?_
  rcases hx with hx | ⟨b, k, hk, rfl⟩
  · rw [Set.mem_singleton_iff.1 hx]; intro v v' _; rfl
  · intro v v' h; exact h b k hk
theorem mem_support_given {α : Type} {p : PMF α} {E : α → Prop} (hne : ∃ x ∈ p.support, E x) {x : α}
    (hx : x ∈ (given p E).support) : E x := by
  unfold given at hx
  rw [dif_pos (by obtain ⟨x, h1, h2⟩ := hne; exact ⟨x, h2, h1⟩)] at hx
  exact ((PMF.mem_support_filter_iff _).1 hx).1
theorem pmf_map_congr {α β : Type} {p : PMF α} {f f' : α → β} (h : ∀ a ∈ p.support, f a = f' a) :
    p.map f = p.map f' := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha]; simp
theorem read_cell (v : Dealt) (b : Bool) (n : ℕ) : read v (cell b n) = v b n := rfl
theorem met_squares (y : Vals) (v : Dealt) :
    Met v ((List.range 30984).map fun n => (([(cell false n, cell false n)], (0 : Affine)), (y n).1)) ↔
      ∀ n < 30984, v false n * v false n = (y n).1 := by
  simp only [Met, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, onPoints,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, read_cell]
  exact forall₂_congr fun n _ => by rw [show read v 0 = 0 from rfl, add_zero]
theorem makeSignAt_eq (y : Vals) (v : Dealt) (n : ℕ) : makeSignAt y v n = (sqrtLow (y n).1)⁻¹ * v false n := rfl
theorem make_local (r : Row) (y : Vals) (g o : ℕ → Moulin.Fp) {v v' : Dealt} (hf : ∀ n < 30984, v false n = v' false n)
    (hk : ∀ n < 5665, v true n = v' true n) :
    (Rooted y v ↔ Rooted y v') ∧ (CondMake r y v g o ↔ CondMake r y v' g o) ∧ idealVal r y v = idealVal r y v' := by
  have hs : ∀ n < 30984, makeSignAt y v n = makeSignAt y v' n := fun n hn => by rw [makeSignAt_eq, makeSignAt_eq, hf n hn]
  have hkey : keyAt y v = keyAt y v' := by
    have hd (i : ℕ) (hi : i < 2816) : digit9 v i = digit9 v' i := by
      refine Fin.ext ?_
      simp only [digit9, hk _ (show 33 + 2 * i < 5665 by omega), hk _ (show 33 + (2 * i + 1) < 5665 by omega)]
    exact congrArg keyOf (Prod.ext (funext fun i => hd _ (by have := i.2; omega)) (funext fun i => hd _ (by have := i.2; omega)))
  have hbit : ∀ i < 30984, bitNat y v i = bitNat y v' i := fun i hi => by unfold bitNat; rw [hs _ (by omega)]
  have hcand : ∀ c < 6, candAt y v c = candAt y v' c := fun c hc => by
    unfold candAt; exact Finset.sum_congr rfl fun j hj => by rw [hbit _ (by simp at hj; omega)]
  have hqm : ∀ c < 1536, qmNat y v c = qmNat y v' c := fun c hc => by
    unfold qmNat; exact Finset.sum_congr rfl fun j hj => by rw [hbit _ (by simp at hj; omega)]
  have hfound : ∀ i, (foundOf g).getD i 0 < 6 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases e : (foundOf g)[i]? with
    | none => simp
    | some c => simpa using (List.mem_filter.1 (List.mem_of_getElem? e)).1
  refine ⟨forall₂_congr fun n hn => by rw [hf n hn], ?_, ?_⟩
  · unfold CondMake
    rw [hkey]
    exact and_congr (forall₂_congr fun c hc => by rw [hcand c hc])
      (and_congr (imp_congr_right fun _ => forall₂_congr fun i _ => by rw [hcand _ (hfound i)])
        (forall₂_congr fun j hj => by rw [hk _ (by omega)]))
  · funext X k
    cases X with
    | key => simp only [idealVal, hkey]
    | testBits => simp only [idealVal, hkey]
    | quotient =>
      show nth (fun c : Fin 1536 => ((qmNat y v c : ℕ) : Moulin.Fp)) k = nth (fun c : Fin 1536 => ((qmNat y v' c : ℕ) : Moulin.Fp)) k
      rw [show (fun c : Fin 1536 => ((qmNat y v c : ℕ) : Moulin.Fp)) = fun c : Fin 1536 => ((qmNat y v' c : ℕ) : Moulin.Fp) from
        funext fun c : Fin 1536 => by rw [hqm c c.2]]
    | seedCoin =>
      show (if k < 12 then v true (21 + k) else 0) = (if k < 12 then v' true (21 + k) else 0)
      split_ifs with h
      · rw [hk _ (by omega)]
      · rfl
    | tieMask =>
      show (if k < 21 then v true k else 0) = (if k < 21 then v' true k else 0)
      split_ifs with h
      · rw [hk _ (by omega)]
      · rfl
    | _ => rfl
attribute [local irreducible] Num.less keygenProgram in
theorem make_law (hs : Solves) (hl : LawSolved) (w : World G) (a : PrepRun G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ)
    (out : Outputs Affine) (seen : List OpenedRelation) (γ : List (Broadcast G)) (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ))
    (hsq : ∀ n < 30984, ((a.transcript.reply 3).sum n).1 ≠ 0) (hne : ∃ x, Met (w.merge Task.plan a.transcript x) seen) :
    (given (unif Fresh) fun x => Met (w.merge Task.plan a.transcript x) seen).map
      (fun x X k => out.shared X k (w.merge Task.plan a.transcript x)) = makeFirst a.transcript.task.row := by
  set r := a.transcript.task.row
  set y := (a.transcript.reply 3).sum
  set Fr := (Task.plan a.transcript.task).Free a.transcript
  set base : Dealt := fun b n => (w.dealt Task.plan a.transcript b n).1
  have hw := make_walk a ρ ht htr
  have hsh := shapeMake r y
  obtain ⟨M, fill, hM, hdep, hoff, hmetM, ys, hsem⟩ := hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    (hsh.1.mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun _ _ => trivial)
    (hsh.2.mono le_rfl le_rfl fun _ _ _ _ _ _ _ _ => trivial) (dataSub_le_belowSub _)
  have hnot : ∀ b n, n < (if b then 5665 else 30984) → (b, n) ∉ M := fun b n hn hmem => by
    have := (hM _ hmem).1; simp only at this; omega
  have hMF : ∀ z ∈ M, Fr z.1 z.2 ∧ z.2 < 2 ^ 22 := fun z hz => by
    have := hM z hz
    rcases z with ⟨b, k⟩
    simp only [Fr]
    cases b <;> simp [Plan.Free, Task.plan, Task.attempts, ht] at this ⊢ <;> omega
  have hFr : (∀ n < 30984, Fr false n) ∧ ∀ n < 5665, Fr true n := by
    simp only [Fr]; constructor <;> intro n hn <;> simp [Plan.Free, Task.plan, Task.attempts, ht] <;> omega
  have key : ∀ x, (Met (fill (mergeWith Fr base x)) seen ↔ Rooted y (mergeWith Fr base x) ∧
      CondMake r y (mergeWith Fr base x) (gatesShown ys) (testShown ys)) ∧ (Met (fill (mergeWith Fr base x)) seen →
      (fun X k => out.shared X k (fill (mergeWith Fr base x))) =
        withSpare 2968 (spareOf 10147 3024 (mergeWith Fr base x)) (idealVal r y (mergeWith Fr base x))) := by
    intro x
    obtain ⟨P, ⟨-, hL⟩, hPiff⟩ := hsem (mergeWith Fr base x) _ (semMake (G.params a.transcript.task.committee) y (fill (mergeWith Fr base x)))
    have hloc := make_local r y (gatesShown ys) (testShown ys) (v := fill (mergeWith Fr base x)) (v' := mergeWith Fr base x)
      (fun n hn => hoff _ false n (hnot false n hn)) (fun n hn => hoff _ true n (hnot true n hn))
    have hsq0 : Met (fill (mergeWith Fr base x)) ((List.range 30984).map fun n =>
        (([(cell false n, cell false n)], (0 : Affine)), (y n).1)) ↔ Rooted y (fill (mergeWith Fr base x)) := by
      rw [met_squares]; exact ⟨fun h n hn => ⟨hsq n hn, h n hn⟩, fun h n hn => (h n hn).2⟩
    rw [hPiff, hsq0]
    refine ⟨⟨fun ⟨hR, hP⟩ => ⟨hloc.1.1 hR, hloc.2.1.1 (((hL hR).1).1 hP)⟩, fun ⟨hR, hC⟩ => ?_⟩, fun ⟨hR, hP⟩ => ?_⟩
    · have hR' := hloc.1.2 hR
      exact ⟨hR', ((hL hR').1).2 (hloc.2.1.2 hC)⟩
    · funext X k
      rw [← hloc.2.2, ← spareOf_congr (v := fill (mergeWith Fr base x)) fun i _ => hoff _ true _ fun c => by
        have := (hM _ c).2; simp at this]
      exact (hL hR).2 hP X k
  have hne' : ∃ x, Rooted y (mergeWith Fr base x) ∧ CondMake r y (mergeWith Fr base x) (gatesShown ys) (testShown ys) := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (key x).1.1 ((hmetM _).1 hx).2⟩
  have hl' := hl Fr base M fill (fun v => Met v seen) (fun v X k => out.shared X k v) hMF hdep hoff hmetM hne
  change (given (unif Fresh) fun x => Met (mergeWith Fr base x) seen).map (fun x X k => out.shared X k (mergeWith Fr base x)) = _
  rw [hl', show (fun x => Met (fill (mergeWith Fr base x)) seen) = fun x => Rooted y (mergeWith Fr base x) ∧
    CondMake r y (mergeWith Fr base x) (gatesShown ys) (testShown ys) from funext fun x => propext (key x).1]
  rw [pmf_map_congr (f' := fun x => withSpare 2968 (spareOf 10147 3024 (mergeWith Fr base x)) (idealVal r y (mergeWith Fr base x)))
    fun x hx => (key x).2 ((key x).1.2
    (mem_support_given (p := unif Fresh) (E := fun x => Rooted y (mergeWith Fr base x) ∧
      CondMake r y (mergeWith Fr base x) (gatesShown ys) (testShown ys))
      ⟨_, PMF.mem_support_uniformOfFintype _, hne'.choose_spec⟩ hx))]
  rw [law_spare (by norm_num) (fun i hi => by simp only [Fr]; simp [Plan.Free, Task.plan, Task.attempts, ht]; omega) base
    (E := fun v => Rooted y v ∧ CondMake r y v (gatesShown ys) (testShown ys)) hne' (idealVal r y) (fun v v' h => by
      have l := make_local r y (gatesShown ys) (testShown ys) (v := v) (v' := v') (fun n _ => h false n nofun)
        fun n hn => h true n (by omega)
      exact ⟨and_congr l.1 l.2.1, l.2.2⟩) (withSpare 2968), Prog.lawMakeCore' r y _ _ Fr base hFr hne']
  rfl

theorem programsMake (hs : Solves) (hl : LawSolved) (ht : Traced) : ProgramsMake := by
  intro G w _ _ c a κ _ hf hk hsound hm
  obtain ⟨ρ, hρ⟩ : ∃ ρ, a.transcript.task = .keygen ρ := by
    revert hm; cases a.transcript.task with
    | keygen ρ => exact fun _ => ⟨ρ, rfl⟩
    | batch => exact fun h => absurd h (by simp)
    | reshare => exact fun h => absurd h (by simp)
  have hnew : a.transcript.task.receivers = ∅ := by rw [hρ]; rfl
  obtain ⟨⟨hsq, -⟩, out, seen, γ, htr, -⟩ := ht G a.transcript.task a.party a.transcript κ rfl (by rw [hρ]; rfl) hnew ((hf.kept κ).1 hk)
  obtain ⟨hne, hto⟩ := make_sound w a ρ hρ out seen γ htr hsound
  have hmem : a.party ∈ a.transcript.task.holders \ G.corrupt := by
    have := hf.task.2
    rw [hnew, Finset.union_empty, ← Task.holders_plain (by rw [hρ]; rfl)] at this
    exact this
  obtain ⟨h, hh⟩ := Finset.min_of_nonempty ⟨_, hmem⟩
  rw [make_redraw w a κ ρ hρ out seen γ htr hto h hh, make_ideal w a κ ρ hρ, ← make_law hs hl w a ρ hρ out seen γ htr
    (fun n hn => (hsq n (by rw [hρ]; exact hn)).1) hne, PMF.bind_map]
  rfl
end MoulinHelped.Adaptive
