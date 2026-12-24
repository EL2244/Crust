import Gyre.Async.Quantum.Proof.Hashed.DoomMove
import Gyre.Async.Quantum.Proof.Hashed.DoomSteps
import Gyre.Async.Quantum.Proof.Hashed.DoomTwinBad
import Gyre.Async.Quantum.Proof.Hashed.Local
open Gyre.Async.Base.Luck Gyre.Async.Basic Gyre.Async.Coupling Gyre.Async.Coupling.Luck Gyre.Async.Digests Gyre.Async.Rename Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Luck.Deal Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Dealing Classical
open Gyre.Async.Base.Luck (claims zD oD rD lD uY colsOn colWeight_eq cols_count masks_le)
open Gyre.Async.Coupling.Luck
open Gyre.Async.Hashed.Doom.Base (num)
section General
variable {K F A P : Type} [CommRing K] [Field F] [Fintype F] [DecidableEq F] [CommRing A] [Algebra K A] [Algebra F A]
  [DecidableEq A] [DecidableEq P] {c c' c'' : Ctx K A P} {cl : DealClaims K A P} {w : CallZero P A} (B : BoxP A P) {m : ℕ}
  {θ r : Fin m → F} {ζ : F} {v : List A}
def Position (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) (S : List ℕ) (x : ℕ) : Prop :=
  x ∈ s.members ∧ x ≠ i ∧ c.agree s i H x (hashedKey s H x) = true ∧
    ((∃ h lf, c.leafOk .none s i H x h lf = true ∧ FreedLeaf c s i H (c.weighs s i H) S x h) ∨
      FreedTotal c s i H (c.weighs s i H) (c.coefW s i H.prev H.N H.roots) S x)
theorem lucky_position {s : Sid P A} {i : ℕ} {H : Header P A} (hr : c.committeeOk s.committee = true) {Bl : List ℕ} (hnd : Bl.Nodup)
    (hB : s.f + 1 ≤ (Bl.filter fun l => decide (l ∈ c.passers s i H)).length) (hL : c.Lucky s i H) :
    ∃ S ∈ Bl.sublistsLen (s.f + 1), (∀ l ∈ S, l ∈ c.passers s i H) ∧
      (¬ c.Claims s i H.prev (family c s i H S 0) ∨ ∃ x, Position c s i H S x) := by
  set S := (Bl.filter fun l => decide (l ∈ c.passers s i H)).take (s.f + 1) with hSdef
  have hsub : S.Sublist Bl := (List.take_sublist _ _).trans List.filter_sublist
  have hlen : S.length = s.f + 1 := by rw [hSdef, List.length_take]; omega
  have hS : ∀ l ∈ S, l ∈ c.passers s i H := fun l hl => by
    simpa using (List.mem_filter.1 (List.mem_of_mem_take hl)).2
  have hSnd : S.Nodup := hnd.sublist hsub
  refine ⟨S, List.mem_sublistsLen.2 ⟨hsub, hlen⟩, hS, ?_⟩
  by_contra hall
  rw [not_or, not_not] at hall
  obtain ⟨hcl, hon⟩ := hall
  have tight : ∀ x h lf, c.leafOk Faults.none s i H x h lf = true → c.agree s i H x (Ctx.hashedKey s H x) = true →
      lf.frag = c.slice s H.prev (trueItem c s i H S x) h := fun x h lf hok ha => by
    by_contra hne
    obtain ⟨hx, hxi, -⟩ := leafOk_spec hok
    exact hon ⟨x, hx, hxi, ha, (false_leaf c hr hSnd hlen hS hok ha hne).imp_left fun k => ⟨h, lf, hok, k⟩⟩
  have hpt : ∀ l ∈ c.passers s i H, ∀ v ∈ c.layout s H.prev, c.boundPt s i H l v = family c s i H S l v := by
    intro l hl v hv
    have hp := passer_pass c hl
    have hm : s.f + 1 ≤ s.members.length := hL.1.trans_le (List.length_filter_le _ _)
    have e := Slices.slice_ext c s H.prev hr Dealing.members_nodup (fun h hh => members_bounds hh) hm
      (fun h hh => tight l h _ (pass_leaf hp hh).1 (hashedKey_of_pass hp ▸ (pass_leaf hp hh).2)) hv
    rw [trueItem, ← hashedKey_of_pass hp] at e
    rw [Ctx.boundPt, Ctx.ptFrom, e]
    exact add_sub_cancel _ _
  have htrue : ∀ v ∈ c.layout s H.prev, ∀ y, c.truePt s y i H v = family c s i H S y v := by
    intro v hv y
    unfold Ctx.truePt
    rw [interp_congr c.I (v' := fun l => family c s i H S l v) fun l hl => hpt l (List.mem_of_mem_take hl) v hv]
    refine interp_of_isPoly c.I ((passers_nodup _).sublist (List.take_sublist _ _))
      (fun l hl => passer_le c hr (List.mem_of_mem_take hl)) (family_isPoly c hlen v) ?_ y
    rw [List.length_take]
    have := hL.1
    omega
  rcases hL.2 with ⟨l, hl, v, hv, hne⟩ | hc | ⟨l, h, lf, hok, ha, hne⟩
  · exact hne ((hpt l hl v hv).trans (htrue v hv l).symm)
  · exact hc (claims_congr (fun v hv => (htrue v hv 0).symm) hcl)
  · exact hne ((tight l h lf hok ha).trans
      (Slices.slice_congr c s H.prev (fun v hv => by rw [trueItem, htrue v hv]) h))
theorem freed_call (hr : c.committeeOk w.s.committee = true) (hA : w.s.proves w.prev = true → Answers B w v θ r ζ) {Bl : List ℕ}
    (hnd : Bl.Nodup) {sh : List (List A)}
    (hB : w.s.f + 1 ≤ (Bl.filter fun l => decide (l ∈ (c.withBoxPOn B cl).passers w.s w.i (w.hdr v sh))).length)
    (hL : (c.withBoxPOn B cl).Lucky w.s w.i (w.hdr v sh)) : ∃ S ∈ Bl.sublistsLen (w.s.f + 1),
    (∀ l ∈ S, l ∈ (c.withBoxPOn B cl).passers w.s w.i (w.hdr v sh)) ∧ ((∃ x, Position c w.s w.i (w.hdr v sh) S x) ∨
      FreedZero c cl w θ S ∨ w.s.proves w.prev = true ∧ ((∃ k, FreedRound c cl w θ v k r (r k) S) ∨ FreedEnd c cl w θ v r ζ S)) := by
  obtain ⟨S, hS, hp, hor⟩ := lucky_position (c := c.withBoxPOn B cl) hr hnd hB hL
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.1 hS
  have hSnd : S.Nodup := hnd.sublist hsub
  refine ⟨S, hS, hp, hor.symm.imp id fun hc => ?_⟩
  have hpr := proves_of_claims hc
  have hA := hA hpr
  have hM : MeetsAt c cl w θ S v r ζ := by
    have e := family_meets (c.withBoxPOn B cl) hr hSnd hlen hp
    change ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 0).ev (Deal.atZero c w S) *
      ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 1).ev (Deal.atZero c w S) =
      ((c.withBoxPOn B cl).forms w.s w.i w.prev w.N w.roots v 2).ev (Deal.atZero c w S) at e
    rw [dealForms_ev B hpr hA, dealForms_ev B hpr hA, dealForms_ev B hpr hA] at e
    exact e
  by_cases h0 : rdS (claimsOf cl w) (evL (Deal.atZero c w S)) θ = ∑ t ∈ Finset.range (2 ^ m),
      rdX (claimsOf cl w) (evL (Deal.atZero c w S)) θ t * rdY (claimsOf cl w) (evL (Deal.atZero c w S)) t
  · exact .inl ⟨hc, h0⟩
  · refine .inr ⟨hpr, ?_⟩
    rcases first_lucky h0 _ _ r ζ hM with ⟨k, h1, h3⟩ | h1
    · refine .inl ⟨k, h1, ?_⟩
      rw [Function.update_eq_self]
      exact h3
    · exact .inr h1
theorem Kin.trans (h : Kin c c') (h' : Kin c'' c') : Kin c c'' := by
  cases c; cases c'; cases c''
  simp only [Kin, withCalls, Ctx.mk.injEq] at h h' ⊢
  simp_all only [and_self]
end General

variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {E : EnvU L} {τ τ' : Luck.Tb L} {c c' : Ctx Fq (V L) ℕ}
  {s : Sd L} {i : ℕ}
def fr (c : Ctx Fq (V L) ℕ) (τ : Place (V L) → V L) (s : Sd L) (i n : ℕ) (h : Header ℕ (V L)) (t : List ℕ × Option (ℕ × ℕ))
    (a : V L) : Prop :=
  let m := rounds s h.prev; let w := zeroOf s i h; let e := degree s.committee; let u := freeCols c s h.prev
  let z := τ (zD s i h.prev h.N h.roots); let θ := thetaIn e m z; let r := roundsIn e τ (rD s i h.prev h.N h.roots) h.masked m
  match t.2 with
  | some y => if n = 0 then FreedLeaf c s i (w.hdr [] []) (Luck.colsOn u (colsIn e a)) t.1 y.1 y.2 else
      n = 3 ∧ FreedTotal c s i (w.hdr [] []) (Luck.colsOn u (colsIn e z)) (wt (thetaIn e 28 a)) t.1 y.1
  | none => if n = 0 then FreedZero c (claims c) w (thetaIn e m a) t.1 else n ≠ 3 ∧ if n = 1 then
      ∃ k : Fin m, h.masked.length = 2 * k + 2 ∧ FreedRound c (claims c) w θ h.masked k r (down e a 0) t.1
    else FreedEnd c (claims c) w θ h.masked r (zetaIn e a) t.1
theorem Kin.fr (h : Kin c c') : Doom.fr c' = Doom.fr c ∧ c'.circ = c.circ ∧ c'.committeeOk = c.committeeOk ∧ textC c' = textC c ∧
    c'.mkRoot = c.mkRoot ∧ c'.honest = c.honest ∧ c'.itemVals = c.itemVals := by
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem kin_pr : Kin c (pr E τ c) := by
  simp only [Kin, pr, Ctx.withBoxPOn, Ctx.withBoxP, withCalls]
def Shows (c : Ctx Fq (V L) ℕ) (s : Sd L) (i n : ℕ) (hd : Header ℕ (V L)) (x y : ℕ) : Prop :=
  x ∈ s.cyc i ∧ y ∈ s.members ∧ (∃ k, (rootOf hd x)[s.m]? = some (keyLeaf s hd.b i x k)) ∧ if n = 0 then
    ∃ lf, leafAt s hd x y = some lf ∧ lf.sid = s ∧ lf.i = i ∧ lf.l = x ∧ lf.h = y ∧ lf.frag.length < 2 ^ 30
  else (c.totalAt s i hd x).isSome
theorem cols_lt {prev} (hp : PremD E c s i prev) (hm : c.nmask = masks) : (c.cols s prev).length < 2 ^ 30 := by
  rw [cols_count, hm]
  have h1 := sized hp.ok
  have h2 : s.n ≤ 128 := (Basic.committeeOk_spec hp.ok).2.1.2
  have h3 := Nat.div_le_self (c.circ.rows s prev + masks s prev + s.f) (s.f + 1)
  have h4 := Nat.div_le_self ((if prev = [] then 2 * s.chunks else 0) + s.f) (s.f + 1)
  have h5 : (if prev = [] then 2 * s.chunks else 0) ≤ 6 := by have := Base.chunks_le s; split_ifs <;> omega
  have h6 := masks_le s prev
  have h7 := hp.rows
  omega
theorem lucky_fr {hd : Header ℕ (V L)} (hτ : Lies sidOf τ) (hp : PremD E c s i hd.prev) (hm : c.nmask = masks)
    (hW : c.colW s i hd.prev hd.N (hd.roots.take s.n) =
      colWeight (fun b => diag (nth (τ (zD s i hd.prev hd.N hd.roots)) (28 + b))) (freeCols c s hd.prev))
    (hψ : c.coefW s i hd.prev hd.N hd.roots = bitProd 28 fun b => diag (nth (τ (oD s i hd.prev hd.N hd.roots)) b))
    (hB : s.f + 1 ≤ ((lowest s (textC c s)).filter fun l => decide (l ∈ (pr E τ c).passers s i hd)).length)
    (hL : (pr E τ c).Lucky s i hd) : let m := rounds s hd.prev
    hd.masked.length ≤ 56 ∧ ∃ t : List ℕ × Option (ℕ × ℕ), t.1 ∈ (lowest s (textC c s)).sublistsLen (s.f + 1) ∧
      (∀ l ∈ t.1, l ∈ (pr E τ c).passers s i hd) ∧ ∃ j, 2 * (j - 1) ≤ hd.masked.length ∧
        (∀ y ∈ t.2, Shows c s i (num m j) hd y.1 y.2) ∧
        let h : Header ℕ (V L) := ⟨hd.prev, hd.N, hd.roots, hd.masked.take (2 * (j - 1)), []⟩
        fr c τ s i (num m j) h t (τ (if j = 0 then zD s i hd.prev hd.N hd.roots else .deal s i (num m j) h)) := by
  have hv : hd.masked.length = masks s hd.prev - 2 := by
    by_contra hv
    have e := family_meets (pr E τ c) (i := i) (H := hd) (S := ((pr E τ c).passers s i hd).take (s.f + 1))
      (by rw [proved_committeeOk]; exact hp.ok)
      ((Dealing.members_nodup.filter _).sublist (List.take_sublist ..)) (by rw [List.length_take]; have := hL.1; omega)
      fun l hl => List.mem_of_mem_take hl
    simp only [Luck.proved_forms, if_neg hv] at e
    simp [Form.ev] at e
  have h56 : hd.masked.length ≤ 56 := by have := masks_le s hd.prev; omega
  have hv' : s.proves hd.prev = true → hd.masked.length = 2 * rounds s hd.prev + 2 := fun h => by
    rw [hv, masks, if_pos h]; rfl
  obtain ⟨e1, e2⟩ := lucky_forms₂ (c.withBoxPOn (Luck.box E τ c) (claims c)) (pr E τ c).forms (pr E τ c).chkForms
    (pr E τ c).mulForms (s := s) (i := i) (H := hd) fun e => by rw [Luck.proved_forms, if_pos hv, Ctx.withBoxPOn]
  have hA : s.proves hd.prev = true → Answers (Luck.box E τ c) (zeroOf s i hd) hd.masked
      (thetaIn (degree s.committee) (rounds s hd.prev) (τ (zD s i hd.prev hd.N hd.roots)))
      (roundsIn _ τ (rD s i hd.prev hd.N hd.roots) hd.masked _) (zetaIn _ (τ (lD s i hd.prev hd.N hd.roots hd.masked))) :=
    fun hpr => ⟨rfl, fun b => hτ.theta (zD s i hd.prev hd.N hd.roots) b, funext fun b => by
      have : 2 * b.1 + 2 < hd.masked.length := by have := hv' hpr; have := b.2; change b.1 < rounds s hd.prev at this; omega
      simp only [Luck.lift, roundsIn, if_pos this]
      exact hτ.first (rD s i hd.prev hd.N hd.roots _), hτ.zeta (lD s i hd.prev hd.N hd.roots hd.masked)⟩
  rw [← proved_with] at e1 e2
  rw [e1] at hB ⊢
  rw [e2] at hL
  rw [colWeight_eq (ϑ := colsIn (degree s.committee) (τ (zD s i hd.prev hd.N hd.roots)))
    fun b => hτ.theta (zD s i hd.prev hd.N hd.roots) (28 + b)] at hW
  replace hψ := hψ.trans (funext (bitProd_eq (θ := thetaIn (degree s.committee) 28 (τ (oD s i hd.prev hd.N hd.roots)))
    fun b => hτ.theta (oD s i hd.prev hd.N hd.roots) b))
  obtain ⟨S, t1, t2, t3⟩ := freed_call (w := zeroOf s i hd) (sh := hd.shown) _ hp.ok hA
    (Dealing.members_nodup.sublist (lowest_sublist _)) hB hL
  refine ⟨h56, ?_⟩
  rcases t3 with ⟨x, hx, hxi, ha, h⟩ | h | ⟨hpr, ⟨k, h⟩ | h⟩
  · have hc := ((cyc_spec hp.mem).2 x).2 ⟨hx, hxi⟩
    change (∃ y lf, c.leafOk .none s i hd x y lf = true ∧ FreedLeaf c s i hd (c.colW s i hd.prev hd.N (hd.roots.take s.n)) S x y) ∨
      FreedTotal c s i hd (c.colW s i hd.prev hd.N (hd.roots.take s.n)) (c.coefW s i hd.prev hd.N hd.roots) S x at h
    rw [hW, hψ] at h
    have posn := freed_position (c := c) (s := s) (i := i) (H := hd) (H' := ⟨hd.prev, hd.N, hd.roots, [], []⟩) (S := S) (x := x)
      rfl rfl (fun _ _ => rfl) rfl
    rcases h with ⟨y, lf, hok, h⟩ | h
    · obtain ⟨-, -, a1, a2, a3, -, a4, a5, a6⟩ := leafOk_spec hok
      have len : lf.frag.length < 2 ^ 30 := by
        obtain ⟨_, b1, b2, -⟩ := h
        cases a2.symm.trans b1
        exact b2 ▸ cols_lt hp hm
      refine ⟨(S, some (x, y)), t1, t2, 0, Nat.zero_le _, fun _ e => ?_, ?_⟩
      · cases e
        exact ⟨hc, a1, ⟨_, (agree_spec ha).1⟩, (if_pos rfl).mpr ⟨lf, a2, a3, a4, a5, a6, len⟩⟩
      · unfold fr
        exact (if_pos rfl).mpr ((posn _).1 y rfl h)
    · refine ⟨(S, some (x, x)), t1, t2, 1, Nat.zero_le _, fun _ e => ?_, ?_⟩
      · cases e
        exact ⟨hc, hx, ⟨_, (agree_spec ha).1⟩, (if_neg three_ne_zero).mpr (h.elim fun _ k => Option.isSome_of_eq_some k.1)⟩
      · unfold fr
        exact (if_neg three_ne_zero).mpr ⟨rfl, (posn _).2 _ rfl h⟩
  · refine ⟨(S, none), t1, t2, 0, Nat.zero_le _, fun _ e => (nomatch e), ?_⟩
    unfold fr
    exact (if_pos rfl).mpr h
  · have hk : 2 * k.1 + 2 < hd.masked.length := by have := k.2; have := hv' hpr; omega
    refine ⟨(S, none), t1, t2, k + 2, by omega, fun _ e => (nomatch e), ?_⟩
    rw [show num (rounds s hd.prev) (k + 2) = 1 from (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by have := k.2; omega))),
      show k.1 + 2 - 1 = k + 1 from rfl]
    unfold fr
    dsimp only
    rw [if_neg one_ne_zero, if_pos rfl, if_neg (Nat.succ_ne_zero _)]
    refine ⟨by decide, k, by rw [List.length_take]; omega, ?_⟩
    rw [show roundsIn _ τ (rD s i hd.prev hd.N hd.roots) hd.masked _ k = _ from if_pos hk] at h
    refine (freedRound_reads _ k (fun b hb => ?_) (fun n hn => ?_) _ S).1 h
    · simp only [roundsIn, List.length_take, List.take_take]
      rw [if_pos (by omega), if_pos (by omega), min_eq_left (by omega)]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show n < 2 * (k.1 + 1) by omega)]
  · have := hv' hpr
    refine ⟨(S, none), t1, t2, rounds s hd.prev + 2, by omega, fun _ e => (nomatch e), ?_⟩
    rw [show num (rounds s hd.prev) (rounds s hd.prev + 2) = 2 from
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega))), List.take_of_length_le (by omega)]
    unfold fr
    dsimp only
    rw [if_neg two_ne_zero, if_neg (by norm_num), if_neg (Nat.succ_ne_zero _)]
    exact ⟨by decide, h⟩
theorem fr_move {n h t a} (h0 : n ≠ 0 → τ' (zD s i h.prev h.N h.roots) = τ (zD s i h.prev h.N h.roots))
    (hr : ∀ b, 2 * b + 2 < h.masked.length → τ' (rD s i h.prev h.N h.roots (h.masked.take (2 * b + 2))) =
      τ (rD s i h.prev h.N h.roots (h.masked.take (2 * b + 2)))) (k : fr c τ s i n h t (drop (degree s.committee) a)) :
    fr c τ' s i n h t a := by
  have e : ∀ m, roundsIn (degree s.committee) τ' (rD s i h.prev h.N h.roots) h.masked m =
      roundsIn _ τ (rD s i h.prev h.N h.roots) h.masked m :=
    fun m => funext fun b => if_ctx_congr Iff.rfl (fun hb => congrArg (down _ · 0) (hr _ hb)) fun _ => rfl
  have e' : colsIn (degree s.committee) (drop (degree s.committee) a) = colsIn (degree s.committee) a := by
    unfold colsIn; rw [down_drop]
  by_cases hn : n = 0
  · obtain ⟨S, _ | y⟩ := t <;> simp only [fr, thetaIn, down_drop, e', if_pos hn] at k ⊢ <;> exact k
  · obtain ⟨S, _ | y⟩ := t <;> simp only [fr, thetaIn, zetaIn, down_drop, e, h0 hn, if_neg hn] at k ⊢ <;> exact k
theorem rare_D (B : Base L) {D : Db L} (hD : Apart D) (x) :
    (uY (V L)).toOuterMeasure {a | B.BadD D x a} ≤ (7 * B.E.p.eps : ℕ) / sixQ := by
  by_cases k : ∃ a, B.BadD D x a
  swap
  · rw [show {a | B.BadD D x a} = ∅ from Set.eq_empty_of_forall_notMem fun a h => k ⟨a, h⟩]
    simp
  obtain ⟨-, s, i, Hd, ws, es, -, h1, -, -, h0, -⟩ := k
  refine le_trans (MeasureTheory.measure_mono fun a ⟨_, _, Hd', _, _, t, k1, _, _, k0, k4, k5, k6, k7, k8⟩ => ?_)
    (badDeal_share (E := B.U) (τ := tab s es) B.c rfl (.deal s i (num (rounds s Hd.prev) ws.length)
      { (B.O D).hd Hd with masked := ws.flatten, shown := [] }))
  obtain ⟨e, rfl, rfl⟩ := h1.unique hD (by exact trivial) (by exact trivial) k1
  obtain ⟨rfl, rfl, e'⟩ := In.deal.inj e
  obtain ⟨e1, e2, e3, -⟩ := Header.mk.inj e'
  have root l (hl : l ∈ s.members) : rootOf Hd l = rootOf Hd' l :=
    (rootOf_positionPart hl).symm.trans ((congrArg (rootOf · l) e').trans (rootOf_positionPart hl))
  rw [← e1] at k4 k7 k8
  replace k8 := freed_tab (s := s) (i := i) (h := { (B.O D).hd Hd' with masked := ws.flatten, shown := [] })
    (h' := { (B.O D).hd Hd with masked := ws.flatten, shown := [] }) e1 e2 rfl
    (fun l hl => by rw [root_masked, root_masked, root l (k6 l hl).1]) (fun y hy => by
      have hx := (((cyc_spec k4.mem).2 _).1 (k7 y hy).1).1
      refine ⟨by rw [root_masked, root_masked, root _ hx], ?_⟩
      split_ifs with hn
      · simp only [leafAt, root_masked, root _ hx]
      · have hw : ws ≠ [] := fun e => hn (by simp [e])
        obtain ⟨_, a⟩ := h0 hw
        obtain ⟨_, a'⟩ := k0 hw
        have : Hd.roots = Hd'.roots := by
          rw [← List.take_append_drop s.n Hd.roots, e3, (In.totals.inj (Option.some.inj (a.symm.trans a'))).2, List.take_append_drop]
        simp only [Opn.hd, e1, e2, this]) k8
  refine ⟨k4, ?_⟩
  obtain ⟨S, _ | y⟩ := t <;> unfold Base.freed at k8 <;> dsimp only at k8 ⊢ <;>
    generalize num (rounds s Hd.prev) ws.length = n at k7 k8 ⊢
  · split_ifs at k8 ⊢
    exacts [.inl ⟨S, k5, k8⟩, absurd ‹_› k8.1, absurd ‹_› k8.1, k8.2.imp fun _ k => ⟨k.1, S, k5, k.2⟩, ⟨S, k5, k8.2⟩]
  · obtain ⟨a1, a2, -⟩ := k7 y rfl
    by_cases hn : n = 0
    · rw [if_pos hn] at k8 ⊢
      exact .inr ⟨(S, y), List.pair_mem_product.2 ⟨k5, List.pair_mem_product.2 ⟨a1, a2⟩⟩, k8⟩
    · rw [if_neg hn] at k8 ⊢
      rw [if_pos k8.1]
      exact ⟨(S, y.1), List.pair_mem_product.2 ⟨k5, a1⟩, k8.2⟩
theorem mem_D {S : Scene L} {y} (h : y ∈ (S.at' S.l.length).2) : (y, S.h y) ∈ S.D := by
  simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map]
  exact ⟨y, h, rfl⟩
theorem caught_D (grounded : Grounded L) (S : Scene L) (h : S.Ok) (k : ¬ DealsFine S) :
    ∃ x, (x, S.h x) ∈ S.D ∧ (S.base h.ok.dims).BadD S.D x (S.h x).2 := by
  simp only [DealsFine, not_forall, not_not] at k
  obtain ⟨s, b, sts, he, ⟨i, hd⟩, hc, hL⟩ := k
  obtain ⟨hσ, kin, -, -, -, tD, -, -, -, gd, -⟩ := grounded S h
  set B := S.base h.ok.dims
  set E := S.env h.ok.dims
  have ec : S.cN = pr E S.τN (Luck.inner E S.H S.τN) := rfl
  have kin' : Kin B.c (Luck.inner E S.H S.τN) := kin.trans (ec ▸ kin_pr)
  have hj := Luck.echoed_joined hσ.reach he
  have hr := ((cx E S.H S.τN).always_joinedOkF hσ.good _ hσ.reach s hj).1
  obtain ⟨h1, -, h3, h4, h5, ⟨key, item, h6⟩, -⟩ :=
    Luck.premises_from hσ.good hσ.reach he hc hL (textC_spec hr).1 (textC_spec hr).2
  have bad : S.cN.honest s i = false := by
    simpa using (List.mem_filter.1 (Luck.premises_from hσ.good hσ.reach he hc hL (C := s.members.filter fun j => !S.cN.honest s j)
      (corrupt_le hr (Dealing.members_nodup.filter _) (fun _ hx => members_positions (List.mem_filter.1 hx).1)
        fun _ hx => (Bool.not_eq_true' _).mp (List.mem_filter.1 hx).2) fun j hj hn => List.mem_filter.2 ⟨hj, by simp [show S.cN.honest s j = false from hn]⟩).2.1).2
  obtain ⟨hR, hk⟩ := hσ.sizes s hj
  have hcom := hasComs_of_joined hσ.good hσ.run hj h1 hd.prev
  rw [cx_eq] at hr h3
  rw [proved_committeeOk] at hr
  rw [proved_textC] at h3
  have rows := hR.rows_le E.u S.H hd.prev
  obtain ⟨hv, t, t1, t2, j, hjm, t4, t3⟩ := lucky_fr (E := E) (c := Luck.inner E S.H S.τN) hσ.lies
    ⟨hr, h1, hcom, h4, h5, rows, hk, hσ.low hj⟩ rfl rfl rfl h3 hL
  obtain ⟨Hd, _, ⟨x, hx, hg⟩, rfl⟩ := gd s i hd key item h6
  have pts := ((S.met h.ok S.l.length).good x hx _ _ _ _ _ hg).1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := kin'.fr
  rw [f1] at t3
  rw [f3] at hr
  rw [f4] at t1
  change Hd.masked.length ≤ 56 at hv
  change 2 * (j - 1) ≤ Hd.masked.length at hjm
  replace rows : B.c.circ.rows s Hd.prev ≤ 2 ^ 28 := f2 ▸ rows
  simp only [ptsD, List.take_of_length_le (show Hd.masked.length ≤ 58 by omega), List.forall_mem_cons] at pts
  rw [kin.fr.2.2.2.2.2.1] at bad
  have still {lf w : Leaf ℕ (V L)} (e : (mover B.E.p B.τ B.c).leaf lf = w) (a : w.sid = s) (b : w.i = i) : lf = w := by
    obtain ⟨a1, -, a3, -⟩ := leaf_names (m := mover B.E.p B.τ B.c) lf
    refine (leaf_other fun k => ?_).symm.trans e
    have := k.2.1
    rw [← a1, ← a3, e, a, b] at this
    exact absurd (bad.symm.trans this) nofun
  have whole l (hl : l ∈ t.1) : B.Whole S.D s i Hd l := by
    obtain ⟨-, a, -, -, e⟩ := pass_spec (passer_pass _ (t2 l hl))
    rw [rootOf_O, kin_pr.fr.2.2.2.2.1, f5] at e
    refine ⟨a, _, _, Eq.trans ?_ e⟩
    refine ((List.map_congr_left fun lf hf => ?_).trans (List.map_id _)).symm
    have k := e ▸ List.mem_map_of_mem hf
    simp only [mkRoot, List.mem_append, List.mem_map, List.mem_singleton] at k
    rcases k with ⟨_, -, k⟩ | k
    exacts [(still rfl (k ▸ rfl) (k ▸ rfl)).symm, (still rfl (k ▸ rfl) (k ▸ rfl)).symm]
  have found y (hy : y ∈ t.2) : y.1 ∈ s.cyc i ∧ y.2 ∈ s.members ∧ B.Found S.D s i (num (rounds s Hd.prev) j) Hd y.1 y.2 := by
    obtain ⟨a1, a2, ⟨κ, a3⟩, a4⟩ := t4 y hy
    have m1 := members_bounds (((cyc_spec h1).2 _).1 a1).1
    have m2 := members_bounds a2
    have hn : s.n ≤ 128 := (Basic.committeeOk_spec hr).2.1.2
    rw [rootOf_O, List.getElem?_map] at a3
    obtain ⟨_, b1, b2⟩ := Option.map_eq_some_iff.1 a3
    refine ⟨a1, a2, ⟨κ, still b2 rfl rfl ▸ b1⟩, ?_⟩
    change (if num (rounds s Hd.prev) j = 0 then _ else _) at a4
    by_cases hn : num (rounds s Hd.prev) j = 0
    · rw [if_pos hn] at a4 ⊢
      obtain ⟨lf, c1, c2, c3, c4, c5, c6⟩ := a4
      rw [leafAt, if_pos a2, rootOf_O, List.getElem?_map] at c1
      obtain ⟨_, d1, d2⟩ := Option.map_eq_some_iff.1 c1
      exact ⟨lf, still d2 c2 c3 ▸ d1, by omega, by omega, c6⟩
    · rw [if_neg hn] at a4 ⊢
      refine (Classical.em _).imp_right fun e => ?_
      rw [totalAt, f7, if_neg (by exact e), show ((B.O S.D).hd Hd).roots.getD s.n [] = _ from rootOf_O Hd (s.n + 1), List.getElem?_map] at a4
      obtain ⟨_, c1⟩ := Option.isSome_iff_exists.1 a4
      obtain ⟨lf, c1, -⟩ := Option.map_eq_some_iff.1 c1
      obtain ⟨c1, c2⟩ := Option.filter_eq_some_iff.1 c1
      obtain ⟨c2, c3⟩ := of_decide_eq_true c2
      obtain ⟨_, d1, d2⟩ := Option.map_eq_some_iff.1 c1
      exact ⟨lf.frag, c3, still (d2.trans c2) rfl rfl ▸ d1⟩
  have prem : PremD B.U B.c s i Hd.prev := ⟨hr, h1, hcom, h4, h5, rows, hk, hσ.low hj⟩
  have zero : S.τN (zD s i Hd.prev Hd.N (Hd.roots.map (B.O S.D).G)) = drop (degree s.committee)
      (S.h (.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] })).2 := by
    have := tD s i 0 ⟨Hd.prev, Hd.N, Hd.roots.take s.n, [], []⟩
    simp only [Opn.hd, List.map_take] at this
    refine this.trans (congrArg (drop (degree s.committee)) ?_)
    show calls S.h S.τ (.deal s i 0 _) = _
    simp only [calls, List.take_take, min_self, if_true]
  rcases j with _ | j
  · refine ⟨_, mem_D pts.1, s, i, Hd, [], [], t, .zero, by simp, by simp, fun e => absurd rfl e, prem, t1, whole, found, ?_⟩
    exact fr_move (τ := S.τN) (fun k => absurd rfl k) (fun _ k => absurd k (by simp)) (zero ▸ t3)
  obtain ⟨ws, es, y, c1, c2, c3, c4, c5, c6, c7, c8⟩ := Chain.link (D := S.D) j Hd.masked (.tot _ (mem_D pts.1)) (mem_D pts.2.1)
    (fun y hy => mem_D (pts.2.2 y hy)) hjm
  have val n (hn : n ≠ 0) v : S.τN (.deal s i n ⟨Hd.prev, Hd.N, Hd.roots.map (B.O S.D).G, v, []⟩) = drop (degree s.committee)
      (link S.h (S.h (.totals (S.h (.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] })).1
        (Hd.roots.drop s.n))) 2 v).2 := by
    refine (tD s i n ⟨Hd.prev, Hd.N, Hd.roots, v, []⟩).trans (congrArg (drop (degree s.committee)) ?_)
    show calls S.h S.τ (.deal s i n _) = _
    simp only [calls, if_neg hn]
  have len : ([[]] ++ ws).length = j + 1 := by simp [c3]
  refine ⟨y, c2, s, i, Hd, _, _, t, c1, c4, by omega, fun _ => ?_, prem, t1, whole, len ▸ found, ?_⟩
  · exact ⟨_, c8⟩
  · change fr B.c _ s i _ ⟨Hd.prev, Hd.N, Hd.roots.map (B.O S.D).G, ws.flatten, []⟩ t _
    rw [len, c5, c6]
    refine fr_move (τ := S.τN) (fun _ => zero ▸ ans_of (i := 0) rfl) (fun n hn => ?_) ?_
    · rw [List.length_take] at hn
      rw [List.take_take, min_eq_left (by omega), val 1 one_ne_zero]
      refine (congrArg (ans s _) (show _ = n + 1 + 1 by simp only [List.length_take]; rw [if_neg one_ne_zero]; omega)).trans ?_
      exact ans_of (c7 (n + 1) (by omega))
    · dsimp only [Opn.hd] at t3
      rw [if_neg (Nat.succ_ne_zero _), val _ (by unfold num; rw [if_neg (Nat.succ_ne_zero _)]; split_ifs <;> decide)] at t3
      exact t3
end Gyre.Async.Hashed.Doom
