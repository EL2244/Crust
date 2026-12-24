import Honest.FAlgA
import Honest.FAlgB
import Honest.FAlgC
/-! The states and messages of an honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

section
variable (o : Ops) (U : Setup) (R : Par) (k : Key) (x : Nat → Int) (d : BatchDraw) (rs : RS) (q : Req)
def th1 : Y := pubH o (.sign rs.th q.I (q.ms ++ q.M))
def th2 : Y := pubH o (.view (th1 o rs q) .nil)
def ph0 : RPhase := { I := q.I, ms := q.ms, M := q.M, μ := evalH o.H (muProg k q.M), th1 := th1 o rs q, th := th2 o rs q }
def psiV (Q : SP) : Vec := form o.E Q.out Q.share.sec (.psi q.I q.M)
def sk1 (Q : SP) : Bytes := sumKey o Q (th1 o rs q) none (RO.bound U Q.hd Q.i q.ms)
/-- Q after the request, with the phase φ. -/
def stAt (Q : SP) (φ : RPhase) : SP :=
  { Q with unused := Q.unused.filter (· ∉ q.I), psk := Q.psk ++ [sk1 o U rs q Q], phases := Q.phases ++ [φ] }
def text1 (Q : SP) : Text := ⟨[], { ent := psiV o q Q }, tagsFor o U Q (th2 o rs q) .wListed fun _ => psiV o q Q⟩
def ans1 (Q : SP) : RAns K := let m := plain ((text1 o U rs q Q).m, (text1 o U rs q Q).tags) []
  .sealed ((mates U Q.hd Q.i).map fun j => (j, derive o (Q.pk j) (.vtag Q.i j (th1 o rs q) none))) []
    (xorB m ((o.ro (.key (sk1 o U rs q Q) (.stream (th1 o rs q) Q.i none))).take m.length))
/-- Nonce, side and challenge by challenge index. -/
def rows (I : List Nat) (L : List (Sig.NP Int)) : List (Nat × Nat × Sig.NP Int) := withKits I (R.kits rs.cs I) L
variable (L : List (Sig.NP Int)) (th : Y)
def vV (Q : SP) : Vec := form o.E Q.out Q.share.sec (.v Q.st q.I (rows R rs q.I L))
def ph2 (Q : SP) : RPhase := { ph0 o k rs q with th := th, r := 2, sent := vV o R rs q L Q, picks := L }
def ph3 (Q : SP) : RPhase := { ph2 o R k rs q L th Q with r := 3 }
def ans2 (Q : SP) : RAns K := .msg { ent := vV o R rs q L Q } (tagsFor o U Q th (.gv L) fun _ => vV o R rs q L Q) []
def opens : List (Nat × FP) := (sides (R.kits rs.cs q.I)).zip ((rows R rs q.I L).map (vOf x d))
def shutOf (Q : SP) (y : Shut) : Bytes := evalH o.H (shut Q.out Q.share.sec q.I y)
def ans3 (Q : SP) : RAns K :=
  .msg { ent := ⟨partOf (R.partySlot Q.i) Q.out q.I (opens R x d rs q L) 0, []⟩ } []
    ((shuts (R.partySlot Q.i) q.I (opens R x d rs q L) L).map fun y => sent (q.lk Q.i) y (shutOf o q Q y))
end
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req}

theorem Ready.grp (h : Ready o U hd k x d a rs wh P) : Grp (U.par hd).S (U.par hd).f := grp_S h.ok.1.1
theorem Ready.team (h : Ready o U hd k x d a rs wh P) : Team U (U.par hd).S (U.par hd).f P := by
  refine ⟨fun i hi => ?_, fun i hi j hj ne => ?_⟩
  · obtain ⟨e, e', -⟩ := h.partySlot i hi
    have k : ¬ hd.kind = .reshare := by rw [h.ok.2.1]; decide
    refine ⟨e', ?_, ?_⟩
    · show (if (P i).hd.kind = .reshare then (U.par (P i).hd).N else (U.par (P i).hd).S) = _
      rw [e, if_neg k]
    · show (if (P i).hd.kind = .reshare then (U.par (P i).hd).f' else (U.par (P i).hd).f) = _
      rw [e, if_neg k]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, e⟩ := h.partySlot i hi
    exact (e j hj ne).1
theorem Ready.low (h : Ready o U hd k x d a rs wh P) : FitS (U.par hd).f (U.par hd).S (fun i => lowOf (P i).out) (lowOf a) :=
  lowOf_fit h.fit.1 h.fit.2
theorem sides_len (ts : List Nat) : (sides ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons a l ih => have : sides (a :: l) = 2 * a :: (2 * a + 1) :: sides l := rfl
                   rw [this, List.length_cons, List.length_cons, ih, List.length_cons]; omega
theorem sides_get : ∀ (ts : List Nat) (g : Nat), g < 2 * ts.length → (sides ts)[g]? = some (2 * ts.getD (g / 2) 0 + g % 2)
  | [], g, h => by simp at h
  | a :: l, 0, _ => rfl
  | a :: l, 1, _ => rfl
  | a :: l, g + 2, h => by
    have e : sides (a :: l) = 2 * a :: (2 * a + 1) :: sides l := rfl
    have := sides_get l g (by rw [List.length_cons] at h; omega)
    rw [e, List.getElem?_cons_succ, List.getElem?_cons_succ, this, show (g + 2) / 2 = g / 2 + 1 by omega, show (g + 2) % 2 = g % 2 by omega,
      List.getD_cons_succ]
theorem rows_get (R : Par) (rs : RS) (I : List Nat) (L : List (Sig.NP Int)) {g : Nat} (hg : g < L.length) :
    (rows R rs I L)[g]? = some ((nonces I).getD (g / 2) 0, 2 * (R.kits rs.cs I).getD (g / 2) 0 + g % 2, L.getD g 0) := by
  unfold rows withKits
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD (l := L),
    List.getElem?_eq_getElem hg]
  simp
theorem last_mem {J : List Nat} (h : 2 ≤ J.length) : J.getLastD 0 ∈ J := by
  cases J with
  | nil => simp at h
  | cons b l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons ..
theorem Asked.sub (hq : Asked U hd q P) : q.X3 ⊆ q.X2 ∧ q.X2 ⊆ q.X1 ∧ q.X1 ⊆ (U.par hd).S :=
  ⟨hq.form.2.2.2.1, hq.form.2.2.2.2.1, hq.form.2.2.2.2.2.1⟩
/-- Each of the three sets has more than 2f distinct holders. -/
theorem Asked.sets (hq : Asked U hd q P) : (q.X1.Nodup ∧ q.X1 ⊆ (U.par hd).S ∧ 2 * (U.par hd).f < q.X1.length) ∧
    (q.X2.Nodup ∧ q.X2 ⊆ (U.par hd).S ∧ 2 * (U.par hd).f < q.X2.length) ∧ q.X3.Nodup ∧ q.X3 ⊆ (U.par hd).S ∧ 2 * (U.par hd).f < q.X3.length := by
  obtain ⟨s3, s2, s1⟩ := hq.sub
  obtain ⟨n1, n2, n3⟩ := hq.nodup
  have l3 := n3.length_le_of_subset s3
  have l2 := n2.length_le_of_subset s2
  have m := hq.many.1
  exact ⟨⟨n1, s1, by omega⟩, ⟨n2, fun _ c => s1 (s2 c), by omega⟩, n3, fun _ c => s1 (s2 (s3 c)), m⟩
theorem phNo_lt (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) : phNo q.I < (U.par hd).nph rs.cs := by
  obtain ⟨-, s2, s3, s4, -, -, -⟩ := hq.form.1
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := q.X1) (by have := hq.sets.1.2.2; omega)
  exact ((h.codes i (hq.sub.2.2 hi)).1 _ ((hq.wide i hi).2.2 _ (last_mem s2))).2 s4
theorem kits_facts (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) :
    ((U.par hd).kits rs.cs q.I).length = (nonces q.I).length ∧ (nonces q.I).length ≤ 3 ∧
    ∀ c ∈ (U.par hd).kits rs.cs q.I, c < 80 ∧ ((U.par hd).cand rs.cs c).isSome = true := by
  obtain ⟨-, s2, s3, s4, -, -, -⟩ := hq.form.1
  have n3 : (nonces q.I).length ≤ 3 := by unfold nonces; rw [List.length_map, List.length_dropLast]; omega
  have c := phNo_lt h hq
  have c' : phNo q.I < ((U.par hd).valid rs.cs).length / 3 := Nat.lt_of_lt_of_le c (Nat.min_le_right ..)
  refine ⟨?_, n3, fun c hc => ?_⟩
  · unfold Par.kits; rw [List.length_take, List.length_drop]; omega
  · have := List.mem_filter.1 (List.mem_of_mem_drop (List.mem_of_mem_take hc))
    exact ⟨List.mem_range.1 this.1, this.2⟩
/-- The rows name nonces below 32 and sides of valid kits. -/
theorem rows_facts (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {L : List (Sig.NP Int)} (hL : L.length = 2 * (nonces q.I).length) :
    (rows (U.par hd) rs q.I L).length = L.length ∧ L.length % 2 = 0 ∧ L.length ≤ 6 ∧
    (rows (U.par hd) rs q.I L).map (·.2.1) = sides ((U.par hd).kits rs.cs q.I) ∧
    (∀ g, g < L.length → ((rows (U.par hd) rs q.I L).getD g (0, 0, 0)).1 = (nonces q.I).getD (g / 2) 0 ∧ ((rows (U.par hd) rs q.I L).getD g (0, 0, 0)).2.2 = L.getD g 0) ∧
    ∀ z ∈ rows (U.par hd) rs q.I L, z.1 < 32 ∧ z.2.1 < 160 ∧ ((U.par hd).cand rs.cs (z.2.1 / 2)).isSome = true := by
  obtain ⟨t1, t2, t3⟩ := kits_facts h hq
  have len : (rows (U.par hd) rs q.I L).length = L.length := by unfold rows withKits; rw [List.length_map, List.length_zipIdx]
  refine ⟨len, by omega, by omega, ?_, fun g hg => ?_, fun z hz => ?_⟩
  · apply List.ext_getElem?
    intro g
    by_cases hg : g < L.length
    · rw [List.getElem?_map, rows_get _ _ _ _ hg, sides_get _ _ (by omega)]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by rw [sides_len]; omega)]
  · rw [List.getD_eq_getElem?_getD, rows_get _ _ _ _ hg]; exact ⟨rfl, rfl⟩
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hz
    have hl : g < L.length := by rw [← len]; exact (List.getElem?_eq_some_iff.1 hg).1
    rw [rows_get _ _ _ _ hl] at hg
    obtain rfl := Option.some.inj hg
    have hm : ((U.par hd).kits rs.cs q.I).getD (g / 2) 0 ∈ (U.par hd).kits rs.cs q.I := by
      have : g / 2 < ((U.par hd).kits rs.cs q.I).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem this
    obtain ⟨a1, a2⟩ := t3 _ hm
    refine ⟨PB.Alg.getD_lt (fun y hy => ?_) (by decide) _, ?_, ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by decide)
    · show 2 * _ + g % 2 < 160; omega
    · show ((U.par hd).cand rs.cs ((2 * _ + g % 2) / 2)).isSome = true
      rw [show ∀ u, (2 * u + g % 2) / 2 = u from fun u => by omega]; exact a2
/-- The public values of a batch are read from its first 17 common parts. -/
theorem cs_ext (R : Par) {cs : List Common} (h : cs.length = 17) (l : List Common) (E : Env) (A : Mat) (wh : List Fq) (μ : Y) (ψ : List FP) (I : List Nat) :
    R.kits (cs ++ l) I = R.kits cs I ∧ picksOf E A R (cs ++ l) wh μ ψ I = picksOf E A R cs wh μ ψ I ∧ R.codes (cs ++ l) = R.codes cs := by
  have g : ∀ r, r < 17 → (cs ++ l).getD r .nil = cs.getD r .nil := fun r hr => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have e1 : R.opened (cs ++ l) = R.opened cs := by funext j u; unfold Par.opened; rw [g 9 (by decide)]
  have e2 : R.valid (cs ++ l) = R.valid cs := by unfold Par.valid Par.cand Par.candP; rw [e1]
  have e3 : wFull A R (cs ++ l) wh = wFull A R cs wh := by funext c m; unfold wFull wpub; rw [g 5 (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · unfold Par.kits; rw [e2]
  · unfold picksOf; rw [e3]
  · unfold Par.codes Par.nph; rw [e2]
theorem fit_on {F : Type} [Lean.Grind.Field F] {pt : Place → F} {f : Nat} {G : List Place} {y y' : Place → F} {v : F} (h : Fit pt f G y v)
    (e : ∀ i ∈ G, y' i = y i) : Fit pt f G y' v := by
  obtain ⟨g, g1, g2, g3⟩ := h; exact ⟨g, g1, fun i hi => (e i hi).trans (g2 i hi), g3⟩
/-- The new phase is found by its number. -/
theorem phaseAt_new (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {i : Place} (hi : i ∈ q.X1) {φ : RPhase} (hφ : φ.I = q.I) (ho : φ.over = false) :
    phaseAt (stAt o U rs q (P i) φ) (phNo q.I) = some (φ, (P i).phases.length) := by
  obtain ⟨c1, c2, -⟩ := h.codes i (hq.sub.2.2 hi)
  obtain ⟨-, s2, -, s4, -⟩ := hq.form.1
  have un := (c1 _ ((hq.wide i hi).2.2 _ (last_mem s2))).1
  show List.find? _ ((P i).phases ++ [φ]).zipIdx = _
  rw [List.zipIdx_append, List.find?_append, List.find?_eq_none.2 fun y hy c => ?_]
  · simp [hφ, ho]
  · have m : y.1 ∈ (P i).phases := List.fst_mem_of_mem_zipIdx hy
    obtain ⟨-, t2, -, t4, -⟩ := c2 _ m
    have e := (of_decide_eq_true c).1
    have e' : y.1.I.getLastD 0 = q.I.getLastD 0 := by unfold phNo at e; omega
    exact un (List.mem_flatMap.2 ⟨y.1, m, e' ▸ last_mem t2⟩)
/-- Ready reads the phases only through their items and number. -/
theorem Ready.next (h : Ready o U hd k x d a rs wh P) (hq : Asked U hd q P) {P' : Place → SP}
    (hP : ∀ i, if i ∉ q.X1 then P' i = P i else ∃ (φ : RPhase) (un : List Nat), φ.I = q.I ∧ P' i = { stAt o U rs q (P i) φ with unused := un } ∧
      (un = (P i).unused.filter (· ∉ q.I) ∨ ∃ g, un = returns ((P i).phases.flatMap (·.I) ++ q.I) ((P i).unused.filter (· ∉ q.I)) q.I g)) :
    Ready o U hd k x d a rs wh P' := by
  have sh : ∀ i, ∃ un ph sk, P' i = { P i with unused := un, phases := ph, psk := sk } := fun i => by
    have := hP i
    split at this
    · exact ⟨_, _, _, this⟩
    · obtain ⟨φ, un, -, e, -⟩ := this; exact ⟨_, _, _, e⟩
  have e1 : ∀ i, (P' i).share = (P i).share := fun i => by obtain ⟨_, _, _, e⟩ := sh i; rw [e]
  have e2 : ∀ i, (P' i).out = (P i).out := fun i => by obtain ⟨_, _, _, e⟩ := sh i; rw [e]
  have e3 : ∀ i, (P' i).pk = (P i).pk := fun i => by obtain ⟨_, _, _, e⟩ := sh i; rw [e]
  have e4 : ∀ i, (P' i).ω = (P i).ω := fun i => by obtain ⟨_, _, _, e⟩ := sh i; rw [e]
  refine ⟨h.ok, by simp only [e1]; exact h.key, h.draw, by simp only [e2]; exact h.fit, by simp only [e2]; exact h.pairs, h.commit,
    by simp only [e4]; exact h.round, fun i hi => ?_, fun i hi => ?_⟩
  · have t := hP i
    split at t
    · rw [t]; exact h.codes i hi
    · obtain ⟨φ, un, hφ, e, hu⟩ := t
      obtain ⟨c1, c2, c3⟩ := h.codes i hi
      have u1 : (P' i).unused = un := by rw [e]
      have u2 : (P' i).phases = (P i).phases ++ [φ] := by rw [e]; rfl
      have u3 : (P' i).psk.length = (P i).psk.length + 1 := by rw [e]; exact List.length_append
      rw [u1, u2, u3, List.flatMap_append, List.flatMap_singleton, hφ, List.length_append, c3]
      have base : ∀ c ∈ (P i).unused.filter (· ∉ q.I), c ∉ (P i).phases.flatMap (·.I) ++ q.I ∧
          (1024 ≤ c → c - 1024 < (U.par hd).nph rs.cs) := fun c hc => by
        obtain ⟨d1, d2⟩ := List.mem_filter.1 hc
        refine ⟨fun m => ?_, (c1 c d1).2⟩
        rcases List.mem_append.1 m with m | m
        · exact (c1 c d1).1 m
        · exact of_decide_eq_true d2 m
      refine ⟨fun c hc => ?_, fun ψ hψ => ?_, rfl⟩
      · rcases hu with rfl | ⟨g, rfl⟩
        · exact base c hc
        · rcases List.mem_append.1 hc with hc | hc
          · exact base c hc
          · obtain ⟨d1, d2⟩ := List.mem_filter.1 hc
            have d3 : c < 1024 := of_decide_eq_true (List.mem_filter.1 d1).2
            exact ⟨(of_decide_eq_true d2).1, fun z => by omega⟩
      · rcases List.mem_append.1 hψ with m | m
        · exact c2 ψ m
        · rw [List.mem_singleton.1 m, hφ]; exact hq.form.1
  · simp only [e3]
    obtain ⟨_, _, _, e⟩ := sh i
    rw [e]; exact h.partySlot i hi
end
end Threshold.Moulin.Hon
