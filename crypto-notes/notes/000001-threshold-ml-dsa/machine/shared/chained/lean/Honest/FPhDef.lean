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

/-- The request fits the ready signers. -/
structure Asked (un : List Nat) (t : Nat) (I : List Nat) (M : Bytes) : Prop where
  t : t < 255
  shape : Shape I
  un : ∀ c ∈ I, c ∈ un
  head : M.head? ≠ some 255
  bytes : IsBytes M
section
variable (o : Ops) (U : Setup) (R : Par) (k : Key) (x : Nat → Int) (d : BatchDraw) (rs : RS) (I : List Nat) (M : Bytes)
def th1 : Y := pubH o (.sign rs.th I M)
def th2 : Y := pubH o (.view (th1 o rs I M) .nil)
def ph0 : RPhase := { I := I, M := M, μ := evalH o.H (muProg k M), th := th2 o rs I M }
def psiV (Q : SP) : Vec := form o.E Q.out Q.share.sec (.psi I M)
def st1 (Q : SP) : SP :=
  { Q with unused := Q.unused.filter (· ∉ I), phases := Q.phases ++ [ph0 o k rs I M], psk := Q.psk ++ [sumKey o Q (th1 o rs I M) none (others R Q.i)] }
def stAt (Q : SP) (φ : RPhase) : SP := { st1 o R k rs I M Q with phases := Q.phases ++ [φ] }
def ans1 (Q : SP) : RAns K :=
  sealed o Q (th1 o rs I M) none (others R Q.i) [] ({ ent := psiV o I M Q }, tagsFor o U Q (th2 o rs I M) .wListed fun _ => psiV o I M Q) []
variable (L : List (Sig.NP Int)) (th : Y)
/-- Nonce, side and challenge by challenge index. -/
def rows : List (Nat × Nat × Sig.NP Int) := withKits I (R.kits rs.cs I) L
def vV (Q : SP) : Vec := form o.E Q.out Q.share.sec (.v Q.st I (rows R rs I L))
def ph2 (Q : SP) : RPhase := { ph0 o k rs I M with th := th, r := 2, sent := vV o R rs I L Q, picks := L }
def ph3 : RPhase := { ph0 o k rs I M with th := th, r := 3, sent := .nil, picks := L }
def ans2 (Q : SP) : RAns K := .msg { ent := vV o R rs I L Q } (tagsFor o U Q th (.gv L) fun _ => vV o R rs I L Q) []
def opens : List (Nat × FP) := (sides (R.kits rs.cs I)).zip ((rows R rs I L).map (vOf x d))
def chalIxV (Q : SP) : Vec := form o.E Q.out Q.share.sec (.gate I (lag ptP R.S Q.i 0) (R.S.idxOf Q.i) R.S.length (opens R x d rs I L))
def encRespOf (Q : SP) (y : Sig.NP Int × Nat) : Bytes :=
  evalH o.H (encRespProg (keyOf Q.out (phNo I) y.2) (zShare Q.out Q.share.sec ((nonces I).getD (y.2 / 2) 0) y.1))
def ans3 (Q : SP) : RAns K :=
  .msg { sum := chalIxV o R x d rs I L Q, encResps := (locked R.f (R.S.idxOf Q.i) R.S.length I L).map (encRespOf o I Q) } [] []
end
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq} {un used : List Nat}
  {t : Nat} {P : Place → SP} {I : List Nat} {M : Bytes}

theorem Ready.grp (h : Ready o U hd k x d a rs wh un used t P) : Grp (U.par hd).S (U.par hd).f := grp_S h.ok.1.1
theorem Ready.team (h : Ready o U hd k x d a rs wh un used t P) : Team U (U.par hd).S (U.par hd).f P := by
  refine ⟨fun i hi => ?_, fun i hi j hj ne => ?_⟩
  · obtain ⟨e, e', -⟩ := h.partySlot i hi
    have k : ¬ hd.kind = .reshare := by rw [h.ok.2.1]; decide
    refine ⟨e', ?_, ?_⟩
    · show (if (P i).hd.kind = .reshare then (U.par (P i).hd).N else (U.par (P i).hd).S) = _
      rw [e, if_neg k]
    · show (if (P i).hd.kind = .reshare then (U.par (P i).hd).f' else (U.par (P i).hd).f) = _
      rw [e, if_neg k]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, e⟩ := h.partySlot i hi
    exact (e j hj ne).1
theorem Ready.low (h : Ready o U hd k x d a rs wh un used t P) : FitS (U.par hd).f (U.par hd).S (fun i => lowOf (P i).out) (lowOf a) :=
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
theorem phNo_lt (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) : phNo I < (U.par hd).nph rs.cs := by
  obtain ⟨-, s2, s3, s4, -, -, -⟩ := q.shape
  have m : I.getLastD 0 ∈ I := by
    cases I with
    | nil => simp at s2
    | cons b l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons ..
  have c := (h.codes _ (q.un _ m)).2
  rwa [if_neg (by omega)] at c
theorem kits_facts (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) :
    ((U.par hd).kits rs.cs I).length = (nonces I).length ∧ (nonces I).length ≤ 3 ∧
    ∀ c ∈ (U.par hd).kits rs.cs I, c < 80 ∧ ((U.par hd).cand rs.cs c).isSome = true := by
  obtain ⟨-, s2, s3, s4, -, -, -⟩ := q.shape
  have n3 : (nonces I).length ≤ 3 := by unfold nonces; rw [List.length_map, List.length_dropLast]; omega
  have c := phNo_lt h q
  have c' : phNo I < ((U.par hd).valid rs.cs).length / 3 := Nat.lt_of_lt_of_le c (Nat.min_le_right ..)
  refine ⟨?_, n3, fun c hc => ?_⟩
  · unfold Par.kits; rw [List.length_take, List.length_drop]; omega
  · have := List.mem_filter.1 (List.mem_of_mem_drop (List.mem_of_mem_take hc))
    exact ⟨List.mem_range.1 this.1, this.2⟩
/-- The rows name nonces below 32 and sides of valid kits. -/
theorem rows_facts (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {L : List (Sig.NP Int)} (hL : L.length = 2 * (nonces I).length) :
    (rows (U.par hd) rs I L).length = L.length ∧ L.length % 2 = 0 ∧ L.length ≤ 6 ∧
    (rows (U.par hd) rs I L).map (·.2.1) = sides ((U.par hd).kits rs.cs I) ∧
    (∀ g, g < L.length → ((rows (U.par hd) rs I L).getD g (0, 0, 0)).1 = (nonces I).getD (g / 2) 0 ∧ ((rows (U.par hd) rs I L).getD g (0, 0, 0)).2.2 = L.getD g 0) ∧
    ∀ z ∈ rows (U.par hd) rs I L, z.1 < 32 ∧ z.2.1 < 160 ∧ ((U.par hd).cand rs.cs (z.2.1 / 2)).isSome = true := by
  obtain ⟨t1, t2, t3⟩ := kits_facts h q
  have len : (rows (U.par hd) rs I L).length = L.length := by unfold rows withKits; rw [List.length_map, List.length_zipIdx]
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
    have hm : ((U.par hd).kits rs.cs I).getD (g / 2) 0 ∈ (U.par hd).kits rs.cs I := by
      have : g / 2 < ((U.par hd).kits rs.cs I).length := by omega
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
/-- Ready reads the phases only through their items and number. -/
theorem Ready.next (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {P' : Place → SP} {un' : List Nat}
    (hP : ∀ i ∈ (U.par hd).S, ∃ φ : RPhase, φ.I = I ∧ P' i = { stAt o (U.par hd) k rs I M (P i) φ with unused := un' })
    (hu : un' = un.filter (· ∉ I) ∨ ∃ g, un' = returns (used ++ I) (un.filter (· ∉ I)) I g) :
    Ready o U hd k x d a rs wh un' (used ++ I) (t + 1) P' := by
  have sh : ∀ i ∈ (U.par hd).S, (P' i).share = (P i).share ∧ (P' i).out = (P i).out ∧ (P' i).pk = (P i).pk := fun i hi => by
    obtain ⟨φ, -, e⟩ := hP i hi; rw [e]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨h.ok, ⟨h.key.1, h.key.2.1, h.key.2.2.1, fun n => fit_on (h.key.2.2.2.1 n) fun i hi => congrArg (·.sec.p n) (sh i hi).1,
    fun n => fit_on (h.key.2.2.2.2 n) fun i hi => congrArg (·.sec.q n) (sh i hi).1⟩, h.draw,
    ⟨fun n hn => fit_on (h.fit.1 n hn) fun i hi => by rw [(sh i hi).2.1], fun n => fit_on (h.fit.2 n) fun i hi => by rw [(sh i hi).2.1]⟩,
    fun p e hp he => ?_, h.commit, fun c hc n hn => ?_, fun c hc => ?_, fun i hi => ?_⟩
  · rw [← h.pads p e hp he]; exact lsum_congr fun i hi => by rw [(sh i hi).2.1]
  · obtain ⟨X, δ, r1, r2⟩ := h.round c hc n hn
    refine ⟨X, δ, r1, r2.trans (congrArg (· + _) (lsum_congr fun i hi => ?_))⟩
    have hs : i ∈ (U.par hd).S := by
      unfold Par.D at hi; split at hi
      · exact hi
      · exact List.mem_of_mem_take hi
    obtain ⟨φ, -, e⟩ := hP i hs
    rw [e]; rfl
  · have base : ∀ c ∈ un.filter (· ∉ I), c ∉ used ++ I ∧ if c < 1024 then True else c - 1024 < (U.par hd).nph rs.cs := fun c hc => by
      obtain ⟨c1, c2⟩ := List.mem_filter.1 hc
      refine ⟨fun m => ?_, (h.codes c c1).2⟩
      rcases List.mem_append.1 m with m | m
      · exact (h.codes c c1).1 m
      · exact of_decide_eq_true c2 m
    rcases hu with rfl | ⟨g, rfl⟩
    · exact base c hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact base c hc
      · obtain ⟨c1, c2⟩ := List.mem_filter.1 hc
        have c3 : c < 1024 := of_decide_eq_true (List.mem_filter.1 c1).2
        exact ⟨(of_decide_eq_true c2).1, by rw [if_pos c3]; trivial⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -, e12, e13, e14, e15⟩ := h.partySlot i hi
    obtain ⟨φ, hφ, e⟩ := hP i hi
    have pk : ∀ j ∈ (U.par hd).S, j ≠ i → (P' i).pk j = (P' j).pk i ∧ Octs 64 ((P' i).pk j) := fun j hj ne => by
      rw [(sh i hi).2.2, (sh j hj).2.2]; exact e15 j hj ne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, e8, ?_, ?_, ?_, ?_, ?_, ?_, pk⟩ <;> rw [e]
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e9
    · exact e10
    · show ((P i).phases ++ [φ]).flatMap (·.I) = _
      rw [List.flatMap_append, e12, List.flatMap_singleton, hφ]
    · show ((P i).phases ++ [φ]).length = _
      rw [List.length_append, e13]; rfl
    · show ((P i).psk ++ [_]).length = _
      rw [List.length_append, e14]; rfl
end
end Threshold.Moulin.Hon
