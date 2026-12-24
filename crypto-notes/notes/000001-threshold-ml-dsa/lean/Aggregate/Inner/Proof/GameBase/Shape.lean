import Aggregate.Inner.Proof.GameBase.Rounds
import Aggregate.Inner.Statement.GameBase
open Aggregate.Iop.Inner


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fields (K E4)

variable {Row S A : Type}

def IRuns (rs : List ℕ) : Iop Row S → ℕ → ℕ → ℕ → Prop
  | .done none, _, _, _ => True
  | .done (some _), _, _, m => m = 0
  | .send M k, n, r, m => Nonempty M ∧ ∀ x, IRuns rs (k x) n r m
  | .commit i M k, n, r, m => i = n ∧ Nonempty M ∧ rs[i]? = some r ∧ ∀ x, IRuns rs (k x) (n + 1) r m
  | .chal C μ k, n, r, m => Takes C μ ∧ ∃ l, m = l + 1 ∧ ∀ c, IRuns rs (k c) n (r + 1) l
  | .read i _ _ k, n, r, m => i < n ∧ ∀ rows, IRuns rs (k rows) n r m

variable {rs : List ℕ}

theorem IRuns.ordered : ∀ {q : Iop Row S} {n r m : ℕ}, IRuns rs q n r m → q.Ordered n
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun x => (h.2 x).ordered
  | .commit _ _ _, _, _, _, h => ⟨h.1, fun x => (h.2.2.2 x).ordered⟩
  | .chal _ _ _, _, _, _, ⟨_, _, _, h⟩ => fun c => (h c).ordered
  | .read _ _ _ _, _, _, _, h => ⟨h.1, fun x => (h.2 x).ordered⟩

theorem IRuns.timed {T : Sorts} {ts : List (Shape T)} :
    ∀ {q : Iop Row S} {n r m : ℕ}, IRuns (ts.map Shape.round) q n r m → Timed ts q r
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun x => (h.2 x).timed
  | .commit _ _ _, _, _, _, h => ⟨by simpa using h.2.2.1, fun x => (h.2.2.2 x).timed⟩
  | .chal _ _ _, _, _, _, ⟨_, _, _, h⟩ => fun c => (h c).timed
  | .read _ _ _ _, _, _, _, h => fun x => (h.2 x).timed

theorem IRuns.rounds : ∀ {q : Iop Row S} {n r m : ℕ}, IRuns rs q n r m →
    ∀ ws, Rounds (q.tree ws) m
  | .done none, _, _, _, _, _ => trivial
  | .done (some _), _, _, _, h, _ => h
  | .send _ _, _, _, _, h, ws => fun x => (h.2 x).rounds ws
  | .commit _ _ _, _, _, _, h, _ => fun x => (h.2.2.2 x.2).rounds _
  | .chal _ _ _, _, _, _, ⟨_, _, e, h⟩, ws => by
      subst e; exact ⟨Nat.succ_pos _, fun c => (h c).rounds ws⟩
  | .read _ _ _ _, _, _, _, h, ws => (h.2 _).rounds ws

theorem IRuns.fair (U : Type) : ∀ {q : Iop Row S} {n r m : ℕ}, IRuns rs q n r m →
    ∃ p : FlatQ U Stream Row S, p.Fair ∧ p.iop = q
  | .done o, _, _, _, _ => ⟨.done o, trivial, rfl⟩
  | .send M _, _, _, _, ⟨⟨x⟩, h⟩ => by
      choose p h1 h2 using fun x => (h x).fair U
      exact ⟨.send M (fun _ => x) p, h1, by simp only [FlatQ.iop, h2]⟩
  | .commit i M _, _, _, _, ⟨_, ⟨x⟩, _, h⟩ => by
      choose p h1 h2 using fun x => (h x).fair U
      exact ⟨.commit i M (fun _ => x) p, h1, by simp only [FlatQ.iop, h2]⟩
  | .chal C μ _, _, _, _, ⟨⟨take, ht⟩, _, _, h⟩ => by
      choose p h1 h2 using fun x => (h x).fair U
      exact ⟨.chal C μ take p, ⟨ht, h1⟩, by simp only [FlatQ.iop, h2]⟩
  | .read i t xs _, _, _, _, ⟨_, h⟩ => by
      choose p h1 h2 using fun x => (h x).fair U
      exact ⟨.read i t xs p, h1, by simp only [FlatQ.iop, h2]⟩

theorem IRuns.cast {q : Iop Row S} {n r m r' m' : ℕ} (h : IRuns rs q n r m) (er : r = r')
    (em : m = m') : IRuns rs q n r' m' := er ▸ em ▸ h

theorem iruns_after {k : A → Iop Row S} {n m : ℕ} : ∀ {p : Prot A} {a r : ℕ}, Runs p a →
    (∀ s, IRuns rs (k s) n (r + a) m) → IRuns rs (.after p k) n r (m + a)
  | .done none, _, _, _, _ => trivial
  | .done (some s), _, _, h, hk => by obtain rfl : _ = 0 := h; exact hk s
  | .send _ _, _, _, h, hk => ⟨h.1, fun x => iruns_after (h.2 x) hk⟩
  | .chal _ _ _, _, _, ⟨h1, l, e, h2⟩, hk => ⟨h1, m + l, by omega, fun c =>
      iruns_after (h2 c) fun s => (hk s).cast (by omega) rfl⟩

theorem iruns_next {k : A → Iop Row S} {n r all : ℕ} {p : Prot A} {a : ℕ} (hp : Runs p a)
    (r' m : ℕ) (er : r' = r + a) (em : all = m + a) (hk : ∀ s, IRuns rs (k s) n r' m) :
    IRuns rs (.after p k) n r all := em ▸ iruns_after hp (er ▸ hk)

theorem iruns_commit {k : Unit → Iop Row S} {n r m : ℕ} (h : rs[n]? = some r)
    (hk : ∀ x, IRuns rs (k x) (n + 1) r m) : IRuns rs (.commit n Unit k) n r m :=
  ⟨rfl, inferInstance, h, hk⟩

theorem iruns_check {k : A → Iop Row S} {n r m : ℕ} {b : Prop} {_ : Decidable b} {p : Prot A}
    (h : IRuns rs (.after p k) n r m) : IRuns rs (.after (check b p) k) n r m := by
  unfold check; split
  · exact h
  · trivial

theorem bitsE : Bits E4 256 := Fields.card_E4
theorem bitsK : Bits K 64 := Circuit.card_K64

theorem iruns_rounds {k : A → Iop Row S} {n m : ℕ} (low : ℕ) {f : E4 → (ℕ → E4) → E4 → Prot A} :
    ∀ (a r : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
    (∀ h pt x, IRuns rs (.after (f h pt x) k) n (r + a) m) →
    IRuns rs (.after (Open.rounds low a h pt x f) k) n r (m + a)
  | 0, _, _, _, _, hk => hk _ _ _
  | a + 1, r, _, _, _, hk => ⟨inferInstance, fun _ => ⟨takes (bitsE.prod bitsE) (by norm_num),
      m + a, rfl, fun _ => iruns_rounds low a (r + 1) _ _ _ fun h pt x =>
        (hk h pt x).cast (by omega) rfl⟩⟩

def joins (R : Open.Code) (G : Option Open.Code) : Option Open.Code := G.filter fun g => g.n = R.n

def leftFrom : List Open.Level → Open.Code → Option Open.Code → ℕ
  | [], R, G => R.n + (if (joins R G).isSome then 1 else 0) + 1
  | lv :: rest, R, G => leftFrom rest (lv.code (R.n + if (joins R G).isSome then 1 else 0))
      (if (joins R G).isSome then none else G) + lv.fold + 2

def fitsFrom (rs : List ℕ) : ℕ → ℕ → List Open.Level → Open.Code → Option Open.Code → Bool
  | _, _, [], R, G => R.queries + ((joins R G).map Open.Code.queries).getD 0 ≤ 300
  | i, r, lv :: rest, R, G => R.queries + ((joins R G).map Open.Code.queries).getD 0 ≤ 300 &&
      rs[i]? == some r && fitsFrom rs (i + 1) (r + 2 + lv.fold) rest
        (lv.code (R.n + if (joins R G).isSome then 1 else 0)) (if (joins R G).isSome then none else G)

variable [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

theorem joining_some (R : RunQ Row) (G : Option (RunQ Row)) :
    (joining R.bare (G.map RunQ.bare)).isSome = (joins R.code (G.map RunQ.code)).isSome := by
  cases G with
  | none => rfl
  | some g => by_cases h : g.code.n = R.code.n <;>
      simp [joining, joins, RunQ.bare, RunQ.on, Option.filter, h]

theorem count_eq (R : RunQ Row) (G : Option (RunQ Row)) : count R.bare (G.map RunQ.bare) =
    R.code.queries + ((joins R.code (G.map RunQ.code)).map Open.Code.queries).getD 0 := by
  cases G with
  | none => rfl
  | some g => by_cases h : g.code.n = R.code.n <;>
      simp [count, joining, joins, RunQ.bare, RunQ.on, Option.filter, h]

theorem total_eq (R : RunQ Row) (G : Option (RunQ Row)) : total R.bare (G.map RunQ.bare) =
    R.code.n + if (joins R.code (G.map RunQ.code)).isSome then 1 else 0 := by
  rw [total, joining_some]; rfl

theorem iruns_queried {g n r m : ℕ} {R : RunQ Row} {G : Option (RunQ Row)} {zj : E4}
    {k : E4 × ((ℕ → E4) → E4) → E4 → Iop Row S} (hR : R.a < n ∧ R.b < n)
    (hG : ∀ g ∈ G, g.a < n ∧ g.b < n) (hc : count R.bare (G.map RunQ.bare) ≤ 300)
    (hk : ∀ s gq, IRuns rs (k s gq) n (r + 1) m) : IRuns rs (queried g R G zj k) n r (m + 1) := by
  refine iruns_after (runs_queries bitsE g hc fun _ _ => runs_ret _) fun d =>
    ⟨hR.1, fun _ => ⟨hR.2, fun _ => ?_⟩⟩
  split
  · exact hk _ _
  · rename_i g' hg'
    have := hG g' (Option.filter_eq_some_iff.1 hg').1
    exact ⟨this.1, fun _ => ⟨this.2, fun _ => hk _ _⟩⟩

theorem iruns_boundaries (pow : ℕ → ℕ) (out : S) : ∀ (lvs : List Open.Level) (l r : ℕ)
    (R : RunQ Row) (G : Option (RunQ Row)) (zj : E4), R.a < 4 + l ∧ R.b < 4 + l →
    (∀ g ∈ G, g.a < 4 + l ∧ g.b < 4 + l) →
    fitsFrom rs (4 + l) r lvs R.code (G.map RunQ.code) = true →
    IRuns rs (boundariesQ wd e4 pow out l lvs R G zj) (4 + l) r
      (leftFrom lvs R.code (G.map RunQ.code))
  | [], l, r, R, G, zj, hR, hG, hf => by
      rw [boundariesQ, leftFrom, ← total_eq]
      refine ⟨inferInstance, fun fin => iruns_queried hR hG ?_ fun s _ => ?_⟩
      · rw [count_eq]; simpa [fitsFrom] using hf
      · refine IRuns.cast (iruns_rounds (m := 0) _ _ _ _ _ _ fun _ _ _ => iruns_check ?_) rfl
          (Nat.zero_add _)
        exact rfl
  | lv :: rest, l, r, R, G, zj, hR, hG, hf => by
      simp only [fitsFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      have hm : (if (joining R.bare (G.map RunQ.bare)).isSome then none else G).map RunQ.code =
          if (joins R.code (G.map RunQ.code)).isSome then none else G.map RunQ.code := by
        rw [joining_some]; split <;> rfl
      rw [boundariesQ, leftFrom, ← hm, ← total_eq]
      rw [← hm, ← total_eq] at hf
      refine iruns_commit hf.1.2 fun _ => iruns_next
        (runs_one bitsE fun _ => runs_send fun _ => runs_ret _) (r + 1) _ rfl rfl fun z => ?_
      refine iruns_queried ⟨by omega, by omega⟩
        (fun g hg => ⟨by have := hG g hg; omega, by have := hG g hg; omega⟩)
        (by rw [count_eq]; rw [hm, total_eq] at hf; exact hf.1.1) fun s gq => ?_
      refine iruns_rounds _ _ _ _ _ _ fun _ _ _ => iruns_check ?_
      refine iruns_boundaries pow out rest (l + 1) _ _ _ _
        ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩ (fun g hg => ?_) hf.2
      have : g ∈ G := by
        split at hg
        · cases hg
        · exact hg
      have := hG g this
      omega

theorem iruns_opening (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4)
    (cs : Fin 9 → Claim E4) (out : S) (r : ℕ)
    (hf : fitsFrom rs 4 (r + (1 + P.g₀.kappa) + (6 + P.g₁.kappa + P.g₁.logMsg) + (1 + P.g₁.kappa))
      P.levels P.c₀ (some P.c₁) = true) :
    IRuns rs (openingQ wd e4 P ids₂ ids₃ c cs out) 4 r (leftFrom P.levels P.c₀ (some P.c₁) +
      (1 + P.g₀.kappa) + (6 + P.g₁.kappa + P.g₁.logMsg) + (1 + P.g₁.kappa)) := by
  have t2 := takes (bitsE.prod bitsE) (by norm_num)
  refine ⟨inferInstance, fun _ => iruns_check ⟨t2, leftFrom P.levels P.c₀ (some P.c₁) +
    P.g₁.kappa + 1 + (6 + P.g₁.kappa + P.g₁.logMsg) + P.g₀.kappa, by omega, fun _ =>
    iruns_rounds _ _ _ _ _ _ fun _ _ _ => iruns_rounds _ _ _ _ _ _ fun _ _ _ =>
    ⟨inferInstance, fun _ => iruns_check ⟨t2, _, rfl, fun _ =>
      iruns_rounds _ _ _ _ _ _ fun _ _ _ =>
      iruns_boundaries wd e4 _ out _ 0 _ _ _ _ ⟨by simp, by simp⟩ ?_ ?_⟩⟩⟩⟩
  · intro g hg
    cases hg
    exact ⟨by simp, by simp⟩
  · have e : r + 1 + P.g₀.kappa + (6 + P.g₁.kappa + P.g₁.logMsg) + 1 + P.g₁.kappa =
        r + (1 + P.g₀.kappa) + (6 + P.g₁.kappa + P.g₁.logMsg) + (1 + P.g₁.kappa) := by omega
    rw [e]
    exact hf

theorem denseRounds_eq (nr : ℕ) : ∀ (as : List ℕ) (np : ℕ),
    denseRounds nr as np = layerRounds nr as np
  | [], _ => rfl
  | a :: as, np => by rw [denseRounds, layerRounds, denseRounds_eq nr as]

def outline (P : Inner.Pins) (fb : ℕ) : List (ℕ × ℕ × List ℕ) :=
  let one (r : ℕ) (c : Inner.Code) : ℕ × ℕ × List ℕ :=
    let capb := min (Nat.log 2 c.queries + 1) (c.logMsg + c.rate)
    (r, capb, List.replicate (c.logMsg + c.rate - capb) 1)
  [(0, P.capLog, List.replicate ((22 - P.capLog) % 2) 1 ++ List.replicate ((22 - P.capLog) / 2) 2),
    one 0 P.c₀, one (P.n + 4) P.c₁, one (2 * P.n + 12) P.c₁] ++
  (P.levels.zip (P.bounds.filterMap Boundary.next)).zipIdx.map fun x =>
    one (fb + ((P.levels.take x.2).map fun lv => 2 + lv.fold).sum) x.1.2

theorem outline_eq {T : Sorts} (b : Labels T) (Z : Statement) :
    (trees b Z).map (fun t => (t.round, t.capLog, t.steps)) = outline Z.pins (firstBoundary Z) := by
  simp only [trees, outline, List.map_append, List.map_map]
  rfl

def entriesOf (o : List (ℕ × ℕ × List ℕ)) (r : ℕ) : ℕ :=
  ((o.filter fun t => t.1 = r).map fun t => 2 ^ t.2.1).sum

theorem entries_eq {T : Sorts} (ts : List (Shape T)) (r : ℕ) :
    entries ts r = entriesOf (ts.map fun t => (t.round, t.capLog, t.steps)) r := by
  simp only [entries, entriesOf, List.filter_map, List.map_map]
  rfl

theorem entriesOf_off (o : List (ℕ × ℕ × List ℕ)) {r : ℕ} (h : r ∉ o.map Prod.fst) :
    entriesOf o r = 0 := by
  rw [entriesOf, List.filter_eq_nil_iff.2 fun t ht e =>
    h (List.mem_map.2 ⟨t, ht, by simpa using e⟩)]
  rfl

def Counts (P : Inner.Pins) (fb : ℕ) : Prop :=
  let o := outline P fb
  let O := P.toOpen ∅ ∅
  let all := fb + ((P.levels.take P.levels.length).map fun lv => 2 + lv.fold).sum + 1 +
    (P.bounds.getLast?.map Boundary.tot).getD 0
  (P.n, all, entriesOf o 0, (o.map fun t => places t.2.1 t.2.2).sum) ∈
    [(8, 766, 144, 8475408), (10, 834, 160, 13456160), (12, 911, 160, 41243424)] ∧
  (∀ r ∈ o.map Prod.fst, r ≠ 0 → entriesOf o r ≤ 128) ∧
  fitsFrom (o.map Prod.fst) 4 fb O.levels O.c₀ (some O.c₁) = true ∧
  all = fb + leftFrom O.levels O.c₀ (some O.c₁) ∧ (o.map Prod.fst)[2]? = some (P.n + 4) ∧
  (o.map Prod.fst)[3]? = some (2 * P.n + 12) ∧ P.n ≤ 12 ∧ P.t ≤ 50 ∧ P.t < 2 ^ (P.capLog + 1) ∧
  P.g₁.logMsg + 6 + (P.g₁.kappa - 1) ≤ 29

instance (P : Inner.Pins) (fb : ℕ) : Decidable (Counts P fb) := by unfold Counts; infer_instance

theorem counts_pins : Counts pins8 745 ∧ Counts pins10 811 ∧ Counts pins12 886 := by
  decide +kernel

theorem counts {Z : Statement} (h : Pinned Z) : Counts Z.pins (firstBoundary Z) := by
  obtain ⟨⟨hp, -, -, hn, -⟩, hs⟩ := h
  have key : ∀ (P : Inner.Pins) (fb : ℕ), Z.pins = P → firstBoundary Z = fb → Counts P fb →
      Counts Z.pins (firstBoundary Z) := fun _ _ e1 e2 h => by rw [e2, e1]; exact h
  simp only [shapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp hs
  rcases hp with hp | hp | hp <;> rw [hp] at hn <;>
    rcases hs with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ <;>
    first
    | (rw [h0] at hn; exact absurd hn (by decide))
    | (first
        | refine key _ _ hp ?_ counts_pins.1
        | refine key _ _ hp ?_ counts_pins.2.1
        | refine key _ _ hp ?_ counts_pins.2.2
       unfold firstBoundary machineRounds Rm.lv1 Rm.cut Rm.hb Rm.l3
       rw [hp, h0, h1, h2, h3, h4, h5]
       decide +kernel)

theorem iruns_inner {Z : Statement} (h : Pinned Z) :
    IRuns ((outline Z.pins (firstBoundary Z)).map Prod.fst) (innerQ wd e4 Z) 2 0 (innerRounds Z) := by
  obtain ⟨-, -, c3, c4, c5, c6, c7, c8, c9, c10⟩ := counts h
  obtain ⟨⟨-, hM, -, hn, -, -, -, -, -, -, -, hck, -⟩, -⟩ := h
  have hs : ∀ o, Runs (sampled Z.pins.g₁ o) 1 := fun _ =>
    runs_many bitsE c10 fun _ => runs_send fun _ => runs_ret _
  have hq : Bits (Query Z.pins.t Z.pins.capLog → Fin (2 ^ 64)) (64 * Z.pins.t) := by
    have := (bits_fin 64).pi (ι := Query Z.pins.t Z.pins.capLog)
    rwa [card_query c9] at this
  have hm : ∀ t, Runs (Z.parts.machine t) (machineRounds Z.M) := fun t =>
    (runs_machine bitsE Z.M hM.sizes.2.2.2.1 hM.sizes.2.2.2.2.1 hck
      (runs_xlink bitsE Z.pins.n Z.pins.g₁) t).cast
      (by simp only [machineRounds, botRounds, denseRounds_eq, hn])
  have hall : innerRounds Z = firstBoundary Z + leftFrom (Z.pins.toOpen ∅ ∅).levels
    (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) := c4
  generalize (outline Z.pins (firstBoundary Z)).map Prod.fst = rs at c3 c5 c6
  have ho := fun c cs (out : List (Leaving E4)) => iruns_opening (rs := rs) wd e4
    (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c cs out
    (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56)) c3
  have hfb : firstBoundary Z = 2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56) +
    (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) + (1 + Z.pins.g₁.kappa) := rfl
  replace ho : ∀ c cs (out : List (Leaving E4)), IRuns rs (openingQ wd e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ c cs out) 4
      (2 * Z.pins.n + 12 + 1 + machineRounds Z.M + 1 + (Z.pins.n + 56))
      (leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀ (some (Z.pins.toOpen ∅ ∅).c₁) +
        (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
        (1 + Z.pins.g₁.kappa)) := ho
  rw [hall, hfb]
  generalize leftFrom (Z.pins.toOpen ∅ ∅).levels (Z.pins.toOpen ∅ ∅).c₀
    (some (Z.pins.toOpen ∅ ∅).c₁) = x at ho
  generalize machineRounds Z.M = y at ho hm
  generalize hz : x + (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) +
    (1 + Z.pins.g₁.kappa) = z at ho
  have hA : Runs Z.parts.frontA (Z.pins.n + 3) := runs_frontA bitsK Z.front c7
  have hB : ∀ l₀ l₁ p v, Runs (Z.parts.boolean l₀ l₁ p v) (Z.pins.n + 56) := fun _ _ _ _ =>
    runs_boolean bitsE Z.bool8 c7 _ _ _ _ _
  have hL : Runs Z.parts.link1 1 := runs_link1 bitsE _ _
  unfold innerQ
  refine iruns_next (runs_many bitsE (by omega) fun _ => runs_send fun _ => hA.map _)
    (Z.pins.n + 4) (z + (Z.pins.n + 58 + y) + (Z.pins.n + 8)) (by omega) (by omega) fun a => ?_
  refine iruns_commit c5 fun _ => iruns_next (hs 0) (Z.pins.n + 5)
    (z + (Z.pins.n + 58 + y) + (Z.pins.n + 7)) rfl rfl fun s₂ => ?_
  refine iruns_next (runs_ground (hq.prod (bitsK.fin 9)) (by omega) fun _ => runs_ret _)
    (Z.pins.n + 6) (z + (Z.pins.n + 58 + y) + (Z.pins.n + 6)) rfl rfl fun d =>
    ⟨by norm_num, fun rows => ?_⟩
  refine iruns_next ((runs_roundsTree bitsK _ _ _ _ _).then fun _ => runs_send fun _ => runs_ret _)
    (2 * Z.pins.n + 12) (z + (Z.pins.n + 58 + y)) (by omega) (by omega) fun items => ?_
  refine iruns_commit c6 fun _ => iruns_next (hs 1) (2 * Z.pins.n + 13)
    (z + (Z.pins.n + 57 + y)) rfl (by omega) fun s₃ => ?_
  exact iruns_next ((hm items).then fun m => hL.then fun l₁ => (hB _ _ _ _).map _) _ z
    (by omega) (by omega) fun o => ho _ _ _

theorem inner_shape : InnerShapeStmt := by
  refine ⟨fun T Row _ wd e4 b Z h => ?_, by decide +kernel⟩
  have hr := iruns_inner wd e4 h
  obtain ⟨c1, c2, -⟩ := counts h
  have e := outline_eq b Z
  have e' : (outline Z.pins (firstBoundary Z)).map Prod.fst = (trees b Z).map Shape.round := by
    rw [← e, List.map_map]; rfl
  refine ⟨hr.ordered, (e' ▸ hr).timed, hr.rounds, fun U => hr.fair U, ?_, fun r hr0 => ?_⟩
  · rw [entries_eq, e]
    have : ((trees b Z).map fun t => places t.capLog t.steps) =
        (outline Z.pins (firstBoundary Z)).map fun t => places t.2.1 t.2.2 := by
      rw [← e, List.map_map]; rfl
    rw [this]
    exact c1
  · rw [entries_eq, e]
    by_cases hm : r ∈ (outline Z.pins (firstBoundary Z)).map Prod.fst
    · exact c2 r hm hr0
    · rw [entriesOf_off _ hm]; omega

end Aggregate.Iop.InnerGame
