import Sylvanite.Spec.Uc.QMix
import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Uc.Absorb
import Sylvanite.Proof.Math.Quantum.Pointwise
import Sylvanite.Proof.Math.Final.Early
/-! The calls of the wrapper for mixed keys. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Inside
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α β : Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} {free : Q → Prop} {S : Scheme Q R Leak} (I : Inside S)
  (made : List (Scheme.Given Leak)) (lim : ℕ∞)

/-- A weight on all calls: a for each hash query and w for the others. -/
noncomputable abbrev wt (a : ℕ) (w : Call free → ℕ) : ((qrom R M).E ⊕ Q) ⊕ Call free → ℕ :=
  Sum.elim (fun x => a * Sum.elim (qrom R M).cost (fun _ => 1) x) w

theorem alone_cost {c : (qrom R M).Prog β} {n} (h : c.Cost (Sum.elim (qrom R M).cost fun _ => 1) n)
    (a w) : (alone c : Env (qrom R M) free Leak β).Cost (wt a w) (a * n) :=
  Cost.subst (g := fun q => ask (Q := _ ⊕ Call free) (R := SumR _ (Call.Ans R Leak)) (.inl q))
    (fun q => Cost.ask (w := wt a w) (.inl q)) (h.smul a)

theorem run_cost {c : Comp Q R β} {n} (h : c.QBound n) (a w s) :
    (I.run (M := M) (free := free) made c s).Cost (wt a w) (a * n) := by
  have : (c.sim (I.look made s.patch) s.table).QBound n := Cost.sim (fun q T => by
    unfold look; split
    · exact .pure _ _
    · split_ifs; exacts [Cost.coin _ _, (Cost.ask _).map _]) h _
  exact (alone_cost (cost_hon (M := qrom R M) this) a w).map _

theorem out_cost (a w) (q : Call free) :
    (out (M := M) (R := R) (Leak := Leak) q).Cost (wt a w) (w q) := Cost.ask ..

variable {cL cS cF : ℕ}

/-- The hash queries made inside for a call. -/
def inner (cL cS cF : ℕ) : Call free → ℕ
  | .cli (.load _) => cL
  | .cli (.start ..) => cS
  | .cli (.finish ..) => cF
  | _ => 0

structure Costs (cL cS cF : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).QBound cL
  stored : ∀ sh r, (S.stored sh r).QBound cL
  start : ∀ k t xs, (I.start k t xs).QBound cS
  finish : ∀ st r, (I.finish st r).QBound cF

/-- The load names one of the references. -/
def Pinned (rs : List Bytes) : Load → Prop
  | .full _ r => ∃ x ∈ rs, r = some x
  | .short _ r => r ∈ rs

variable {I} {w v : Call free → ℕ}

/-- v bounds w on the calls that are passed on. -/
structure Over (rs : List Bytes) (w v : Call free → ℕ) : Prop where
  load : ∀ l l', Pinned rs l' → w (.cli (.load l')) ≤ v (.cli (.load l))
  start : ∀ k k' t xs, w (.cli (.start k' t xs)) ≤ v (.cli (.start k t xs))
  finish : ∀ j j' r, w (.cli (.finish j' r)) ≤ v (.cli (.finish j r))
  other : ∀ q, (∀ c, q ≠ .cli c) → (∀ c, q ≠ .key c) → w q ≤ v q

theorem answer_cost (h : I.Costs cL cS cF) (hv : Over (refs made) w v) (a) (q : Call free) (s) :
    (I.answer (M := M) made lim q s).Cost (wt a w) (a * inner cL cS cF q + v q) := by
  have o : ∀ q' : Call free, ∀ n, w q' ≤ n →
      (out (M := M) (R := R) (Leak := Leak) q').Cost (wt a w) n := fun q' n e => (out_cost a w q').mono e
  have live : ∀ i (q : Call free) d, (∀ c, q ≠ .cli c) → (∀ c, q ≠ .key c) →
      (I.onLive (M := M) s i q d).Cost (wt a w) (a * inner cL cS cF q + v q) := fun i q d h1 h2 => by
    unfold onLive; split_ifs
    exacts [(o _ _ ((hv.other q h1 h2).trans (Nat.le_add_left ..))).map _, .pure _ _]
  rcases q with _ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (o _ _ ((hv.other _ (by simp) (by simp)).trans (Nat.le_add_left ..))).map _
  · exact .pure _ _
  iterate 5 exact live _ _ _ (by simp) (by simp)
  · refine (I.run_cost made (h.validate pk r) a w s).bind fun x => ?_
    simp only [sort]; split
    · exact .pure _ _
    · split_ifs with h1
      exacts [(o _ _ (hv.load _ (.full pk _) ⟨_, h1, rfl⟩)).map _, .pure _ _, .pure _ _]
  · simp only [answer]; split_ifs with h1
    · exact (o _ _ ((hv.load _ (.short sh r) h1).trans (Nat.le_add_left ..))).map _
    · exact (I.run_cost made (h.stored sh r) a w s).bind fun x => .pure _ _
    · exact .pure _ _
  · simp only [answer]; split
    · exact .pure _ _
    · exact (o _ _ ((hv.start ..).trans (Nat.le_add_left ..))).map _
    · exact ((I.run_cost made (h.start ..) a w s).mono (Nat.le_add_right ..)).map _
  · simp only [answer]; split
    · exact .pure _ _
    · split_ifs
      · exact .pure _ _
      refine Cost.map ?_ _
      split
      · exact (o _ _ ((hv.finish ..).trans (Nat.le_add_left ..))).map _
      · exact ((I.run_cost made (h.finish ..) a w s).mono (Nat.le_add_right ..)).map _

theorem sim_cost (h : I.Costs cL cS cF) (hv : Over (refs made) w v) (a)
    {Z : Env (qrom R M) free Leak α} {n}
    (hZ : Z.Cost (wt a fun q => a * inner cL cS cF q + v q) n) (s) :
    (Z.sim (I.step made lim) s).Cost (wt a w) n := by
  refine Cost.sim ?_ hZ s
  rintro (((J | q) | q) | q) s
  · exact (alone_cost (Cost.ask _) a w).map _
  · exact (Cost.coin _ 0).bind' (fun _ => (alone_cost (Cost.ask _) a w).map _) (le_of_eq (zero_add _))
  · exact I.run_cost made (Cost.ask q) a w s
  · exact answer_cost made lim h hv a q s

theorem keys_cost (a) (w : Call free → ℕ) (u : ℕ) :
    (keys (M := M) (R := R) (Leak := Leak) u).Cost (wt a w) (u * w (.key none)) := by
  induction u with
  | zero => exact .pure _ _
  | succ n ih => exact ih.bind' (fun _ => (out_cost a w _).map _) (by simp [add_mul])

variable {u qH qU qE qV qL qS qF : ℕ} {Z : Env (qrom R M) free Leak α}

theorem env_calls (h : I.Costs cL cS cF) (hv : ∀ rs, Over rs w v) {n} (hZ : Calls Z v n) :
    Calls (I.env u lim Z) w (u * w (.key none) + n) := by
  have e : ∀ w : Call free → ℕ, wt (R := R) (M := M) 0 w = Sum.elim (fun _ => 0) w := fun w => by
    funext x; cases x <;> simp
  have := (keys_cost 0 w u).bind fun made => sim_cost made lim h (hv _) 0 (Z := Z) (n := n)
    (by simp only [zero_mul, zero_add]; rw [e]; exact hZ) {}
  rwa [e] at this

/-- **The wrapper's calls.** -/
theorem env_bound (h : I.Costs cL cS cF) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Bound (I.env u lim Z) (qH + (qL * cL + qS * cS + qF * cF)) u qU qE qV qL qS qF := by
  have ov : ∀ {w : Call free → ℕ}, (∀ l l', w (.cli (.load l')) = w (.cli (.load l))) →
      (∀ k k' t xs, w (.cli (.start k' t xs)) = w (.cli (.start k t xs))) →
      (∀ j j' r, w (.cli (.finish j' r)) = w (.cli (.finish j r))) → ∀ rs, Over rs w w :=
    fun a b c _ => ⟨fun l l' _ => (a l l').le, fun k k' t xs => (b k k' t xs).le,
      fun j j' r => (c j j' r).le, fun _ _ _ => le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (keys_cost (free := free) 1 (fun | .hash .. => 1 | _ => 0) u).bind fun made =>
      sim_cost (free := free) made lim h (ov (w := fun | .hash .. => 1 | _ => 0) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ => rfl) _) 1 (Z := Z) ((hZ.hash.add (((hZ.load.smul cL).add (hZ.start.smul cS)).add
        (hZ.finish.smul cF))).mono_weight (by
          rintro (x | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _)) <;>
            simp [wt, inner, Cli.wLoad, Cli.wStart, Cli.wFinish])) {}
    refine (this.mono_weight ?_).mono (le_of_eq (by ring))
    rintro (x | (_ | _ | _ | _ | _ | _ | _ | _)) <;> simp [wt]
  · exact (env_calls lim h (v := fun _ => 0)
      (fun _ => ⟨fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => le_rfl,
        fun q _ h => by cases q <;> simp_all⟩) (Calls.zero Z)).mono (by simp)
  all_goals
    refine Calls.mono (env_calls lim h (ov (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ => rfl)
      (by first | exact hZ.upkeep | exact hZ.eval | exact hZ.value | exact hZ.load | exact hZ.start
                | exact hZ.finish)) (by simp)

/-! ### Only honest references are loaded outside -/

theorem _root_.Sylvanite.Comp.Leaves.bind' {Q : Type} {R : Q → Type} {α β : Type} {p : α → Prop}
    {q : β → Prop} {c : Comp Q R β} (hc : Leaves q c) {k : β → Comp Q R α}
    (h : ∀ b, q b → Leaves p (k b)) : Leaves p (c >>= k) := by
  induction hc with
  | pure a => exact h _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem _root_.Sylvanite.Comp.run_inv_free {Q : Type} {R : Q → Type} {α σ : Type}
    {h : ∀ q, σ → PMF (R q × σ)} {w : Q → ℕ} (J : σ → Prop)
    (hJ : ∀ q s, w q = 0 → J s → ∀ o ∈ (h q s).support, J o.2) {c : Comp Q R α} (hc : c.Cost w 0)
    {s} (hs : J s) : ∀ o ∈ (c.run h s).support, J o.2 := by
  induction c generalizing s with
  | pure a => simpa using hs
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    simp only [run_query, PMF.mem_support_bind_iff]
    rintro o ⟨x, hx, ho⟩
    exact ih _ ((h2 _).mono (by omega)) (hJ q s (by omega) hs x hx) o ho
  | sample p k ih =>
    simp only [run_sample, PMF.mem_support_bind_iff]
    rintro o ⟨x, -, ho⟩
    exact ih _ (hc.of_sample x) hs o ho

/-- An invariant of honest parties on the calls of weight zero. -/
theorem _root_.Sylvanite.Final.Model.serve_inv_free {M : Model Q R} {G σ τ : Type} {RG : G → Type}
    {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ t : τ) {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {w : G → ℕ} (J : σ → Prop) (hJ : ∀ q s, w q = 0 → J s → ∀ o ∈ ((h q s).eval H).support, J o.2)
    {A : M.Adv G RG α} (hA : Calls A w 0) {s} (hs : J s) :
    ∀ o ∈ ((serve h A s).run (M.at H e t₀).step t).support, J o.1.2 := by
  intro o ho
  rw [← at_serve H e t₀, serve_eq_drive, run_drive (M := M.at H e t₀)] at ho
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine run_inv_free (fun s => J s.1) ?_ hA hs y hy
  rintro (q | q) s hq hs o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact hs
  · rw [at_hon'] at ho'
    obtain ⟨o, ho'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
    exact hJ q _ hq hs o ho''

/-- A loaded key has the reference that was asked for. -/
structure Pins (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop where
  full : ∀ pk r l ck, May H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  short : ∀ sh r l ck, May H (S.stored sh r) (l, some ck) → S.cref ck = r

open Classical in
noncomputable def wAlien (rs : List Bytes) : Call free → ℕ
  | .cli (.load l) => if Pinned rs l then 0 else 1
  | .key _ => 1
  | _ => 0

/-- The parties with the book of alienAdv. -/
noncomputable def watched (lim : ℕ∞) (q : Call free)
    (s : (List (Option Bytes) × Bool) × S.Servers × S.Clients) :
    Comp Q R (q.Ans R Leak × (List (Option Bytes) × Bool) × S.Servers × S.Clients) :=
  (fun o => (o.1, (match q, o.1 with
      | .key _, r => (s.1.1 ++ [r.2.map Prod.snd], s.1.2)
      | .cli (.load _), r => (s.1.1, s.1.2 || r.2.any fun k => some k ∉ s.1.1)
      | _, _ => s.1), o.2)) <$> parties S lim q s.2

theorem watched_keys (lim' : ℕ∞) (u : ℕ) (t) : Leaves (fun o => o.2.1 = (o.1.map (·.2.map Prod.snd), false))
    (serve (M := qrom R M) (watched (free := free) (S := S) lim') (keys u) (([], false), t)) := by
  induction u with
  | zero => exact .pure rfl
  | succ n ih =>
    simp only [keys, serve_bind, serve_map, out, serve_call, watched, hon_map, Functor.map_map]
    exact ih.bind' fun o e => .map _ fun x => by simp [e]

theorem watched_inv {H} (hp : Pins S H) (lim' : ℕ∞) (rs : List Bytes) (q : Call free) (s)
    (hq : wAlien rs q = 0) (hs : s.1.2 = false ∧ ∀ r ∈ rs, some r ∈ s.1.1) :
    ∀ o ∈ ((watched (S := S) lim' q s).eval H).support, o.2.1.2 = false ∧ ∀ r ∈ rs, some r ∈ o.2.1.1 := by
  intro o ho
  simp only [watched, eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  rcases q with _ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | _ | _ <;> try exact hs
  · cases hq
  · simp only [wAlien, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simp [parties, Scheme.clients] at hx
    obtain ⟨l, k, h1, rfl⟩ := hx
    refine ⟨?_, hs.2⟩
    rcases k with _ | k <;> simp [hs.1]
    rw [hp.full _ _ _ _ (by simpa [May] using h1)]; exact hs.2 _ hr
  · simp only [wAlien, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hq
    refine ⟨?_, hs.2⟩
    simp only [parties, Scheme.clients] at hx
    split_ifs at hx <;> simp at hx
    · obtain ⟨l, k, h1, rfl⟩ := hx
      rcases k with _ | k <;> simp [hs.1]
      rw [hp.short _ _ _ _ (by simpa [May] using h1)]; exact hs.2 _ hq
    · subst hx; simp [hs.1]

/-- **No client outside accepts a key of the adversary.** -/
theorem alien_zero (h : I.Costs cL cS cF) (hp : ∀ H, Pins S H) (lim' : ℕ∞) (Z : Env (qrom R M) free Leak α) :
    Wrap.alienAdv S lim' (I.env u lim Z) = 0 := by
  unfold Wrap.alienAdv Uc.real
  rw [serve_map, serve_wrap_of _ _ (watched lim') (fun q s => by cases q with
      | cli c => cases c <;> simp [watched]
      | _ => simp [watched]),
    ← pr_true_eq]
  refine le_antisymm ((Model.Pointwise.qrom R M).pr_le_const fun H _ τ e t => le_of_eq (pr_eq_zero ?_))
    zero_le
  simp only [Functor.map_map, env, serve_bind, at_run]
  intro b hb
  erw [run_map, run_bind] at hb
  simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hb
  obtain ⟨_, ⟨o, ⟨x, hx, ho⟩, rfl⟩, rfl⟩ := hb
  have k := (watched_keys lim' u _).run _ _ x hx
  have c := sim_cost (I := I) x.1.1 lim h (w := wAlien (refs x.1.1)) (v := fun _ => 0)
    ⟨fun _ _ a => by simp [wAlien, a], fun _ _ _ _ => le_rfl, fun _ _ _ => le_rfl,
      fun q a b => by cases q <;> simp_all [wAlien]⟩ 0 (Z := Z) (n := 0)
    ((Cost.zero Z).mono_weight (by rintro (x | x) <;> simp [wt])) {}
  have := serve_inv_free (M := qrom R M) e t x.2 (w := wAlien (refs x.1.1))
    (fun s => s.1.2 = false ∧ ∀ r ∈ refs x.1.1, some r ∈ s.1.1)
    (fun q s => watched_inv (hp H) lim' _ q s) (c.mono_weight (by rintro (x | x) <;> simp [wt]))
    (by rw [k]; simp [refs]) o ho
  simp [this.1]

end Sylvanite.Final.Uc.Inside
