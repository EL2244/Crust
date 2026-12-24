import Selection.Proof.Threshold.Defs
/-! The linear algebra of the outer hop. -/
namespace Selection.Thr.Out
open Faest
open Faest.Prog hiding pure bind
open Faest.GF (sumOver)
open Faest.Thr (samples_random)
open Faest.Thr.Shamir (sumL sumL_mul)
open Protocol
variable {G : Protocol} {k : Nat}

/-- Signer `i`'s additive share of `w`, before masking. -/
def own (Q : G.Quorum) (i : G.Party) (w : G.Word) : G.Word := w.map (G.weight (G.members Q) i * G.vanishing i * ·)

def part (Q : G.Quorum) (e : G.Party × G.Party → G.Word) (w : G.Word) (i : G.Party) : G.Word :=
  ((G.peers Q i).map fun j => e (G.pair i j)).foldr plus (own Q i w)

theorem last_part (hG : G.Valid) {z : Fin (G.t - 1) → G.K} (hz : Van z) (ht : 0 < G.t) {Q i} (hQ : G.t ≤ (G.members Q).length)
    (hi : i ∈ G.members Q) (hh : i ∉ G.corrupt) (e w) : part Q e w i = ((G.peers Q i).map (part Q e w)).foldr plus w := by
  refine vext fun c => ?_
  have pe (i) : G.peers Q i = ((G.members Q).filter (· ∉ G.corrupt)).filter (· ≠ i) := by
    simp [peers, Bool.and_comm]
  have one : (sumL (G.members Q) fun i => G.weight (G.members Q) i * G.vanishing i) = 1 := by
    have := sumL_weight hG ht (members_nodup Q) hQ (Vector.replicate 1 1) (Vector.ofFn fun d => Vector.replicate 1 (z d)) 0
    simpa only [shareOf, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate, Fin.eta, hz.eq] using this
  have tot : (sumL ((G.members Q).filter (· ∉ G.corrupt)) fun i => (own Q i w)[c]) = w[c] := by
    refine Eq.trans ?_ ((congrArg (w[c] * ·) one).trans (GF.mul_one _))
    rw [sumL_filter]
    refine Eq.trans (congrArg _ (funext fun j => ?_)) (sumL_mul ..)
    rw [own, map_get]
    by_cases h : j ∈ G.corrupt
    · rw [ite_eq_right (by simpa using h), hz.zero j h, GF.mul_zero, GF.mul_zero]
    · rw [ite_eq_left (by simpa using h), GF.mul_comm]
  rw [foldr_get, ← tot]
  simp only [part, foldr_get, pe]
  exact last_answer ((members_nodup Q).filter _) (List.mem_filter.2 ⟨hi, by simpa using hh⟩) (fun i => (own Q i w)[c])
    (e := fun i j => (e (G.pair i j))[c]) fun i j => by rw [pair_comm]

theorem answer_eq {c d : Coins G} {i tk} (h : c.s = addMul d.s (G.vanishing i) tk) (Q Y known ms) :
    G.answer c i Q Y (known :: ms) = G.answer d i Q Y [known, ms.foldr plus (own Q i (G.eval tk Y))] := by
  simp only [answer, List.foldr_cons, List.foldr_nil, h, eval_lin]
  generalize G.eval d.s Y = x, G.eval tk Y = y
  refine congrArg _ (vext fun j => ?_)
  rw [plus_get, ← List.map_id ms, foldr_get, foldr_get, own, map_get, map_get, map_get, addMul_get]
  exact aux ..
where aux (s w x v y : G.K) : s + w * (x + v * y) = s + w * v * y + w * x := by grind

theorem X_masked {O S : Sig} {σ : Type} (H : (q : O.Q) → O.R q) (h : Handler S O σ) (sid : Sid G) (x : Vector G.K k) (pad s U) :
    X H h (G.maskedShares sid x pad) s U = avg fun r => U (sid.signers.map fun i => plus (G.shareOf x r i) (pad i)) s := by
  simp only [maskedShares, share, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (((samples_random _).vec _).vec _)]

/-- Masked shares of `x` are masked shares of zero under shifted pads. -/
theorem masked_le {z : Fin (G.t - 1) → G.K} (hz : Van z) (l : List G.Party) (x : Vector G.K k) {p p' : G.Party → Vector G.K k}
    (hp : ∀ i ∈ l, p i = addMul (p' i) (G.vanishing i) x) (U U' : List (Vector G.K k) → Rat) (hU : ∀ v, U v ≤ U' v) :
    (avg fun r => U (l.map fun i => plus (G.shareOf x r i) (p i))) ≤
      avg fun r => U' (l.map fun i => plus (G.shareOf zeros r i) (p' i)) := by
  rw [← avg_inj (bump z x) (fun _ _ => bump_inj) fun r => U' (l.map fun i => plus (G.shareOf zeros r i) (p' i))]
  refine avg_mono fun r => ?_
  have zz : (zeros : Vector G.K k) = plus x x := vext fun _ => by rw [plus_get, zeros_get, GF.add_self]
  rw [List.map_congr_left (g := fun i => plus (G.shareOf zeros (bump z x r) i) (p' i)) fun i hi => by
    rw [zz, shareOf_bump hz, hp i hi]
    refine vext fun c => ?_
    simp only [plus_get, addMul_get]
    exact (by intros; grind : ∀ a b c : G.K, a + (b + c) = a + c + b) _ _ _]
  exact hU _

/-! ## The honest coins, from the dummy pads `d` and the MAC keys `o` -/

abbrev CV (G : Protocol) := Vector (Coins G) G.n

def mix (tk : G.Ticket) (x : G.S.Table) (o d : CV G) : CV G := Vector.ofFn fun i =>
  ⟨addMul d[i].s (G.vanishing i) tk, o[i].δ, o[i].β, addMul d[i].p (G.vanishing i) x⟩

theorem ticket_merge (a sid) {x y : CV G} (g) (h : ∀ i : G.Party, x[i].δ = y[i].δ ∧ x[i].β = y[i].β) :
    G.ticket a (G.merge sid x g) = G.ticket a (G.merge sid y g) :=
  ticket_congr a fun i => by
    simp only [merge, get_ofFn]
    split
    · exact h i
    · exact ⟨rfl, rfl⟩

theorem avg_mix (tk : CV G → G.Ticket) (htk : ∀ x y : CV G, (∀ i : G.Party, x[i].δ = y[i].δ ∧ x[i].β = y[i].β) → tk x = tk y)
    (x) (U : CV G → Rat) : avg U = avg fun o => avg fun d => U (mix (tk o) x o d) := by
  have := avg_inj (fun p : CV G × CV G => (mix (tk p.1) x p.1 p.2, mix zeros zeros p.2 p.1)) ?_ fun p => U p.1
  · rw [avg_prod, avg_prod] at this
    simp only [avg_const] at this
    exact this.symm
  rintro ⟨o, d⟩ ⟨o', d'⟩ h
  have h1 (i : G.Party) := congrArg (fun p : CV G × CV G => p.1[i]) h
  have h2 (i : G.Party) := congrArg (fun p : CV G × CV G => p.2[i]) h
  simp only [mix, get_ofFn, Coins.mk.injEq] at h1 h2
  rw [htk o o' fun i => ⟨(h1 i).2.1, (h1 i).2.2.1⟩] at h1
  have ext {a b : Coins G} (h1 : a.s = b.s) (h2 : a.δ = b.δ) (h3 : a.β = b.β) (h4 : a.p = b.p) : a = b := by
    cases a; cases b; simp only [Coins.mk.injEq]; exact ⟨h1, h2, h3, h4⟩
  exact Prod.ext (vext fun i => ext (addMul_inj (h2 i).1) (h1 i).2.1 (h1 i).2.2.1 (addMul_inj (h2 i).2.2.2))
    (vext fun i => ext (addMul_inj (h1 i).1) (h2 i).2.1 (h2 i).2.2.1 (addMul_inj (h1 i).2.2.2))

theorem merge_mix {z : Fin (G.t - 1) → G.K} (hz : Van z) {sid : Sid G} (tk x) (o d given : CV G) (i : G.Party)
    (hi : i ∈ sid.signers) :
    (G.merge sid (mix tk x o d) given)[i] = ⟨addMul (G.merge sid d given)[i].s (G.vanishing i) tk,
      (G.merge sid o given)[i].δ, (G.merge sid o given)[i].β, addMul (G.merge sid d given)[i].p (G.vanishing i) x⟩ := by
  simp only [merge, mix, get_ofFn, hi, true_and]
  by_cases e : i ∈ G.corrupt
  · simp only [e, not_true, ite_false, hz.zero i e, addMul_zero]
  · simp only [e, not_false_eq_true, ite_true]

end Selection.Thr.Out
