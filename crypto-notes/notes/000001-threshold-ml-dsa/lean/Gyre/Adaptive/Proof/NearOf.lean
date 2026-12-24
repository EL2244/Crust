import Gyre.Adaptive.Proof.Last
/-! # The reduction's present coins are near the real ones -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ} {π : Record p} {ω₀ ω₁ : Coins p}
  {t s₁ : State p} {l r : List (Fall p)}

/-- What holds at a later fall. -/
structure Next (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω₁ : Coins p) (u : Inner p) (x : Fall p) (t t' s₁ : State p) :
    Prop where
  bound : Bound u.fallen
  new : x.1 ∉ u.fallen
  card : #u.fallen < p.f
  ext : Extends t t'
  ext' : Extends t' s₁
  basic : Basic Γ H E ω₁ u.fallen t'
  state : x.2.1 = blank t'
  solves : Solves Γ H E g (cut g t' (values Γ H E ω₁)) u.fallen u.coins (blank t') (solution Γ H E g u x)
theorem Next.zero {u x t'} (X : Next Γ H E g ω₁ u x t t' s₁) {n : ℕ}
    (h : ∀ y M, t'.procs[n]? = some y → y.party ∉ u.fallen → y.members = some M → ¬ Spent g t' (y.task, M)) :
    nth (solution Γ H E g u x) n = 0 := by
  unfold nth; split
  · rename_i hn
    exact (X.solves.1 ⟨n, hn⟩).resolve_right fun ⟨y, a, b, M, c, d, _⟩ => h y M a b c d
  · rfl
theorem Next.apart {u x t'} (X : Next Γ H E g ω₁ u x t t' s₁) {sid} (h : ¬ Spent g t' sid) : AgreeOn t' sid (solution Γ H E g u x) 0 :=
  fun n y a b c => (X.solves.1 n).resolve_right fun ⟨y', a', _, M, c', d, _⟩ => by
    cases a.symm.trans a'; cases c.symm.trans c'; rw [b] at d; exact h d
variable (G : Γ.Good) (hp : Bound (fell (l ++ r))) (nd : ((l ++ r).map (·.1)).Nodup)
  (Z : Final Γ H E g N (fell (l ++ r)) π ω₁ t s₁) {k : KeyDraw} {δ : Fin N → G.Draw}
  (L : Linked G H E (fell (l ++ r)) π ω₁ (innerAt Γ H E g ω₀ (l ++ r)).coins k δ)
  (A : ∀ l' x r', l' ++ x :: r' = r → ∃ t', At Γ H E g ω₁ (fell (l ++ r)) (l ++ l') x t' s₁ ∧ Extends t t')
include hp nd Z L A
theorem along (Q : Inner p → Prop) (h0 : Q (innerAt Γ H E g ω₀ l))
    (step : ∀ u x t', Next Γ H E g ω₁ u x t t' s₁ → fell l ⊆ u.fallen → values Γ H E u.coins = values Γ H E (innerAt Γ H E g ω₀ l).coins →
      Q u → Q (after Γ H E g u x)) : Q (innerAt Γ H E g ω₀ (l ++ r)) := by
  refine tail Q h0 fun l' x r' e => ?_
  obtain ⟨t', a, ex⟩ := A l' x r' e
  have e' : l ++ r = (l ++ l') ++ x :: r' := by rw [← e, List.append_assoc]
  have new := fell_new (e' ▸ nd)
  have bd : Bound (fell (l ++ l')) := hp.sub (e' ▸ fell_mono _ _)
  refine step _ x t' ?_ (by rw [innerAt_fallen]; exact fell_mono _ _) (values_tail' G l l')
  have := solved G hp Z (congrArg fell e'.symm) (by rw [← e']; exact L) a
  rw [← innerAt_fallen (Γ := Γ) (H := H) (E := E) (g := g) (ω := ω₀) (l ++ l')] at this new bd
  exact ⟨bd, new.1, new.2.trans_le (e' ▸ hp.card), ex, a.later.extends,
    by rw [innerAt_fallen]; exact a.reached.basic (innerAt_fallen (l ++ l') ▸ bd) (skel_of_natural natural G), a.state, this⟩
/-- The coins of a process that no later solution moves. -/
theorem coins_same {n x} (hx : t.procs[n]? = some x)
    (h : x.party ∈ fell l ∨ ∃ M j, x.members = some M ∧ (j, (x.task, M)) ∈ t.disclosed) : ω₁.of n = (innerAt Γ H E g ω₀ l).coins.of n := by
  have no : ∀ y M, s₁.procs[n]? = some y → y.party ∉ fell l → y.members = some M → ¬ Spent g s₁ (y.task, M) := by
    intro y M a b c d
    obtain ⟨y', a', gr⟩ := Z.ext.procs n x hx
    cases a.symm.trans a'
    obtain ⟨M', j, h1, h2⟩ := h.resolve_left fun h => b (gr.1 ▸ h)
    cases c.symm.trans (gr.2.2.1 _ h1).1
    obtain ⟨u, hu, e⟩ := (Z.spent G hp).1 d
    exact (Z.batch G hp hu).2.2.2.2.2.2 j (by rw [e, gr.2.1]; exact Z.ext.disclosed.subset h2)
  refine (L.same n fun b hb i d => ?_).trans (along G hp nd Z L A (fun u => u.coins.of n = _) rfl fun u y t' X sub _ q => ?_)
  · obtain ⟨D, h', V, e, -, hi, -⟩ := id d
    obtain ⟨y, -, a1, a2, a3, a4, -⟩ := Z.header G hp hb e d
    exact no y _ a1 (fun h => hi (a2 ▸ fell_mono l r h)) a4 (by rw [a3]; exact (Z.spent G hp).2 ⟨b, hb, rfl⟩)
  · refine (of_plus_zero _ _ (X.zero fun y M a b c d => ?_)).trans q
    obtain ⟨y', a', gr⟩ := X.ext'.procs n y a
    exact no y' M a' (fun h => b (gr.1 ▸ sub h)) (gr.2.2.1 _ c).1 (by rw [gr.2.1]; exact d.mono X.ext')
theorem points_same (m q) {c} (hc : c ∈ fell l) : (ω₁.of m q).at c = ((innerAt Γ H E g ω₀ l).coins.of m q).at c := by
  obtain ⟨W, e, -⟩ := L.moved
  rw [e, at_plus _ _ (bumpCoef_at hp.ok.1 hp.card (fell_mono l r hc))]
  exact along G hp nd Z L A (fun u => (u.coins.of m q).at c = _) rfl fun u x t' X sub _ h =>
    (at_plus _ _ (dent_at hp.ok.1 X.card (sub hc)) m q).trans h
theorem near (R : Reached Γ H E ω₁ (fell (l ++ r)) t) : Near Γ H E g ω₁
    (fun x => last Γ H E (fell (l ++ r)) π ω₁ (innerAt Γ H E g ω₀ (l ++ r)).coins x + (innerAt Γ H E g ω₀ (l ++ r)).extra x)
    (innerAt Γ H E g ω₀ l) t := by
  have B := R.basic hp (skel_of_natural natural G)
  have hL : ∀ {t'}, Extends t' s₁ → ¬ Lucky Γ H E ω₁ t' := fun e a => Z.luck (e.lucky a)
  have zero : ∀ {t' sid j x V}, Extends t' s₁ → ∀ {F'}, Basic Γ H E ω₁ F' t' → t'.member sid j = some x → V <+: x.view →
      ((skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) →
      ((skeleton Γ H E sid V).2 = false ∨ ¬ Spent g t' sid ∧ ∃ k, (sid, V, k) ∈ t'.first) →
      values Γ H E ω₁ sid V = values Γ H E (innerAt Γ H E g ω₀ l).coins sid V := by
    intro t' sid j x V e F' B' hx hV hk h
    obtain ⟨y, hy, gr⟩ := e.member hx
    rw [← values_tail' G l r]
    exact Z.zero G hp L hy (hV.trans gr.2.2.2.1) hk (h.imp id fun ⟨a, k₀, b⟩ =>
      ⟨fun c => a (B'.spent_back e hx ⟨V, k₀, b⟩ c), k₀, e.first.subset b⟩)
  refine ⟨fun m q c hc => points_same G hp nd Z L A m q (innerAt_fallen l ▸ hc), fun n x M o hA ho => ?_,
    fun n x M j hA hd => coins_same G hp nd Z L A hA.proc (.inr ⟨M, j, hA.joined, hd⟩), fun x hx => ?_,
    fun sid j x D h W hx hj hV hk G' hG hc hjG v => ?_, fun sid j x V v hx hV hs hj hk i => ?_,
    fun sid j x V hx hV hk h => zero Z.ext B hx hV hk h⟩
  · have hr : o.rows = rowsOf (x.task, M) := by rw [(R.procs.honest n x hA.proc).2.2.2.1 M hA.joined o ho]; rfl
    have hn := (B.honest n x hA.proc).1
    obtain ⟨W, e, sup⟩ := L.moved
    rw [e, header_plus]
    · refine along G hp nd Z L A (fun u => header _ (u.coins.of n) _ = _) rfl fun u y t' X _ _ q => (header_plus _ _ _ ?_).trans q
      rw [nth_lt _ _ hn]
      rcases X.solves.1 ⟨n, hn⟩ with h | ⟨z, a, -, -, -, -, b⟩
      · rw [h, total_trim_zero]
      · obtain ⟨z', a', gr⟩ := X.ext.procs n x hA.proc
        cases a'.symm.trans a
        exact hr ▸ b o ((gr.2.2.1 M hA.joined).2.trans ho)
    · rw [nth_lt _ _ hn]
      rcases sup ⟨n, hn⟩ with h | ⟨b, hb, D, h, V, i, e₁, d, tot⟩
      · rw [h, total_trim_zero]
      · obtain ⟨y, k', a1, -, -, -, a5, a6⟩ := Z.header G hp hb e₁ d
        obtain ⟨z', a', gr⟩ := Z.ext.procs n x hA.proc
        cases a'.symm.trans a1
        cases a5.symm.trans ((gr.2.2.1 M hA.joined).2.trans ho)
        exact hr ▸ tot _ a6
  · rw [innerAt_fallen] at hx
    rw [last_known G hp Z x (hx.imp (.imp (fell_mono l r ·) (fell_mono l r ·)) id), zero_add]
    refine along G hp nd Z L A (fun u => u.extra x = _) rfl fun u y t' X sub _ q => ?_
    simp only [after, q, X.state]
    split
    swap
    · exact add_zero _
    rename_i sp
    obtain ⟨sid, V, G', v, a, b⟩ := x
    simp only [shift]
    rw [if_neg, add_zero]
    rintro ⟨-, h1, h2⟩
    obtain ⟨w, hw, e⟩ := (Z.spent G hp).1 (Spent.mono X.ext' sp)
    have no := (Z.batch G hp hw).2.2.2.2.2.2
    rcases hx with (h | h) | h | h
    exacts [(mem_sdiff.1 (mem_of_min h2)).2 (sub h), (mem_sdiff.1 h1).2 (sub h), no _ (e ▸ Z.ext.disclosed.subset h),
      no _ (e ▸ Z.ext.disclosed.subset h)]
  · have hun : (skeleton Γ H E sid x.view).2 = false := by
      by_contra a
      rw [hV, skeleton_dealt] at a hk
      exact no_sum_after (pre_bare sid D) (by simpa using a) hk
    have sg (a b : Party p) (y z : Fq) : signed a b (y + z) = signed a b y + signed a b z ∧ signed a b (y - z) = signed a b y - signed a b z := by
      unfold signed; split <;> constructor <;> ring
    have h1 := last_gap G hp Z L B hx hV hk hG hc hjG v
    have h2 := along G hp nd Z L A (fun u => weight G' j * ((polys Γ H E u.coins sid x.view).getD v 0).eval (point j) +
        ∑ i ∈ G'.erase j, signed j i (u.extra (sid, x.view, G', v, min i j, max i j)) = _) rfl fun u y t' X sub _ q => by
      rw [← q]
      simp only [after, X.state, (sg _ _ _ _).1, sum_add_distrib]
      by_cases sp : Spent g (blank t') sid
      · simp only [if_pos sp, shift, held]
        have := star_sum G' u.fallen (fun a => weight G' a * ((polys Γ H E (plus u.coins (solution Γ H E g u y) (dent u.fallen y.1)) sid
          x.view).getD v 0 - (polys Γ H E u.coins sid x.view).getD v 0).eval (point a)) hjG
          (fun a ha => by rw [eval_sub, polys_root G _ _ (dent_root hp.ok.1 X.card ha), sub_self, mul_zero]) (by
            rw [sum_weight_eval hp.ok.1 G' ((natDegree_sub_le _ _).trans_lt (by
              rw [hc]; exact Nat.lt_succ_of_le (max_le (B.low G hp (hL Z.ext) hx hk _ v) (B.low G hp (hL Z.ext) hx hk _ v)))),
              eval_sub, polys_root G _ _ (dent_eval_zero _ _), sub_self])
        rw [eval_sub] at this
        linear_combination this
      · obtain ⟨x', hx', gr⟩ := X.ext.member hx
        rw [X.basic.front_plus G hx' gr.2.2.2.1 (by simp [hV]) (X.apart sp) hun]
        simp [if_neg sp, signed]
    simp only [(sg _ _ _ _).1, (sg _ _ _ _).2, sum_add_distrib, sum_sub_distrib]
    linear_combination h1 - h2
  · have h₀ : V ≠ [] := by rintro rfl; simp [skeleton, Plan.front] at hk
    have h2 := along G hp nd Z L A (fun u => ((polys Γ H E u.coins sid V).getD i 0).eval (point j) + (bump u.fallen).eval (point j) *
        ((values Γ H E ω₁ sid V).getD i 0 - (values Γ H E (innerAt Γ H E g ω₀ l).coins sid V).getD i 0) = _) rfl fun u y t' X sub vs q => by
      rw [← q]
      simp only [after]
      rw [polys_plus G _ _ _ hk, dent_poly X.card X.new, eval_sub]
      by_cases hjF : j ∈ u.fallen
      · rw [bump_root hp.ok.1 hjF, bump_root hp.ok.1 (mem_insert_of_mem hjF)]; ring
      obtain ⟨x', hx', gr⟩ := X.ext.member hx
      have hV' := hV.trans gr.2.2.2.1
      have hs' := X.ext.said.subset hs
      have sl : slope Γ H E (solution Γ H E g u y) sid V i =
          (values Γ H E ω₁ sid V).getD i 0 - (values Γ H E (innerAt Γ H E g ω₀ l).coins sid V).getD i 0 := by
        have fr : (skeleton Γ H E sid V).2 = false ∨ ∃ k, (sid, V, k) ∈ t'.first := by
          cases hl : (skeleton Γ H E sid V).2
          exacts [.inl rfl, .inr (X.basic.released j sid V v hs' hjF hl)]
        have pl := polys_plus G u.coins (solution Γ H E g u y) (Pi.single 0 1) hk i 0
        rw [one_poly, eval_one, one_mul, ← values_getD, ← values_getD, vs] at pl
        by_cases sp : Spent g t' sid
        · rw [X.solves.2 j sid V v hs' hjF sp hk] at pl
          split at pl
          · rename_i hf; rw [cut, if_pos ⟨sp, hf⟩] at pl; linear_combination -pl
          · rename_i hf
            rw [zero X.ext' X.basic hx' hV' hk (.inl (fr.resolve_right hf))]; rw [vs] at pl; linear_combination -pl
        rw [zero X.ext' X.basic hx' hV' hk (fr.imp id fun a => ⟨sp, a⟩), sub_self]
        rcases fr with hl | ⟨k₀, hf⟩
        · rw [values_getD, X.basic.front_plus G hx' hV' h₀ (X.apart sp) hl, ← values_getD, vs] at pl
          linear_combination -pl
        · rw [X.basic.slope_congr hx' hV' h₀ (X.apart sp) fun name w c e => X.apart fun a => sp (spent_iff.2 ⟨⟨V, k₀, hf⟩,
            .inr ⟨name, w, c, e, ((spent_iff.1 a).2.resolve_right fun ⟨_, _, _, b, _⟩ => by cases b).2⟩⟩), slope_zero G hk]
      rw [sl]; ring
    obtain ⟨W, e, -⟩ := L.moved
    have a1 := polys_plus G (innerAt Γ H E g ω₀ (l ++ r)).coins W (bumpCoef (fell (l ++ r))) hk i (point j)
    have a2 := polys_plus G (innerAt Γ H E g ω₀ (l ++ r)).coins W (bumpCoef (fell (l ++ r))) hk i 0
    rw [← e, bumpCoef_poly hp.card] at a1 a2
    rw [bump_zero, one_mul, ← values_getD, ← values_getD, values_tail' G l r] at a2
    rw [innerAt_fallen (l ++ r)] at h2
    rw [a1, ← h2, a2]; ring
end Gyre.Adaptive
