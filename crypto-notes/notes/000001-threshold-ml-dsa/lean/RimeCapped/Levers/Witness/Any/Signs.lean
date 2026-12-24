import RimeCapped.Levers.Witness.Any.Honest
import RimeCapped.Levers.Witness.Any.Rows
/-! # The honest run signs on the path of zeros -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Real Common Levers.Row RimeCapped.Wit
open RimeCapped.Any.Wit (centre_cast nearest_zero)
open Levers.Wit (moves_zero pick_all)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {D : Draws G} {O : Ora D} {msg : Bytes} {ω : ℕ} {gid : Dig} {F : Bytes} {S : Signers G} {κ : Choice} {ℓ : ℕ}

/-- If Commit passes, the books have room, some attempt is flagged by all, and Combine passes, the run gives a signature at a released input. -/
theorem gives (hT : 1 ≤ G.ρ.T) {v} (e : Ends O (answer D) (honest D ω gid F S msg) v) (commits : ∀ i tk, O.commit i v.a.2 gid tk ≠ none)
    (room : Room (Books.empty : Books G.ρ) ∧ 0 < G.ρ.Q ∧ 1 ≤ G.ρ.ns)
    (flags : ∀ B : Begun O (v.plan gid F S), ∃ j, ∀ n, (B.ready (muOf O (v.plan gid F S) msg) n v.key j).isSome)
    (passes : ∀ (B : Begun O (v.plan gid F S)) j x s r n, B.Lives j x s r → let t := image v.a.2 (total v.key); let k := PK.of v.a t
      let z := ∑ l, (B.Y l j).1 + scale (O.ch (O.mu k msg) (B.w j s r n) - G.ρ.fixed) (total v.key).1
      size z < 2 ^ 19 ∧ given O ω k msg (B.w j s r n) (G.ρ.off (v.a, t) F x (beta (B.lo j)) + z) ≠ none) {b} (c : Can O.rel (Signed D ω S msg v) b) : b := by
  refine ((signed_or hT e).resolve_left fun h => ?_).elim fun _ p => (p.2 _).eq _ c ▸ p.1
  obtain ⟨o, s, e₁, c₀⟩ := honest_ends e
  obtain ⟨g, c₁, e₂⟩ := session_split c₀
  rcases gather_ends (start_fresh rfl rfl) c₁ with ⟨-, st⟩ | ⟨B, -, ⟨-, k⟩ | ⟨j, -, rd, A, rfl⟩⟩
  · rcases st.why with ⟨n, tk, k⟩ | ⟨⟨n, k⟩, -⟩
    exacts [commits _ _ k, k (books_fresh n ▸ room.1)]
  · exact k ⟨_, dif_pos (flags B), fun n => ⟨(flags B).choose_spec n, may_open room.2.2 (books_fresh n ▸ room.2.1) _⟩⟩
  obtain ⟨x, I, r, n, L, a, rfl⟩ := A.lives hT
  obtain ⟨short, k⟩ := passes B j x I r n L
  obtain ⟨σ, k⟩ := Option.ne_none_iff_exists'.1 k
  rw [Option.bind_some, L.aimed, a, Option.bind_some, Option.bind_some] at e₂
  dsimp only at e₂
  rw [responses_sum, plain_sum hT] at e₂
  rw [e₂.trans ((congrArg (fun z => given O ω _ msg _ (_ + z)) (centre_cast short)).trans k)] at e₁
  exact given_ne k (e₁.symm.trans h)

/-- On the matrix 0, with the key, nonces, refinements, pads, tags and masks 0 and a constant hash, all checks pass and the honest run signs. -/
theorem zero_signs (F' : Fit G κ ℓ) (grid : G.stock = false) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0) (k₅ : κ.d0 ≤ G.ρ.M⁻¹)
    {y : G.ρ.Places × Challenge} (hy : y.2 + G.ρ.fixed ∈ fits G.ρ) (check : G.check 0 fun _ => some y) {keys I o} (J : 0 < G.ρ.J)
    (sets : places (ρ := G.ρ) 0 0 keys = some I) (fit : G.ρ.Fits (sampleInBall o)) (admits : G.ρ.admits I (sampleInBall o - G.ρ.fixed))
    (hg : (G.ρ.g : ℕ) ≤ G.ρ.G) (moves : ∀ n, (∀ p, G.ρ.moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | G.ρ.moves I 0 n p ≠ 0} ≤ 55)
    (short : ∀ e, size (G.ρ.off ((0, 0), 0) F e 0) < 524288 - 196) (room : Room (Books.empty : Books G.ρ) ∧ 0 < G.ρ.Q) :
    ∃ D : Draws G, D.Near κ ∧ ∀ gid S msg,
      0 < odds D (answer D) (honest D 55 gid F S msg) fun v => (v.key.Passes v.checks ∧ ·) <$> Signed D 55 S msg v := by
  have R := F'.row.1
  obtain ⟨D, near, s, s', key, checks, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong G κ k₁ k₂ k₃ k₄ {0}
  refine ⟨D, near, fun gid S msg => ?_⟩
  let a : Rho × Mat := (0, 0)
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (Levers.Wit.zero_nonce R a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (Levers.Wit.zero_finer R a.2)
  obtain ⟨u₀, m₃⟩ := (residue G.ρ.k).support_nonempty
  let O : Ora D := ⟨fun _ => o, fun
    | .token .. | .view .. | .view2 .. | .view3 .. | .tag .. | .mask .. | .file .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0)
    | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u | .rank .. => u₀, 0, 0, .univ⟩
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have f : O.Fits := fun c => by
    cases c with
    | low => rw [Cell.law, s]; exact pd _
    | high => rw [Cell.law, s']; exact pd _
    | draw _ u _ => fin_cases u; exacts [m₀, m₁, m₂]
    | rank => exact m₃
    | _ => exact PMF.mem_support_uniformOfFintype _
  refine odds_pos f rfl a (key 0 0 (fun _ => (zero_exact F' grid).1) (zero_exact F' grid).2) (checks (fun _ _ => some y) fun _ _ => ⟨y, rfl, hy⟩)
    fun v ea ek es e b c => ?_
  obtain ⟨a', key, s₀, out, u⟩ := v
  dsimp only at ea ek es
  subst ea ek es
  obtain ⟨b, c', rfl⟩ := can_map.1 c
  obtain ⟨n, K, -⟩ := R.sizes
  have t : total (Key.of 0 0 : Key G) = 0 := by simp only [total, piece_zero, nearest_zero, sum_const_zero]
  let P := View.plan (⟨a, Key.of 0 0, fun _ _ => some y, out, u⟩ : View G Forgery) gid F S
  have pt : P.t = 0 := by simp only [P, View.plan, t, Common.image_zero]
  have Y (B : Begun O P) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have Z {B : Begun O P} {j e v r} (L : B.Lives j e v r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ v.2))
  have st (B : Begun O P) j e : B.sets j e = some (0, I) := by
    have z β : G.ρ.offsets (a, 0) F e β = 0 := by simp only [offsets, a, app_zero_mat, Levers.Wit.high_zero, scale_zero, sub_zero]
    rw [Begun.sets, B.low_sum, pt]; simp only [offer, show P.a = a from rfl, show P.file = F from rfl, z, Y, Common.image_zero, Levers.Wit.index_zero, low_zero, sum_const_zero]
    exact congrArg (Option.map _) sets
  have pos {B : Begun O P} {j e r} (L : B.Lives j e (0, I) r) : B.pos j (0, I) r = 0 := by
    simp only [Begun.pos, Y, Z L, Common.image_zero, Levers.Wit.index_zero, Levers.Wit.steps_zero, sum_const_zero, Levers.Wit.position_zero]
  refine ⟨fun i _ S _ => (rest_zero i S).symm ▸ check, gives F'.sizes.1 e (fun _ _ => commit_ne f ⟨s, s'⟩ (fun _ _ => congrArg Option.isSome h₀) _ _ _)
    ⟨room.1, room.2, n⟩ (fun B => ?_) (fun B j x v r k L => ?_) c'⟩
  · obtain ⟨e, v, r, L⟩ := B.lives (j := ⟨0, n.trans K⟩) ⟨⟨0, J⟩, by rw [st]; rfl⟩ fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
    cases (st B _ e).symm.trans L.2.1
    refine ⟨⟨0, n.trans K⟩, fun l => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, B.choice (muOf O P msg) ⟨0, n.trans K⟩ (0, I) r = some k := pick_all (fun _ => fit) hg R.pick.1 _ _
    rw [L.ready, hk, Option.bind_some]
    refine congrArg Option.isSome (if_pos ⟨admits, ?_⟩)
    have M := R.orders.1
    rw [rest_zero, show B.y ⟨0, n.trans K⟩ r l = 0 by simp only [Begun.y, Y, Z L, add_zero], ← Levers.Wit.real_zero]
    refine h₂ _ (le_min (k₅.trans (inv_le_one_of_one_le₀ M.le)) (k₅.trans_eq ?_))
    exact ((congrArg exp (Levers.Wit.zero_theta I _)).trans (by rw [exp_neg, exp_log (by linarith)])).symm
  cases (st B _ x).symm.trans L.2.1
  have hw : B.w j (0, I) r k = G.ρ.moves I 0 k := by
    rw [Begun.w, pos L]; funext p; rw [candidate, Pi.add_apply]; simp
  have z c u : reached (.of a 0) c u = 0 := by simp only [reached, PK.of, Levers.Wit.high_zero, a, app_zero_mat, scale_zero, sub_zero]
  have hb : highBits 0 = 0 := funext fun p => show useHint false 0 = 0 by decide +kernel
  have lo : beta (B.lo j) = 0 := by
    rw [B.low_sum]; simp only [Y, Common.image_zero, Levers.Wit.index_zero, low_zero, sum_const_zero, Levers.Wit.beta_zero]
  simp only [hw, lo, Y, t, Common.image_zero, Prod.fst_zero, scale_zero, add_zero, sum_const_zero]
  refine ⟨by simp [size], Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨short _, fun p => ?_, ?_⟩, rfl⟩⟩⟩
  · simp only [combine, z, hb, Pi.zero_apply]
    rcases mem_insert.1 ((moves k).1 p) with h | h
    · rw [h]; decide +kernel
    · rw [mem_singleton.1 h]; decide +kernel
  · simpa only [combine, z, hb, weight, Pi.zero_apply, decide_eq_true_eq, ne_comm] using (moves k).2

theorem rows_room : ∀ r ∈ rows, ∀ (t : Programs r) C, Room (G := r.sharing t C) Books.empty := by
  intro r hr t C
  refine ⟨(zero_add _).trans_le ((by decide : ∀ r ∈ rows, r.K ≤ r.Qa) r hr), ?_⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun v => ?_, fun v => ?_⟩ <;>
    simp only [Books.empty, List.map_nil, List.sum_nil, zero_add, card_empty, Nat.cast_zero, Books.reserve1, Books.reserve2] <;>
    exact mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v)
theorem rows_plain : ∀ r ∈ rows, 0 < r.Q ∧ r.lm ≤ 2 ^ 16 ∧ (r.ng.toPNat' : ℕ) ≤ 256 := by decide
theorem rowsSign : RowsSign := fun r hr off rate C f short => by
  obtain ⟨I, e, k⟩ := first_set hr (widest r off rate)
  obtain ⟨o, ho⟩ := sample_onto Levers.Wit.flat_ball
  obtain ⟨k₁, k₂, k₃, k₄⟩ := allowed r
  refine zero_signs (Rows.rowsFit r hr _ (widest_sound r off rate) C (1 / 2 ^ 60) 0) rfl k₁ k₂ k₃ k₄ ?_ (y := (I, Levers.Wit.flat)) (flat_mem r off rate)
    (widest_check r off rate _) (o := o) (by norm_num) e (ho ▸ flat_fits r off rate) ?_ (rows_plain r hr).2.2 (moves_zero I.1) short
    ⟨rows_room r hr _ C, (rows_plain r hr).1⟩
  · have : (r.lm : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast (rows_plain r hr).2.1)
    refine le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this))
    rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  · rw [ho, add_sub_cancel_right]; exact admits_first hr fun p hp => ((k p).1 hp).2
end RimeCapped.Levers.Any.Wit
