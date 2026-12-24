import RimeCapped.Witness.Any.Honest
import RimeCapped.Witness.Any.ZeroRun
import RimeCapped.Witness.Any.Toy
import RimeCapped.Witness.Any.Small
/-! # The honest run signs -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {D : Draws G} {O : Ora D} {msg : Bytes} {ω : ℕ} {gid : Dig} {S : Signers G}

/-- If Commit passes, the books have room, some attempt is flagged by all, and Combine passes, the run gives a signature at a released input. -/
theorem gives (hT : 1 ≤ G.ρ.T) {v} (e : Ends O (answer D) (honest D ω gid S msg) v) (commits : ∀ i tk, O.commit i v.a.2 gid tk ≠ none)
    (room : Room (Books.empty : Books G.ρ) ∧ 0 < G.ρ.Q ∧ 1 ≤ G.ρ.ns)
    (flags : ∀ B : Begun O (v.plan gid S 0), ∃ j, ∀ n, (B.ready (muOf O (v.plan gid S 0) msg) ∅ n v.key j).isSome)
    (passes : ∀ (B : Begun O (v.plan gid S 0)) j x I r, B.Lives j x I r → let k := PK.of v.a (image v.a.2 (total v.key))
      let z := ∑ n, (B.Y n j).1 + scale (O.ch (O.mu k msg) (B.w j x I r)) (total v.key).1
      size z < 2 ^ 19 ∧ given O ω k msg (B.w j x I r) (G.ρ.offset x + z) ≠ none) {b} (c : Can O.rel (Signed D ω S msg v) b) : b := by
  refine ((signed_or hT e).resolve_left fun h => ?_).elim fun _ p => (p.2 _).eq _ c ▸ p.1
  obtain ⟨o, s, e₁, c₀⟩ := honest_ends e
  obtain ⟨g, c₁, e₂⟩ := session_split c₀
  rcases gather_ends (start_fresh rfl rfl) c₁ with ⟨-, st⟩ | ⟨B, -, ⟨-, k⟩ | ⟨j, -, rd, A, rfl⟩⟩
  · rcases st.why with ⟨n, tk, k⟩ | ⟨⟨n, k⟩, -⟩
    exacts [commits _ _ k, k (books_fresh n ▸ room.1)]
  · exact k ⟨_, dif_pos (flags B), fun n => ⟨(flags B).choose_spec n, may_open room.2.2 (books_fresh n ▸ room.2.1) _⟩⟩
  obtain ⟨x, I, r, L, rfl, -⟩ := A.lives hT
  obtain ⟨short, k⟩ := passes B j x I r L
  obtain ⟨σ, k⟩ := Option.ne_none_iff_exists'.1 k
  rw [Option.bind_some, L.aimed, Option.bind_some] at e₂
  dsimp only at e₂
  rw [responses_sum, plain_sum hT] at e₂
  rw [e₂.trans ((congrArg (fun z => given O ω _ msg _ (G.ρ.offset x + z)) (centre_cast short)).trans k)] at e₁
  exact given_ne k (e₁.symm.trans h)
theorem completes (G : Sharing) (D : Draws G) (η γ1 γ2 γ β) (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β) (gid S msg) :
    odds D (answer D) (honest D 1536 gid S msg) (Signed D 1536 S msg) = 1 := odds_one fun O F v e b c => by
  obtain ⟨-, hT, -, n, K, -⟩ := St.room
  refine gives hT e (fun _ _ => St.commit F _ _ _ _) ⟨(St.empty le_rfl).1, (St.empty le_rfl).2, n⟩ (fun B => ?_) (fun B j x I r L => ?_) c
  · obtain ⟨x, I, r, -, h⟩ := B.steady St ⟨0, n.trans K⟩
    exact ⟨_, fun n => by rw [h _ _ _ _ (notMem_empty _)]; rfl⟩
  have d l := Sh.draws v.a.2 _ _ (B.hY l j)
  have d' l := (d l).2.2 I _ _ (L.2.2 l)
  have s := size_total fun U => Sh.piece _ (mem_key e.1 U)
  obtain ⟨u, hu, near⟩ := sums G.ρ Sh.grids.1 v.a.2 x I (B.Y · j) r γ 0 0 0 Sh.grids.2.1 Sh.grids.2.2
    fun l => ⟨(d' l).1, fun p => ⟨(d l).2.1 p, (d' l).2.2 p⟩⟩
  simp only [sum_add_distrib, add_sub_cancel_right] at hu
  have hw : B.w j x I r = highBits u := hu
  have z o := size_response o (fun l => (d l).1) s.1
  have := Sh.sizes.2
  rw [hw]
  refine ⟨(z _).trans_lt (by omega), Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨?_, hint_of_near ?_, weight_le _⟩, rfl⟩⟩⟩
  · exact ((size_add_le _ _).trans (add_le_add (Sh.sizes.1 x) (z _))).trans_lt (by omega)
  · refine (gap_total v.a _ (G.ρ.offset x) (y := fun l => ((B.Y l j).1, (B.Y l j).2 + r l)) near (fun l => (d' l).2.1) s.2).trans_lt ?_
    rw [mul_add] at this; omega
/-- On the path of zeros, at a good matrix. -/
theorem zero_signs {ℓ} (F : Fit G smallChoice ℓ) (Z : ∀ A, ZeroPath D A) (J : 1 ≤ G.ρ.J) (room : Room (Books.empty : Books G.ρ) ∧ 0 < G.ρ.Q) (gid S msg) :
    0 < odds D (answer D) (honest D 55 gid S msg) fun v => (Good G.ρ smallChoice v.a.2 ∧ v.key.Passes v.checks ∧ ·) <$> Signed D 55 S msg v := by
  obtain ⟨A, good⟩ := exists_good F (show (1 / 2 ^ 200 : ℝ) < 1 by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by norm_num))
  obtain ⟨O, I₀, c₀, f, d, -, -, -, commits, run⟩ := zero_run (Z A) J
  refine odds_pos f d (0, A) (Z A).key fun v ea ek e b c => ?_
  obtain ⟨a, key, s, o, u⟩ := v
  dsimp only at ea ek
  subst ea ek
  obtain ⟨b, c', rfl⟩ := can_map.1 c
  obtain ⟨n, K, -⟩ := F.row.1.sizes
  refine ⟨good, passes_zero (Z A) _, gives F.sizes.1 e (fun _ _ => commits _ _ _) ⟨room.1, room.2, n⟩ (fun B => ?_) (fun B j x I r L => ?_) c'⟩
  · obtain ⟨x, -, -, -, h⟩ := (run _ rfl B).2 ⟨0, n.trans K⟩
    exact ⟨_, fun n => congrArg Option.isSome (h _ _ n (notMem_empty _))⟩
  obtain ⟨Y, k⟩ := run _ rfl B
  obtain ⟨x', -, w, one, -⟩ := k j
  obtain ⟨rfl, rfl, rfl⟩ := one _ _ _ L
  have t : total (Key.of 0 0 : Key G) = 0 := by simp only [total, piece_zero, nearest_zero, sum_const_zero]
  have hw : (0 : Vec 6 (ZMod 16)) = highBits 0 := funext fun p => by show 0 = useHint false 0; decide +kernel
  have z c : reached (.of (0, A) 0) c 0 = 0 := by
    have : scaleUp (high 0) = 0 := by simpa [show Common.low 0 = 0 from funext fun _ => rfl, modq_zero] using scaleUp_high_add_low 0
    simp only [reached, PK.of, this, modq_zero, app_zero, scale_zero, sub_zero]
  simp only [w, Y, t, image_zero, (Z A).offset, Pi.zero_apply, Prod.fst_zero, scale_zero, add_zero, sum_const_zero]
  rw [hw]
  refine ⟨by simp [size], Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨by simp [size], hint_of_near (by rw [z]; simp [size, centred]), ?_⟩, rfl⟩⟩⟩
  simp [combine, z, weight]

theorem signs' : Signs := by
  refine ⟨completes, fun C => ⟨toy_steady C, toy_short C, toy_two C⟩, fun m h1 h2 C G hG => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl
  · exact (zero_grid h2 C).imp fun D h => ⟨h.1, zero_signs (grid_fits h1 h2 C) h.2 le_rfl
      ⟨⟨show 0 + 2 ≤ 1024 by norm_num, grid_holds⟩, show 0 < 1024 by norm_num⟩⟩
  · exact (zero_stock h2 C).imp fun D h => ⟨h.1, zero_signs (stock_fits h1 h2 C) h.2 le_rfl
      ⟨⟨show 0 + 2 ≤ 1024 by norm_num, stock_holds⟩, show 0 < 1024 by norm_num⟩⟩
end RimeCapped.Any.Wit
