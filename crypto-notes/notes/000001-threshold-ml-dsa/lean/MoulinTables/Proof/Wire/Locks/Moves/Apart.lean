import MoulinTables.Proof.Wire.Locks.Moves.Tails

/-! # The message of the keeper apart -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B B' : Board R} {K K' : Cells R}
  {I I₂ : View p → Option (Inner R)} {S : Side R} {v : View p} {s : Secrets R} {j : p.Party} {J : Job R}

/-- The terms with the entries `c` in the clear and `x` in bodies. -/
def terms (v : View p) (c : Terms R) (x : Inner R) : Terms R := Sums.keep v (c.1, c.2.1, c.2.2.1, x)
theorem body_terms (c : Terms R) (x : Inner R) {i : Fin 16} {k} (r : Released v i) (hk : k ∈ v.list.signers) : bodyOf (terms v c x) i k = x i k :=
  if_pos ⟨r, hk⟩
/-- The covered terms and the stream, from a spare value and the true stream. -/
def reshuffle (T : Finset p.Party) (X : Inner R) : Inner R × (Fin 16 → (p.Party → R.K) × Vec 5 Fq) ≃ Inner R × (Fin 16 → (p.Party → R.K) × Vec 5 Fq) where
  toFun x := (fun i k => if k ∈ T then X i k + (x.2 i).1 k else x.1 i k, fun i => (fun k => if k ∈ T then x.1 i k else (x.2 i).1 k, (x.2 i).2))
  invFun x := (fun i k => if k ∈ T then (x.2 i).1 k else x.1 i k, fun i => (fun k => if k ∈ T then x.1 i k - X i k else (x.2 i).1 k, (x.2 i).2))
  left_inv x := by ext i k <;> [skip; skip; rfl] <;> dsimp only <;> split_ifs <;> simp
  right_inv x := by ext i k <;> [skip; skip; rfl] <;> dsimp only <;> split_ifs <;> simp

theorem Tied.apart (F : Fine (R := R) C C' ε) (h : Tied C C' B B' S.opened K K' I) (a : B.Allows C (.send j (.step v) J)) (hs : Has K v s)
    (ap : Apart C' v.list.signers j) (c : Terms R) (X : Inner R) (hI : ∀ v', v' ≠ v → I₂ v' = I v')
    (hI' : ¬ v.list.signers \ C ⊆ insert j (B.who (.step v)) → I₂ v = some X)
    (sum : v.list.signers \ C ⊆ insert j (B.who (.step v)) → ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers →
      bodyOf (J.total C C' s (.step v) - theirs C C' J s v - ∑ l ∈ v.list.signers \ C, update (B.sent (.step v)) j (terms v c X) l) i k = 0) :
    Coupled (Ends C C' B B' j (.step v) J I₂) 1 0 (lawWith (host C') (padTail C C' J B.toNotes s j (.step v) (terms v c X)) (S, K))
      ((unif (Inner R)).bind fun y => lawWith (host C') (tail C C' J (J.notes C B'.toNotes (.step v)) s j (.step v) (terms v c y)) (S, K')) := by
  have hj := (Apart.honest F ap).2
  have old (y : Spot p) (hy : ∃ i, y = .body v i j ∨ y = .lock v i j) : K (.spot y) = K' (.spot y) :=
    h.spots y fun c => by obtain ⟨i, rfl | rfl⟩ := hy <;> exact a.2.1 c.2.1
  have fresh (i : Fin 16) (r : Released v i) : K (.spot (.body v i j)) = none := by_contra fun n =>
    (h.reached _ n).elim a.2.1 fun o => not_complete a (h.inv.formed a).2 (h.inv.of_chain (.inr a) (mem_sdiff.1 ap.1).1 r o).1
  obtain ⟨T, e, hT⟩ := locks_fresh (s := s) h a hj
  choose T₂ e₂ hT₂ using fun l => streams_fresh (J := J) (s := s) (S := S) (K := T l) hj fun i r => ((hT l).2.1 _ (by simp)).trans (fresh i r)
  obtain ⟨T', e', hT'⟩ := streams_fresh (J := J) (s := s) (S := S) (K := K') hj fun i r => (old _ ⟨i, .inl rfl⟩).symm.trans (fresh i r)
  intro φ φ' h1 hφ
  simp only [padTail, tail_eq, lockedOr, if_neg hj, pure_bind, mean_bind, mean_lawWith_seq, mean_lawWith_sample, e, e₂, e', mean_map, one_mul, add_zero]
  refine mean_three (reshuffle v.list.signers X) (fun i : Fin 16 => J.setting.response C' v J.values i j) fun l r b => ?_
  obtain ⟨t₁, t₂, t₃⟩ := hT l
  obtain ⟨u₁, u₂, u₃⟩ := hT₂ l b
  obtain ⟨w₁, w₂, w₃⟩ := hT' (reshuffle v.list.signers X (r, b)).2
  obtain ⟨N, law, rel⟩ := Tied.close (m := terms v c X) (m' := terms v c (reshuffle v.list.signers X (r, b)).1) (I₂ := I₂) (K₂ := T₂ l b)
    (K₂' := T' (reshuffle v.list.signers X (r, b)).2) (z := fun i : Fin 16 => if Released v i then J.setting.response C' v J.values i j + l i else 0) F h a
    (hs.mono fun c _ x hx => u₃ c x (t₃ c x hx))
    (fun c hc => (u₂ c fun i _ e => by subst e; exact hc).trans ((t₂ c fun i _ e => by subst e; exact hc).trans
      ((h.plain c hc).trans (w₂ c fun i _ e => by subst e; exact hc).symm)))
    (fun c x hx => u₃ c x (t₃ c x hx)) w₃
    (fun y n => ⟨(u₂ _ fun i _ e => (n i).1 (Cell.spot.inj e).symm).trans (t₂ _ fun i _ e => (n i).2 (Cell.spot.inj e).symm),
      w₂ _ fun i _ e => (n i).1 (Cell.spot.inj e).symm⟩)
    (fun i n => (u₂ _ fun k r e => n ⟨ap, by cases e; exact r⟩).trans ((t₂ _ (by simp)).trans ((old _ ⟨i, .inl rfl⟩).trans
      (w₂ _ fun k r e => n ⟨ap, by cases e; exact r⟩).symm)))
    (fun i n => (u₂ _ (by simp)).trans ((t₂ _ fun k r e => n ⟨hj, by cases e; exact r⟩).trans ((old _ ⟨i, .inr rfl⟩).trans (w₂ _ (by simp)).symm)))
    (fun n => absurd ap n) ⟨_, rfl⟩ (fun _ i r => by rw [u₃ _ _ (t₁ i r), if_pos r]; simp)
    (fun _ i rl => ⟨_, _, u₁ i rl, w₁ i rl, rfl, fun k => by
      split_ifs with hk
      · rw [body_terms _ _ rl hk, body_terms _ _ rl hk]; simp [reshuffle, hk]
      · simp [reshuffle, hk]⟩) hI
    (fun n g ap' => by
      obtain rfl := Apart.unique ap ap'
      exact ⟨fun w => absurd (mem_insert_self ..) w, fun _ => ⟨X, hI' n, fun i k r hk => by rw [update_self, body_terms _ _ r hk]⟩⟩) sum
  rw [padEnd, lockEnd, mean_lawWith_seq, mean_lawWith_seq, opening_law]
  erw [law]
  rw [mean_pure, mean_pure, mean_lawWith_pure, mean_lawWith_pure, if_pos ⟨v, rfl, ap⟩]
  refine hφ _ _ ⟨Prod.ext ?_ rfl, rfl, rel⟩
  refine Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext (add_zero _) (funext fun i => funext fun k => ?_)))
  show (if _ then X i k else 0) + (if _ then _ else 0) = if _ then _ else 0
  split_ifs with r
  · simp [reshuffle, r.2]
  · exact add_zero _

end MoulinTables.Wire.Locks
