import Pingo.Game.Inner.Secrets.Strip
import Pingo.Game.Inner.Secrets.Lift
import Pingo.Game.Inner.Resample2
import Pingo.Game.Inner.Ledger.Legal
import Pingo.Game.Inner.Ledger.Merge
import Pingo.Seeds.Proof.Sharing

/-! # Pingo: no guess at a toss counts

The piece of `U*` under a label is unread until a signer outside `U*` sends its point. A right guess at the polynomial before that
call is a right guess at this piece. -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family}

/-- The hidden cells of tosses that no call has read. -/
def unread (C : Finset (Party Γ)) (l : Ledger Γ) : Set (Cell Γ × (Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ)) :=
  {x | ∃ lst, x.1 = .elem (.toss lst) ∧ ¬ l.Tossed C lst ∧ ∀ L ∈ (l.listed lst).bind l.layout, ∃ U, x.2 = .inl U ∧ U.1 = L.star C}
def tossPut (C : Finset (Party Γ)) (l : Ledger Γ) (v : Hid Γ) (s : St Γ) : St Γ := { s with hid := overlay₂ (unread C l) v s.hid }

variable {C : Finset (Party Γ)} {l : Ledger Γ}
theorem unread_mono {T p x a} (al : l.Allows C T p x) : unread C (⟨x, a⟩ :: l) ⊆ unread C l := by
  rintro _ ⟨lst, e, n, h⟩
  refine ⟨lst, e, fun ⟨pid, L, j, b, c, d, m⟩ => n ⟨pid, L, j, al.listed b, al.layout c, d, m.cons⟩, fun L m => h L ?_⟩
  obtain ⟨pid, b, c⟩ := Option.bind_eq_some_iff.1 m
  exact Option.bind_eq_some_iff.2 ⟨pid, al.listed b, al.layout c⟩
theorem unread_answer {x : Inner Γ} (a a' : x.Ans) : unread C (⟨x, a⟩ :: l) = unread C (⟨x, a'⟩ :: l) := by
  have e : listed (⟨x, a⟩ :: l) = listed (⟨x, a'⟩ :: l) := by cases x <;> rfl
  have e' : layout (⟨x, a⟩ :: l) = layout (⟨x, a'⟩ :: l) := by cases x <;> rfl
  simp only [unread, Tossed, e, e', has_cons]

variable (C) (key : KeyOnly.Public) (part : Parts Γ) (l)
theorem stage_five {x : Inner Γ} (hx : ∀ lst a, x ≠ .tryTurn lst a) (s : St Γ) :
    stage C key part 4 l x s = stage C key part 5 l x s := by
  cases x <;> first | rfl | exact (hx _ _ rfl).elim
theorem base_point {lst : Dig} {j : Place Γ} {a} (s : St Γ) {H : Hid Γ}
    (e : ∀ c p, (c, p) ∉ unread C (⟨.point lst j, a⟩ :: l) → H c p = s.hid c p) :
    base C key part l (.point lst j) { s with hid := H } = rehid H <$> base C key part l (.point lst j) s := by
  refine base_of_retape C key part l s H fun L m => ?_
  have m' : (l.listed lst).bind l.layout = some L := m
  simp only [truth, m', Option.elim_some, map_pure, retape]
  by_cases h : j ∈ L.star C
  · have : Γ.places.point (cellsAt (merge C L s.tapes H) L (.elem (.toss lst))) j =
        Γ.places.point (cellsAt (merge C L s.tapes s.hid) L (.elem (.toss lst))) j := by
      refine sum_congr rfl fun U u => ?_
      rw [cellsAt_merge, cellsAt_merge, e]
      rintro ⟨_, q, -, n⟩
      cases q
      obtain ⟨V, q, c⟩ := n L m'
      cases q; exact (mem_filter.1 u).2 (c ▸ h)
    simp only [this, h, not_true, if_false]
  · obtain ⟨pid, b, c⟩ := Option.bind_eq_some_iff.1 m'
    rw [cellsAt_merge_congr (H := H) (H' := s.hid) fun U => e _ _ ?_]
    rintro ⟨_, q, n, -⟩
    cases q; exact n ⟨pid, L, j, b, c, h, has_cons.2 (.inl rfl)⟩
theorem stage_unread {x : Inner Γ} {a} (s : St Γ) {H : Hid Γ} (e : ∀ c p, (c, p) ∉ unread C (⟨x, a⟩ :: l) → H c p = s.hid c p)
    (t : Fips) (F : (x.Ans × St Γ) × Fips → ℝ≥0∞) : mean (lawWith fipsRo (stage C key part 5 l x { s with hid := H }) t) F =
      mean (lawWith fipsRo (stage C key part 5 l x s) t) fun r => F (rehid H r.1, r.2) := by
  have pl : ∀ c, plain c → H c = s.hid c := fun c h => funext fun p => e c p fun ⟨_, q, _⟩ => by cases q; exact h
  by_cases hx : ∃ p b k j w, x = .cells p b k j w
  · obtain ⟨pid, b, k, j, w, rfl⟩ := hx
    have q : ∀ s, stage C key part 5 l (.cells pid b k j w) s = ((l.layout pid).elim (pure s) fun L =>
      sample (s.commit key part 5 L pid b k j w)) >>= fun s => (·, s) <$> sample (unif _) := fun _ => rfl
    simp only [q]
    rcases l.layout pid with _ | L
    · simp only [Option.elim_none, pure_bind, mean_lawWith_map]; rfl
    simp only [Option.elim_some, mean_lawWith_sample_seq, mean_lawWith_map, St.commit, Nat.reduceLT, if_true]
    rcases s.att pid b k j with _ | a
    · simp only [Option.elim_none, mean_pure']; rfl
    · simp only [Option.elim_some, mean_map']; rfl
  rw [← mean_lawWith_map]
  congr 2
  cases x
  case cells => exact (hx ⟨_, _, _, _, _, rfl⟩).elim
  case tryLeaf => rfl
  case tryGate => rfl
  case tryTurn => rfl
  case trySd => rfl
  case commit => rfl
  case gate => rfl
  case reply => rfl
  case read => exact base_read ..
  case point => exact base_point C l key part s e
  case prove ct k j =>
    have e : ∀ s, stage C key part 5 l (.prove ct k j) s = sample (unif Salt) >>= fun salt =>
      (fun r => (r.1.map fun y => (salt, y.2), r.2)) <$> base C key part l (.prove ct k j) s := fun _ => rfl
    simp only [e, base_plain C key part l (x := .prove ct k j) trivial s pl, map_bind, Functor.map_map]; rfl
  case opens ct j last =>
    have e : ∀ s, stage C key part 5 l (.opens ct j last) s = opens key part 5 l ct j last s := fun _ => rfl
    simp only [e, opens, Nat.reduceLT, if_true, map_elim, map_pure, map_bind, pure_bind]
    cases last <;> rfl
  all_goals exact base_plain C key part l (by trivial) s pl
theorem writes_toss : Writes C (tossPut (Γ := Γ) C) (Legal C) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, .nil, fun _ _ _ _ a h u => .cons a h u,
    fun T E G => by
      simpa only [mean_resample₂, tossPut] using mean_unif_resample₂ (unread C []) fun H => G { tapes := T, fair := E, hid := H }⟩
theorem toss_again {S : Set _} (h : S ⊆ unread C l) (s : St Γ) (G : St Γ → ℝ≥0∞) : mean (unif (Hid Γ)) (fun v => G (tossPut C l v s)) =
    mean (unif (Hid Γ)) fun v => mean (unif (Hid Γ)) fun v' => G { s with hid := overlay₂ S v' (tossPut C l v s).hid } := by
  have := mean_resample₂_resample₂ (unread C l) S s.hid fun H => G { s with hid := H }
  rw [Set.union_eq_self_of_subset_right h] at this
  simpa only [mean_resample₂, tossPut] using this.symm

theorem turns_at (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (D : Outer Γ (Bytes × Sig)) {g : ℕ} (hD : Law.Calls guesses D g) :
    runAt 4 C key part D ≤ runAt 5 C key part D + g * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine runAt_le_unread (writes_toss C) (by decide) (fun l s t x h al φ one => ?_) (fun l s _ => toss_again C l subset_rfl s)
    (fun l s t x h al φ => ?_) hD
  · by_cases hx : ∀ lst a, x ≠ .tryTurn lst a
    · simp only [stage_five C l key part hx]; exact le_self_add
    obtain ⟨lst, a, rfl⟩ : ∃ lst a, x = .tryTurn lst a := by simpa using hx
    have e4 : ∀ s, stage C key part 4 l (.tryTurn lst a) s = base C key part l (.tryTurn lst a) s := fun _ => rfl
    have e5 : ∀ s, stage C key part (4 + 1) l (.tryTurn lst a) s = pure ((), s) := fun _ => rfl
    simp only [e4, e5, mean_lawWith_pure]
    refine (mean_le_add_bad _ (g' := fun v => φ (((), tossPut C l v s), t)) (fun _ => mean_le_one _ one) (B := fun v =>
      ¬ l.Tossed C lst ∧ ∃ L ∈ (l.listed lst).bind l.layout, a = Seeds.coeffs Γ.places
        (cellsAt ((layoutFor l (.tryTurn lst a)).elim s.tapes ((tossPut C l v s).at C)) L (.elem (.toss lst))))
      fun v _ n => ?_).trans (add_le_add le_rfl ?_)
    · rw [base_wrong C key part l (x := .tryTurn lst a) (a := ()) (s := tossPut C l v s) (by simp only [truth]; rfl) n,
        mean_lawWith_pure]
    by_cases q : ¬ l.Tossed C lst ∧ ∃ L, L ∈ (l.listed lst).bind l.layout
    · obtain ⟨n, L, m⟩ := q
      have m' : layoutFor l (.tryTurn lst a) = some L := m
      have u : (Cell.elem (.toss lst), Sum.inl (starSet r few L)) ∈ unread C l :=
        ⟨lst, rfl, n, fun L' m' => ⟨_, rfl, by cases m.symm.trans m'; rfl⟩⟩
      have := mean_resample₂_guess u s.hid (fun H => a 0 - value fun U =>
        if U = starSet r few L then 0 else cellsAt (merge C L s.tapes H) L (.elem (.toss lst)) U) fun H v => by
          congr 2; funext U; split_ifs with c
          · rfl
          · rw [cellsAt_merge, cellsAt_merge, put_of_ne _ (by simpa using c)]
      rw [mean_resample₂] at this
      refine (mean_ind_mono _ ?_).trans (this.le.trans (by simp [guesses]))
      rintro v - ⟨-, L', e, c⟩
      cases m.symm.trans e
      rw [m'] at c
      rw [c, (Seeds.Proof.unread _ _ _ _ _ (starSet r few L)).2.1, value_split (starSet r few L)]
      exact (cellsAt_merge_hidden (hidden_starSet r few L) _).symm.trans (add_sub_cancel_left _ _).symm
    · exact ((mean_ind_eq_zero _ _).2 fun v _ ⟨n, L, e, _⟩ => q ⟨n, L, e⟩).le.trans zero_le
  · rw [toss_again C l (unread_mono (a := Classical.arbitrary _) al) s fun s => mean (lawWith fipsRo (stage C key part 5 l x s) t) φ]
    refine congrArg _ (funext fun v => ?_)
    rw [stage_unread C l key part (a := Classical.arbitrary _) (tossPut C l v s) (fun _ _ _ => rfl) t, mean_comm]
    refine congrArg _ (funext fun v' => ?_)
    simp only [unread_answer _ (Classical.arbitrary _), tossPut]
    exact stage_unread C l key part (a := Classical.arbitrary _) (tossPut C l v s) (fun _ _ n => overlay₂_of_not_mem _ _ n) t φ
theorem _root_.Pingo.Game.turns : Turns := Step.of_at (fun _ _ => by positivity) fun Γ C key part D N g f c => by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← ZMod.card prime]
  exact turns_at C key part f.row f.few D c.1
end Pingo.Game.Secrets
