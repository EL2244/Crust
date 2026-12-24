import KeyMoves.Statement.EngineClaim

/-! # The limits of the claim on messages, checked

A late choice among names can empty the bound, the reduction as written reads a very large table, the gates ask more than `load`, and no place is packed. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Common Common.KeyOnly Finset Function Classical KeyMoves.OnEngine

/-- **A late choice among free names empties the bound.** An adversary makes `2N + 1` calls, all of the engine's hash: one under each of `N` names, one more whose
reply picks one of them, and `N` under this name. At all caps that it meets the last term is `14 N² / 2^256` or more. This is over `2^-94` at `N = 2^80` and over 1 at
`N = 2^127`. -/
def Spread : Prop := (∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) k most ε, Infinite T.Name → π.Ok C k most ε → 0 ≤ ε →
    ∀ w : Serving D g, w.1.origin = .first → ∀ N ≤ Fintype.card (π.at' w).F.Dg, ∃ A : π.Player Unit, A.Calls (fun _ => true) (2 * N + 1) ∧
      A.Calls (fun | .inr ⟨_, .engine (.hash _)⟩ => false | _ => true) 0 ∧ ∀ c e, Plan.Capped A c →
        Names (·.getRight?.map (·.1)) (∑ w ∈ ·, π.price k most ε c w ≤ e) A ∅ → 14 * N ^ 2 / 2 ^ 256 ≤ e) ∧
  (1 / 2 ^ 94 : ℝ) < 14 * (2 ^ 80) ^ 2 / 2 ^ 256 ∧ (1 : ℝ) < 14 * (2 ^ 127) ^ 2 / 2 ^ 256
/-- **The table of known streams is large.** At digests of 64 bytes the reduction makes `2^528` calls or more for it, on some path. -/
def Eager : Prop := ∀ (T : Sorts) (D : Design T) (g : ℕ) (π : Plan D g) z w (n : ℕ), 0 < (π.at' w).p.N → Fintype.card (π.at' w).F.Dg = 2 ^ 512 →
  (π.known z w univ.toList).Calls (fun _ => true) n → 2 ^ 528 ≤ n
/-- **Gates that stay shut.** `H₊` answers 0 under a key that has not served, and no party draws a salt before the birth. Under the premises no place is packed,
and `q` divides the number of strings. -/
def Shut : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) v pub w (s : π.Gates),
  (w ∉ s.served → ∀ κ l i, π.gates Q v pub (.inr ⟨w, .late (.plus κ l i)⟩) s = pure ((0, none), s)) ∧
  (¬ s.born → ∀ j, π.gates Q v pub (.inr ⟨w, .draw j⟩) s = pure (none, s)) ∧
  ∀ k most ε, π.Ok C k most ε → (∀ o : (π.at' w).F.Order, o.Fits → ∀ x, ((π.at' w).X.layout o).bundle x = none) ∧ Common.q ∣ Nat.card T.S

variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} (π : Plan D g)
/-- A call of the engine's hash under `w`. -/
def once (w : Serving D g) (k : (π.at' w).F.Dg → π.Player Unit) : π.Player Unit := .ask (.inr ⟨w, .engine (.hash (.name (.inr [])))⟩) k
/-- One call under each name of a list, and then `A`. -/
def calling (l : List (Serving D g)) (A : π.Player Unit) : π.Player Unit := l.foldr (fun w A => once π w fun _ => A) A
theorem calling_names {p} (A) : ∀ (l : List (Serving D g)) S, Names (·.getRight?.map (·.1)) p (calling π l A) S →
    Names (·.getRight?.map (·.1)) p A (S ∪ l.toFinset)
  | [], S, h => by rw [List.toFinset_nil, union_empty]; exact h
  | w :: l, S, h => by
    convert calling_names A l _ (h (Classical.arbitrary (π.at' w).F.Dg)) using 1
    ext; simp [or_assoc]
theorem calling_rest {o} (A) : ∀ (l : List (Serving D g)) (n : ℕ), (calling π l A).Calls o n → A.Calls o n
  | [], _, h => h
  | w :: l, _, h => (calling_rest A l _ (h.2 (Classical.arbitrary (π.at' w).F.Dg))).mono (Nat.sub_le ..)
theorem calling_under (w) : ∀ N n : ℕ,
    (calling π (.replicate N w) (pure ())).Calls (fun | .inr ⟨w', .engine (.hash _)⟩ => w' = w | _ => false) n → N ≤ n
  | 0, _, _ => Nat.zero_le _
  | N + 1, n, h => by
    have a := h.1
    have b := calling_under w N _ (h.2 (Classical.arbitrary (π.at' w).F.Dg))
    simp at a b; omega
theorem calling_all {A : π.Player Unit} {n} (h : A.Calls (fun _ => true) n) : ∀ l : List (Serving D g), (calling π l A).Calls (fun _ => true) (l.length + n)
  | [] => h.mono (by simp)
  | _ :: l => ⟨by simp; omega, fun _ => (calling_all h l).mono (by simp)⟩
theorem calling_only {A : π.Player Unit} (h : A.Calls (fun | .inr ⟨_, .engine (.hash _)⟩ => false | _ => true) 0) :
    ∀ l : List (Serving D g), (calling π l A).Calls (fun | .inr ⟨_, .engine (.hash _)⟩ => false | _ => true) 0
  | [] => h
  | _ :: l => ⟨le_rfl, fun _ => calling_only h l⟩
theorem names_infinite [Infinite T.Name] (w : Serving D g) (h : w.1.origin = .first) : Infinite (Serving D g) :=
  .of_injective (fun x : T.Name => (⟨{ w.1 with heard := x }, by
    obtain ⟨a, b, c, -⟩ := w.2; exact ⟨a, b, c, by simp only [h]⟩⟩ : Serving D g)) fun _ _ e => congrArg (·.1.heard) e
theorem card_field {k most ε} (ok : π.Ok C k most ε) (w) : Fintype.card (π.at' w).F.R.K = 2 ^ 256 := by
  have e := Fintype.card_of_bijective (ok.teams w).1.frame.coin
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← sq, show (256 : ℕ) ^ 64 = (2 ^ 256) ^ 2 by decide +kernel] at e
  exact (Nat.pow_left_injective (by decide) e).symm
theorem error_ge {p} (F : MoulinTables.Run.Frame p) (hK : Fintype.card F.R.K = 2 ^ 256) (k h m : ℕ) : h * (14 / 2 ^ 256 : ℝ) ≤ F.error k h m := by
  simp only [MoulinTables.Run.Frame.error, hK]
  have : (0 : ℝ) ≤ 1 / SeedEngine.residues F.words.check.Λ + 1 / SeedEngine.residues F.small.check.Λ := by positivity
  refine le_add_of_nonneg_of_le (by positivity) ?_
  gcongr
  · exact Nat.le_add_right _ _
  · push_cast; linarith
theorem spread : Spread := by
  refine ⟨fun T D C g π k most ε _ ok hε w hw N hN => ?_, by norm_num, by norm_num⟩
  have := names_infinite w hw
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (Serving D g) N
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α := S) (β := (π.at' w).F.Dg) (by rwa [Fintype.card_coe, hS])
  let pick : (π.at' w).F.Dg → Serving D g := extend i Subtype.val fun _ => w
  refine ⟨calling π S.toList (once π w fun r => calling π (.replicate N (pick r)) (pure ())), ?_, ?_, fun c e caps few => ?_⟩
  · refine (calling_all π (n := N + 1) ?_ _).mono (by rw [length_toList, hS]; omega)
    exact ⟨by simp, fun r => (calling_all π (A := pure ()) (n := 0) trivial _).mono (by simp)⟩
  · refine calling_only π ?_ _
    exact ⟨le_rfl, fun _ => calling_only π (A := pure ()) trivial _⟩
  have low (v) : ((c v).engine : ℝ) * (14 / 2 ^ 256) ≤ π.price k most ε c v :=
    (error_ge _ (card_field π ok v) k _ _).trans (le_add_of_nonneg_right (by positivity))
  have each (v) (hv : v ∈ S) : (N : ℝ) * (14 / 2 ^ 256) ≤ π.price k most ε c v := by
    have a := ((calling_rest π _ _ _ (caps.engine v)).2 (i ⟨v, hv⟩)).mono (Nat.sub_le ..)
    simp only [pick, i.injective.extend_apply] at a
    have : (N : ℝ) ≤ (c v).engine := by exact_mod_cast calling_under π v N _ a
    exact le_trans (by gcongr) (low v)
  refine le_trans ?_ (calling_names π _ _ _ (calling_names π _ _ _ few (Classical.arbitrary (π.at' w).F.Dg)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := S) (fun v hv => by simp [hv]) fun v _ _ => le_trans (by positivity) (low v))
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum S _ _ each)
  rw [hS, nsmul_eq_mul]; ring

theorem calls_unmap {Z : Type} {R : Z → Type} {α β : Type} (o : Z → Bool) (f : α → β) : ∀ (c : Prog Z R α) n, (f <$> c).Calls o n → c.Calls o n
  | .ret _, _, _ => trivial
  | .draw _ k, n, h => fun b => calls_unmap o f (k b) n (h b)
  | .ask _ k, _, h => ⟨h.1, fun r => calls_unmap o f (k r) _ (h.2 r)⟩
theorem known_calls (z w) : ∀ (l : List (π.at' w).G.Use) (n : ℕ), (π.known z w l).Calls (fun _ => true) n → l.length ≤ n
  | [], _, _ => Nat.zero_le _
  | u :: l, n, ⟨a, b⟩ => by
    have := known_calls z w l (n - 1) (by exact calls_unmap _ _ _ _ (b 0))
    simp at a ⊢; omega
theorem eager : Eager := fun T D g π z w n hN dg h => by
  refine le_trans ?_ (known_calls π z w _ n h)
  let j : (π.at' w).p.Party := ⟨0, hN⟩
  have := Fintype.card_le_of_injective (fun x : (π.at' w).F.Dg × ZMod (2 ^ 16) => (SeedEngine.Setting.Use.pad x.2 x.1 s(j, j) : (π.at' w).G.Use))
    (fun _ _ e => by injection e with a b; exact Prod.ext b a)
  rwa [Fintype.card_prod, dg, ZMod.card, ← pow_add, ← card_univ, ← length_toList] at this

theorem shut : Shut := fun T D C g π Q v pub w s => by
  refine ⟨fun h κ l i => ?_, fun h j => ?_, fun k most ε ok => ⟨fun o fits x => ?_, ?_⟩⟩
  · simp only [Plan.gates, Team.gate, if_neg h]; rfl
  · simp only [Plan.gates, Team.gate, h, false_and, if_false]
  · obtain ⟨J, -, -, -, fam, -⟩ := ok.teams w
    by_contra hb
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨⟨a, -, -, c⟩, -⟩ := (J.rules o fits).2.2.2.2.2.2.2.1 x b hb
    obtain ⟨O, sub, card, all⟩ := c _ Subset.rfl (Nat.le_add_right ..)
    have : (o.program ((π.at' w).X.layout o)).preparers ⊆ O := fun j hj => by
      by_contra n
      have := all j hj n
      change _ ∈ (π.at' w).F.family at this
      rw [fam] at this; exact notMem_empty _ this
    have := card_le_card this
    have := J.sets.1
    change 2 * (π.at' w).p.f + _ ≤ _ at a
    omega
  · let j : (π.at' w).p.Party := ⟨0, (ok.teams w).2.2.1 ▸ lt_of_lt_of_le (by decide) w.2.1.1.1⟩
    rw [Nat.card_congr (π.split w (.pad (.commit 0) s(j, j))), Nat.card_prod]
    refine Dvd.dvd.mul_right ?_ _
    change _ ∣ Nat.card (Vec 5 Fq × Vec 6 Fq)
    rw [Nat.card_prod, Nat.card_fun]
    exact Dvd.dvd.mul_right (Dvd.dvd.trans (by simp [Fq]) (dvd_pow_self _ (by simp))) _

end KeyMoves.Witness.Engine
