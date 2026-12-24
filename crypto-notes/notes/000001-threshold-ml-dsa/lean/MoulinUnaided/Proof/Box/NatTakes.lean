import MoulinUnaided.Proof.Box.FrameTape
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open MoulinUnaided.Box.Program (Takes)
variable {G : Setup} {S ι κ α β : Type} {n g m m' : ℕ} [Fintype ι] [Fintype κ]

def Program.Ends (Q : α → Prop) : Program S α → Prop
  | ret a => Q a
  | fresh _ _ k | mul _ _ _ _ k => ∀ v, (k v).Ends Q
  | tell _ _ _ k => ∀ v, (k v).Ends Q
  | need _ k => k.Ends Q
theorem Program.Ends.bind {Q : α → Prop} {Q' : β → Prop} {c : Program S α} {f : α → Program S β} (h : c.Ends Q)
    (hf : ∀ a, Q a → (f a).Ends Q') : (c >>= f).Ends Q' := by
  induction c with
  | ret a => exact hf a h
  | fresh ι i k ih => exact fun v => ih v (h v)
  | mul ι i x y k ih => exact fun v => ih v (h v)
  | tell ι i x k ih => exact fun v => ih v (h v)
  | need p k ih => exact ih h
theorem Program.ends_true (c : Program S α) : c.Ends fun _ => True := by
  induction c with
  | ret a => trivial
  | fresh ι i k ih => exact ih
  | mul ι i x y k ih => exact ih
  | tell ι i x k ih => exact ih
  | need p k ih => exact ih
theorem ends_bind {Q : β → Prop} {c : Program S α} {f : α → Program S β} (hf : ∀ a, (f a).Ends Q) : (c >>= f).Ends Q :=
  c.ends_true.bind fun a _ => hf a
theorem Program.Ends.out {Q : α → Prop} {c : Program S α} (h : c.Ends Q) (sup : ℕ → S) (view : ℕ → Fp) :
    ∀ u w a, c.out sup view u w = some a → Q a := by
  induction c with
  | ret a => intro _ _ _ e; cases e; exact h
  | fresh ι i k ih => exact fun _ _ => ih _ (h _) _ _
  | mul ι i x y k ih => exact fun _ _ => ih _ (h _) _ _
  | tell ι i x k ih => exact fun _ _ => ih _ (h _) _ _
  | need p k ih => intro u w a e; simp only [Program.out] at e; split_ifs at e; exact ih h u w a e
theorem Program.Ends.takes {Q : α → Prop} {c : Program S α} {f : α → Program S β} (hf : ∀ a, Q a → (f a).Takes m') :
    ∀ {m}, c.Ends Q → c.Takes m → (c >>= f).Takes (m + m') := by
  induction c with
  | ret a => exact fun e _ => (hf a e).mono (by omega)
  | fresh ι i k ih => exact fun e h => ⟨h.1.trans (by omega), fun v => (ih v (e v) (h.2 v)).mono (by have := h.1; omega)⟩
  | mul ι i x y k ih => exact fun e h => ⟨h.1.trans (by omega), fun v => (ih v (e v) (h.2 v)).mono (by have := h.1; omega)⟩
  | tell ι i x k ih => exact fun e h v => ih v (e v) (h v)
  | need p k ih => exact fun e h => ih e h

theorem takes_bind {c : Program S α} {f : α → Program S β} (hc : c.Takes m) (hf : ∀ a, (f a).Takes m') :
    (c >>= f).Takes (m + m') := Takes.bind hf hc
theorem takes_pure (a : α) : (pure a : Program S α).Takes 0 := trivial
theorem takes_map {c : Program S α} (f : α → β) (hc : c.Takes m) : (f <$> c).Takes m := takes_bind (m' := 0) hc fun _ => trivial
theorem takes_fresh (ι : Type) [Fintype ι] : (fresh ι : Program S _).Takes (Fintype.card ι) := ⟨le_rfl, fun _ => trivial⟩
theorem takes_mul (x y : ι → S) : (mul x y).Takes (Fintype.card ι) := ⟨le_rfl, fun _ => trivial⟩
theorem takes_tell (x : ι → S) : (open' x).Takes 0 := fun _ => trivial
theorem takes_need (p : Prop) : (need p : Program S _).Takes 0 := trivial
theorem takes_mulOne (x y : S) : (mulOne x y).Takes 1 := takes_map _ (takes_mul _ _)
theorem takes_tellOne (x : S) : (tellOne x).Takes 0 := takes_map _ (takes_tell _)
theorem takes_each : ∀ {n} {c : Fin n → Program S α}, (∀ i, (c i).Takes m) → (each n c).Takes (n * m)
  | 0, _, _ => trivial
  | _ + 1, _, h => Takes.mono (takes_bind (h 0) fun _ => takes_bind (takes_each fun i => h i.succ) fun _ => takes_pure _)
    (by rw [Nat.succ_mul]; omega)
theorem takes_rows (tie : κ → ι → Fp) (mask : κ → ι → S) :
    (rows tie mask).Takes (Fintype.card κ * 3 * (1 + Fintype.card ι)) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_pure _)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact le_of_eq (by ring))
theorem takes_untied (κ ι : Type) [Fintype κ] [Fintype ι] :
    (untied κ ι : Program S _).Takes (Fintype.card κ * (3 + 4 * Fintype.card ι)) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_rows _ _)
    (by simp only [Fintype.card_prod]; exact le_of_eq (by ring))

variable [AddCommGroup S]
theorem takes_joined : ∀ l : List (S × S), (joined l).Takes l.length ∧ (joined l).Ends (·.length ≤ l.length)
  | [] => ⟨trivial, le_rfl⟩
  | [_] => ⟨trivial, le_rfl⟩
  | x :: y :: l => by
    obtain ⟨h1, h2⟩ := takes_joined l
    have h3 (a : S × S) : ((a :: ·) <$> joined l).Ends (·.length ≤ (x :: y :: l).length) :=
      h2.bind fun _ h => Nat.succ_le_succ (Nat.le_succ_of_le h)
    rw [joined]
    refine ⟨Takes.mono (takes_bind (m' := 1 + l.length) (takes_mulOne _ _) fun a => ?_) (by simp; omega),
      ends_bind fun a => ?_⟩ <;> split_ifs
    · exact (takes_bind (takes_pure _) fun _ => takes_map _ h1).mono (by omega)
    · exact takes_bind (takes_mulOne _ _) fun _ => takes_map _ h1
    · exact h3 _
    · exact ends_bind fun _ => h3 _
theorem takes_rounds : ∀ (n : ℕ) (l : List (S × S)), l.length ≤ g → (rounds n l).Takes (n * g)
  | 0, _, _ => trivial
  | n + 1, l, h => Takes.mono (Program.Ends.takes (fun l' h' => takes_rounds n l' (le_trans h' h)) (takes_joined l).2
    (takes_joined l).1) (by rw [Nat.succ_mul]; omega)
omit [AddCommGroup S] in
theorem takes_join (A B : Finset (Fin 7)) (p : Finset (Fin 7) → S) : (join A B p).Takes 128 :=
  Takes.mono (takes_bind (takes_mul _ _) fun _ => takes_pure _)
    (by simpa using Fintype.card_subtype_le (Joins A B))
theorem takes_ties (v : κ → ι → S) : (ties v).Takes (Fintype.card κ * Fintype.card ι) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_tell _) fun _ => takes_pure _) (by simp)
theorem takes_tied (v : κ → ι → S) : (tied v).Takes (Fintype.card κ * (3 + 4 * Fintype.card ι)) :=
  Takes.mono (takes_bind (takes_ties _) fun _ => takes_rows _ _) (le_of_eq (by ring))
theorem takes_tiedBeside (v : κ → ι → S) (a : κ → Fin 3 → S) :
    (tiedBeside v a).Takes (Fintype.card κ * (12 + 4 * Fintype.card ι)) :=
  Takes.mono (takes_bind (takes_ties _) fun _ => takes_rows _ _)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; exact le_of_eq (by ring))
theorem takes_moving (base : Vec 5 S) : (conversion base).Takes 36005 :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_tiedBeside _ _) fun _ =>
    takes_bind (takes_untied _ _) fun _ => takes_pure _) (by simp)

variable [Module Fp S]
theorem takes_signs (ι : Type) [Fintype ι] : (signs ι : Program S _).Takes (2 * Fintype.card ι) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_bind (takes_tell _) fun _ =>
    takes_bind (takes_need _) fun _ => takes_pure _) (by omega)
theorem takes_trits (ι : Type) [Fintype ι] : (trits ι : Program S _).Takes (3 * Fintype.card ι) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_bind (takes_mul _ _) fun _ =>
    takes_bind (takes_tell _) fun _ => takes_bind (takes_need _) fun _ => takes_pure _) (by omega)
theorem takes_tags (tk : Fin 3 → S) (v : KeyVec S) : (tags tk v).Takes 8838 :=
  Takes.mono (takes_bind (takes_mul _ _) fun _ => takes_pure _) (by simp)
theorem takes_pairing (a b : Fp) (x y : Both S) : (pairing a b x y).Takes 2816 :=
  Takes.mono (takes_bind (takes_mul _ _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_pure _) (by simp)
theorem takes_dealing {t : ℕ} (ht : t ≤ 128) (g : Toss) (k : Auth S) : (dealing G t g k).Takes 749433 :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_fresh _) fun _ => takes_bind (takes_tell _) fun _ =>
    takes_pure _) (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega)
theorem takes_entering : (loading : Program S _).Takes 50085 :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_tags _ _) fun _ =>
    takes_bind (takes_tiedBeside _ _) fun _ => takes_pure _) (by simp)
theorem takes_covering : (covering : Program S _).Takes 3003 :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_ties _) fun _ => takes_rows _ _) (by simp)
theorem Setup.Ok.small (hG : G.Ok) (ρ : ℕ) : G.t ρ ≤ 128 :=
  (hG.2 ρ).2.2.1.trans (by cases G.cls ρ <;> decide)
theorem takes_handing (hG : G.Ok) (ρ : ℕ) (g : Toss) : (reshare G ρ g : Program S _).Takes (2 ^ 24) :=
  Takes.mono (takes_bind takes_entering fun _ => takes_bind (takes_dealing (hG.small ρ) _ _) fun _ =>
    takes_bind (takes_moving _) fun _ => takes_pure _) (by norm_num)

variable [One S]
theorem takes_bits (ι : Type) [Fintype ι] : (bits ι : Program S _).Takes (2 * Fintype.card ι) := takes_map _ (takes_signs ι)
theorem takes_num (g : ℕ) : (num g : Program S _).Takes (5 * g) :=
  Takes.mono (takes_bind (takes_bits _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_pure _) (by simp; omega)
omit [Module Fp S] in
theorem takes_less (x : Num g S) (k : ℕ) : (x.less k).Takes (5 * g) := takes_rounds 5 _ (by simp)
theorem takes_candidate : (candidate : Program S _).Takes 220 :=
  takes_bind (takes_num 22) fun x => takes_bind (takes_less x _) fun _ => takes_bind (takes_tellOne _) fun _ => takes_pure _
theorem takes_hot (x : Num 22 S) : x.hot.Takes 384 :=
  takes_bind (takes_bind (takes_bind (takes_join _ _ _) (takes_join _ _)) (takes_join _ _)) fun _ => takes_pure _
theorem takes_atMost (x : Num 22 S) (v : S) (cap : ℕ) : (x.atMost v cap).Takes 220 :=
  takes_bind (takes_tellOne _) fun _ => takes_bind (takes_less x _) fun _ => takes_bind (takes_less x _) fun _ => takes_pure _
attribute [local irreducible] trits signs bits Num.less num candidate pairing tied Num.hot untied covering conversion dealing tags
  Num.atMost each mul fresh open' need loading Takes
theorem takes_making (hG : G.Ok) (ρ : ℕ) (g : Toss) : (keygen G ρ g : Program S _).Takes (2 ^ 24) :=
  Takes.mono (takes_bind (takes_fresh _) fun _ => takes_bind (takes_dealing (hG.small ρ) _ _) fun _ =>
    takes_bind (takes_trits _) fun _ => takes_bind (takes_moving _) fun _ => takes_bind (takes_pairing _ _ _ _) fun _ =>
    takes_bind (takes_fresh _) fun _ => takes_bind (takes_tags _ _) fun _ => takes_bind (takes_each fun _ => takes_candidate)
    fun _ => takes_bind (takes_need _) fun _ => takes_bind (takes_mul _ _) fun _ => takes_bind (takes_atMost _ _ _) fun _ =>
    takes_bind (takes_atMost _ _ _) fun _ => takes_bind (takes_tied _) fun _ => takes_bind (takes_bits _) fun _ =>
    takes_bind (takes_tied _) fun _ => takes_bind (takes_tell _) fun _ => takes_pure _) (by simp)
theorem takes_block : (block : Program S _).Takes 518144 :=
  Takes.mono (takes_bind (takes_signs _) fun _ => takes_bind (takes_bits _) fun _ => takes_bind (takes_signs _) fun _ =>
    takes_bind (takes_mul _ _) fun _ => takes_mul _ _) (by simp)
theorem takes_noise : (noise : Program S _).Takes 3123 :=
  Takes.mono (takes_bind (takes_each fun _ => takes_num _) fun _ => takes_bind (takes_bits _) fun _ =>
    takes_bind (takes_each fun _ => takes_less _ _) fun _ => takes_pure _) (by simp)
attribute [local irreducible] noise block
theorem takes_trying (r : Proof.Row) (m : KeyVec S) (x : Both S) : (attempt r m x).Takes 26896 := by
  unfold attempt
  refine Takes.mono (takes_bind takes_noise fun _ => takes_bind takes_candidate fun a => takes_bind (m' := 23333)
    takes_candidate fun b => ?_) (by norm_num)
  rcases a.or b with _ | c
  · exact (takes_pure _).mono (Nat.zero_le _)
  exact Takes.mono (takes_bind (takes_pairing _ _ _ _) fun _ => takes_bind (takes_tied _) fun _ =>
    takes_bind (takes_hot c) fun _ => takes_bind (takes_tied _) fun _ => takes_bind (takes_untied _ _) fun _ =>
    takes_bind takes_covering fun _ => takes_pure _) (by simp)
attribute [local irreducible] attempt
theorem takes_batching (r : Proof.Row) (nb : ℕ) : (batch r nb : Program S _).Takes (2 ^ 24) := by
  unfold batch
  refine Takes.mono (takes_bind takes_entering fun e => takes_bind (takes_each (m := 625728) fun b => ?_)
    fun _ => takes_pure _) (by norm_num)
  split_ifs
  · exact takes_bind takes_block fun _ => takes_each fun _ => takes_trying _ _ _
  · exact (takes_pure _).mono (Nat.zero_le _)
end MoulinUnaided.Box
