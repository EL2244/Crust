import LowerBounds.Aggregate.Sets.Proof.Run
/-! # Proof of the bound on signer sets -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset Run
set_option exponentiation.threshold 600

instance {Ω A D W C G F : Type} [Nonempty Ω] [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F] :
    Nonempty (Coins Ω A D W C G F) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩⟩

theorem Pr_pick {F M : Type} [Fintype F] {pick : F → M} (h : Injective pick) (l : List M) {n : ℝ} (hl : (l.length : ℝ) ≤ n) :
    (Pr fun f => pick f ∈ l) ≤ n / Fintype.card F := by
  unfold Pr
  refine div_le_div_of_nonneg_right (le_trans ?_ hl) (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card_of_injOn pick (fun f hf => by simpa using hf) h.injOn).trans (List.toFinset_card_le l)

theorem Pr_hits {S D : Type} [Fintype S] [Fintype D] [Nonempty D] (sets : List S) (seen : List D) {a b : ℕ}
    (ha : sets.length ≤ a) (hb : seen.length ≤ b) : (Pr fun β : S → D => ∃ s ∈ sets, β s ∈ seen) ≤ a * b / Fintype.card D := by
  have hd : (Pr fun d : D => d ∈ seen) ≤ b / Fintype.card D := Pr_pick injective_id seen (by exact_mod_cast hb)
  have one : ∀ s, (Pr fun β : S → D => β s ∈ seen) ≤ b / Fintype.card D := fun s =>
    ((Lens.at (T := D) s).Pr_get fun d => d ∈ seen).le.trans hd
  have h1 := Pr_exists sets.toFinset fun s (β : S → D) => β s ∈ seen
  have h2 := sum_le_card_nsmul sets.toFinset _ _ fun s _ => one s
  refine (Pr_mono fun β ⟨s, h1, h2⟩ => ⟨s, List.mem_toFinset.2 h1, h2⟩).trans (h1.trans (h2.trans ?_))
  rw [nsmul_eq_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (List.toFinset_card_le _).trans ha) (by positivity)

variable {S M D W C G F : Type}
def lensG {Ω A : Type} : Lens (Coins Ω A D W C G F) G := ⟨fun z => z.g, fun z g => { z with g := g }, by simp, by simp, by simp⟩
def lensF {Ω A : Type} : Lens (Coins Ω A D W C G F) F := ⟨fun z => z.f, fun z f => { z with f := f }, by simp, by simp, by simp⟩
/-- All digests of one message, which the coins `g` and `f` name. -/
def column {Ω : Type} (c : G → F → M) : Lens (Coins Ω (S × M) D W C G F) (S → D) where
  get z s := z.μ (s, c z.g z.f)
  set z b := { z with μ := mix z.μ (c z.g z.f) [] b }
  get_set z b := by funext s; simp [mix]
  set_get z := by
    have : (mix z.μ (c z.g z.f) [] fun s => z.μ (s, c z.g z.f)) = z.μ := funext fun a => by
      unfold mix; split_ifs with h
      · rw [← h.1]
      · rfl
    simp only [this]
  set_set z b b' := by
    have : mix (mix z.μ (c z.g z.f) [] b) (c z.g z.f) [] b' = mix z.μ (c z.g z.f) [] b' := funext fun a => by
      unfold mix; split_ifs <;> rfl
    simp only [this]

/-- A run that never names the message `m` does not see the digests of `m`. -/
theorem unmix {O : Type} {H : D × W → C} {μ : S × M → D} {m : M} {b : S → D} (P : Run (S × M) D W C O)
    (h : m ∉ (P.inputs H (mix μ m [] b)).map Prod.snd) :
    P.eval H μ = P.eval H (mix μ m [] b) ∧ P.calls H μ = P.calls H (mix μ m [] b) :=
  P.congr (fun _ _ => rfl) fun a ha => (if_neg fun e => h (List.mem_map.2 ⟨a, mem_inputs ha, e.1⟩)).symm

namespace Combining
variable (A : Combining S M D W C) (msg : G → M) (pick : F → M) (z : Coins A.Ω (S × M) D W C G F)

def Early : Prop := msg z.g ∈ ((A.before z.ω).inputs z.H z.μ).map Prod.snd
def Named : Prop := pick z.f ∈ ((A.before z.ω).inputs z.H z.μ).map Prod.snd ++
  ((A.run msg z).inputs z.H z.μ).map Prod.snd ++ A.joined ((A.run msg z).eval z.H z.μ)
def Clashes : Prop := Clash z.H z.μ (msg z.g) (A.run msg z) [] ((A.before z.ω).heads z.H z.μ)
def Stale : Prop := ∃ s ∈ ((A.run msg z).inputs z.H z.μ).map Prod.fst,
  z.μ (s, pick z.f) ∈ (A.before z.ω).heads z.H z.μ ++ (A.run msg z).heads z.H z.μ
/-- The exchange of the two values of `H`. -/
def swapped (p : S × W) : Coins A.Ω (S × M) D W C G F :=
  { z with H := z.H ∘ Equiv.swap (z.μ (p.1, msg z.g), p.2) (z.μ (p.1, pick z.f), p.2) }
def pin (t : ℕ) : Option (S × W) := (redirect z.H z.μ (msg z.g) (pick z.f) (A.run msg z) [] t).2

theorem swapped_invol (p : S × W) : Involutive fun z : Coins A.Ω (S × M) D W C G F => A.swapped msg pick z p := fun z => by
  simp only [swapped, comp_assoc]
  rw [show (Equiv.swap _ _ ∘ Equiv.swap _ _ : D × W → D × W) = id from funext fun x => Equiv.swap_apply_self _ _ x]; rfl

variable [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F] {q₀ Q q n : ℕ} {ε : ℝ}
variable {A msg pick}

/-- An unserved set gives a forgery after the exchange. -/
theorem forges (h : A.Premises msg pick q₀ Q q n ε) {s w} (hc : A.Completed msg z s w) (hs : ¬ A.Served msg z s w)
    (h1 : ¬ A.Named msg pick z) (h2 : ¬ A.Clashes msg z) (h3 : ¬ A.Stale msg pick z) :
    ∃ t ∈ range q, ∃ p, A.pin msg pick (A.swapped msg pick z p) t = some p ∧ A.Forges msg pick (A.swapped msg pick z p) t := by
  obtain ⟨v1, v2⟩ := h.verified z s w hc
  have hin : s ∈ ((A.run msg z).inputs z.H z.μ).map Prod.fst := List.mem_map.2 ⟨_, mem_inputs v2, rfl⟩
  have star : z.μ (s, pick z.f) ∉ (A.before z.ω).heads z.H z.μ ++ (A.run msg z).heads z.H z.μ := fun e => h3 ⟨s, hin, e⟩
  obtain ⟨t, ht, e⟩ := redirect_eq (m' := pick z.f) (A.run msg z) (log := []) (h.corrupt _ _ _ _) (fun e => hs (.inl e))
    (fun e => hs (.inr e)) v1 (fun s' hs' e => distinct _ e h2 List.not_mem_nil List.not_mem_nil
      (hs'.resolve_left List.not_mem_nil) v2) (.inr ⟨[], _, List.not_mem_nil, h2, v2⟩)
  set z' := A.swapped msg pick z (s, w)
  have est : A.st z' = A.st z := ((A.before z.ω).congr (H := z.H) (μ := z.μ) (fun x hx => by
    refine congrArg z.H (Equiv.swap_apply_of_ne_of_ne (fun c => ?_) fun c => ?_)
    · exact not_seen _ h2 List.not_mem_nil v2 (by simpa [c] using mem_heads hx)
    · exact star (List.mem_append_left _ (by simpa [c] using mem_heads hx))) fun _ _ => rfl).1
  have erun : A.run msg z' = A.run msg z := by unfold run; rw [est]; rfl
  have eH : z'.H (z.μ (s, pick z.f), w) = z.H (z.μ (s, msg z.g), w) := congrArg z.H (Equiv.swap_apply_right _ _)
  have er := e z'.H (fun y hy ne => congrArg z.H (Equiv.swap_apply_of_ne_of_ne ne fun c =>
    star (List.mem_append_right _ (by simpa [c] using mem_heads hy)))) eH
  have er' : redirect z'.H z'.μ (msg z'.g) (pick z'.f) (A.run msg z') [] t =
      ((A.run msg z).eval z.H z.μ, some (s, w)) := by rw [erun]; exact er
  refine ⟨t, mem_range.2 ht, (s, w), by rw [pin, er'], s, w, by rw [er'], ?_, ?_⟩
  · obtain ⟨σ, o1, o2⟩ := hc
    exact ⟨σ, by rw [er']; exact o1, by rw [est]; exact eH ▸ o2⟩
  · rw [er']; exact fun c => h1 (List.mem_append_right _ c)

/-- One honest call serves one set. -/
theorem count_le (h : A.Premises msg pick q₀ Q q n ε) (hs : ∀ s w, A.Completed msg z s w → A.Served msg z s w)
    (h2 : ¬ A.Clashes msg z) : #{s | ∃ w, A.Completed msg z s w} ≤ ((A.run msg z).calls z.H z.μ).countP (·.1) := by
  have : ∀ s, (∃ w, A.Completed msg z s w) → ∃ c ∈ ((A.run msg z).calls z.H z.μ).filter (·.1),
      (∃ w, c.2 = .inl (z.μ (s, msg z.g), w)) ∨ c.2 = .inr (s, msg z.g) := fun s ⟨w, hw⟩ =>
    (hs s w hw).elim (fun e => ⟨_, List.mem_filter.2 ⟨e, rfl⟩, .inl ⟨w, rfl⟩⟩) fun e => ⟨_, List.mem_filter.2 ⟨e, rfl⟩, .inr rfl⟩
  choose c hc hc' using this
  have mem : ∀ s : {s // s ∈ ({s | ∃ w, A.Completed msg z s w} : Finset S)}, ∃ w, A.Completed msg z s.1 w := fun s => by
    have := s.2
    rw [mem_filter] at this
    exact this.2
  rw [List.countP_eq_length_filter, ← card_attach]
  refine (card_le_card_of_injOn (fun s => c s.1 (mem s)) (fun s _ => List.mem_toFinset.2 (hc _ _))
    fun s _ s' _ e => Subtype.ext ?_).trans (List.toFinset_card_le _)
  obtain ⟨w, hw⟩ := mem s
  obtain ⟨w', hw'⟩ := mem s'
  have a := hc' s.1 ⟨w, hw⟩
  have b := hc' s'.1 ⟨w', hw'⟩
  rw [show c s.1 ⟨w, hw⟩ = c s'.1 ⟨w', hw'⟩ from e] at a
  rcases a with ⟨_, a⟩ | a <;> rcases b with ⟨_, b⟩ | b <;> rw [a] at b
  · exact distinct _ (Prod.mk.inj (Sum.inl.inj b)).1 h2 List.not_mem_nil List.not_mem_nil (h.verified z _ w hw).2
      (h.verified z _ w' hw').2
  · cases b
  · cases b
  · exact congrArg Prod.fst (Sum.inr.inj b)

omit [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F] in
theorem short {O : Type} {P : Run (S × M) D W C O} {k : ℕ} (h : P.Within k) (H μ) :
    (P.inputs H μ).length ≤ k ∧ (P.heads H μ).length ≤ k :=
  ⟨(List.length_filterMap_le _ _).trans (P.length_pts h), (List.length_filterMap_le _ _).trans (P.length_pts h)⟩

variable [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F]
theorem Pr_early (hm : Injective msg) (h : A.Premises msg pick q₀ Q q n ε) :
    Pr (A.Early (F := F) msg) ≤ q₀ / Fintype.card G := (lensG (Ω := A.Ω)).Pr_le fun z =>
  (Pr_mono fun _ hb => hb).trans (Pr_pick hm (((A.before z.ω).inputs z.H z.μ).map Prod.snd) (by
    rw [List.length_map]; exact_mod_cast (short (h.before z.ω) z.H z.μ).1))

theorem Pr_named (hp : Injective pick) (h : A.Premises msg pick q₀ Q q n ε) :
    Pr (A.Named msg pick) ≤ (q₀ + Q + n) / Fintype.card F := (lensF (Ω := A.Ω)).Pr_le fun z =>
  (Pr_mono fun _ hb => hb).trans (Pr_pick hp (((A.before z.ω).inputs z.H z.μ).map Prod.snd ++
      ((A.run msg z).inputs z.H z.μ).map Prod.snd ++ A.joined ((A.run msg z).eval z.H z.μ)) (by
    have a1 := (short (h.before z.ω) z.H z.μ).1
    have a2 : ((A.run msg z).inputs z.H z.μ).length ≤ Q := (short (h.session _ _) z.H z.μ).1
    have a3 := h.joined ((A.run msg z).eval z.H z.μ)
    rw [List.length_append, List.length_append, List.length_map, List.length_map]
    exact_mod_cast add_le_add (add_le_add a1 a2) a3))

theorem Pr_clashes (h : A.Premises msg pick q₀ Q q n ε) :
    (Pr fun z : Coins A.Ω (S × M) D W C G F => ¬ A.Early msg z ∧ A.Clashes msg z) ≤
    Q * (q₀ + Q) / Fintype.card D := (column fun g _ => msg g).Pr_le fun z => by
  refine (Pr_mono fun b hb => ?_).trans ((Pr_clash (H := z.H) (m := msg z.g) (A.run msg z) z.μ []
    ((A.before z.ω).heads z.H z.μ) (h.session _ _)).trans ?_)
  · obtain ⟨e1, e2⟩ := unmix (A.before z.ω) hb.1
    have e1' : (A.before z.ω).eval z.H z.μ = (A.before z.ω).eval z.H (mix z.μ (msg z.g) [] b) := e1
    have e2' : (A.before z.ω).calls z.H z.μ = (A.before z.ω).calls z.H (mix z.μ (msg z.g) [] b) := e2
    unfold run st heads pts
    rw [e1', e2']; exact hb.2
  · gcongr; exact_mod_cast (short (h.before _) _ _).2

omit [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F] [Nonempty D] [Nonempty C]
  [Nonempty G] [Nonempty F] in
theorem stale_set (b : S → D) (hn : ¬ A.Named msg pick { z with μ := mix z.μ (pick z.f) [] b })
    (hs : A.Stale msg pick { z with μ := mix z.μ (pick z.f) [] b }) :
    ∃ s ∈ ((A.run msg z).inputs z.H z.μ).map Prod.fst, b s ∈ (A.before z.ω).heads z.H z.μ ++ (A.run msg z).heads z.H z.μ := by
  obtain ⟨e1, e2⟩ := unmix (A.before z.ω) fun e => hn (List.mem_append_left _ (List.mem_append_left _ e))
  have er : A.run msg { z with μ := mix z.μ (pick z.f) [] b } = A.run msg z := congrArg (A.session · (msg z.g)) e1.symm
  unfold Named at hn
  unfold Stale at hs
  rw [er] at hn hs
  obtain ⟨s, s1, s2⟩ := hs
  obtain ⟨-, e4⟩ := unmix (A.run msg z) fun e => hn (List.mem_append_left _ (List.mem_append_right _ e))
  have v : mix z.μ (pick z.f) [] b (s, pick z.f) = b s := if_pos ⟨rfl, List.not_mem_nil⟩
  refine ⟨s, ?_, ?_⟩
  · unfold inputs pts; rw [e4]; exact s1
  · unfold heads pts; rw [e2, e4, ← v]; exact s2

theorem Pr_stale (h : A.Premises msg pick q₀ Q q n ε) :
    (Pr fun z : Coins A.Ω (S × M) D W C G F => ¬ A.Named msg pick z ∧ A.Stale msg pick z) ≤
      Q * (q₀ + Q) / Fintype.card D := (column fun _ f => pick f).Pr_le fun z => by
  have a1 := (short (h.before z.ω) z.H z.μ).2
  have a2 : ((A.run msg z).inputs z.H z.μ).length ≤ Q ∧ ((A.run msg z).heads z.H z.μ).length ≤ Q := short (h.session _ _) _ _
  have := Pr_hits (((A.run msg z).inputs z.H z.μ).map Prod.fst)
    ((A.before z.ω).heads z.H z.μ ++ (A.run msg z).heads z.H z.μ) ((List.length_map _).trans_le a2.1)
    (List.length_append.trans_le (add_le_add a1 a2.2))
  rw [Nat.cast_add] at this
  exact (Pr_mono fun b hb => stale_set z b hb.1 hb.2).trans this

omit [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F] in
theorem Pr_forges (h : A.Premises msg pick q₀ Q q n ε) :
    (Pr fun z : Coins A.Ω (S × M) D W C G F => ∃ t ∈ range q, ∃ p,
    A.pin msg pick (A.swapped msg pick z p) t = some p ∧ A.Forges msg pick (A.swapped msg pick z p) t) ≤ q * ε := by
  refine (Pr_exists _ _).trans ((sum_le_card_nsmul _ _ ε fun t ht => ?_).trans (by simp))
  refine (Pr_mono fun z ⟨p, e⟩ => ⟨p, mem_univ p, e⟩).trans ((Pr_exists univ _).trans
    (le_trans ?_ (h.unforged t (mem_range.1 ht))))
  refine (sum_le_sum fun p _ => (Pr_bij (A.swapped_invol msg pick p).bijective
    fun z => A.pin msg pick z t = some p ∧ A.Forges msg pick z t).le).trans ?_
  simp only [Pr_eq_Ex]
  rw [← Ex_sum]
  refine Ex_mono fun z => ?_
  cases e : A.pin msg pick z t with
  | none => simp only [reduceCtorEq, false_and, if_false, sum_const_zero]; split_ifs <;> norm_num
  | some p => rw [sum_eq_single p (fun p' _ ne => by simp [ne.symm]) (by simp)]; simp

end Combining

open Combining in
theorem late_holds : Late := by
  intro S M D W C G F _ _ _ _ _ _ _ _ _ _ _ A msg pick q₀ Q q n ε hm hp h
  have b1 := Pr_early hm h
  have b2 := Pr_named hp h
  have b3 := Pr_clashes h
  have b4 := Pr_stale h
  have b5 := Pr_forges h
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans ((add_le_add b5 ((Pr_or _ _).trans (add_le_add b1
    ((Pr_or _ _).trans (add_le_add b2 ((Pr_or _ _).trans (add_le_add b3 b4))))))).trans (le_of_eq (by unfold error; ring))))
  by_contra c
  simp only [not_or, not_and] at c
  obtain ⟨c0, c1, c2, c3, c4⟩ := c
  rcases hz with ⟨s, w, a, b⟩ | hz
  · exact c0 (forges z h a b c2 (c3 c1) (c4 c2))
  · exact absurd hz (not_lt.2 (count_le z h (fun s w a => by_contra fun b => c0 (forges z h a b c2 (c3 c1) (c4 c2))) (c3 c1)))

theorem numbers_hold : Numbers := by
  intro q₀ Q q n ε h0 h1 h2
  have a : (q₀ : ℝ) ≤ 2 ^ 100 := by exact_mod_cast h0
  have b : (Q : ℝ) ≤ 2 ^ 100 := by exact_mod_cast h1
  have c : (n : ℝ) ≤ 2 ^ 100 := by exact_mod_cast h2
  unfold error
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ q * ε + 2 ^ 100 / 2 ^ 256 + (2 ^ 100 + 2 ^ 100 + 2 ^ 100) / 2 ^ 256 +
        2 * 2 ^ 100 * (2 ^ 100 + 2 ^ 100) / 2 ^ 512 := by gcongr
    _ ≤ _ := by rw [add_assoc, add_assoc]; exact add_le_add le_rfl (by norm_num)
end LowerBounds.Aggregate.Sets
