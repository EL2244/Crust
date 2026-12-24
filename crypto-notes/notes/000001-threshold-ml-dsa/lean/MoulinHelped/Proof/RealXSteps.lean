import MoulinHelped.Proof.LinkCountAll
import MoulinHelped.Proof.RealXRows
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count
open Common (Layer Game Nothing onBelow)
open Common.Hop (calls_add calls_le calls_one calls_sample)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

section
variable {Q' Q'' Z₀ : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
theorem calls_right_all {c : Q'' → Bool} {p : Prog (Q'' ⊕ Z₀) (Two R'' V₀) β} {n : ℕ} {Z₁ : Type} {V₁ : Z₁ → Type}
    (h : Law.Calls (Sum.elim c fun _ => true) p n) :
    Law.Calls (Sum.elim c fun _ => true) (right (Z₀ := Z₁) (V₀ := V₁) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with g | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem spends_serve_all {I' α' I'' α'' : Type} (L' : Layer I' R' α' I'' R'' α'') (c : Q'' → Bool) (w : Q' → ℕ) (w₀ : Z₀ → ℕ)
    (h₀ : ∀ z, 1 ≤ w₀ z) (hw : ∀ y t, Law.Calls (Sum.elim c fun _ => true) (L'.host y t) (w y)) :
    ∀ {f : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {n : ℕ} {P : β → Prop} (t : L'.σ),
      WSpends (Sum.elim w w₀) f n (fun a _ => P a) →
      Law.Spends (Sum.elim c fun _ => true) (f.serve (L'.inner V₀) t) n fun r _ => P r.1 := by
  intro f
  induction f with
  | ret a => intro n P t h; exact h
  | draw p k ih => intro n P t h; exact fun b hb => ih b t (h b hb)
  | ask y k ih =>
    intro n P t h
    obtain ⟨h1, h2⟩ := h
    rcases y with y | z
    · show Law.Spends _ ((right (L'.host y t)).bind fun r => (k r.1).serve (L'.inner V₀) r.2) n _
      rw [Law.spends_bind]
      exact Law.spends_of_calls (calls_right_all (hw y t)) h1 fun r m hm =>
        Pass.spends_up (ih r.1 r.2 (h2 r.1)) hm fun _ _ _ e _ => e
    · have hz := h₀ z
      simp only [Sum.elim_inr] at h1
      refine ⟨by simp; omega, fun v => ?_⟩
      have := spends_mono (ih v t (h2 v)) (show n - w₀ z ≤ n - 1 by omega)
      simpa [Prog.bind] using this
end

theorem wspends_map {Q : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R α} {n : ℕ} {P : β → ℕ → Prop} (f : α → β)
    (h : WSpends w p n fun a m => P (f a) m) : WSpends w (f <$> p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem wspends_of_calls {Q : Type} {R : Q → Type} {p : Prog Q R α} {n : ℕ} (a : ℕ) (h : Law.Calls (fun _ => true) p n) :
    WSpends (fun _ => a) p (a * n) fun _ _ => True := by
  induction p generalizing n with
  | ret x => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih =>
    obtain ⟨h1, h2⟩ := h
    have h1' : 1 ≤ n := by simpa using h1
    refine ⟨by nlinarith, fun r => ?_⟩
    have := ih r (h2 r)
    simp only [Bool.toNat_true] at this
    rwa [show a * n - a = a * (n - 1) by rw [Nat.mul_sub, Nat.mul_one]]
theorem calls_via_side {Q' Z : Type} {R' : Q' → Type} {V : Z → Type} (c : Q' → Bool) {p : Prog Z V β} {n : ℕ}
    (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim c fun _ => true) (p.via fun y => (.ask (.inr y) .ret : Prog (Q' ⊕ Z) (Two R' V) (V y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

variable (k : Kit G)
section
variable {c : Cell → Bool}
theorem each_calls {β : Type} (m : ℕ) {n : ℕ} (f : Fin m → Sh β) (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (each m f) (m * n) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    exact calls_le (n := n) (m := m * n) (h 0) (fun _ => calls_le (n := m * n) (m := 0) (ih _ fun i => h i.succ) (fun _ => trivial)
      (by omega)) (by rw [Nat.succ_mul]; omega)
theorem own1 (s : HiddenStore G) (x : Place) : Law.Calls c (s.own x) 1 := by
  dsimp only [HiddenStore.own]
  split
  · exact Law.calls_map.2 (calls_one _)
  · exact Law.calls_map.2 (calls_one _)
  · exact calls_one _
theorem ask1 (s : HiddenStore G) (f : Fun) : Law.Calls c (s.ask f) 1 := by
  cases f with
  | g w y =>
    dsimp only [HiddenStore.ask]
    split
    · exact own1 _ _
    · exact calls_one _
  | hash y => exact calls_one _
  | prf a b y => exact calls_one _
theorem prf1 (kind : Fin 3) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Law.Calls c (HiddenStore.prfAt kind e w y) 1 := by
  cases e <;> exact calls_one _
theorem gAt1 (s : HiddenStore G) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Law.Calls c (s.gAt e w y) 1 := by
  cases e with
  | inl n => exact own1 _ _
  | inr b => exact (ask1 s (.g (label w) (encode (b :: y))) :)
theorem draws1 (s : HiddenStore G) (x : Place) (h : Bool) : Law.Calls c (s.draws x h) 1 := by
  dsimp only [HiddenStore.draws]
  split
  · trivial
  · split_ifs
    · exact Law.calls_map.2 (own1 _ _)
    · exact Law.calls_map.2 (calls_sample _)
end
theorem shut_calls (s : HiddenStore G) (x : SecretCall G) : Law.Calls (fun _ => true) (s.answer k x) 8 := by
  cases x with
  | ask f => exact Law.calls_mono (Law.calls_map.2 (ask1 s f)) (by norm_num)
  | hash y => exact Law.calls_mono (Law.calls_map.2 (calls_one _)) (by norm_num)
  | hedge y n => trivial
  | source => trivial
  | nonce => exact Law.calls_map.2 (Law.calls_map.2 (calls_sample _))
  | seed => trivial
  | enc h =>
    cases h with
    | inl h =>
      dsimp only [HiddenStore.answer]
      split_ifs
      · exact Law.calls_map.2 (calls_sample _)
      · trivial
    | inr key => exact Law.calls_map.2 (calls_sample _)
  | pair h ct n x y =>
    dsimp only [HiddenStore.answer]
    refine Law.calls_map.2 ?_
    split
    · exact calls_le (n := 1) (m := 1) (prf1 _ _ _ _) (fun _ => calls_le (n := 1) (m := 0) (prf1 _ _ _ _) (fun _ => trivial) le_rfl)
        (by norm_num)
    · trivial
  | outside h ct y => exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
  | run n y =>
    dsimp only [HiddenStore.answer]
    refine Law.calls_map.2 ?_
    split
    · exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
    · trivial
  | tag n y => exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
  | check n y τ =>
    dsimp only [HiddenStore.answer]
    split_ifs
    · trivial
    · exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
  | commitHash n key y => exact Law.calls_mono (Law.calls_map.2 (gAt1 _ _ _ _)) (by norm_num)
  | onlinePad n y h =>
    dsimp only [HiddenStore.answer]
    rcases s.pairs.getD n (.inr []) with c | b
    · exact Law.calls_mono (draws1 _ _ _) (by norm_num)
    · exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
  | draws n x =>
    dsimp only [HiddenStore.answer]
    rcases x.input with _ | y
    · trivial
    · rcases s.names.getD n (.inr []) with c | b
      · exact Law.calls_mono (draws1 _ _ _) (by norm_num)
      · exact Law.calls_mono (Law.calls_map.2 (gAt1 _ _ _ _)) (by norm_num)
  | dither n y r =>
    dsimp only [HiddenStore.answer]
    split_ifs
    · exact Law.calls_map.2 (calls_sample _)
    · exact Law.calls_map.2 (Law.calls_mono (each_calls 8 _ fun _ => gAt1 _ _ _ _) (by norm_num))
  | wideMask => exact Law.calls_map.2 (calls_sample _)
  | disclose n l =>
    dsimp only [HiddenStore.answer]
    split
    · trivial
    · refine Law.calls_map.2 ?_
      rcases s.disclosed.lookup _ with _ | b
      · exact Law.calls_map.2 (calls_sample _)
      · trivial
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · dsimp only [HiddenStore.answer]
      rcases x.input with _ | y
      · trivial
      · rcases s.names.getD n (.inr []) with c | b
        · exact Law.calls_mono (Law.calls_map.2 (prf1 2 (.inl c) y.1 y.2)) (by norm_num)
        · exact Law.calls_mono (Law.calls_map.2 (gAt1 s (.inr b) y.1 y.2)) (by norm_num)
    · exact Law.calls_mono (Law.calls_map.2 (prf1 _ _ _ _)) (by norm_num)
theorem relay_marks (y : StepCall G ⊕ SecretCall G) (t : HiddenStore G) :
    Law.Calls (Sum.elim Move.isOra fun _ => true) ((relay k Win).host y t) 8 := by
  rcases y with (b | x)
  · cases b <;> exact ⟨(Bool.toNat_le _).trans (by norm_num), fun _ => trivial⟩
  · exact calls_via_side Move.isOra (shut_calls k t x)
theorem relay_moves (y : StepCall G ⊕ SecretCall G) (t : HiddenStore G) :
    Law.Calls (onBelow fun m => !Move.isOra m) ((relay k Win).host y t) 1 := by
  rcases y with (b | x)
  · cases b <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact Law.calls_mono (Linking.Count.calls_side _ _) (Nat.zero_le _)
abbrev low (k : Kit G) := (vault (G := G) true (Party G → Bytes) Win).comp (relay k Win)
theorem low_marks (y : Vault G) (t : (low k).σ) :
    Law.Calls (Sum.elim Move.isOra fun _ => true) ((low k).host y t) (8 * Count.weight y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_all (relay k Win) Move.isOra (fun _ => 8) (fun _ => 0) (fun z => z.elim)
    (relay_marks k) t.2 (P := fun _ => True) ?_))
  exact wspends_map _ (wspends_via (fun _ => 8) (wspends_of_calls 8 (vault_calls true y)))
theorem low_moves (y : Vault G) (t : (low k).σ) :
    Law.Calls (onBelow fun m => !Move.isOra m) ((low k).host y t) (Count.weight y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_inner (relay k Win) _ (fun _ => 1) (relay_moves k) t.2 (P := fun _ => True) ?_))
  have h := wspends_of_calls 1 (vault_calls (c := fun _ => true) true y)
  rw [Nat.one_mul] at h
  exact wspends_map _ (wspends_via (fun _ => 1) h)

theorem reducer_marks (hk : k.Ok) :
    (reducer k Win).Steps isOra (Sum.elim Move.isOra fun _ => true) (fun s => Count.Inv s.1) (2 ^ 40) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ _ m => nomatch m
  refine spends_serve_all (low k) Move.isOra (fun y => 8 * Count.weight y) (fun _ => 0) (fun z => z.elim) (low_marks k) s.2
    (wspends_via (fun y => 8 * Count.weight y) ((answer_costs hk.1 x o s.1 i).weigh _ 8 8 (2 ^ 19) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega

theorem reducer_moves (hk : k.Ok) :
    (reducer k Win).Steps isOra (onBelow fun m => !Move.isOra m) (fun s => Count.Inv s.1) (2 ^ 30) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ _ m => nomatch m
  refine spends_serve_inner (low k) _ Count.weight (low_moves k) s.2
    (wspends_via Count.weight ((answer_costs hk.1 x o s.1 i).weigh _ 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega

theorem reducer_steps : ReducerSteps := fun _ k hk => ⟨fun s => Count.Inv s.1, reducer_marks k hk, reducer_moves k hk⟩
end MoulinHelped.ByteMove
