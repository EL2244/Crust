import SeedEngine.Keyed.Proof.Keeps
/-! Tools for counts: two classes under an invariant, sums over keys, and distinct labels along a run. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal

section Tools
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type}

theorem calls_serve_two {o' : Q' → Bool} {o₁ o₂ : Q → Bool} {k m₁ m₂ : ℕ} {I : σ → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → (h x s).Calls o' ((o₁ x).toNat + k * (o₂ x).toNat))
    (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (h₁ : p.Calls o₁ m₁) (h₂ : p.Calls o₂ m₂)
    {s : σ} (hs : I s) : (p.serve h s).Calls o' (m₁ + k * m₂) := by
  have := calls_serve_inv (o' := o') (univ : Finset Bool) (fun b => if b then o₁ else o₂) (fun b => if b then 1 else k)
    (h := h) (fun x s i => by simpa using hh x s i) keep (p := p) (m := fun b => if b then m₁ else m₂)
    (fun b _ => by cases b <;> simpa) hs
  simpa using this

theorem calls_union {p : Prog Q R α} (o : ι → Q → Bool) (n : ι → ℕ) (B : Finset ι) (h : ∀ a ∈ B, p.Calls (o a) (n a)) :
    p.Calls (fun x => ∃ a ∈ B, o a x) (∑ a ∈ B, n a) := by
  induction B using Finset.induction_on with
  | empty => exact (Prog.Calls.none p _).of_le fun x => by simp
  | insert a B ha ih =>
    rw [sum_insert ha]
    exact ((h a (mem_insert_self _ _)).or (ih fun b hb => h b (mem_insert_of_mem hb))).of_le fun x => by simp

theorem calls_via_one {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {m : ℕ}
    (hg : ∀ x, (g x).Calls o' (o x).toNat) {p : Prog Q R α} (hp : p.Calls o m) : (p.via g).Calls o' m := by
  simpa using Prog.Calls.via (k := 1) (fun x => by simpa using hg x) hp
end Tools

section Labels
variable {O L α β : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop} {n : ℕ}

theorem distinct_map {p : Prog (O ⊕ L) (Two RO Y) α} (f : α → β) {t : Finset L} (h : Distinct long n p t) :
    Distinct long n (f <$> p) t := by
  induction p generalizing t with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- A first part that asks for long labels in B only. -/
theorem distinct_bind {p : Prog (O ⊕ L) (Two RO Y) α} {f : α → Prog (O ⊕ L) (Two RO Y) β} {B : Finset L} (hB : #B ≤ n)
    {Z : α → Prop} (hp : p.Calls (Sum.elim (fun _ => false) fun l => long l ∧ l ∉ B) 0) (hZ : Common.Leaves Z p)
    (hf : ∀ a, Z a → ∀ t ⊆ B, Distinct long n (f a) t) {t : Finset L} (ht : t ⊆ B) : Distinct long n (p >>= f) t := by
  induction p generalizing t with
  | ret a => exact hf a hZ t ht
  | draw l k ih => exact fun b => ih b (hp b) (hZ b) ht
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r (hp.2 r) (hZ r) ht
    · have z := hp.1
      have sub : (if long l then insert l t else t) ⊆ B := by
        split_ifs with e
        · refine insert_subset ?_ ht
          by_contra k
          simp [e, k] at z
        · exact ht
      exact ⟨(card_le_card sub).trans hB, fun r => ih r (by simpa using hp.2 r) (hZ r) sub⟩
end Labels

variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- The names of all runs and joins lie in B. -/
def Named (B : Finset G.Dg) (s : G.Real) : Prop :=
  (∀ i n L, Going (s.runs i n) L → L.view.rid ∈ B) ∧ ∀ i n y, s.joined i n = some y → y.2 ∈ B

theorem Named.step {B : Finset G.Dg} {s : G.Real} (hs : Named B s) {c : G.Call} {β : Type} {r : β × G.Real}
    (h : Stepped X c s r) : ∃ B', B ⊆ B' ∧ #B' ≤ #B + c.starts.toNat ∧ Named B' r.2 := by
  obtain ⟨ρ, h⟩ := h
  have sub : B ⊆ if c.starts then insert ρ B else B := by
    split_ifs
    exacts [subset_insert _ _, Subset.rfl]
  refine ⟨if c.starts then insert ρ B else B, sub, ?_, fun i n L e => ?_, fun i n y e => sub ?_⟩
  · cases c.starts
    exacts [le_rfl, card_insert_le _ _]
  · rcases h.runs i n L e with ⟨L₀, k, -, e₂⟩ | ⟨x, priv, rfl, -, -, e₂⟩
    · exact sub (e₂ ▸ hs.1 i n L₀ k)
    · exact e₂ ▸ mem_insert_self _ _
  · rcases h.joined i n y e with k | ⟨L, k, rfl⟩
    exacts [hs.2 i n y k, hs.1 i n L k]

/-- A step reads seeds under names in B only. -/
theorem asks_named {B : Finset G.Dg} {s : G.Real} (hs : Named B s) (c : G.Call) :
    (asks X c s).Calls (Sum.elim (fun _ => false) fun y => ∃ n U, y.2.2 = .seed n U ∧ n ∉ B) 0 :=
  asks_reads (fun _ => rfl) fun i P p h => reading_zero fun u _ hu => by
    simp only [Sum.elim_inr, decide_eq_false_iff_not, not_exists, not_and, not_not]
    rintro n U rfl
    cases h with
    | start rid hy k => simp at hu
    | join k =>
      rcases hu with hu | ⟨_, hu⟩
      · exact (show n = _ from hu) ▸ hs.1 _ _ _ (.inl k)
      · cases hu
    | reply v k e => exact (show n = v.rid from hu) ▸ e ▸ hs.1 _ _ _ (.inr k)
    | verdict k => exact (show n = _ from hu) ▸ hs.1 _ _ _ (.inr k)
    | peek k => obtain ⟨_, hu⟩ := hu; cases hu; exact hs.2 _ _ _ k

theorem asks_hashes' (hX : X.Shaped) {s : G.Real} (hs : Inv X s) (c : G.Call) :
    (asks X c s).Calls Sum.isLeft (((fun | .hash _ => true | _ => false : G.Call → Bool) c).toNat +
      (2 + (Fintype.card G.H + 1) * parts G.deep) *
        ((fun | .start .. | .join .. | .reply .. => true | _ => false : G.Call → Bool) c).toNat) := by
  have := asks_hashes hX hs c
  cases c <;> exact this

end SeedEngine.Keyed.Proof
