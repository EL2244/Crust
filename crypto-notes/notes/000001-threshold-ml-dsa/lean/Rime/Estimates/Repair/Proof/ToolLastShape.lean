import Rime.Estimates.Repair.Proof.ToolSpec
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {Q Q' G Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type}

theorem spends_down (ν : (z : Z) → PMF (V z)) {o : G → Bool} {t : Prog (G ⊕ Z) (Two RG V) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends (Sum.elim o fun _ => false) t n P) (T : Common.Side V) : Law.Spends o (down ν t T) n fun r m => P r.1 m := by
  induction t generalizing n T with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with g | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · have h2 := h.2; simp only [Sum.elim_inr, Bool.toNat_false, Nat.sub_zero] at h2
      cases e : T z with
      | some v => rw [down_some ν k e]; exact ih v (h2 v) T
      | none => rw [down_none ν k e]; exact fun v _ => ih v (h2 v) _
theorem spends_aside (ν : (z : Z) → PMF (V z)) {o : G → Bool} {t : Prog (G ⊕ Z) (Two RG V) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends (Sum.elim o fun _ => false) t n P) : Law.Spends o (aside ν t) n P := by
  rw [aside, serve_keeps, Law.spends_map]; exact spends_down ν h _
theorem calls_serve {o : Q → Bool} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c (h x s) (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) :
    Law.Calls c (p.serve h s) n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    refine Law.calls_bind.mpr (Law.spends_of_calls (hh x s) hp.1 fun r m hm => ?_)
    exact Law.calls_mono (ih r.1 (hp.2 r.1) r.2) hm
theorem spends_serve {o : Q → Bool} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (I : σ → ℕ → Prop)
    (hh : ∀ x s m k, I s m → (o x).toNat ≤ m → Law.Spends c (h x s) k fun r _ => I r.2 (m - (o x).toNat))
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) {s : σ} (hs : I s n) (k : ℕ) :
    Law.Spends c (p.serve h s) k fun r _ => ∃ m, I r.2 m := by
  induction p generalizing s n k with
  | ret a => exact ⟨n, hs⟩
  | draw p f ih => exact fun b hb => ih b (hp b hb) hs k
  | ask x f ih =>
    exact Law.spends_bind.mpr ((hh x s n k hs hp.1).imp fun r m hr => ih r.1 (hp.2 r.1) hr m)
theorem ret_bind' {Q : Type} {R : Q → Type} {α β : Type} (x : α) (f : α → Prog Q R β) : (Prog.ret x >>= f) = f x := rfl
theorem ask_bind' {Q : Type} {R : Q → Type} {α β : Type} (q : Q) (k : R q → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.ask q k >>= f) = Prog.ask q fun r => k r >>= f := rfl
theorem map_ret' {Q : Type} {R : Q → Type} {α β : Type} (x : α) (f : α → β) : (f <$> (Prog.ret x : Prog Q R α)) = Prog.ret (f x) := rfl
theorem map_ask' {Q : Type} {R : Q → Type} {α β : Type} (q : Q) (k : R q → Prog Q R α) (f : α → β) :
    (f <$> Prog.ask q k) = Prog.ask q fun r => f <$> k r := rfl
theorem pure_ret' {Q : Type} {R : Q → Type} {α : Type} (x : α) : (pure x : Prog Q R α) = Prog.ret x := rfl
variable {K : Kem} {L D : Type} {a b : ℕ}
theorem toLast_host (v j : ℕ) (x : Lasting K L D) (s : Book K L D × (K.EK × K.CT × Key) × Bool × Bool) :
    Law.Calls (Sum.elim (fun _ => true) fun _ => false) ((toLast K L D a b v j).host x s) (x matches .dec ..).toNat := by
  obtain ⟨s, y, c, f⟩ := s
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [toLast, serve]
  · split_ifs <;> simp [Law.Calls, pairOf, call, pure_ret', map_ret', map_ask', ret_bind', ask_bind']
  · rcases s.again l d with _ | z
    · split_ifs <;> simp [Law.Calls, pairOf, coins, call, pure_ret', map_ret', map_ask', ret_bind', ask_bind']
    · simp [Law.Calls, pure_ret']
  · by_cases g : l ∈ s.keys
    · rw [if_pos g]
      rcases s.given l ct with _ | z
      · by_cases h : s.keys.idxOf l = v
        · simp [h, Law.Calls, call, pure_ret', map_ret', map_ask']
        · simp [h, Law.Calls, pairOf, call, pure_ret', map_ret', map_ask']
      · simp [Law.Calls, pure_ret', map_ret']
    · rw [if_neg g]; simp [Law.Calls, pure_ret']
theorem calls_bind' {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} :
    Law.Calls o (p >>= f) n ↔ Law.Spends o p n fun a m => Law.Calls o (f a) m := Law.calls_bind
theorem spends_bind' {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    Law.Spends o (p >>= f) n P ↔ Law.Spends o p n fun a m => Law.Spends o (f a) m P := Law.spends_bind
theorem toLast_calls (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) {n : ℕ}
    (hB : Law.Calls (fun x => x matches .dec ..) (B ()) n) (y : K.EK × K.CT × Key) :
    Law.Calls (fun _ => true) ((toLast K L D a b v j).run B y) n := by
  rw [Law.calls_iff, Layer.run]
  refine spends_aside _ ?_
  rw [← Law.calls_iff]
  refine calls_bind'.mpr ?_
  exact calls_bind'.mpr (Law.spends_of_calls (calls_serve (toLast_host (a := a) (b := b) v j) hB _) le_rfl fun r m _ => trivial)
theorem met_length (s : Book K L D) (l : L) : (s.met l).length ≤ s.count l + s.seen.length := by
  simp only [Book.met, Book.count, List.length_append, List.length_map, List.countP_eq_length_filter]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _
def isDec (x : Lasting K L D) : Bool := x matches .dec ..
theorem toSlip_host (v j n : ℕ) (x : Lasting K L D) (s : Book K L D × Dig × List K.CT) (m k : ℕ)
    (hs : s.2.2.length ≤ b + (n - m) ∧ s.1.seen.length ≤ n - m ∧ m ≤ n) (hm : (isDec x).toNat ≤ m) :
    Law.Spends (Sum.elim (fun _ => false) fun _ => false) ((toSlip K L D a b v j).host x s) k fun r _ =>
      r.2.2.2.length ≤ b + (n - (m - (isDec x).toNat)) ∧
        r.2.1.seen.length ≤ n - (m - (isDec x).toNat) ∧ m - (isDec x).toNat ≤ n := by
  obtain ⟨s, y, c⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  dsimp only at h1 h2 h3
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [isDec, toSlip, serve, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero] at hm ⊢
  · split_ifs <;> simp [Law.Spends, pairOf, call, pure_ret', map_ret', map_ask', ret_bind', ask_bind', Book.add, h1, h2, h3]
  · rcases s.again l d with _ | z
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · rw [if_pos g]
        have hl : (s.met l).length ≤ b + (n - m) := by have := met_length s l; omega
        split_ifs <;> simp [Law.Spends, pairOf, coins, call, pure_ret', map_ret', map_ask', ret_bind', ask_bind', h1, h2,
          h3, hl]
      · rw [if_neg g]; simp [Law.Spends, pure_ret', h1, h2, h3]
    · simp [Law.Spends, pure_ret', h1, h2, h3]
  · split_ifs <;> simp [Law.Spends, pairOf, call, pure_ret', map_ret', map_ask', ret_bind', ask_bind'] <;> omega
theorem toSlip_list (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) {n : ℕ}
    (hB : Law.Calls (fun x => x matches .dec ..) (B ()) n) (x : Dig) :
    Law.Spends (fun _ => false) ((toSlip K L D a b v j).run B x) 0 fun l _ => l.length ≤ b + n := by
  rw [Layer.run]
  refine spends_aside _ (spends_bind'.mpr ?_)
  exact spends_bind'.mpr ((spends_serve (fun s m => s.2.2.length ≤ b + (n - m) ∧ s.1.seen.length ≤ n - m ∧ m ≤ n)
    (o := isDec) (fun x s m k hs hm => toSlip_host (a := a) (b := b) v j n x s m k hs hm) hB (s := (⟨[], [], []⟩, x, []))
    ⟨by simp, by simp, le_rfl⟩ 0).imp fun r m h => by
      obtain ⟨m', h1, -, -⟩ := h; show r.2.2.2.length ≤ b + n; omega)
end Rime.Estimates.Repair.Last
