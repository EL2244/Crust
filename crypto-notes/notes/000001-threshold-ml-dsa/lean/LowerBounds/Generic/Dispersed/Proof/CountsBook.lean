import LowerBounds.Generic.Dispersed.Proof.DispersalSpans
/-! # The calls that the replies make to the layer below -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Counting
open Classical Finset Function Common LowerBounds.Exact Dispersal
set_option linter.unusedSectionVars false

section
variable {Q α : Type} {R : Q → Type} {o : Q → Bool}
theorem each_sum {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (hf : ∀ i, (f i).Calls o (a i)) :
    (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (hf 0).bind_le (fun _ => (ih fun i => hf i.succ).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl
theorem spans_card {v : Q → Option Bytes} {n : ℕ} [∀ x, Nonempty (R x)] {p : Prog Q R α} {seen : Finset Bytes}
    (h : Spans v n p seen) : #seen ≤ n := by
  induction p generalizing seen with
  | ret a => exact h
  | draw l k ih => obtain ⟨b, -⟩ := l.support_nonempty; exact ih b (h b)
  | ask x k ih => exact (card_le_card subset_union_left).trans (ih (Classical.arbitrary _) (h _))
end

variable {S : Signer} {F : Type} [Field F] [Fintype F] {ω : Wrap S F} {β : Type}
instance (x : ω.Call) : Nonempty (ω.Reply x) := by cases x <;> exact ⟨none⟩

/-- One output, where `a` bounds the marked calls for cells and `b` marks the blocks. -/
theorem out_calls (o : ω.Low → Bool) (hide : Option ℕ) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) {msg : Bytes} {B : Finset (Fin ω.N)}
    (hm : ω.formed msg ∧ ω.Names B) (bk : ω.Book) (k : ω.Reply (.inl (msg, B)) × ω.Book → Prog ω.Low Wrap.Low.Ans β) {a b m : ℕ}
    (helper : ∀ e, o (.cell (.helper B e)) = false) (block : ∀ x, (o (.block x)).toNat ≤ b)
    (cells : (o (.cell (.wrap (S.rep pk msg)))).toNat + ∑ i, (o (.cell (.token i (S.rep pk msg, B)))).toNat ≤ a)
    (old : ∀ e, bk.kept (S.rep pk msg) = some e → ∀ y, (k (some (e.wrapped, y), { bk with seen := msg :: bk.seen })).Calls o m)
    (new : bk.kept (S.rep pk msg) = none → ∃ n, (o (.sign msg)).toNat + (if hide = some bk.count then 25 * b else 0) + n ≤ m ∧
      ∀ sg x y, (k (some (x, y), ⟨bk.count + 1, update bk.kept (S.rep pk msg) (some ⟨bk.count, msg, sg, x⟩),
        msg :: bk.seen, bk.given⟩)).Calls o n) :
    (ω.replies hide pk C (.inl (msg, B)) bk >>= k).Calls o (a + m) := by
  have one : ∀ x, (call (R := Wrap.Low.Ans) x).Calls o (o x).toNat := fun x => Prog.Calls.call x
  have hH : (each ω.extra fun e => (call (R := Wrap.Low.Ans) (.cell (.helper B e)) : Prog ω.Low _ (Key F))).Calls o 0 :=
    (Prog.Calls.each (a := 0) fun e => (one (.cell (.helper B e))).mono (by simp [helper e])).mono (by simp)
  have hT : (each ω.N fun i => (call (R := Wrap.Low.Ans) (.cell (.token i (S.rep pk msg, B))) : Prog ω.Low _ (Key F))).Calls o
      (∑ i, (o (.cell (.token i (S.rep pk msg, B)))).toNat) := each_sum fun i => one _
  have hB : (each 25 fun t => (call (R := Wrap.Low.Ans) (.block (S.rep pk msg, t)) : Prog ω.Low _ (Fin 136 → F))).Calls o (25 * b) :=
    Prog.Calls.each fun t => (one _).mono (block _)
  simp only [Wrap.replies, if_pos hm]
  by_cases h : hide = some ((bk.kept (S.rep pk msg)).elim bk.count (·.number))
  · simp only [if_pos h]
    rcases e : bk.kept (S.rep pk msg) with _ | en
    · obtain ⟨n, le, hn⟩ := new e
      rw [e] at h
      rw [if_pos (show hide = some bk.count from h)] at le
      simp only [bind_assoc, pure_bind, bind_map_left]
      refine hH.bind_le (fun y => (one (.sign msg)).bind fun sg => hB.bind fun _ => hn _ _ _) ?_
      omega
    · simp only [pure_bind, bind_map_left, bind_assoc]
      refine hH.bind_le (fun y => old en e y) ?_
      omega
  · simp only [if_neg h]
    rcases e : bk.kept (S.rep pk msg) with _ | en
    · obtain ⟨n, le, hn⟩ := new e
      simp only [bind_assoc, pure_bind, each_pure]
      refine (one (.cell (.wrap (S.rep pk msg)))).bind_le (fun _ => hT.bind fun _ => (one (.sign msg)).bind fun sg => hn _ _ _) ?_
      omega
    · simp only [bind_assoc, pure_bind]
      refine (one (.cell (.wrap (S.rep pk msg)))).bind_le (fun _ => hT.bind fun _ => old en e _) ?_
      omega

/-- One token. -/
theorem token_calls (o : ω.Low → Bool) (hide : Option ℕ) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (x : ω.Ask) (bk : ω.Book)
    (k : ω.Reply (.inr x) × ω.Book → Prog ω.Low Wrap.Low.Ans β) {a m : ℕ}
    (cell : ω.Gives C x → (o (.cell (.token x.1 (S.rep pk x.2.1, x.2.2)))).toNat ≤ a)
    (hk : ∀ t seen given, (k (t, { bk with seen := seen, given := given })).Calls o m) :
    (ω.replies hide pk C (.inr x) bk >>= k).Calls o (a + m) := by
  simp only [Wrap.replies]
  split_ifs with h
  · simp only [bind_assoc, pure_bind]
    exact ((Prog.Calls.call _).mono (cell h)).bind fun t => hk _ _ _
  · exact (hk none bk.seen bk.given).mono (Nat.le_add_left _ _)

def isSign : ω.Low → Bool | .sign _ => true | _ => false
def isBlock : ω.Low → Bool | .block _ => true | _ => false
def isMaster : ω.Low → Bool | .sign _ | .cell (.wrap _) => true | _ => false
def isToken (i : Fin ω.N) : ω.Low → Bool | .cell (.token i' _) => i' = i | _ => false

/-- Each value of `μ` is signed once. -/
theorem sign_calls (hide : Option ℕ) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) {n : ℕ} {α : Type} (p : Prog ω.Call ω.Reply α)
    (seen : Finset Bytes) (hp : Spans (ω.valueOf pk) n p seen) (bk : ω.Book) (inv : ∀ mu ∈ seen, bk.kept mu ≠ none) :
    (p.serve (ω.replies hide pk C) bk).Calls isSign (n - #seen) := by
  induction p using Prog.induction_do generalizing seen bk with
  | hp a => trivial
  | hs β l k ih => exact fun b => ih b seen (hp b) bk inv
  | hc x k ih =>
    rw [serve_seq, serve_call, ← zero_add (n - #seen)]
    have hp' : ∀ r, Spans (ω.valueOf pk) n (k r) (seen ∪ (ω.valueOf pk x).toFinset) := hp
    rcases x with ⟨msg, B⟩ | x
    · by_cases hm : ω.formed msg ∧ ω.Names B
      · simp only [Wrap.valueOf, if_pos hm, Option.toFinset_some, union_singleton] at hp'
        refine out_calls isSign hide pk C hm bk _ (b := 0) (fun _ => rfl) (fun _ => le_rfl) (by simp [isSign])
          (fun e he y => (ih _ _ (hp' _) _ fun mu hmu => ?_).mono (Nat.sub_le_sub_left (card_le_card (subset_insert _ _)) _))
          fun he => ⟨n - #(insert (S.rep pk msg) seen), ?_, fun sg x y => ih _ _ (hp' _) _ fun mu hmu => ?_⟩
        · rcases mem_insert.1 hmu with rfl | h
          exacts [by simp [he], inv mu h]
        · have := spans_card (hp' none)
          rw [card_insert_of_notMem fun h => inv _ h he] at this ⊢
          simp only [isSign, Bool.toNat_true, mul_zero, ite_self]
          omega
        · by_cases h : mu = S.rep pk msg
          · subst h; simp
          · simpa only [update_of_ne h] using inv mu ((mem_insert.1 hmu).resolve_left h)
      · simp only [Wrap.valueOf, if_neg hm, Option.toFinset_none, union_empty] at hp'
        simp only [Wrap.replies, if_neg hm, pure_bind, zero_add]
        exact ih _ _ (hp' _) _ inv
    · simp only [Wrap.valueOf, Option.toFinset_none, union_empty] at hp'
      exact token_calls isSign hide pk C x bk _ (fun _ => le_rfl) fun t _ _ => ih _ _ (hp' _) _ inv

/-- The blocks are asked once. -/
theorem block_calls (j : ℕ) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) {α : Type} (p : Prog ω.Call ω.Reply α) (bk : ω.Book) :
    (p.serve (ω.replies (some j) pk C) bk).Calls isBlock (if bk.count ≤ j then 25 else 0) := by
  induction p using Prog.induction_do generalizing bk with
  | hp a => trivial
  | hs β l k ih => exact fun b => ih b bk
  | hc x k ih =>
    rw [serve_seq, serve_call, ← zero_add (if bk.count ≤ j then 25 else 0)]
    rcases x with ⟨msg, B⟩ | x
    · by_cases hm : ω.formed msg ∧ ω.Names B
      · refine out_calls isBlock _ pk C hm bk _ (b := 1) (fun _ => rfl) (fun _ => le_rfl) (by simp [isBlock])
          (fun e he y => ih _ _) fun he => ⟨if bk.count + 1 ≤ j then 25 else 0, ?_, fun sg x y => ih _ _⟩
        simp only [isBlock, Bool.toNat_false, Option.some.injEq]
        split_ifs <;> omega
      · simp only [Wrap.replies, if_neg hm, pure_bind, zero_add]
        exact ih _ _
    · exact token_calls isBlock _ pk C x bk _ (fun _ => le_rfl) fun t _ _ => ih _ _

/-- An output reads `K'` at most twice, and a token does not read it. -/
theorem master_reply (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (x : ω.Call) (bk : ω.Book) :
    (ω.replies none pk C x bk).Calls isMaster (2 * x.isLeft.toNat) := by
  rw [← bind_pure (ω.replies none pk C x bk)]
  rcases x with ⟨msg, B⟩ | x
  · by_cases hm : ω.formed msg ∧ ω.Names B
    · exact out_calls isMaster _ pk C hm bk _ (a := 1) (b := 0) (m := 1) (fun _ => rfl) (fun _ => le_rfl) (by simp [isMaster])
        (fun _ _ _ => trivial) fun _ => ⟨0, by simp [isMaster], fun _ _ _ => trivial⟩
    · simp only [Wrap.replies, if_neg hm]; trivial
  · exact token_calls isMaster _ pk C x bk _ (a := 0) (m := 0) (fun _ => le_rfl) fun _ _ _ => trivial

/-- The calls for tokens that are answered. -/
def given (C : Finset (Fin ω.N)) : ω.Call → Bool | .inl _ => false | .inr x => ω.Gives C x
/-- An output or a token reads each token key at most once. -/
theorem token_reply (i : Fin ω.N) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (x : ω.Call) (bk : ω.Book) :
    (ω.replies none pk C x bk).Calls (isToken i) (1 * (x.isLeft || given C x).toNat) := by
  rw [← bind_pure (ω.replies none pk C x bk)]
  rcases x with ⟨msg, B⟩ | x
  · by_cases hm : ω.formed msg ∧ ω.Names B
    · refine out_calls (isToken i) _ pk C hm bk _ (a := 1) (b := 0) (m := 0) (fun _ => rfl) (fun _ => le_rfl) ?_
        (fun _ _ _ => trivial) fun _ => ⟨0, by simp [isToken], fun _ _ _ => trivial⟩
      simp only [isToken, Bool.toNat_false, zero_add]
      rw [sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
      simp
    · simp only [Wrap.replies, if_neg hm]; trivial
  · exact token_calls (isToken i) _ pk C x bk _ (m := 0) (fun h => by simpa [given, h] using Bool.toNat_le _) fun _ _ _ => trivial

end LowerBounds.Generic.Dispersed.Counting
