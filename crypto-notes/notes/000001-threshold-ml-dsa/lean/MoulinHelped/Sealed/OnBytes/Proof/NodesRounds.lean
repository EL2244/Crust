import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Proof.Packed.FlowCalm
/-! # The rounds of a batch

Echo sets lie among the parties, round 2 has no echo, and the echo committed of a packed batch is the message of round 18. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {O Q α β : Type} {R : Q → Type}

/-- Each message that is formed after n replies meets P n, and an end after n replies meets E n. -/
def Along (P : ℕ → Outgoing G O → Prop) (E : ℕ → β → Prop) : ℕ → PartySteps G O Q R β → Prop
  | n, .done b => E n b
  | _, .fail => True
  | n, .send m k => P n m ∧ ∀ r l, Along P E (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Along P E n (k y)
variable {P : ℕ → Outgoing G O → Prop}
theorem Along.bind {E : ℕ → α → Prop} {E' : ℕ → β → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} {n}
    (h : Along P E n p) (h' : ∀ m a, E m a → Along P E' m (f a)) : Along P E' n (p >>= f) := by
  show Along P E' n (p.bind f)
  induction p generalizing n with
  | done a => exact h' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem Along.imp {P' : ℕ → Outgoing G O → Prop} {E E' : ℕ → α → Prop} {p : PartySteps G O Q R α} {n} (h : Along P E n p)
    (u : ∀ n m, P n m → P' n m) (u' : ∀ n a, E n a → E' n a) : Along P' E' n p := by
  induction p generalizing n with
  | done a => exact u' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨u _ _ h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem along_require (p : Prop) (n) : Along P (fun m _ => m = n ∧ p) n (require p : PartySteps G O Q R _) := by
  unfold require; split
  exacts [⟨rfl, ‹_›⟩, trivial]
theorem along_fitted (s f x n) : Along P (fun m _ => m = n) n (fitted s f x : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f x
  exacts [trivial, rfl]
theorem along_exchange {m : Outgoing G O} {n} (h : P n m) : Along P (fun k _ => k = n + 1) n (exchange m : PartySteps G O Q R _) :=
  ⟨h, fun _ _ => rfl⟩
theorem along_listing {i s e x step n} (h : ∀ b, P n { body := b, echo := e, lists := i ∈ s, step := step }) :
    Along P (fun k _ => k = n + 1) n (listing i s e x step : PartySteps G O Q R _) := ⟨h _, fun _ _ => rfl⟩

variable (t : Task G) (i : Party G)
/-- A message before the commit point. -/
def Early (n : ℕ) (m : Outgoing G (PartyState G)) : Prop := m.echo ⊆ t.parties ∧ (n ≤ 1 → m.echo = ∅ ∧ m.lists = false) ∧ m.spread = false ∧
  (t.slots ≠ 0 → n ≤ 17 ∧ (m.step matches .commit ↔ n = 17))
/-- The commit point. -/
def Passes (n : ℕ) (_ : PrepResult G) : Prop := 3 ≤ n ∧ i ∈ t.holders ∧ (t.slots ≠ 0 → n = 18)
variable {t i}
theorem signers_sub : t.signers ⊆ t.parties := by
  unfold Task.signers; split
  · exact filter_subset _ _
  · exact empty_subset _
theorem holders_sub : t.holders ⊆ t.parties := by
  unfold Task.holders; split
  · refine union_subset signers_sub fun j m => ?_
    have := List.mem_of_mem_take (List.mem_toFinset.1 m)
    exact (mem_sdiff.1 ((mem_sort _).1 this)).1
  · exact fun _ m => m
theorem signers_holders : t.signers ⊆ t.holders := by
  unfold Task.holders; split
  exacts [subset_union_left, signers_sub]
theorem holders_plain (h : t.slots = 0) : t.holders = t.parties := by
  unfold Task.holders; split
  · cases h
  · rfl
theorem after_parties (b : t matches .batch ..) : t.afterCommit.parties = t.holders := by
  cases t with
  | batch S key K => rcases K with ⟨a, _ | k, w, T⟩ <;> rfl
  | _ => cases b
theorem after_signers : t.afterCommit.signers = t.signers := by
  cases t with
  | batch S key K =>
    rcases K with ⟨a, _ | k, w, T⟩
    · rfl
    · ext j
      exact ⟨fun m => mem_filter.2 ⟨holders_sub (mem_filter.1 m).1, (mem_filter.1 m).2⟩, fun m => mem_filter.2 ⟨signers_holders m, (mem_filter.1 m).2⟩⟩
  | _ => rfl
theorem dealers_sub (b : t matches .batch ..) : t.dealers.toFinset ⊆ t.parties := by
  cases t with
  | batch S key K => exact fun j m => holders_sub ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 m)))
  | _ => cases b
theorem packed_echo (hi : i ∈ t.parties) : Packed.echo t i ⊆ t.parties := by
  unfold Packed.echo; split
  exacts [fun _ m => m, by simpa]
private theorem quiet {n b} {l : Bool} (h : 2 ≤ n) (u : t.slots ≠ 0 → n ≤ 16) {e} (he : e ⊆ t.parties) :
    Early t n { body := b, echo := e, lists := l } :=
  ⟨he, fun c => by omega, rfl, fun c => ⟨by have := u c; omega, by have := u c; simp; omega⟩⟩
private theorem coin {n} (h : 2 ≤ n) (u : t.slots ≠ 0 → n ≤ 16) (x) : Along (Early t) (fun k _ => k = n + 1) n (openCoin t i x) :=
  (along_listing fun _ => quiet h u (empty_subset _)).bind fun _ _ e => e ▸ (along_fitted ..).bind fun _ _ e => e
theorem plain_shows (h : t.slots = 0) (Pl : Plan) (p : Program Affine β) : ∀ c seen m x n, 2 ≤ n →
    Along (Early t) (fun k _ => 2 ≤ k) n (Pl.openings t i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ e => e
  | fail => exact fun _ _ _ _ _ _ => trivial
  | step c k ih => exact fun _ _ _ _ n e => ⟨quiet e (fun c => (c h).elim) (empty_subset _), fun _ _ => ih _ _ _ _ _ _ (by omega)⟩
theorem plain_check (h : t.slots = 0) (Pl : Plan) (l m n) (e : 2 ≤ n) : Along (Early t) (fun k _ => 2 ≤ k) n (Pl.check t i l m) := by
  have u {k} : t.slots ≠ 0 → k ≤ 16 := fun c => (c h).elim
  have fold {k} (e : 2 ≤ k) (a b c) : Along (Early t) (fun j _ => j = k + 1) k (foldRound t i a b c) :=
    (along_exchange (quiet e u (empty_subset _))).bind fun _ _ e => e
  refine (coin e u _).bind fun _ _ e₁ => (fold (by omega) ..).bind fun _ _ e₂ => (coin (by omega) u _).bind fun _ _ e₃ =>
    (fold (by omega) ..).bind fun _ _ e₄ => (coin (by omega) u _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
    (along_listing fun _ => quiet (by omega) u fun _ m => m).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
    (along_require ..).bind fun _ _ e₉ => (along_fitted ..).bind fun _ _ e => ?_
  show 2 ≤ _; omega
theorem packed_shows (hi : i ∈ t.parties) (r : Broadcast G) (p : Program Affine β) : ∀ n seen u, 3 ≤ n → n ≤ 11 →
    Along (Early t) (fun k _ => k = 11) (n - 1) (Packed.openings t i r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih =>
    intro n seen u a b
    unfold Packed.openings
    split
    · refine ⟨quiet (by omega) (fun _ => by omega) (empty_subset _), fun _ _ => ?_⟩
      have := ih ((List.range c.length).map fun j => (0, Packed.out t n j)) (n + 1)
      rw [show n - 1 + 1 = n + 1 - 1 by omega]
      exact this _ _ (by omega) (by omega)
    · refine ⟨quiet (by omega) (fun _ => by omega) (packed_echo hi), fun _ _ => ?_⟩
      dsimp only
      split
      · show n - 1 + 1 = 11; omega
      · trivial
theorem packed_check (hi : i ∈ t.parties) (l l') : Along (Early t) (fun k _ => k = 17) 11 (Packed.check t i l l') := by
  have fold {k} (e : 2 ≤ k) (e' : k ≤ 16) (a b c d f g) : Along (Early t) (fun j _ => j = k + 1) k (Packed.foldRound t i a b c d f g) :=
    (along_exchange (quiet e (fun _ => e') (empty_subset _))).bind fun _ _ e => e
  refine (along_listing fun _ => quiet (by omega) (fun _ => by omega) (empty_subset _)).bind fun _ _ e₀ => (along_fitted ..).bind fun _ _ e₀' =>
    (along_require ..).bind fun _ _ e₁ => (fold (by omega) (by omega) ..).bind fun _ _ e₂ => (coin (by omega) (fun _ => by omega) _).bind fun _ _ e₃ =>
    (fold (by omega) (by omega) ..).bind fun _ _ e₄ => (coin (by omega) (fun _ => by omega) _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
    (along_listing fun _ => quiet (by omega) (fun _ => by omega) (packed_echo hi)).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
    (along_fitted ..).bind fun _ _ e₉ => (along_require ..).imp (fun _ _ a => a) fun _ _ e => ?_
  omega
/-- The steps of a party in a batch, from round 1 to the commit point. -/
theorem along_party (b : t matches .batch ..) (hi : i ∈ t.parties) : Along (Early t) (Passes t i) 0 (t.plan.party t i) := by
  have low {n b} (h : n ≤ 1) : Early t n { body := b } := ⟨empty_subset _, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => ⟨by omega, by simp; omega⟩⟩
  refine (along_exchange (low (by omega))).bind fun _ _ e => ?_
  subst e
  split
  · rename_i c
    refine (along_exchange (low le_rfl)).bind fun _ _ e₀ => (along_exchange (quiet (by omega) (fun _ => by omega) (packed_echo hi))).bind fun m _ e₁ =>
      (along_require ..).bind fun m' _ e₂ => ?_
    obtain rfl : m' = 4 - 1 := by omega
    refine (packed_shows hi _ _ 4 _ _ (by omega) (by omega)).bind fun _ _ e₃ => ?_
    subst e₃
    refine (packed_check hi ..).bind fun _ _ e₄ => ?_
    subst e₄
    refine (along_exchange ⟨packed_echo hi, fun _ => by omega, rfl, fun _ => ⟨le_rfl, by simp⟩⟩).bind fun _ _ e₅ =>
      (along_require ..).bind fun _ _ e₆ => ⟨by omega, e₆.2, fun _ => by omega⟩
  · rename_i c
    have c : t.slots = 0 := by simpa using c
    refine (along_exchange (low le_rfl)).bind fun _ _ e₀ => ?_
    rw [if_pos (by cases t <;> first | rfl | cases b)]
    refine (along_exchange (quiet (by omega) (fun u => (u c).elim) fun _ m => m)).bind fun _ _ e₁ => (along_require ..).bind fun _ _ e₂ =>
      (plain_shows c _ _ _ _ _ _ _ (by omega)).bind fun _ _ e₃ => (plain_check c _ _ _ _ e₃).bind fun _ _ e₄ =>
      (along_exchange ⟨fun _ m => m, fun _ => by omega, rfl, fun u => (u c).elim⟩).bind fun _ _ e₅ =>
      ⟨by omega, (holders_plain c).symm ▸ hi, fun u => (u c).elim⟩
/-- After the commit point each echo runs among the parties of the task, which are the holders. -/
def Late (t : Task G) (_ : ℕ) (m : Outgoing G OutputShares) : Prop := m.echo ⊆ t.parties ∧ ¬ m.step matches .commit
theorem late_batched (n x more) {step : Step} (h : ¬ step matches .commit) (k) :
    Along (Late t) (fun j _ => j = k + 2) k (openBatched t i n x more step) :=
  (along_exchange ⟨fun _ m => m, h⟩).bind fun _ _ e₁ => (along_fitted ..).bind fun _ _ e₂ =>
    (along_listing fun _ => ⟨fun _ m => m, by simp⟩).bind fun _ _ e₃ => (along_fitted ..).bind fun _ _ e₄ => by show _ = _; omega
/-- The load of the key has two rounds. -/
theorem along_load (key word told) (k) : Along (Late t) (fun j _ => j = k + 2) k (some <$> openMaskedKey t i key word told) :=
  Along.bind (E := fun j _ => j = k + 2) ((late_batched _ _ _ (by simp) k).bind fun _ _ e _ => e) fun _ _ e => e
end MoulinHelped.Sealed.OnBytes
