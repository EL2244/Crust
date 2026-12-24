-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.LinkShape`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreEarly
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreFol
open MoulinHelped.Adaptive.Packed
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Moulin.Engine (nth)
variable {G : Setup} {β γ : Type} {t : Task G} {i : Party G} {past : List (Broadcast G)}
variable {ok : List (Broadcast G) → ℕ → Outgoing G (PartyState G) → Prop} {fin : List (Broadcast G) → ℕ → γ → Prop}
attribute [local instance] noBad

abbrev FolE (ok : List (Broadcast G) → ℕ → Outgoing G (PartyState G) → Prop) (fin : List (Broadcast G) → ℕ → γ → Prop) (p : PreCommit G γ)
    (past : List (Broadcast G)) : Prop := Fol ok (fun _ => True) (fun _ _ => True) fin p past 0
theorem fol_coin {x} {f : _ → PreCommit G γ} (u : ∀ s : Outgoing G (PartyState G), s.echo = ∅ → ok past 0 s) (h : ∀ r v, FolE ok fin (f v) (r :: past)) :
    FolE ok fin (openCoin t i x >>= f) past := fol_bind (fol_listing (u _ rfl) fun r _ => fol_fitted fun _ => .done (h r _))
theorem ok_of {now : List (Broadcast G)} {n : ℕ} {s : Outgoing G (PartyState G)} (h : now.length = n) (l : n < passAt t) (l' : 2 ≤ n ∨ s.lists = false)
    (l'' : n ≠ 3 ∨ t.attempts = 0) (u : Shaped t i (fun _ => True) (t.rounds.getD n []) s) : okEarly t i now 0 s := by
  subst h; exact ⟨l, u, fun c => l'.elim (fun _ => by omega) id, fun c c' => l''.elim (fun n => (n c).elim) fun n => (c' n).elim⟩
theorem fol_packed {r₃ : Broadcast G} {f : (ℕ → Option β) × List SlotRelation × MoulinMajority.Vals → PreCommit G γ} (p : Program Affine β) :
    ∀ (past : List (Broadcast G)) n seen u, past.length + 1 = n → 4 ≤ n ∧ n ≤ 11 → (n = 4 → past.head? = some r₃) →
    (∀ now (s : Outgoing G (PartyState G)), past.length ≤ now.length → now.length < 10 → s.echo = ∅ →
      (now.length = 3 → now.head? = some r₃ ∧ ∀ o, (s.body o).seeds = (t.plan.audit t i o r₃).seeds) → ok now 0 s) →
    (∀ now (s : Outgoing G (PartyState G)), now.length = 10 → s.echo = echo t i → s.spread = false → (∀ o, (s.body o).entry = 0) → ok now 0 s) →
    (∀ x now, now.length = 11 → FolE ok fin (f x) now) → FolE ok fin (openings t i r₃ p n seen u >>= f) past := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ _ _ _ _ => .fail
  | fail => exact fun _ _ _ _ _ _ _ _ _ _ => .fail
  | step cl k ih =>
    intro past n seen u hn h11 h4 o o' e
    rw [openings]
    by_cases c : n < 11
    · rw [if_pos c]
      refine .fly (o past _ le_rfl (by omega) rfl fun z => ⟨h4 (by omega), fun _ => ?_⟩) fun r l => ih _ (r :: past) _ _ _
        (by simp [hn]) (by omega) (fun z => by omega) (fun now s a => o now s (by simp at a; omega)) o' e
      simp only [if_pos (show n = 4 by omega)]
    · rw [if_neg c]
      refine .fly (o' past _ (by omega) rfl rfl fun _ => rfl) fun r l => ?_
      dsimp only; split
      exacts [e _ _ (by simp; omega), .fail]
theorem fol_last {c : Prop} {fin : List (Broadcast G) → ℕ → Unit → Prop} (h : fin past 0 ()) : FolE ok fin (require c) past := by
  unfold require; split_ifs
  exacts [.done h, .fail]
theorem fol_summingK {n R σ x x' m} {f : _ → PreCommit G γ} (u : ∀ s : Outgoing G (PartyState G), s.echo = ∅ → ok past 0 s)
    (h : ∀ r v, FolE ok fin (f v) (r :: past)) : FolE ok fin (Packed.foldRound t i n R σ x x' m >>= f) past :=
  fol_bind (fol_flight (u _ rfl) fun r _ => .done (h r _))
theorem fol_checkK {l l'} {f : Unit → PreCommit G γ}
    (u : ∀ now (s : Outgoing G (PartyState G)), past.length ≤ now.length → now.length < past.length + 5 → s.echo = ∅ → ok now 0 s)
    (u' : ∀ now x, now.length = past.length + 5 → (∀ o, Van (if i ∈ t.holders then (56, 16) else (24, 0)) (x o)) →
      ok now 0 (listed i t.parties (echo t i) x .other))
    (h : ∀ now, now.length = past.length + 6 → FolE ok fin (f ()) now) : FolE ok fin (check t i l l' >>= f) past := by
  refine fol_bind ?_
  unfold check
  refine fol_listing (u _ _ (by simp) (by simp) rfl) fun _ _ => fol_fitted fun _ => fol_require fun _ => ?_
  refine fol_summingK (u _ · (by simp) (by simp)) fun _ _ => fol_coin (u _ · (by simp; omega) (by simp)) fun _ _ => ?_
  refine fol_summingK (u _ · (by simp; omega) (by simp)) fun _ _ => fol_coin (u _ · (by simp; omega) (by simp)) fun _ _ => fol_require fun _ => ?_
  refine fol_listing (u' _ _ (by simp) fun o => ?_) fun _ _ => fol_fitted fun _ => fol_fitted fun _ => ?_
  · dsimp only
    split_ifs
    · exact van_cat (n := (24, 0)) (m := (32, 16)) (van_cat (n := (24, 0)) (van_narrow _))
    · exact van_cat (n := (24, 0)) (van_zero (0, 0))
  · exact fol_last (h _ (by simp))
theorem echo_packed (hi : i ∈ t.parties) {name to' f more} : echo t i = echoOf t i (.echo name t.partyList to' f more) := by
  unfold echo echoOf Leaver
  by_cases c : i ∈ t.holders
  · rw [if_pos c, if_neg (by simp [c])]; exact olds_set t
  · rw [if_neg c, if_pos (by simp [c, hi])]
theorem packed_shape (hk : t.slots ≠ 0) (hi : i ∈ t.parties) (h : past.length = 1) :
    FolE (okEarly t i) (fun past _ κ => past.length = passAt t ∧ (∀ o, Tidy (κ.out i o) ∧ (t matches .keygen _ → κ.out i o .wideMask = 0)) ∧ ¬ Leaver t i) (engine t i) past := by
  have pass := passAt_packed hk
  have tags (n : ℕ) : (t.rounds.getD n []).find? Field.Tags = if n = 2 then some (.echo "dealt" t.partyList (dealtTo t true)) else
      if n = 10 then some (.echo "held" t.partyList (dealtTo t true)) else if n = 16 then some (.echo "gate" t.partyList (dealtTo t true)
        [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]) else if n = 17 then some (.echo "locked" t.partyList (dealtTo t true)) else none := by
    obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
    rcases Nat.lt_or_ge n 18 with u | u
    · interval_cases n <;> rfl
    · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using u), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have quiet {now : List (Broadcast G)} {s : Outgoing G (PartyState G)} (a : now.length ∉ [2, 10, 16, 17]) (c : s.echo = ∅) :
      Shaped t i (fun _ => True) (t.rounds.getD now.length []) s := shaped_none (by simp at a; rw [tags]; simp [a]) c
  have empty {n name} {s : Outgoing G (PartyState G)} (a : (t.rounds.getD n []).find? Field.Tags = some (.echo name t.partyList (dealtTo t true)))
      (c : s.echo = echo t i) (sp : s.spread = false) (v : ∀ o, (s.body o).entry = 0) : Shaped t i (fun _ => True) (t.rounds.getD n []) s :=
    shaped_echo' a (c.trans (echo_packed hi)) sp fun o j _ _ => by rw [v]; exact ⟨rfl, van_zero _⟩
  unfold engine
  refine fol_flight (ok_of rfl (by omega) (.inr rfl) (.inl (by omega)) (quiet (by simp [h]) rfl)) fun r₂ _ => ?_
  refine fol_flight (ok_of (n := 2) (by simp [h]) (by omega) (.inl le_rfl) (.inl (by decide)) (empty (tags 2) rfl rfl fun _ => rfl)) fun r _ => ?_
  refine fol_require fun hr => fol_packed _ _ 4 _ _ (by simp [h]) (by omega) (fun _ => rfl) (fun now s a b c d => ?_)
    (fun now s a b c d => ok_of a (by omega) (.inl (by omega)) (.inl (by omega)) (empty (tags 10) b c d)) fun x now e => ?_
  · simp only [List.length_cons, h] at a
    refine ⟨by omega, quiet (by simp; omega) c, fun _ => by omega, fun e z u r' hr' c hc => ?_⟩
    obtain ⟨e', d'⟩ := d e
    cases e'.symm.trans hr'
    exact ⟨mem_range.1 (hr.2 hc), fun o => by rw [d' o]; exact if_pos ⟨u, hc⟩⟩
  refine fol_checkK (fun now' s a b c => ok_of rfl (by omega) (.inl (by omega)) (.inl (by omega)) (quiet (by simp; omega) c))
    (fun now' y a v => ok_of (n := 16) (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
      (shaped_echo' (tags 16) (echo_packed hi) rfl fun o j _ _ => ⟨rfl, ?_⟩))
    fun now' a => fol_flight (ok_of (n := 17) (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
      (empty (tags 17) rfl rfl fun _ => rfl)) fun _ _ => fol_require fun kp =>
        .done ⟨by simp; omega, fun o => ⟨Keep.Core.cut_zero _, fun c => by obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk; cases c⟩, by simp [Leaver, kp]⟩
  have := v o
  show Van _ (if i ∈ t.parties then y o else 0)
  simp only [if_pos hi, Field.entry, if_neg hk, dealtTo, if_true, mem_sort]
  split_ifs at this ⊢ <;> exact this
end MoulinHelped.Adaptive.OnBytes.Linking.Core
