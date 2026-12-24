import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Nodes
import MoulinHelped.Sealed.OnBytes.Proof.NodesDepth
/-! # The rounds of key generation and resharing -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {S α β : Type}

theorem exact_true {P : α → Prop} {p : Program S α} {n} (h : Exact P p n) : Exact (fun _ => True) p n := by
  induction p generalizing n with
  | done a => exact ⟨h.1, trivial⟩
  | fail => trivial
  | step c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
section
variable [AddCommGroup S] [Module Moulin.Fp S] [One S]
attribute [local irreducible] Exact
theorem exact_keygen (r : Row) (kept e : ℕ → S) : Exact (fun _ => True) (keygenProgram r kept e) 13 := by
  refine Exact.bind (n := max 4 7) (m := 6) (.par (P := fun _ => True) (P' := fun _ => True) ?_ (exact_all (d := 7) (by omega) fun _ => ?_)) fun _ _ =>
    (exact_need _).bind (m := 6) fun _ _ => Exact.bind (P := fun _ => True) (n := 6) (m := 0) ?_ fun _ _ => exact_pure _
  · refine Exact.bind (P := fun _ => True) (n := 2) (m := max 1 2) ?_ fun _ _ => exact_true (.par (P' := fun _ => True) (exact_masked ..) ?_)
    · exact (exact_masked ..).bind (m := 1) fun _ _ => (exact_reveal ..).bind (m := 0) fun _ _ => (exact_need _).bind (m := 0) fun _ _ => exact_pure _
    · exact (exact_masked ..).bind (m := 1) fun _ _ => (exact_masked ..).bind (m := 0) fun _ _ => exact_pure _
  · exact (exact_masked ..).bind (m := 6) fun _ _ => (exact_less ⟨22, _, _⟩ _ (by norm_num)).bind (m := 1) fun _ _ =>
      Exact.bind (P := fun _ => True) (n := 1) (m := 0) ((exact_reveal ..).bind (m := 0) fun _ _ => (exact_need _).bind (m := 0) fun _ _ => exact_pure _) fun _ _ => exact_pure _
  · exact (exact_reveal ..).bind (m := 5) fun _ _ => (exact_all (d := 4) (by omega) fun _ =>
      (exact_merges 4 _ (by simp [Num.segments])).map fun _ _ => trivial).bind (m := 1) fun _ _ => exact_masked ..
end

theorem exact_plan {ρ} (e live) : Exact (fun _ => True) ((Task.keygen ρ : Task G).plan.program e live) 13 := exact_keygen ..
variable {t : Task G} {i : Party G}
theorem tagging_keygen (ρ n) : tagging (.keygen ρ : Task G) n = G.members ρ := by
  unfold tagging taggers; dsimp only; split <;> rfl
theorem everyone_keygen (ρ) : everyone (.keygen ρ : Task G) = G.members ρ := union_empty _
theorem tagging_early (b : ¬ isBatch t) {n} (h : n ≤ 5) : tagging t n = everyone t := by
  cases t with
  | keygen ρ => rw [tagging_keygen, everyone_keygen]
  | batch => exact (b rfl).elim
  | reshare => exact if_neg (by omega)
/-- The number of replies before the echo that commits, and before the write. -/
def lockK : Task G → ℕ | .keygen _ => 22 | _ => 2
def writeK : Task G → ℕ | .keygen _ => 31 | _ => 8
/-- The parties that store. -/
def storers : Task G → Finset (Party G) | .reshare _ _ ρ | .keygen ρ => G.members ρ | _ => ∅
theorem tagging_write (b : ¬ isBatch t) : tagging t (writeK t) = storers t := by
  cases t with
  | keygen ρ => exact tagging_keygen ..
  | batch => exact (b rfl).elim
  | reshare => rfl
theorem testers_eq (b : ¬ isBatch t) (ok : t.Ok) : t.testers = storers t := by
  cases t with
  | keygen ρ => exact if_pos rfl
  | batch => exact (b rfl).elim
  | reshare => exact if_neg ok.2.2.2.2.2.ne_empty
/-- The parties that store tag each round. -/
theorem storers_tag (b : ¬ isBatch t) (n) : storers t ⊆ tagging t n := by
  cases t with
  | keygen ρ => exact (tagging_keygen ..).ge
  | batch => exact (b rfl).elim
  | reshare => unfold tagging; dsimp only; split; exacts [fun _ m => m, subset_union_right]
theorem tagging_late (b : ¬ isBatch t) {n} (h : 6 ≤ n) : tagging t n = storers t := by
  cases t with
  | keygen ρ => exact tagging_keygen ..
  | batch => exact (b rfl).elim
  | reshare => exact if_pos h
theorem departs_iff (b : ¬ isBatch t) (m : i ∈ everyone t) : Departs i t ↔ i ∉ storers t := by
  cases t with
  | keygen ρ => exact ⟨fun u => Bool.noConfusion u.1, fun u => (u ((everyone_keygen ρ).le m)).elim⟩
  | batch => exact (b rfl).elim
  | reshare => exact ⟨fun u => u.2, fun u => ⟨rfl, u⟩⟩
/-- A message of a key run before the commit point. -/
structure KeyEarly (t : Task G) (n : ℕ) (m : Outgoing G (PartyState G)) : Prop where
  (echo : m.echo ⊆ tagging t n) (low : n ≤ 1 → m.echo = ∅ ∧ m.lists = false) (flat : m.spread = false) (seeds : ∀ o c, (m.body o).seeds c = none)
  (le : n ≤ lockK t) (lock : m.step matches .commit ↔ n = lockK t)
  (all : n = 2 ∨ n = lockK t → m.echo = everyone t ∧ m.lists = false ∧ ∀ o, (m.body o).entry = 0)
private theorem mid' {ρ n : ℕ} {b e} {l : Bool} (h : 2 < n) (h' : n < 22) (he : e ⊆ G.members ρ) (hb : ∀ o c, Message.seeds (b o) c = none) :
    KeyEarly (.keygen ρ : Task G) n { body := b, echo := e, lists := l } :=
  ⟨by rwa [tagging_keygen], fun c => by omega, rfl, hb, h'.le, by simp [lockK]; omega, fun c => by simp [lockK] at c; omega⟩
theorem keygen_shows {ρ} (Pl : Plan) (p : Program Affine β) : ∀ d c seen m x n, (∀ o c, Message.seeds (x o) c = none) → Exact (fun _ => True) p d → 2 < n → n + d ≤ 22 →
    Along (KeyEarly (.keygen ρ : Task G)) (fun k _ => k = n + d) n (Pl.openings (.keygen ρ) i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ _ e _ _ => by show _ = _; rw [e.1]; rfl
  | fail => exact fun _ _ _ _ _ _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun d _ _ _ x n hx e u u' => ⟨mid' u (by have := e.1; omega) (empty_subset _) hx, fun _ _ =>
      (ih _ _ _ _ _ _ _ (fun _ _ => rfl) (e.2 _) (by omega) (by have := e.1; omega)).imp (fun _ _ a => a) fun _ _ a => by have := e.1; omega⟩
/-- The steps of a party in a key run, from round 1 to the commit point. -/
theorem along_keyRun (b : ¬ isBatch t) (ok : t.Ok) : Along (KeyEarly t) (fun n _ => n = lockK t + 1) 0 (t.plan.party t i) := by
  have two : 2 ≤ lockK t := by cases t <;> simp [lockK]
  have low {n b} (h : n ≤ 1) (hb : ∀ o c, Message.seeds (b o) c = none) : KeyEarly t n { body := b } :=
    ⟨empty_subset _, fun _ => ⟨rfl, rfl⟩, rfl, hb, by omega, by simp; omega, fun c => by omega⟩
  refine (along_exchange (low (by omega) fun _ _ => rfl)).bind fun _ _ e => ?_
  rw [if_neg (by cases t <;> first | exact fun u => u rfl | exact (b rfl).elim)]
  refine (along_exchange (low (by omega) fun _ _ => rfl)).bind fun _ _ e₀ => ?_
  subst e e₀
  cases t with
  | batch => exact (b rfl).elim
  | reshare S key ρ =>
    rw [if_neg (by exact ok.2.2.2.2.2.ne_empty)]
    exact (along_exchange ⟨(tagging_early b (by omega)).ge, fun _ => by omega, rfl, fun _ _ => rfl, le_rfl, by simp [lockK],
      fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩).bind fun _ _ e₁ => e₁
  | keygen ρ =>
    rw [if_pos (by rfl)]
    have list {n : ℕ} (h : 2 < n) (h' : n < 22) {s e} (he : e ⊆ G.members ρ) (x) :
        Along (KeyEarly (.keygen ρ)) (fun k _ => k = n + 1) n (MoulinHelped.listing i s e x : PreCommit G _) := ⟨mid' h h' he fun _ _ => rfl, fun _ _ => rfl⟩
    have coin {n} (h : 2 < n) (h' : n < 22) (x) : Along (KeyEarly (.keygen ρ)) (fun k _ => k = n + 1) n (openCoin (.keygen ρ : Task G) i x) :=
      (list h h' (empty_subset _) _).bind fun _ _ e => e ▸ (along_fitted ..).bind fun _ _ e => e
    have fold {k} (h : 2 < k) (h' : k < 22) (a b c) : Along (KeyEarly (.keygen ρ)) (fun j _ => j = k + 1) k (foldRound (.keygen ρ : Task G) i a b c) :=
      (along_exchange (mid' h h' (empty_subset _) fun _ _ => rfl)).bind fun _ _ e => e
    refine (along_exchange ⟨(tagging_keygen ..).ge, fun _ => by omega, rfl, fun _ _ => rfl, by simp [lockK], by simp [lockK],
      fun _ => ⟨(everyone_keygen ρ).symm, rfl, fun _ => rfl⟩⟩).bind fun _ _ e₁ => (along_require ..).bind fun _ _ e₂ =>
      (keygen_shows _ _ 13 _ _ _ _ _ ?_ ?_ (by omega) (by omega)).bind fun _ _ e₃ =>
      Along.bind (E := fun k _ => k = 22) ?_ fun _ _ e₄ => ?_
    · exact fun o c => by rw [if_pos (by rfl)]
    · exact exact_plan _ _
    · refine (coin (by omega) (by omega) _).bind fun _ _ e₁ => (fold (by omega) (by omega) ..).bind fun _ _ e₂ => (coin (by omega) (by omega) _).bind fun _ _ e₃ =>
        (fold (by omega) (by omega) ..).bind fun _ _ e₄ => (coin (by omega) (by omega) _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
        (list (by omega) (by omega) (fun _ m => m) _).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
        (along_require ..).bind fun _ _ e₉ => (along_fitted ..).bind fun _ _ e => ?_
      show _ = _; omega
    · subst e₄
      exact (along_exchange ⟨(tagging_keygen ..).ge, fun _ => by omega, rfl, fun _ _ => rfl, le_rfl, by simp [lockK],
        fun _ => ⟨(everyone_keygen ρ).symm, rfl, fun _ => rfl⟩⟩).bind fun _ _ e₅ => e₅

/-! ## After the commit point -/
/-- As Along, where each service that is asked meets A. -/
def Ahead (A : Ask → Prop) (P : ℕ → Outgoing G OutputShares → Prop) (E : ℕ → β → Prop) : ℕ → PostCommit G β → Prop
  | n, .done b => E n b
  | _, .fail => True
  | n, .send m k => P n m ∧ ∀ r l, Ahead A P E (n + 1) (k r l)
  | n, .ask x k => A x ∧ ∀ y, Ahead A P E n (k y)
variable {A : Ask → Prop} {P : ℕ → Outgoing G OutputShares → Prop}
theorem Ahead.bind {E : ℕ → α → Prop} {E' : ℕ → β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} {n}
    (h : Ahead A P E n p) (h' : ∀ m a, E m a → Ahead A P E' m (f a)) : Ahead A P E' n (p >>= f) := by
  show Ahead A P E' n (p.bind f)
  induction p generalizing n with
  | done a => exact h' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Ahead.along {E : ℕ → β → Prop} {p : PostCommit G β} {n} (h : Ahead A P E n p) : Along P E n p := by
  induction p generalizing n with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h.2 y)
theorem ahead_exchange {m : Outgoing G OutputShares} {n} (h : P n m) : Ahead A P (fun k _ => k = n + 1) n (exchange m) := ⟨h, fun _ _ => rfl⟩
theorem ahead_ask {x : Ask} {n} (h : A x) : Ahead A P (fun k _ => k = n) n (ask x) := ⟨h, fun _ => rfl⟩
theorem ahead_require (p : Prop) (n) : Ahead A P (fun m _ => m = n ∧ p) n (require p) := by
  unfold require; split
  exacts [⟨rfl, ‹_›⟩, trivial]
theorem ahead_fitted (s f x n) : Ahead A P (fun m _ => m = n) n (fitted s f x) := by
  unfold fitted; cases fit G.point s f x
  exacts [trivial, rfl]
/-- A message of a key run after the commit point and before the write. In the four rounds of the tag test, the parties that store list entries in an
echo among them. -/
structure KeyLate (t : Task G) (n : ℕ) (m : Outgoing G OutputShares) : Prop where
  (echo : m.echo ⊆ tagging t n) (step : m.step = .other ∨ ∃ k of x s, m.step = .tag k of x s) (seeds : ∀ o c, (m.body o).seeds c = none) (lt : lockK t < n ∧ n < writeK t)
  (spread : m.spread = decide (t matches .keygen _ ∧ n = 25)) (last : writeK t ≤ n + 4 → m.echo = storers t ∧ m.lists)
def quietAsk : Ask → Prop | .matrix _ | .weights .. => True | _ => False
/-- The end of a key run: the write of a share whose public part meets K, the empty echo among the parties S, the report, and the result b. -/
def Tail (K : KeyInfo → Prop) (S : Finset (Party G)) (b : β) (p : PostCommit G β) : Prop := ∃ key share, K key ∧
  p = .ask (.store key share) fun _ => .send { echo := S } fun _ _ => .ask (.report key) fun _ => .done b
/-- Messages that meet KeyLate, and then the end, after writeK t replies. -/
def Writing (t : Task G) (K : KeyInfo → Prop) (b : β) : ℕ → PostCommit G β → Prop
  | _, .done _ => False
  | _, .fail => True
  | n, .send m k => KeyLate t n m ∧ ∀ r l, Writing t K b (n + 1) (k r l)
  | n, .ask x k => quietAsk x ∧ (∀ y, Writing t K b n (k y)) ∨ n = writeK t ∧ Tail K (storers t) b (.ask x k)
theorem Ahead.stores {K : KeyInfo → Prop} {b : β} {E : ℕ → α → Prop} {p : PostCommit G α} {f : α → PostCommit G β} {n}
    (h : Ahead quietAsk (KeyLate t) E n p) (h' : ∀ m a, E m a → Writing t K b m (f a)) : Writing t K b n (p >>= f) := by
  show Writing t K b n (p.bind f)
  induction p generalizing n with
  | done a => exact h' _ _ h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact .inl ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Writing.map {K : KeyInfo → Prop} {a : α} {p : PostCommit G α} {n} (h : Writing t K a n p) (f : α → β) : Writing t K (f a) n (f <$> p) := by
  show Writing t K (f a) n (p.bind fun x => .done (f x))
  induction p generalizing n with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih =>
    refine h.imp (fun u => ⟨u.1, fun y => ih y (u.2 y)⟩) fun ⟨e, key, share, u, v⟩ => ⟨e, key, share, u, ?_⟩
    cases v; rfl
theorem stores_storing {K : KeyInfo → Prop} {key share n} (e : n = writeK t) (h : K key) : Writing t K () n (MoulinHelped.storing (storers t) key share) :=
  Or.inr ⟨e, key, share, h, rfl⟩
/-- The four rounds of the tag test, at a party that stores. -/
theorem ahead_tagTest (b : ¬ isBatch t) (e : t.testers = storers t) (hi : i ∈ storers t) (of c x s more) {n} (hn : n + 4 = writeK t) :
    Ahead quietAsk (KeyLate t) (fun k _ => k = writeK t) n (tagTest t i of c x s more) := by
  have low : lockK t < n ∧ (n = 27 ∨ n = 4) := by cases t <;> simp [lockK, writeK] at hn ⊢ <;> omega
  have list {m : ℕ} (h : n ≤ m ∧ m < n + 4) (k y) : Ahead quietAsk (KeyLate t) (fun j _ => j = m + 1) m
      (do pure ((← fitted t.testers (t.degree true) (← MoulinHelped.listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) := by
    refine Ahead.bind (E := fun j _ => j = m + 1) ⟨⟨e ▸ storers_tag b m, .inr ⟨_, _, _, _, rfl⟩, fun _ _ => rfl, by omega, ?_, fun _ => ⟨e, ?_⟩⟩, fun _ _ => rfl⟩
      fun _ _ u => u ▸ (ahead_fitted ..).bind fun _ _ u => u
    · exact (decide_eq_false fun u => by have := u.2; omega).symm
    · exact decide_eq_true (e ▸ hi)
  refine (list (by omega) ..).bind fun _ _ e₁ => ?_
  subst e₁
  refine (list (by omega) ..).bind fun _ _ e₂ => ?_
  subst e₂
  refine (list (by omega) ..).bind fun _ _ e₃ => ?_
  subst e₃
  refine (list (by omega) ..).bind fun _ _ e₄ => ?_
  subst e₄
  unfold require; split
  exacts [show _ = _ by omega, trivial]
theorem stores_keygen {ρ} (hi : i ∈ G.members ρ) (sid no of) :
    Writing (.keygen ρ) (fun k => k.runNo = no ∧ k.keyNo = of ∧ k.committee = ρ) () 23 (keygenFinish (.keygen ρ : Task G) i sid no of) := by
  have one {n : ℕ} {b e} {l sp : Bool} (he : e ⊆ G.members ρ) (hb : ∀ o c, Message.seeds (b o) c = none) (h : 22 < n ∧ n < 27) (h' : sp = decide (n = 25)) :
      KeyLate (.keygen ρ : Task G) n { body := b, echo := e, lists := l, spread := sp } :=
    ⟨by rwa [tagging_keygen], .inl rfl, hb, ⟨h.1, by simp only [writeK]; omega⟩, by simpa using h', fun c => by simp only [writeK] at c; omega⟩
  have list {n : ℕ} (h : 22 < n ∧ n < 27) (h' : n ≠ 25) (x) : Ahead quietAsk (KeyLate (.keygen ρ)) (fun k _ => k = n + 1) n
      (MoulinHelped.listing i (G.members ρ) (G.members ρ) x) := ⟨one (fun _ m => m) (fun _ _ => rfl) h (by simpa using h'), fun _ _ => rfl⟩
  refine Ahead.stores (E := fun k _ => k = 24) ⟨one (empty_subset _) (fun _ _ => rfl) (by omega) rfl, fun _ _ => rfl⟩ fun _ _ e₁ => ?_
  subst e₁
  refine Ahead.stores (E := fun k _ => k = 25) ((list (by omega) (by omega) _).bind fun _ _ e => e ▸ (ahead_fitted ..).bind fun _ _ e => e) fun _ _ e₂ => ?_
  subst e₂
  refine (ahead_ask (x := .matrix _) trivial).stores fun _ _ e => (ahead_ask (x := .weights ..) trivial).stores fun _ _ e' => ?_
  subst e e'
  refine Ahead.stores (E := fun k _ => k = 27) ?_ fun _ _ e₃ => ?_
  · refine Ahead.bind (E := fun k _ => k = 25 + 1) (ahead_exchange ?_) fun _ _ e => ?_
    · exact one (fun _ m => m) (fun _ _ => rfl) (by omega) rfl
    subst e
    exact (ahead_fitted ..).bind fun _ _ e => e ▸ (list (by omega) (by omega) _).bind fun _ _ e => e ▸ (ahead_fitted ..).bind fun _ _ e => e
  · exact (ahead_require ..).stores fun _ _ e₄ => (ahead_require ..).stores fun _ _ e₅ =>
      (ahead_tagTest (t := .keygen ρ) Bool.false_ne_true (if_pos rfl) hi _ _ _ _ _ (by show _ = 31; omega)).stores fun _ _ e₆ =>
        stores_storing (t := .keygen ρ) e₆ ⟨rfl, rfl, rfl⟩
/-- The message of round 4 of a resharing. -/
theorem fourth_reshare {S key ρ} (b : OutputShares → Vals) : KeyLate (.reshare S key ρ : Task G) 3 { body := fun o => { sum := b o } } :=
  ⟨empty_subset _, .inl rfl, fun _ _ => rfl, by simp [lockK, writeK], by simp, fun c => by simp [writeK] at c⟩
theorem stores_reshare {S key ρ} (no) :
    Writing (.reshare S key ρ) (· = { key with runNo := no, committee := ρ }) () 3 (resharing (.reshare S key ρ : Task G) i key ρ no) := by
  refine Ahead.stores (E := fun k _ => k = 4) ⟨fourth_reshare _, fun _ _ => rfl⟩ fun _ _ e₁ => ?_
  subst e₁
  exact (ahead_require ..).stores fun _ _ e₂ => (ahead_tagTest (t := .reshare S key ρ) Bool.false_ne_true (if_neg (ne_empty_of_mem e₂.2)) e₂.2 _ _ _ _ _
    (by show _ = 8; omega)).stores fun _ _ e₃ => stores_storing (t := .reshare S key ρ) e₃ rfl
/-- An old party asks for nothing, and its inner steps end with round 4. -/
theorem leaves_reshare {S key ρ} (old : i ∉ G.members ρ) (no) : ∃ b : OutputShares → Vals,
    resharing (.reshare S key ρ : Task G) i key ρ no = .send { body := fun o => { sum := b o } } fun _ _ => .fail := by
  refine ⟨_, congrArg _ (funext fun r => funext fun l => ?_)⟩
  show PartySteps.bind (require (i ∈ G.members ρ)) _ = _
  rw [require, if_neg old]; rfl

/-! ## The deal -/
/-- The message of round 2 of a key run, and the steps after it. -/
theorem party_deal (b : ¬ isBatch t) : ∃ k, (match t.plan.party t i with | .send _ k => k {} 0 | p => p) =
    .send { body := fun o => { deal := fun b => t.plan.entry t i o b } } k := by
  cases t with
  | batch => exact (b rfl).elim
  | _ => exact ⟨_, rfl⟩
/-- A deal is additive in the streams, and reads nothing else. -/
theorem entry_add (Pl : Plan) (x y : Party G → PairStreams × PairStreams) (r r' r'' d d' d'') (b : Bool) :
    Pl.entry t i ⟨x + y, r, d⟩ b = Pl.entry t i ⟨x, r', d'⟩ b + Pl.entry t i ⟨y, r'', d''⟩ b := by
  have n {k} (u v : Fin k → Twin) : nth (u + v) = nth u + nth v := funext fun j => by simp only [nth, Pi.add_apply]; split <;> simp
  funext j
  simp only [Plan.entry, Pi.add_apply]
  split
  · funext k
    simp only [PartyState.curve, through, Pi.add_apply, Prod.fst_add, n, smul_add, sum_add_distrib, cut]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> split <;> simp <;> ring
  · simp
theorem entry_new (Pl : Plan) (h : i ∉ t.dealers) (o b) : Pl.entry t i o b = 0 := funext fun _ => if_neg fun u => h u.1
end MoulinHelped.Sealed.OnBytes.ChosenMoves
