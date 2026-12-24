import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbersB
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
open Classical Finset Function Common Common.Hop MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)

/-! ## Steps after the commit point -/
/-- The key has the two numbers x, if these are given. -/
def Numbered (x : Option (ℕ × ℕ)) (k : KeyInfo) : Prop := ∀ y ∈ x, k.runNo = y.1 ∧ k.keyNo = y.2
inductive Pr (K : KeyRel) (x : Option (ℕ × ℕ)) (P : α → β → Prop) : PostCommit G α → PostCommit G β → Prop
  | done {a b} : P a b → Pr K x P (.done a) (.done b)
  | fail : Pr K x P .fail .fail
  | send {m m' k k'} : blank m = blank m' → (∀ r l, Pr K x P (k r l) (k' r l)) → Pr K x P (.send m k) (.send m' k')
  | matrix rho {k k'} : (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.matrix rho) k) (.ask (.matrix rho) k')
  | weights s ω {k k'} : (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.weights s ω) k) (.ask (.weights s ω) k')
  | offsets r A mu wt {k k'} : (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.offsets r A mu wt) k) (.ask (.offsets r A mu wt) k')
  | spend {key key'} A m {k k'} : K key key' → (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.spend key A m) k) (.ask (.spend key' A m) k')
  | store {key key'} sh {k k'} : K key key' → Numbered x key → (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.store key sh) k) (.ask (.store key' sh) k')
  | report key key' {k k'} : (∀ y, Pr K x P (k y) (k' y)) → Pr K x P (.ask (.report key) k) (.ask (.report key') k')
variable {K K' : KeyRel} {x : Option (ℕ × ℕ)} {γ δ : Type} {P : α → β → Prop} {P' : γ → δ → Prop} {p : PostCommit G α} {q : PostCommit G β}
theorem Pr.bind {f : α → PostCommit G γ} {g : β → PostCommit G δ} (h : Pr K x P p q) (u : ∀ a b, P a b → Pr K x P' (f a) (g b)) :
    Pr K x P' (p >>= f) (q >>= g) := by
  induction h with
  | done h => exact u _ _ h
  | fail => exact .fail
  | send m _ ih => exact .send m ih
  | matrix _ _ ih => exact .matrix _ ih
  | weights _ _ _ ih => exact .weights _ _ ih
  | offsets _ _ _ _ _ ih => exact .offsets _ _ _ _ ih
  | spend _ _ h _ ih => exact .spend _ _ h ih
  | store _ h h' _ ih => exact .store _ h h' ih
  | report _ _ _ ih => exact .report _ _ ih
theorem Pr.mono {P₁ : α → β → Prop} (h : Pr K x P p q) (le : K ≤ K') (u : ∀ a b, P a b → P₁ a b) : Pr K' x P₁ p q := by
  induction h with
  | done h => exact .done (u _ _ h)
  | fail => exact .fail
  | send m _ ih => exact .send m ih
  | matrix _ _ ih => exact .matrix _ ih
  | weights _ _ _ ih => exact .weights _ _ ih
  | offsets _ _ _ _ _ ih => exact .offsets _ _ _ _ ih
  | spend _ _ h _ ih => exact .spend _ _ (le _ _ h) ih
  | store _ h h' _ ih => exact .store _ (le _ _ h) h' ih
  | report _ _ _ ih => exact .report _ _ ih
theorem Pr.next {p : PostCommit G α} {f : α → PostCommit G γ} {g : α → PostCommit G δ} (h : Pr K x Eq p p) (u : ∀ a, Pr K x P' (f a) (g a)) :
    Pr K x P' (p >>= f) (p >>= g) := h.bind fun a _ e => e ▸ u a
theorem Pr.both {p q : PostCommit G α} {f : α → PostCommit G γ} {g : α → PostCommit G δ} (h : Pr K x Eq p q) (u : ∀ a, Pr K x P' (f a) (g a)) :
    Pr K x P' (p >>= f) (q >>= g) := h.bind fun a _ e => e ▸ u a
theorem pr_exchange (m) : Pr K x Eq (exchange m : PostCommit G _) (exchange m) := .send rfl fun _ _ => .done rfl
theorem pr_require (c : Prop) : Pr K x Eq (require c : PostCommit G _) (require c) := by unfold require; split_ifs; exacts [.done rfl, .fail]
theorem pr_fitted (s f l) : Pr K x Eq (fitted s f l : PostCommit G _) (fitted s f l) := by
  unfold fitted; cases fit G.point s f l; exacts [.fail, .done rfl]
theorem pr_listing (i s e y st) : Pr K x Eq (MoulinHelped.listing i s e y st : PostCommit G _) (MoulinHelped.listing i s e y st) := .send rfl fun _ _ => .done rfl
theorem pr_checked (t : Task G) (i y st) : Pr K x Eq (openChecked t i y st) (openChecked t i y st) :=
  (pr_listing ..).next fun _ => (pr_fitted ..).next fun _ => .done rfl
theorem pr_batched (t : Task G) (i n y more st) : Pr K x Eq (openBatched t i n y more st) (openBatched t i n y more st) :=
  (pr_exchange _).next fun _ => (pr_fitted ..).next fun _ => (pr_listing ..).next fun _ => (pr_fitted ..).next fun _ => .done rfl
theorem pr_storing {k k'} (h : K k k') (n : Numbered x k) (s : Finset (Party G)) (sh) : Pr K x Eq (MoulinHelped.storing s k sh) (MoulinHelped.storing s k' sh) :=
  .store _ h n fun _ => .send rfl fun _ _ => .report _ _ fun _ => .done rfl
theorem pr_tagTest (t : Task G) (i of of' n y s more) : Pr K x Eq (tagTest t i of n y s more) (tagTest t i of' n y s more) :=
  have l (k z) : Pr K x Eq (MoulinHelped.listing i t.testers t.testers z (.tag k of y s) >>= fun l => fitted t.testers (t.degree true) l >>= fun v => (pure (v 0) : PostCommit G Vals))
      (MoulinHelped.listing i t.testers t.testers z (.tag k of' y s) >>= fun l => fitted t.testers (t.degree true) l >>= fun v => (pure (v 0) : PostCommit G Vals)) :=
    .send rfl fun _ _ => (pr_fitted ..).next fun _ => .done rfl
  (l ..).both fun _ => (l ..).both fun _ => (l ..).both fun _ => (l ..).both fun _ => pr_require _
theorem pr_summed (l n y st own holds) : Pr K x Eq (summed l n y st own holds : PostCommit G _) (summed l n y st own holds) := .send rfl fun _ _ => .done rfl
/-- Ready batches that differ in the numbers of their key. -/
def Br (K : KeyRel) (b b' : ReadyBatch) : Prop := K b.key b'.key ∧ b.A = b'.A ∧ b.maskedKey = b'.maskedKey ∧ b.image = b'.image
abbrev Rr (K : KeyRel) : Option ReadyBatch → Option ReadyBatch → Prop := Option.Rel (Br K)
theorem Rr.mono {b b'} (h : Rr K b b') (le : K ≤ K') : Rr K' b b' := Option.Rel.imp' h fun _ _ u => ⟨le _ _ u.1, u.2⟩
theorem Pr.none {p q : PostCommit G Unit} (h : Pr K x Eq p q) : Pr K x (Rr K) ((fun _ => none) <$> p) ((fun _ => none) <$> q) :=
  h.bind fun _ _ _ => .done .none
theorem pr_keygen (t : Task G) (i sid) {a b a' b'} (h : ∀ c r v, K ⟨a, b, c, r, v⟩ ⟨a', b', c, r, v⟩) (n : ∀ y ∈ x, a = y.1 ∧ b = y.2) :
    Pr K x Eq (keygenFinish t i sid a b) (keygenFinish t i sid a' b') :=
  (pr_exchange _).next fun _ => (pr_checked ..).next fun _ => .matrix _ fun _ => .weights _ _ fun _ => (pr_batched ..).next fun _ =>
    (pr_require _).next fun _ => (pr_require _).next fun _ => (pr_tagTest ..).both fun _ => pr_storing (h ..) n _ _
variable {t t' : Task G} (tw : Twins t t') (i : Party G)
include tw
theorem pr_reshare {k k' : KeyInfo} {ρ a a'} (h : K { k with runNo := a, committee := ρ } { k' with runNo := a', committee := ρ })
    (n : Numbered x { k with runNo := a, committee := ρ }) : Pr K x Eq (resharing t i k ρ a) (resharing t' i k' ρ a') := by
  unfold resharing; rw [tw.atParties, tw.atReceivers, tw.atTagTest]
  exact (pr_exchange _).next fun _ => (pr_require _).next fun _ => (pr_tagTest ..).both fun _ => pr_storing h n _ _
theorem pr_load {k k' : KeyInfo} (h : K k k') (e : k.rho = k'.rho) (word told) :
    Pr K x (Rr K) (some <$> openMaskedKey t i k word told) (some <$> openMaskedKey t' i k' word told) := by
  refine Pr.bind (P := Br K) ?_ fun _ _ u => .done (.some u)
  unfold openMaskedKey; rw [tw.atOpenBatched, tw.atRounded, e]
  exact (pr_batched ..).next fun _ => .matrix _ fun _ => .done ⟨h, rfl, rfl, rfl⟩
theorem pr_signing {b b'} (h : Br K b b') (ts m) : Pr K x Eq (signing t i b ts m) (signing t' i b' ts m) := by
  obtain ⟨k, A, d, im⟩ := b; obtain ⟨k', A', d', im'⟩ := b'; obtain ⟨h, ⟨⟩, ⟨⟩, ⟨⟩⟩ := h
  unfold signing; rw [tw.atParties, tw.atOpenBatched, tw.atOpenChecked, tw.atRow, tw.atTestShare]
  exact .spend _ _ h fun _ => (pr_exchange _).next fun _ => (pr_batched ..).next fun _ => .offsets _ _ _ _ fun _ => (pr_require _).next fun _ =>
    (pr_checked ..).next fun _ => (pr_checked ..).next fun _ => (pr_require _).next fun _ => .send rfl fun _ _ => .fail
theorem pr_fast {b b'} (h : Br K b b') (ts m) : Pr K x Eq (fastSigning t i b ts m) (fastSigning t' i b' ts m) := by
  obtain ⟨k, A, d, im⟩ := b; obtain ⟨k', A', d', im'⟩ := b'; obtain ⟨h, ⟨⟩, ⟨⟩, ⟨⟩⟩ := h
  unfold fastSigning; rw [tw.atRow, tw.atSigners, tw.atTestShare, tw.atDepositOf, tw.atMacOf, tw.atTestGap, tw.atMacTimes]
  exact .spend _ _ h fun _ => (pr_summed ..).next fun _ => .offsets _ _ _ _ fun _ => (pr_require _).next fun _ =>
    (pr_summed ..).next fun _ => (pr_summed ..).next fun _ => (pr_summed ..).next fun _ => .fail
omit tw

/-! ## The state after the commit point -/
structure Lr (K : KeyRel) (x : Option (ℕ × ℕ)) (a a' : OnlineRun G) : Prop where
  (party : a.party = a'.party) (dg : Dr K a.transcript a'.transcript) (own : a.own.2 = a'.own.2) (log : blanked a.log = blanked a'.log)
  (wait : Option.Rel (fun k k' => ∀ r l, Pr K x (Rr K) (k r l) (k' r l)) a.wait a'.wait) (result : Option.Rel (Rr K) a.result a'.result)
def Sr (K : KeyRel) (y y' : Party G × KeyInfo × Vals) : Prop := y.1 = y'.1 ∧ K y.2.1 y'.2.1 ∧ y.2.2 = y'.2.2
def Wr (K : KeyRel) (y y' : ℕ × Transcript G × Bytes × Bytes) : Prop := (∃ k k', K k k' ∧ y.1 = k.keyNo ∧ y'.1 = k'.keyNo) ∧ Dr K y.2.1 y'.2.1 ∧ y.2.2 = y'.2.2
/-- The state of four rounds. -/
structure FR (K : KeyRel) (f f' : FastState G) : Prop where
  waits : Forall₂ (fun y y' => y.1 = y'.1 ∧ ∀ r l, Pr K none Eq (y.2 r l) (y'.2 r l)) f.waits f'.waits
  pads : Forall₂ (fun y y' => Dr K y.1 y'.1 ∧ y.2 = y'.2) f.pads f'.pads
  marks : Forall₂ (fun y y' => (y.1.1 = y'.1.1 ∧ Dr K y.1.2 y'.1.2) ∧ y.2 = y'.2) f.marks f'.marks
theorem FR.mono {f f' : FastState G} (h : FR K f f') (le : K ≤ K') : FR K' f f' :=
  ⟨h.1.imp fun _ _ u => ⟨u.1, fun r l => (u.2 r l).mono le fun _ _ => id⟩, h.2.imp fun _ _ u => ⟨u.1.mono le, u.2⟩, h.3.imp fun _ _ u => ⟨⟨u.1.1, u.1.2.mono le⟩, u.2⟩⟩
structure SR (K : KeyRel) (L : ℕ → Option (ℕ × ℕ)) (s s' : State G) : Prop where
  (runs : ∀ n, Option.Rel (Lr K (L n)) s.runs[n]? s'.runs[n]?) (tags : Forall₂ (Gr K) s.tags s'.tags) (stored : Forall₂ (Sr K) s.stored s'.stored)
  (sessions : Forall₂ (Wr K) s.sessions s'.sessions) (spent : s.attemptsSpent = s'.attemptsSpent) (fast : FR K s.fast s'.fast)
variable {L L' : ℕ → Option (ℕ × ℕ)} {s s' : State G}
theorem Lr.mono {a a' : OnlineRun G} (h : Lr K x a a') (le : K ≤ K') : Lr K' x a a' :=
  ⟨h.1, h.2.mono le, h.3, h.4, Option.Rel.imp' h.5 fun _ _ u r l => (u r l).mono le fun _ _ v => v.mono le, Option.Rel.imp' h.6 fun _ _ v => v.mono le⟩
theorem SR.mono (h : SR K L s s') (le : K ≤ K') : SR K' L s s' :=
  ⟨fun n => Option.Rel.imp' (h.1 n) fun _ _ u => u.mono le, h.2.imp fun _ _ u => u.mono le, h.3.imp fun _ _ u => ⟨u.1, le _ _ u.2.1, u.2.2⟩,
    h.4.imp fun _ _ ⟨⟨k, k', u, v⟩, w, z⟩ => ⟨⟨k, k', le _ _ u, v⟩, w.mono le, z⟩, h.5, h.6.mono le⟩
theorem SR.length (h : SR K L s s') : s.runs.length = s'.runs.length := by
  have e (n : ℕ) : s.runs[n]? = none ↔ s'.runs[n]? = none := by have := h.runs n; revert this; cases s.runs[n]? <;> cases s'.runs[n]? <;> rintro ⟨⟩ <;> simp
  simp only [List.getElem?_eq_none_iff] at e
  exact le_antisymm ((e _).2 le_rfl) ((e _).1 le_rfl)
theorem runs_set (h : SR K L s s') (c) {a a'} (u : Lr K (L c) a a') (n : ℕ) : Option.Rel (Lr K (L n)) (s.runs.set c a)[n]? (s'.runs.set c a')[n]? := by
  rw [List.getElem?_set, List.getElem?_set, h.length]
  split_ifs with e
  exacts [e ▸ .some u, .none, h.runs n]
theorem runs_snoc {l l' : List (OnlineRun G)} (len : l.length = l'.length) (h : ∀ n, Option.Rel (Lr K (L n)) l[n]? l'[n]?) (e : ∀ n < l.length, L' n = L n) {a a'}
    (u : Lr K (L' l.length) a a') (n : ℕ) : Option.Rel (Lr K (L' n)) (l ++ [a])[n]? (l' ++ [a'])[n]? := by
  rcases lt_trichotomy n l.length with c | rfl | c
  · rw [List.getElem?_append_left c, List.getElem?_append_left (len ▸ c), e n c]; exact h n
  · rw [List.getElem?_concat_length, len, List.getElem?_concat_length, ← len]; exact .some u
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; exact .none
/-- What a move does to the state: the number of runs, and new shares under the numbers x. -/
def Grew (x : Option (ℕ × ℕ)) (n : ℕ) (s s₁ : State G) : Prop := s₁.runs.length = n ∧ ∃ l, s₁.stored = l ++ s.stored ∧ ∀ y ∈ l, Numbered x y.2.1
def Ended (K : KeyRel) (L : ℕ → Option (ℕ × ℕ)) (x : Option (ℕ × ℕ)) (n : ℕ) (s : State G) (r r' : Response G × State G) : Prop :=
  r.1 = r'.1 ∧ SR K L r.2 r'.2 ∧ Grew x n s r.2
theorem Ended.still (h : SR K L s s') (y) {s₀ : State G} (e : s.stored = s₀.stored := by rfl) : Ended K L x s.runs.length s₀ (y, s) (y, s') :=
  ⟨rfl, h, rfl, [], e, nofun⟩
abbrev hooks (wide : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => wide, fun _ _ => pure, fun a f x s => down (State.padded a f x s)⟩
theorem down_map' (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := Hop.via_map ..
variable (F : Fair K) {wide : Low G Vals}
include F
theorem Lr.ready {a a' : OnlineRun G} {b b'} (v : Lr K x a a') (h : Rr K b b') : Lr K x (a.ready b) (a'.ready b') ∧ a.deposit b = a'.deposit b' := by
  have tw := v.dg.1.twins F
  have o : (a.ready b).own.2 = (a'.ready b').own.2 := by
    cases h with
    | none => exact v.own
    | some h => simp only [OnlineRun.ready, Option.elim]; rw [v.own, v.party, tw.atDepositShare _ h.2.1 h.2.2.1]
  refine ⟨⟨v.1, v.2, o, v.4, v.5, by cases h with | none => exact .none | some h => exact .some (.some h)⟩, ?_⟩
  rw [OnlineRun.deposit, OnlineRun.deposit, o, tw.atSigners, v.party, show b.isSome = b'.isSome by cases h <;> rfl]
theorem lock_settle {c} {p q : PostCommit G (Option ReadyBatch)} (h : Pr K (L c) (Rr K) p q) (u : SR K L s s') :
    Lock (Ended K L (L c) s.runs.length s) (State.settle (hooks wide) c p s) (State.settle (hooks wide) c q s') := by
  induction h generalizing s s' with
  | fail => exact .ret (.still u _)
  | @done b b' h =>
    refine .ret ⟨?_, ⟨fun n => ?_, u.2, u.3, u.4, u.5, u.6⟩, List.length_modify .., [], rfl, nofun⟩
    · have := u.runs c; revert this; dsimp only; cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
      exacts [rfl, (Lr.ready F (by assumption) h).2]
    simp only [List.getElem?_modify]
    have := u.runs n; revert this; cases s.runs[n]? <;> cases s'.runs[n]? <;> rintro ⟨⟩
    · exact .none
    rename_i v; refine .some ?_; split_ifs
    exacts [(v.ready F h).1, v]
  | @send m m' _ _ q h _ =>
    obtain ⟨q₁, q₂, -⟩ := blank_parts q
    rw [State.settle, State.settle]
    have := u.runs c; revert this
    rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rintro ⟨⟩
    · exact .ret (.still u _)
    rename_i v
    simp only [Option.elim, pure_bind, e, e', Option.getD_some, Run.send]
    refine .ret ⟨by rw [v.own, q₁], ⟨runs_set u c ⟨v.1, v.2, v.3, congrArg₂ List.cons (Prod.ext q (by rw [v.own, q₁])) v.log, .some h, v.6⟩, ?_, u.3, u.4, u.5, u.6⟩, List.length_set, [], rfl, nofun⟩
    rw [v.party, q₂]; dsimp only; split_ifs
    exacts [.cons ⟨rfl, v.2, by rw [v.own, q₁]⟩ u.2, u.2]
  | matrix _ _ ih | weights _ _ _ ih | offsets _ _ _ _ _ ih =>
    rw [State.settle, State.settle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret (.still u _)
    simp only [Option.elim, State.serve, down_map', bind_map_left]
    exact .same _ fun _ => ih _ u
  | @spend k k' A m _ _ hk _ ih =>
    rw [State.settle, State.settle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret (.still u _)
    rename_i a a' v
    have e : k.pk A = k'.pk A := by rw [KeyInfo.pk, KeyInfo.pk, (F.same _ _ hk).2.1, (F.same _ _ hk).2.2]
    simp only [Option.elim, State.serve, down_map', bind_map_left, e]
    exact .same _ fun mu => ih _ (s := { s with sessions := (k.keyNo, a.transcript, m, mu) :: s.sessions })
      (s' := { s' with sessions := (k'.keyNo, a'.transcript, m, mu) :: s'.sessions }) ⟨u.1, u.2, u.3, .cons ⟨⟨k, k', hk, rfl, rfl⟩, v.2, rfl⟩ u.4, u.5, u.6⟩
  | @store k k' sh _ _ hk n _ ih =>
    rw [State.settle, State.settle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret (.still u _)
    rename_i a a' v
    refine (ih () (s := { s with stored := (a.party, k, sh a.own.2) :: s.stored }) (s' := { s' with stored := (a'.party, k', sh a'.own.2) :: s'.stored })
      ⟨u.1, u.2, .cons ⟨v.1, hk, by rw [v.own]⟩ u.3, u.4, u.5, u.6⟩).imp fun _ _ ⟨r₁, r₂, r₃, l, r₄, r₅⟩ => ⟨r₁, r₂, r₃, l ++ [(a.party, k, sh a.own.2)], by rw [r₄]; simp, ?_⟩
    simp only [List.mem_append, List.mem_singleton]; rintro y (m | rfl); exacts [r₅ y m, n]
  | report k k' _ ih =>
    rw [State.settle, State.settle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret (.still u _)
    rename_i a a' _
    exact ih () (s := { s with reports := (a.party, k) :: s.reports }) (s' := { s' with reports := (a'.party, k') :: s'.reports }) ⟨u.1, u.2, u.3, u.4, u.5, u.6⟩
theorem SR.share (u : SR K L s s') (h : Tr K t t') (j) : s.share t j = s'.share t' j := by
  have e {k k'} (hk : K k k') : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = k).map (·.2.2) = (s'.stored.find? fun y => y.1 = j ∧ y.2.1 = k').map (·.2.2) := by
    have := rel_find (p := fun y => y.1 = j ∧ y.2.1 = k) (q := fun y => y.1 = j ∧ y.2.1 = k') u.stored fun a b v => by
      rw [decide_eq_decide, v.1, (F.iff _ _ _ _ v.2.1 hk).1]
    revert this; cases s.stored.find? _ <;> cases s'.stored.find? _ <;> rintro ⟨⟩
    exacts [rfl, congrArg some (by rename_i v; exact v.2.2)]
  cases h with
  | keygen => rfl
  | batch S n hk | reshare S n hk => simp only [State.share, e hk]; rfl
theorem lock_next (u : SR K L s s') (c r p) :
    Lock (Ended K L (L c) s.runs.length s) (State.answer (hooks wide) (.next c r p) s) (State.answer (hooks wide) (.next c r p) s') := by
  have := u.runs c; revert this
  rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rintro ⟨⟩
  · simp only [State.answer, e, e']; exact .ret (.still u _)
  rename_i v
  obtain ⟨y, -, h, h'⟩ := take_rel F v.1 v.2 v.4 u.tags (ap := fun _ => False) (ap' := fun _ => False) (fun _ => Iff.rfl) r p
  have u' : SR K L { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
      { s' with runs := s'.runs.set c { a' with wait := none, transcript := ⟨a'.transcript.task, r :: a'.transcript.past⟩ } } :=
    ⟨runs_set u c ⟨v.1, v.2.cons r, v.3, v.4, .none, v.6⟩, u.2, u.3, u.4, u.5, u.6⟩
  have w := v.wait; revert w h h'
  rcases a.wait with _ | k <;> rcases a'.wait with _ | k' <;> rintro h h' ⟨⟩
  · simp only [State.answer, e, e', h, h', Option.bind_none]; exact .ret (.still u _)
  rename_i w
  rcases y with _ | y | l <;> simp only [State.answer, e, e', h, h', Option.bind_some, Option.map_none, Option.map_some, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  · exact .ret (.still u _)
  · exact .ret ⟨rfl, u', List.length_set, [], rfl, nofun⟩
  · exact (lock_settle F (w r l) u').imp fun _ _ ⟨r₁, r₂, r₃, r₄⟩ => ⟨r₁, r₂, r₃.trans List.length_set, r₄⟩
theorem lock_sign (u : SR K L s s') (c ts m) : Lock (fun r r' => SR K L r.2 r'.2 ∧ s.runs.length ≤ r.2.runs.length)
    (State.answer (hooks wide) (.sign c ts m) s) (State.answer (hooks wide) (.sign c ts m) s') := by
  have := u.runs c; revert this
  rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rintro ⟨⟩
  · simp only [State.answer, e, e']; exact .ret ⟨u, le_rfl⟩
  rename_i v
  have w := v.result; revert w
  rcases h : a.result with _ | _ | b <;> rcases h' : a'.result with _ | _ | b' <;> rintro ⟨⟩ <;> simp only [State.answer, e, e', h, h']
  · exact .ret ⟨u, le_rfl⟩
  · exact .ret ⟨u, le_rfl⟩
  · rename_i w; cases w
  · rename_i w; cases w
  rename_i w; replace w : Br K b b' := by cases w; assumption
  have tw := v.dg.1.twins F
  have go (n : ℕ) : Lock (fun r r' => SR K L r.2 r'.2 ∧ s.runs.length ≤ r.2.runs.length)
      (State.settle (hooks wide) s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party b ts m) { s with
        attemptsSpent := n, runs := s.runs.set c { a with result := some (some { b with image := fun τ => if τ ∈ ts then none else b.image τ }) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩] })
      (State.settle (hooks wide) s.runs.length ((fun _ => none) <$> signing a'.transcript.task a'.party b' ts m) { s' with
        attemptsSpent := n, runs := s'.runs.set c { a' with result := some (some { b' with image := fun τ => if τ ∈ ts then none else b'.image τ }) } ++
          [⟨a'.party, ⟨a'.transcript.task, { request := (ts, m) } :: a'.transcript.past⟩, a'.own, [], none, none⟩] }) := by
    have l₁ : Lr K (L c) { a with result := some (some { b with image := fun τ => if τ ∈ ts then none else b.image τ }) }
        { a' with result := some (some { b' with image := fun τ => if τ ∈ ts then none else b'.image τ }) } :=
      ⟨v.1, v.2, v.3, v.4, v.5, .some (.some ⟨w.1, w.2.1, w.2.2.1, by rw [w.2.2.2]⟩)⟩
    refine (lock_settle F (L := L) (by rw [← v.party]; exact (pr_signing tw a.party w ts m).none) ?_).imp fun _ _ z => ⟨z.2.1, ?_⟩
    · exact ⟨runs_snoc (by simp [u.length]) (runs_set u c l₁) (fun _ _ => rfl) ⟨v.1, v.2.cons _, v.3, rfl, .none, .none⟩, u.2, u.3, u.4, rfl, u.6⟩
    rw [z.2.2.1]; simp
  have em : (s'.attemptsSpent + if a'.transcript.task.IsSpender a'.party then ts.length else 0) =
      s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0 := by rw [← u.spent, ← tw.atIsSpender, ← v.party]
  rw [em, ← u.length]
  exact .ite (by rw [w.2.2.2]) (fun _ => go _) fun _ => .ret ⟨u, le_rfl⟩
theorem SR.mark (u : SR K L s s') (j) {d d' : Transcript G} (v : Dr K d d') : s.fast.marks.lookup (j, d) = s'.fast.marks.lookup (j, d') :=
  rel_lookup (R := fun y y' => y.1 = y'.1 ∧ Dr K y.2 y'.2) u.fast.marks fun _ _ w => by rw [Prod.ext_iff, Prod.ext_iff, ← w.1, v.iff F w.2]
theorem lock_padded (u : SR K L s s') {a a' : OnlineRun G} (v : Lr K x a a') {m m'} (q : blank m = blank m') (pad) :
    Lock (fun r r' => r.1 = r'.1 ∧ SR K L r.2 r'.2) (State.padded a m pad s) (State.padded a' m' pad s') := by
  obtain ⟨q₁, -, q₃, q₄, -⟩ := blank_parts q
  have tw := v.dg.1.twins F
  have e : s.last a = s'.last a' := by
    rw [State.last, State.last, ← v.party, u.mark F a.party (d := ⟨a.transcript.task, a.transcript.past.tail⟩) (d' := ⟨a'.transcript.task, a'.transcript.past.tail⟩)
      ⟨v.dg.1, congrArg List.tail v.dg.2⟩]
  unfold State.padded; dsimp only
  rw [e, q₃, rel_lookup u.fast.pads (a := a.transcript) (b := a'.transcript) fun _ _ w => v.dg.iff F w, tw.atSigners, tw.atAdditiveShares, q₁, v.own, v.party]
  refine .ite Iff.rfl (fun _ => .same _ fun y => .ret ⟨by simp only [State.formed, q₄], u.1, u.2, u.3, u.4, u.5, u.6.1, .cons ⟨v.dg, rfl⟩ u.6.2, ?_⟩) fun _ => .ret ⟨rfl, u⟩
  exact .cons ⟨⟨v.party, v.dg⟩, rfl⟩ u.6.3
theorem lock_fast {c pad} {p q : PostCommit G Unit} (h : Pr K none Eq p q) (u : SR K L s s') :
    Lock (fun r r' => r.1 = r'.1 ∧ SR K L r.2 r'.2) (State.fastSettle (hooks wide) c pad p s) (State.fastSettle (hooks wide) c pad q s') := by
  induction h generalizing s s' with
  | fail | done => exact .ret ⟨rfl, u⟩
  | @send m m' _ _ q h _ =>
    rw [State.fastSettle, State.fastSettle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret ⟨rfl, u⟩
    rename_i a a' v
    refine ((lock_padded F u v q pad).via _).map fun ⟨y, _⟩ ⟨y', _⟩ ⟨e, z⟩ => ?_
    cases e
    exact ⟨rfl, runs_set z c ⟨v.1, v.2, v.3, congrArg₂ List.cons (Prod.ext q rfl) v.log, v.5, v.6⟩, z.2, z.3, z.4, z.5, .cons ⟨rfl, h⟩ z.6.1, z.6.2, z.6.3⟩
  | matrix _ _ ih | weights _ _ _ ih | offsets _ _ _ _ _ ih =>
    rw [State.fastSettle, State.fastSettle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret ⟨rfl, u⟩
    simp only [Option.elim, State.serve, down_map', bind_map_left]
    exact .same _ fun _ => ih _ u
  | @spend k k' A m _ _ hk _ ih =>
    rw [State.fastSettle, State.fastSettle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret ⟨rfl, u⟩
    rename_i a a' v
    have e : k.pk A = k'.pk A := by rw [KeyInfo.pk, KeyInfo.pk, (F.same _ _ hk).2.1, (F.same _ _ hk).2.2]
    simp only [Option.elim, State.serve, down_map', bind_map_left, e]
    exact .same _ fun mu => ih _ (s := { s with sessions := (k.keyNo, a.transcript, m, mu) :: s.sessions })
      (s' := { s' with sessions := (k'.keyNo, a'.transcript, m, mu) :: s'.sessions }) ⟨u.1, u.2, u.3, .cons ⟨⟨k, k', hk, rfl, rfl⟩, v.2, rfl⟩ u.4, u.5, u.6⟩
  | @store k k' sh _ _ hk n _ ih =>
    rw [State.fastSettle, State.fastSettle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret ⟨rfl, u⟩
    rename_i a a' v
    exact ih () (s := { s with stored := (a.party, k, sh a.own.2) :: s.stored }) (s' := { s' with stored := (a'.party, k', sh a'.own.2) :: s'.stored })
      ⟨u.1, u.2, .cons ⟨v.1, hk, by rw [v.own]⟩ u.3, u.4, u.5, u.6⟩
  | report k k' _ ih =>
    rw [State.fastSettle, State.fastSettle]
    have := u.runs c; revert this
    cases s.runs[c]? <;> cases s'.runs[c]? <;> rintro ⟨⟩
    · exact .ret ⟨rfl, u⟩
    rename_i a a' _
    exact ih () (s := { s with reports := (a.party, k) :: s.reports }) (s' := { s' with reports := (a'.party, k') :: s'.reports }) ⟨u.1, u.2, u.3, u.4, u.5, u.6⟩
theorem lock_fastSign (u : SR K L s s') (c ts m pad) : Lock (fun r r' => r.1 = r'.1 ∧ SR K L r.2 r'.2)
    (State.answer (hooks wide) (.fastSign c ts m pad) s) (State.answer (hooks wide) (.fastSign c ts m pad) s') := by
  have := u.runs c; revert this
  rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rintro ⟨⟩
  · simp only [State.answer, e, e']; exact .ret ⟨rfl, u⟩
  rename_i v
  have w := v.result; revert w
  rcases h : a.result with _ | _ | b <;> rcases h' : a'.result with _ | _ | b' <;> rintro ⟨⟩ <;> simp only [State.answer, e, e', h, h']
  · exact .ret ⟨rfl, u⟩
  · exact .ret ⟨rfl, u⟩
  · rename_i w; cases w
  · rename_i w; cases w
  rename_i w; replace w : Br K b b' := by cases w; assumption
  have tw := v.dg.1.twins F
  have l₁ : Lr K (L c) { a with result := some (some { b with image := fun τ => if τ ∈ ts then none else b.image τ }) }
      { a' with result := some (some { b' with image := fun τ => if τ ∈ ts then none else b'.image τ }) } :=
    ⟨v.1, v.2, v.3, v.4, v.5, .some (.some ⟨w.1, w.2.1, w.2.2.1, by rw [w.2.2.2]⟩)⟩
  have em : (s'.attemptsSpent + if a'.transcript.task.IsSpender a'.party then ts.length else 0) =
      s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0 := by rw [← u.spent, ← tw.atIsSpender, ← v.party]
  rw [em, ← u.length]
  refine .ite (by rw [w.2.2.2, tw.atSigners, v.party]) (fun _ => lock_fast F (by rw [← v.party]; exact pr_fast tw a.party w ts m) ?_) fun _ => .ret ⟨rfl, u⟩
  exact ⟨runs_snoc (by simp [u.length]) (runs_set u c l₁) (fun _ _ => rfl) ⟨v.1, v.2.cons _, v.3, rfl, .none, .none⟩, u.2, u.3, u.4, rfl, u.6⟩
theorem lock_fastNext (u : SR K L s s') (c r pad) : Lock (fun r r' => r.1 = r'.1 ∧ SR K L r.2 r'.2)
    (State.answer (hooks wide) (.fastNext c r pad) s) (State.answer (hooks wide) (.fastNext c r pad) s') := by
  have := u.runs c; have w := rel_lookup' (S := fun k k' : Broadcast G → (Party G → Vals) → PostCommit G Unit => ∀ r l, Pr K none Eq (k r l) (k' r l)) u.fast.waits c; revert this w
  rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rcases f : s.fast.waits.lookup c with _ | k <;>
    rcases f' : s'.fast.waits.lookup c with _ | k' <;> rintro ⟨⟩ ⟨⟩ <;> simp only [State.answer, e, e', f, f']
  · exact .ret ⟨rfl, u⟩
  · exact .ret ⟨rfl, u⟩
  · exact .ret ⟨rfl, u⟩
  rename_i v w
  exact lock_fast F (w r 0) ⟨runs_set u c ⟨v.1, v.2.cons r, v.3, v.4, v.5, v.6⟩, u.2, u.3, u.4, u.5, rel_filter u.6.1 fun _ _ z => by rw [z.1], u.6.2, u.6.3⟩
theorem lock_probed {p q : PostCommit G Unit} (h : Pr K none Eq p q) (a a' : OnlineRun G) (y) :
    Lock (fun z z' : MoulinHelped.Step => (z matches .commit) = (z' matches .commit)) (State.peekProbed (hooks wide) a s y p) (State.peekProbed (hooks wide) a' s' y q) := by
  induction h with
  | fail | done => exact .ret rfl
  | @send m m' _ _ q _ _ =>
    obtain ⟨-, -, q₃, -, q₅⟩ := blank_parts q
    rw [State.peekProbed, State.peekProbed, q₃]
    refine .ret ?_; split_ifs; exacts [q₅, rfl]
  | matrix _ _ ih | weights _ _ _ ih | offsets _ _ _ _ _ ih =>
    rw [State.peekProbed, State.peekProbed]
    simp only [State.serve, down_map', bind_map_left]
    exact .same _ fun _ => ih _
  | @spend k k' A m _ _ hk _ ih =>
    have e : k.pk A = k'.pk A := by rw [KeyInfo.pk, KeyInfo.pk, (F.same _ _ hk).2.1, (F.same _ _ hk).2.2]
    rw [State.peekProbed, State.peekProbed]
    simp only [State.serve, down_map', bind_map_left, e]
    exact .same _ fun _ => ih _
  | store _ _ _ _ ih => exact ih ()
  | report _ _ _ ih => exact ih ()
theorem lock_peek (u : SR K L s s') (c r) : Lock (fun z z' : MoulinHelped.Step × State G => (z.1 matches .commit) = (z'.1 matches .commit) ∧ z.2 = s ∧ z'.2 = s')
    (State.answerProbed (hooks wide) (.peek c r) s) (State.answerProbed (hooks wide) (.peek c r) s') := by
  have := u.runs c; have w := rel_lookup' (S := fun k k' : Broadcast G → (Party G → Vals) → PostCommit G Unit => ∀ r l, Pr K none Eq (k r l) (k' r l)) u.fast.waits c; revert this w
  rcases e : s.runs[c]? with _ | a <;> rcases e' : s'.runs[c]? with _ | a' <;> rcases f : s.fast.waits.lookup c with _ | k <;>
    rcases f' : s'.fast.waits.lookup c with _ | k' <;> rintro ⟨⟩ ⟨⟩ <;> simp only [State.answerProbed, e, e', f, f']
  · exact .ret ⟨rfl, rfl, rfl⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
  rename_i v w
  rw [← v.party, u.mark F a.party v.dg]
  exact (lock_probed F (w r 0) a a' _).map fun _ _ z => ⟨z, rfl, rfl⟩
/-- The entry at a commit, where the left side stores under the number n. -/
theorem lock_enter (u : SR K L s s') {e e' : Entry G} (p₁ : e.party = e'.party) (p₂ : Dr K e.transcript e'.transcript) (p₃ : e.revealed = e'.revealed)
    (p₄ : e.out = e'.out) (old : ∀ n < s.runs.length, L' n = L n) {n} (new : L' s.runs.length = some (n, (keyIn e.transcript.task).elim n (·.keyNo)))
    (kg : e.transcript.task matches .keygen _ → ∀ c r v, K ⟨n, n, c, r, v⟩ ⟨e'.runNo, e'.keyNo, c, r, v⟩)
    (rs : ∀ k k' ρ, K k k' → K { k with runNo := n, committee := ρ } { k' with runNo := e'.runNo, committee := ρ }) :
    Lock (fun r r' => r.1 = r'.1 ∧ SR K L' r.2 r'.2 ∧ r.2.runs.length = s.runs.length + 1)
      (State.enter (hooks wide) { e with runNo := n, keyNo := n } s) (State.enter (hooks wide) e' s') := by
  obtain ⟨j, ⟨t, past⟩, no, of, rv, out⟩ := e; obtain ⟨j', ⟨t', past'⟩, no', of', rv', out'⟩ := e'
  obtain ⟨h, ⟨⟩⟩ := p₂; cases p₁; cases p₃; cases p₄
  have tw := h.twins F; have sh := u.share F h j
  have go (own) {p q} (v : Pr K (L' s.runs.length) (Rr K) p q) : Lock (fun r r' => r.1 = r'.1 ∧ SR K L' r.2 r'.2 ∧ r.2.runs.length = s.runs.length + 1)
      (State.settle (hooks wide) s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (n, own), [], none, none⟩] })
      (State.settle (hooks wide) s'.runs.length q { s' with runs := s'.runs ++ [⟨j, ⟨t', past⟩, (no', own), [], none, none⟩] }) := by
    rw [← u.length]
    have w : SR K L' { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (n, own), [], none, none⟩] } { s' with runs := s'.runs ++ [⟨j, ⟨t', past⟩, (no', own), [], none, none⟩] } :=
      ⟨runs_snoc u.length u.runs old ⟨rfl, ⟨h, rfl⟩, rfl, rfl, .none, .none⟩, u.2, u.3, u.4, u.5, u.6⟩
    exact (lock_settle F v w).imp fun _ _ z => ⟨z.1, z.2.1, z.2.2.1.trans (by simp)⟩
  cases h with
  | keygen ρ =>
    simp only [State.enter, bind_map_left]
    exact .same _ fun _ => go _ (pr_keygen _ _ _ (kg rfl) fun y m => by rw [new] at m; cases m; exact ⟨rfl, rfl⟩).none
  | batch S K₁ hk =>
    simp only [State.enter, pure_bind, sh]
    exact go _ (pr_load tw j hk (F.same _ _ hk).2.1 _ _)
  | reshare S ρ hk =>
    simp only [State.enter, pure_bind, sh]
    exact go _ (pr_reshare tw j (rs _ _ ρ hk) fun y m => by rw [new] at m; cases m; exact ⟨rfl, rfl⟩).none
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
