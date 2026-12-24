import MoulinMajority.Sealed.OnBytes.Proof.NodesRounds
/-! # The depth of the commit point, and where dithers enter messages -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {S α β : Type}

/-- Each path that does not fail has n rounds, and its result meets last. -/
def Exact (last : β → Prop) : Program S β → ℕ → Prop
  | .done b, n => n = 0 ∧ last b
  | .fail, _ => True
  | .step _ k, n => 0 < n ∧ ∀ r, Exact last (k r) (n - 1)
theorem Exact.bind {P : α → Prop} {P' : β → Prop} {p : Program S α} {f : α → Program S β} {n m k} (h : Exact P p n) (h' : ∀ a, P a → Exact P' (f a) m)
    (e : k = n + m := by omega) : Exact P' (p >>= f) k := by
  show Exact P' (p.bind f) k
  induction p generalizing n k with
  | done a => obtain ⟨rfl, u⟩ := h; rw [e, Nat.zero_add]; exact h' a u
  | fail => trivial
  | step c q ih => exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem Exact.map {P : α → Prop} {P' : β → Prop} {p : Program S α} {f : α → β} {n} (h : Exact P p n) (h' : ∀ a, P a → P' (f a)) : Exact P' (f <$> p) n :=
  Exact.bind (f := fun a => .done (f a)) (m := 0) h fun a u => ⟨rfl, h' a u⟩
theorem Exact.par {P : α → Prop} {P' : β → Prop} {p : Program S α} {q : Program S β} {n m} (h : Exact P p n) (h' : Exact P' q m) :
    Exact (fun z => P z.1 ∧ P' z.2) (p.par q) (max n m) := by
  induction p generalizing q n m with
  | done a => obtain ⟨rfl, u⟩ := h; rw [Program.par, Nat.zero_max]; exact h'.map fun _ v => ⟨u, v⟩
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b => obtain ⟨rfl, u⟩ := h'; rw [Program.par, Nat.max_zero]; exact h.map fun _ v => ⟨v, u⟩
    | fail => trivial
    | step c' k' =>
      refine ⟨by have := h.1; omega, fun r => ?_⟩
      rw [show max n m - 1 = max (n - 1) (m - 1) by omega]; exact ih _ (h.2 _) (h'.2 _)
theorem exact_all [Zero α] {p : ℕ → Program S α} {d n} (hn : 0 < n) (h : ∀ i, Exact (fun _ => True) (p i) d) : Exact (fun _ => True) (all n p) d := by
  have (l : List ℕ) : Exact (fun _ => True) ((l.map p).foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])) (if l = [] then 0 else d) := by
    induction l with
    | nil => exact ⟨rfl, trivial⟩
    | cons a l ih =>
      have := ((h a).par ih).map (f := fun z => z.1 :: z.2) (P' := fun _ => True) fun _ _ => trivial
      rwa [show max d (if l = [] then 0 else d) = if a :: l = [] then 0 else d by split <;> simp] at this
  have := this (List.range n)
  rw [if_neg (by simp; omega)] at this
  exact this.map fun _ _ => trivial
theorem exact_need (p : Prop) : Exact (fun _ => True) (need p : Program S _) 0 := by
  unfold need; split
  exacts [⟨rfl, trivial⟩, trivial]
variable [AddCommGroup S] [Module Moulin.Fp S] [One S]
theorem exact_open (a n p) (v : ℕ → S) : Exact (fun _ => True) (openRelations a n p v) 1 := ⟨one_pos, fun _ => ⟨rfl, trivial⟩⟩
theorem exact_reveal (n p) (v : ℕ → S) : Exact (fun _ => True) (reveal n p v) 1 := (exact_open ..).map fun _ _ => trivial
theorem exact_masked (a n p) (v : ℕ → S) : Exact (fun _ => True) (maskedOpen a n p v) 1 := (exact_open ..).map fun _ _ => trivial
theorem exact_merge : ∀ l : List (S × S), Exact (·.length = (l.length + 1) / 2) (mergeRound l) (if 2 ≤ l.length then 1 else 0)
  | [] => ⟨rfl, by simp⟩
  | [_] => ⟨rfl, by simp⟩
  | x :: y :: l => by
    have := ((exact_masked false (if l = [] then 1 else 2) [(fun _ => x.2, fun i => if i = 0 then y.1 else y.2)] 0).par (exact_merge l)).map
      (f := fun z => (x.1 + z.1 0, z.1 1) :: z.2) (P' := (·.length = ((x :: y :: l).length + 1) / 2)) fun z u => by simp [u.2]; omega
    rwa [show max 1 (if 2 ≤ l.length then 1 else 0) = if 2 ≤ (x :: y :: l).length then 1 else 0 by split <;> simp] at this
theorem exact_merges : ∀ (n : ℕ) (l : List (S × S)), 2 ^ n < 2 * l.length → Exact (fun _ => True) (mergeRounds n l) n
  | 0, _, _ => ⟨rfl, trivial⟩
  | n + 1, l, h => by
    have := exact_merge l
    have p : 0 < 2 ^ n := by positivity
    rw [if_pos (by rw [pow_succ] at h; omega)] at this
    refine this.bind (m := n) fun l' e => exact_merges n l' ?_
    rcases n with _ | n
    · omega
    · rw [pow_succ, pow_succ] at h; rw [pow_succ, e]; omega
theorem exact_less (x : Num S) (k) (h : 16 < x.g) : Exact (fun _ => True) (x.less k) 5 :=
  (exact_merges 5 _ (by simp [Num.segments]; omega)).map fun _ _ => trivial
theorem exact_pure (a : α) : Exact (fun _ => True) (pure a : Program S α) 0 := ⟨rfl, trivial⟩
section
attribute [local irreducible] Exact
theorem exact_monomials (a) (m : ℕ → S) : Exact (fun _ => True) (monomials a m) 1 := (exact_masked ..).bind (m := 0) fun _ _ => exact_pure _
theorem exact_noise {K} (h : 0 < K) (b : ℕ → ℕ → S) : Exact (fun _ => True) (noiseAndMasks K b) 7 := by
  refine (exact_all h fun _ => exact_masked ..).bind (m := 6) fun _ _ => Exact.bind (n := max 5 2) (m := 1) (.par (exact_all (d := 5) (by omega) fun n => ?_)
    (exact_all (d := 2) (by omega) fun _ => ?_)) fun _ _ => Exact.bind (n := max 1 1) (m := 0) (.par (P := fun _ => True) ?_ (exact_all (by omega) fun _ => exact_masked ..)) fun _ _ => exact_pure _
  · dsimp only
    by_cases c : n % 15 < 13
    · rw [if_pos c]; refine exact_less _ _ ?_; show 16 < 23; norm_num
    · rw [if_neg c]; exact exact_less ⟨22, _, _⟩ _ (by norm_num)
  · exact ((exact_monomials ..).bind (fun _ _ => exact_monomials ..) rfl).bind (m := 0) fun _ _ => exact_pure _
  · exact (exact_reveal ..).bind (m := 0) fun _ _ => (exact_need _).bind (m := 0) fun _ _ => exact_pure _
theorem exact_batch (r : Row) (kept e : ℕ → S) {K} (h : 4 ≤ K) (live) : Exact (fun _ => True) (batchProgram r kept e K live) 7 := by
  refine Exact.bind (n := max 3 7) (m := 0) (.par (P := fun _ => True) ?_ (exact_noise (by omega) _)) fun _ _ => exact_pure _
  exact (exact_all (d := 2) (by omega) fun _ => (exact_masked ..).bind (fun _ _ => exact_reveal ..) rfl).bind (m := 1) fun _ _ =>
    (exact_all (by omega) fun _ => exact_masked ..).bind (m := 0) fun _ _ => exact_pure _
end

variable {t : Task G} {i : Party G}
/-- The number of replies before the echo committed. -/
def lock (t : Task G) : ℕ := if t.slots = 0 then 16 else 17
def Locked (t : Task G) (n : ℕ) (m : Outgoing G (PartyState G)) : Prop := n ≤ lock t ∧ (m.step matches .commit ↔ n = lock t)
private theorem soon {n b e} {l : Bool} (h : n < lock t) : Locked t n { body := b, echo := e, lists := l } := ⟨h.le, by simp; omega⟩
theorem locked_shows (Pl : Plan) (p : Program Affine β) : ∀ d c seen m x n, Exact (fun _ => True) p d → n + d ≤ lock t →
    Along (Locked t) (fun k _ => k = n + d) n (Pl.openings t i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ e _ => by show _ = _; rw [e.1]; rfl
  | fail => exact fun _ _ _ _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun d _ _ _ _ n e u => ⟨soon (by have := e.1; omega), fun _ _ =>
      (ih _ _ _ _ _ _ _ (e.2 _) (by have := e.1; omega)).imp (fun _ _ a => a) fun _ _ a => by have := e.1; omega⟩
/-- The echo committed is the message after lock t replies, for each party, and the commit point follows it. -/
theorem along_lock (b : t matches .batch ..) (ok : t.Ok) (hi : i ∈ t.parties) : Along (Locked t) (fun n _ => n = lock t + 1) 0 (t.plan.party t i) := by
  by_cases c : t.slots = 0
  swap
  · exact (along_party b hi).imp (fun n m u => by unfold Locked; rw [lock, if_neg c]; exact u.2.2.2 c) fun n _ u => by simpa [lock, c] using u.2.2 c
  have L : lock t = 16 := if_pos c
  have coin {n} (h : n < 16) (x) : Along (Locked t) (fun k _ => k = n + 1) n (openCoin t i x) :=
    (along_listing fun _ => soon (L ▸ h)).bind fun _ _ e => e ▸ (along_fitted ..).bind fun _ _ e => e
  have fold {k} (e : k < 16) (a b c) : Along (Locked t) (fun j _ => j = k + 1) k (foldRound t i a b c) :=
    (along_exchange (soon (L ▸ e))).bind fun _ _ e => e
  refine (along_exchange (soon (by omega))).bind fun _ _ e => ?_
  rw [if_neg (not_not.2 c)]
  refine (along_exchange (soon (by omega))).bind fun _ _ e₀ => ?_
  rw [if_pos (by cases t <;> first | rfl | cases b)]
  refine (along_exchange (soon (by omega))).bind fun _ _ e₁ => (along_require ..).bind fun _ _ e₂ =>
    (locked_shows _ _ 7 _ _ _ _ _ ?_ (by omega)).bind fun _ _ e₃ => Along.bind (E := fun k _ => k = 16) ?_ fun _ _ e₄ =>
    (along_exchange ⟨by omega, by simp; omega⟩).bind fun _ _ e₅ => by show _ = _; omega
  · cases t with
    | batch S key K => exact exact_batch _ _ _ ok.2.2.2.1 _
    | _ => cases b
  · refine (coin (by omega) _).bind fun _ _ e₁ => (fold (by omega) ..).bind fun _ _ e₂ => (coin (by omega) _).bind fun _ _ e₃ =>
      (fold (by omega) ..).bind fun _ _ e₄ => (coin (by omega) _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
      (along_listing fun _ => soon (by omega)).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
      (along_require ..).bind fun _ _ e₉ => (along_fitted ..).bind fun _ _ e => ?_
    show _ = _; omega

/-- A message shows a dither only as an audited one of a rounding party, and no other party reads dithers. -/
def Dry (t : Task G) (i : Party G) (f : PartyState G → Message G) : Prop :=
  (∀ o c d, (f o).seeds c = some d → d = o.dither c ∧ i ∈ t.rounders ∧ c < t.candidates) ∧ (i ∉ t.rounders → ∀ s r d d', f ⟨s, r, d⟩ = f ⟨s, r, d'⟩)
theorem dry_audit {r : Broadcast G} (h : r.audited ⊆ range t.candidates) (Pl : Plan) : Dry t i fun o => Pl.audit t i o r := by
  refine ⟨fun o c d e => ?_, fun u s r' d d' => ?_⟩
  · simp only [Plan.audit] at e
    split_ifs at e with v
    exact ⟨(Option.some.inj e).symm, v.1, mem_range.1 (h v.2)⟩
  · simp only [Plan.audit, u, false_and, if_false]; rfl
theorem dry_rounding (Pl : Plan) (u : i ∉ t.rounders) (o o') : Pl.roundingMessage t i o = Pl.roundingMessage t i o' := by
  simp only [Plan.roundingMessage, if_neg u]
theorem Dry.of {f : PartyState G → Message G} (h : ∀ o c, (f o).seeds c = none) (h' : i ∉ t.rounders → ∀ s r d d', f ⟨s, r, d⟩ = f ⟨s, r, d'⟩) :
    Dry t i f := ⟨fun o c d e => (by rw [h] at e; cases e), h'⟩
def Dries (t : Task G) (i : Party G) (p : PreCommit G β) : Prop := ∀ n, Along (fun _ m => Dry t i m.body) (fun _ _ => True) n p
theorem Dries.bind {p : PreCommit G α} {f : α → PreCommit G β} (h : Dries t i p) (h' : ∀ a, Dries t i (f a)) : Dries t i (p >>= f) :=
  fun n => (h n).bind fun m a _ => h' a m
theorem dries_exchange {m : Outgoing G (PartyState G)} (h : Dry t i m.body) : Dries t i (exchange m) := fun _ => ⟨h, fun _ _ => trivial⟩
theorem dries_fitted (s f x) : Dries t i (fitted s f x) := fun n => (along_fitted s f x n).imp (fun _ _ a => a) fun _ _ _ => trivial
theorem dries_require (p) : Dries t i (require p) := fun n => (along_require p n).imp (fun _ _ a => a) fun _ _ _ => trivial
theorem dries_done (a : α) : Dries t i (pure a) := fun _ => trivial
theorem dries_listing {s e x} (h : ∀ s r d d', x ⟨s, r, d⟩ = x ⟨s, r, d'⟩) : Dries t i (listing i s e x) :=
  fun _ => ⟨Dry.of (fun _ _ => rfl) fun _ a b c d => by simp only [h a b c d], fun _ _ => trivial⟩
theorem dries_coin {x} (h : ∀ s r d d', x ⟨s, r, d⟩ = x ⟨s, r, d'⟩) : Dries t i (openCoin t i x) :=
  (dries_listing h).bind fun _ => (dries_fitted _ _ _).bind fun _ => dries_done _
theorem dries_shows (Pl : Plan) (p : Program Affine β) : ∀ c seen m x, Dry t i x → Dries t i (Pl.openings t i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun _ _ _ x h n => ⟨⟨fun o c d e => h.1 o c d e, fun u s r d d' => by dsimp only; rw [h.2 u s r d d']; rfl⟩,
      fun _ _ => ih _ _ _ _ _ (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl) _⟩
theorem dries_check (Pl : Plan) (l m) : Dries t i (Pl.check t i l m) :=
  have fold (a b) {x} (h : ∀ s r d d', x ⟨s, r, d⟩ = x ⟨s, r, d'⟩) : Dries t i (foldRound t i a b x) :=
    (dries_exchange (Dry.of (fun _ _ => rfl) fun _ s r d d' => by dsimp only; rw [h s r d d']; rfl)).bind fun _ => dries_done _
  (dries_coin fun _ _ _ _ => rfl).bind fun _ => (fold _ _ fun _ _ _ _ => rfl).bind fun _ => (dries_coin fun _ _ _ _ => rfl).bind fun _ =>
    (fold _ _ fun _ _ _ _ => rfl).bind fun _ => (dries_coin fun _ _ _ _ => rfl).bind fun _ => (dries_require _).bind fun _ =>
    (dries_listing fun _ _ _ _ => rfl).bind fun _ => (dries_fitted _ _ _).bind fun _ => (dries_require _).bind fun _ => (dries_fitted _ _ _).bind fun _ => dries_done _
theorem dries_packed {r : Broadcast G} (h : r.audited ⊆ range t.candidates) (p : Program Affine β) : ∀ n seen u, Dries t i (Packed.openings t i r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ => trivial
  | step c k ih =>
    intro n seen u m
    unfold Packed.openings
    split
    · refine ⟨?_, fun _ _ => ih _ _ _ _ _⟩
      dsimp only
      split_ifs
      all_goals first
        | exact (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)
        | exact ⟨(dry_audit h t.plan).1, fun u s r' d d' => by have := (dry_audit h t.plan).2 u s r' d d'; dsimp only at this ⊢; rw [this]; rfl⟩
    · refine ⟨(Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl), fun _ _ => ?_⟩
      dsimp only
      split <;> trivial
theorem dries_packedCheck (l l') : Dries t i (Packed.check t i l l') :=
  have fold (a b c) {x y z} (h : ∀ s r d d', x ⟨s, r, d⟩ = x ⟨s, r, d'⟩ ∧ y ⟨s, r, d⟩ = y ⟨s, r, d'⟩ ∧ z ⟨s, r, d⟩ = z ⟨s, r, d'⟩) :
      Dries t i (Packed.foldRound t i a b c x y z) :=
    (dries_exchange (Dry.of (fun _ _ => rfl) fun _ s r d d' => by dsimp only; rw [(h s r d d').1, (h s r d d').2.1, (h s r d d').2.2])).bind fun _ => dries_done _
  (dries_listing fun _ _ _ _ => rfl).bind fun _ => (dries_fitted _ _ _).bind fun _ => (dries_require _).bind fun _ =>
    (fold _ _ _ fun _ _ _ _ => ⟨rfl, rfl, rfl⟩).bind fun _ => (dries_coin fun _ _ _ _ => rfl).bind fun _ =>
    (fold _ _ _ fun _ _ _ _ => ⟨rfl, rfl, rfl⟩).bind fun _ => (dries_coin fun _ _ _ _ => rfl).bind fun _ => (dries_require _).bind fun _ =>
    (dries_listing fun _ _ _ _ => rfl).bind fun _ => (dries_fitted _ _ _).bind fun _ => (dries_fitted _ _ _).bind fun _ => dries_require _
theorem along_dry (b : t matches .batch ..) (n) : Along (fun _ m => Dry t i m.body) (fun _ _ => True) n (t.plan.party t i) := by
  refine Dries.bind (dries_exchange (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)) (fun _ => ?_) n
  split
  · refine (dries_exchange (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)).bind fun _ => (dries_exchange (Dry.of (fun _ _ => rfl) fun u s r d d' => ?_)).bind fun _ n =>
      (along_require ..).bind fun m _ e => ((dries_packed e.2.2 _ _ _ _).bind fun _ => (dries_packedCheck _ _).bind fun _ =>
        (dries_exchange (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)).bind fun _ => (dries_require _).bind fun _ => dries_done _) m
    dsimp only; rw [dry_rounding _ u _ ⟨s, r, d'⟩]; rfl
  · rename_i c
    have c : t.slots = 0 := by simpa using c
    refine (dries_exchange (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)).bind fun _ => ?_
    rw [if_pos (by cases t <;> first | rfl | cases b)]
    refine (dries_exchange (Dry.of (fun _ _ => rfl) fun u s r d d' => ?_)).bind fun _ n => (along_require ..).bind fun m _ e => ((dries_shows _ _ _ _ _ _ ?_).bind fun _ =>
      (dries_check _ _ _).bind fun _ => (dries_exchange (Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl)).bind fun _ => dries_done _) m
    · dsimp only; rw [dry_rounding _ u _ ⟨s, r, d'⟩]; rfl
    · split_ifs
      exacts [(Dry.of (fun _ _ => rfl) fun _ _ _ _ _ => rfl), dry_audit (by simpa [Task.candidates, Task.audits, c, two_mul] using e.2.2.2) _]
end MoulinMajority.Sealed.OnBytes
