import Ml87.Nilas.Proof.UHands
-- A copy of `Nilas.Proof.UHandsFirst` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the first steps

Both games make all signers at the start. The left one draws the shares of the real signers then; the right one draws none.
Nothing else differs, so the left law with those shares erased is the right law. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α β : Type}

/-- The layer's code makes no call of the signers but `new` and `H`. -/
def NewHash : Low P I α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, NewHash (k b)
  | .ask (.inl (.hash _)) k => ∀ r, NewHash (k r)
  | .ask (.inl .new) k => ∀ r, NewHash (k r)
  | .ask (.inl (.signer ..)) _ => False
  | .ask (.inr _) k => ∀ r, NewHash (k r)
theorem NewHash.bind {p : Low P I α} {f : α → Low P I β} (hp : NewHash p) (hf : ∀ a, NewHash (f a)) : NewHash (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with (_ | _ | _) | z
    · exact fun r => ih r (hp r)
    · exact fun r => ih r (hp r)
    · exact hp.elim
    · exact fun r => ih r (hp r)
theorem NewHash.viaHash (q : Prg α) : NewHash (q.via fun y => many P I (.hash y)) := by
  induction q with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask y k ih => exact fun r => ih r
theorem NewHash.each {n : ℕ} {f : Fin n → Low P I α} (h : ∀ i, NewHash (f i)) : NewHash (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem newHash_first (n : ℕ) (a) : NewHash (first P I U n none a) :=
  (NewHash.each (f := fun _ => many P I .new) fun _ => fun _ => trivial).bind fun _ =>
    (NewHash.each fun _ => NewHash.viaHash _).bind fun _ => trivial

variable (mh mh' : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
/-- Two hosts of signers that agree on `new` and `H`, up to a map of states, give laws that agree up to that map. -/
theorem runAt_newHash (m : Signers P → Signers P)
    (hn : ∀ t, fixed (fun y => γ (.inr y)) (mh' .new (m t)) = (fixed (fun y => γ (.inr y)) (mh .new t)).map fun r => (r.1, m r.2))
    (hh : ∀ y t, fixed (fun y => γ (.inr y)) (mh' (.hash y) (m t)) =
      (fixed (fun y => γ (.inr y)) (mh (.hash y) t)).map fun r => (r.1, m r.2))
    {p : Low P I α} (hp : NewHash p) (t : Signers P) :
    runAt mh' γ p (m t) = (runAt mh γ p t).map fun y => (y.1, m y.2) := by
  induction p generalizing t with
  | ret a => show PMF.pure (a, m t) = (PMF.pure (a, t)).map _; rw [PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (hp b) t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with (y | _ | _) | z
    · refine (runAt_bind mh' γ (many P I (.hash y)) k _).trans ?_
      rw [show runAt mh γ (.ask (.inl (.hash y)) k) t = runAt mh γ (many P I (.hash y) >>= k) t from rfl,
        runAt_bind, runAt_many, runAt_many, hh, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (hp r.1) r.2)
    · refine (runAt_bind mh' γ (many P I .new) k _).trans ?_
      rw [show runAt mh γ (.ask (.inl .new) k) t = runAt mh γ (many P I .new >>= k) t from rfl,
        runAt_bind, runAt_many, runAt_many, hn, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (hp r.1) r.2)
    · exact hp.elim
    · exact ih _ (hp _) t
/-- A property of the signers' states that `new` and `H` keep. -/
theorem runAt_keeps (B : Signers P → Prop)
    (hn : ∀ t, B t → ∀ r ∈ (fixed (fun y => γ (.inr y)) (mh .new t)).support, B r.2)
    (hh : ∀ y t, B t → ∀ r ∈ (fixed (fun y => γ (.inr y)) (mh (.hash y) t)).support, B r.2)
    {p : Low P I α} (hp : NewHash p) (t : Signers P) (ht : B t) : ∀ y ∈ (runAt mh γ p t).support, B y.2 := by
  induction p generalizing t with
  | ret a => intro y hy; rw [show runAt mh γ (.ret a) t = .pure (a, t) from rfl, PMF.mem_support_pure_iff] at hy; exact hy ▸ ht
  | draw q k ih =>
    intro y hy
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih b (hp b) t ht y hb
  | ask x k ih =>
    rcases x with (y' | _ | _) | z
    · intro y hy
      rw [show runAt mh γ (.ask (.inl (.hash y')) k) t = runAt mh γ (many P I (.hash y') >>= k) t from rfl, runAt_bind,
        runAt_many] at hy
      obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact ih r.1 (hp r.1) r.2 (hh y' t ht r hr) y hy
    · intro y hy
      rw [show runAt mh γ (.ask (.inl .new) k) t = runAt mh γ (many P I .new >>= k) t from rfl, runAt_bind, runAt_many] at hy
      obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact ih r.1 (hp r.1) r.2 (hn t ht r hr) y hy
    · exact hp.elim
    · intro y hy; exact ih _ (hp _) t ht y hy

/-! ## The first steps of the two games -/
variable (u : ℕ)
/-- The signers' states with the shares of the real signers up to `u` erased. -/
def erase (t : Signers P) : Signers P :=
  (t.1, { t.2 with slots := fun ℓ => if ℓ ≤ u then (t.2.slots ℓ).map (Many.Slot.withShare 0) else t.2.slots ℓ })
theorem erase_empty (a : Rho × Mat) : erase u ((a, .empty) : Signers P) = (a, .empty) := by
  unfold erase Many.Desk.empty; simp
theorem erase_real (t : Signers P) {j : ℕ} (hj : j ≤ u) (s : Pair) (sh n) :
    erase u (t.1, (⟨t.2.table, update t.2.slots j (some (.real ⟨s, none, 0, fun _ => none⟩)), sh, n⟩ : Many.Desk (signer P))) =
      ((erase u t).1, ⟨(erase u t).2.table, update (erase u t).2.slots j (some (.real ⟨0, none, 0, fun _ => none⟩)), sh, n⟩) := by
  unfold erase
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext ℓ
  by_cases e : ℓ = j
  · subst e; simp [hj, Many.Slot.withShare]
  · simp only [update_of_ne e]
theorem erase_high (t : Signers P) {j : ℕ} (hj : u < j) (m : Many.Slot (signer P)) (sh n) :
    erase u (t.1, (⟨t.2.table, update t.2.slots j (some m), sh, n⟩ : Many.Desk (signer P))) =
      ((erase u t).1, ⟨(erase u t).2.table, update (erase u t).2.slots j (some m), sh, n⟩) := by
  unfold erase
  refine Prod.ext rfl ?_
  dsimp only
  congr 1
  funext ℓ
  by_cases e : ℓ = j
  · subst e; simp [show ¬ ℓ ≤ u by omega]
  · simp only [update_of_ne e]
theorem fixed_bind_pure {Z β γ' : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V β) (f : β → γ') :
    fixed g (p >>= fun m => pure (f m)) = (fixed g p).map f := by
  rw [fixed_bind]; rfl
variable {u}
theorem erase_new (t : Signers P) :
    fixed (fun y => γ (.inr y)) (manyHostL P U W (u + 1) .new (erase u t)) =
      (fixed (fun y => γ (.inr y)) (manyHost P U W (u + 1) .new t)).map fun r => (r.1, erase u r.2) := by
  simp only [manyHost, manyHostL, Many.simHost, Many.simHostL, show (erase u t).2.next = t.2.next from rfl]
  split_ifs with hn
  · simp only [Many.Plan.makeAt, Many.makeLate, fixed_map]
    split_ifs with hj
    · simp only [Many.realSlot, fixed_bind, fixed_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
      simp only [erase_real u t (show t.2.next ≤ u by omega)]
      rw [PMF.bind_const]
      rfl
    · rw [fixed_bind_pure, fixed_bind_pure, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      congr 1
      funext m
      exact (congrArg (Prod.mk _) (erase_high u t (by omega) m.1 _ _)).symm
  · rw [fixed_map, fixed_map]
    show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.map _ (PMF.pure _))
    rw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
theorem erase_hash (y) (t : Signers P) :
    fixed (fun y => γ (.inr y)) (manyHostL P U W (u + 1) (.hash y) (erase u t)) =
      (fixed (fun y => γ (.inr y)) (manyHost P U W (u + 1) (.hash y) t)).map fun r => (r.1, erase u r.2) := by
  rw [manyHost_hash, manyHostL_hash, fixed_map, fixed_map, PMF.map_comp]
  rfl

/-- The signers on the left while they are made: real up to `u` with their shares, ideal after `u` with no key yet. -/
structure Early (u : ℕ) (t : Signers P) : Prop where
  table : t.2.table = fun _ => none
  next : t.2.next ≤ U
  unmade : ∀ ℓ, t.2.next ≤ ℓ → t.2.slots ℓ = none
  real : ∀ ℓ, ℓ < t.2.next → ℓ ≤ u → ∃ s, t.2.slots ℓ = some (.real ⟨s, none, 0, fun _ => none⟩)
  sim : ∀ ℓ, ℓ < t.2.next → u < ℓ → ∃ p, t.2.slots ℓ = some (.sim p none fun _ => none)
theorem early_new {t : Signers P} (h : Early (U := U) u t) :
    ∀ r ∈ (fixed (fun y => γ (.inr y)) (manyHost P U W (u + 1) .new t)).support, Early (U := U) u r.2 ∧
      r.2.2.next = min (t.2.next + 1) U ∧ r.2.1 = t.1 := by
  intro r hr
  simp only [manyHost, Many.simHost] at hr
  split_ifs at hr with hn
  · rw [fixed_map] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [fixed_bind] at hy
    obtain ⟨m, hm, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    have mk : (u < t.2.next → ∃ p, m.1 = .sim p none fun _ => none) ∧ (t.2.next ≤ u → ∃ s, m.1 = .real ⟨s, none, 0, fun _ => none⟩) := by
      have lv : Leaves (fun m : Many.Slot (signer P) × Vec 7 ℤ => (u < t.2.next → ∃ p, m.1 = .sim p none fun _ => none) ∧
          (t.2.next ≤ u → ∃ s, m.1 = .real ⟨s, none, 0, fun _ => none⟩)) (Many.Plan.makeAt (signer P) W (u + 1) t.2.next) := by
        unfold Many.Plan.makeAt
        split_ifs with hj
        · exact leaves_seq _ fun s => ⟨fun k => by omega, fun _ => ⟨s, rfl⟩⟩
        · exact leaves_seq _ fun _ => by
            unfold Many.idealSlot
            exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨fun _ => ⟨_, rfl⟩, fun k => by omega⟩
      exact leaves_fixed _ lv m hm
    refine ⟨⟨h.table, by dsimp only; omega, fun ℓ l => ?_, fun ℓ l k => ?_, fun ℓ l k => ?_⟩, by dsimp only; omega, rfl⟩
    · dsimp only at l ⊢; rw [update_of_ne (by omega)]; exact h.unmade ℓ (by omega)
    · dsimp only at l ⊢
      by_cases e : ℓ = t.2.next
      · subst e; rw [update_self]; obtain ⟨s, hs⟩ := mk.2 k; exact ⟨s, by rw [hs]⟩
      · rw [update_of_ne e]; exact h.real ℓ (by omega) k
    · dsimp only at l ⊢
      by_cases e : ℓ = t.2.next
      · subst e; rw [update_self]; obtain ⟨p, hp⟩ := mk.1 k; exact ⟨p, by rw [hp]⟩
      · rw [update_of_ne e]; exact h.sim ℓ (by omega) k
  · rw [fixed_map, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨h, by have := h.next; dsimp only; omega, rfl⟩
theorem early_each (k : ℕ) (t : Signers P) (h : Early (U := U) u t) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (each k fun _ => many P I .new) t).support, Early (U := U) u y.2 ∧
      y.2.2.next = min (t.2.next + k) U ∧ y.2.1 = t.1 := by
  induction k generalizing t with
  | zero =>
    intro y hy
    rw [show runAt (manyHost P U W (u + 1)) γ (each 0 fun _ => many P I .new) t = .pure (Fin.elim0, t) from rfl,
      PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨h, by have := h.next; dsimp only; omega, rfl⟩
  | succ k ih =>
    intro y hy
    rw [show (each (k + 1) fun _ => many P I .new) = many P I .new >>= fun a => (each k fun _ => many P I .new) >>= fun v =>
      pure (Fin.cons a v) from rfl, runAt_bind, runAt_many] at hy
    obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨e1, e2, e3⟩ := early_new (γ := γ) (W := W) h r hr
    rw [runAt_bind] at hy
    obtain ⟨v, hv, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [runAt_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    obtain ⟨f1, f2, f3⟩ := ih r.2 e1 v hv
    exact ⟨f1, by rw [f2, e2]; omega, f3.trans e3⟩

/-- The desk after the first step. -/
def startDesk (a : Rho × Mat) (keys : List (I.PK × I.SK)) : Desk P I U :=
  ⟨((a, keys), ⟨keys, [], fun _ => none, 0, []⟩), ⟨[], fun _ => none, [], [], fun _ => none, False⟩, none, fun _ => none,
    fun _ _ => 0, fun _ _ => none, .fair⟩
theorem first_support (n : ℕ) (a : Rho × Mat) : ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (first P I U n none a) (a, .empty)).support,
    Early (U := U) u y.2 ∧ y.2.2.next = U ∧ y.2.1 = a ∧ ∃ keys : List (I.PK × I.SK), keys.length = n ∧
      y.1 = ((a, keys.map (·.1)), startDesk a keys) := by
  intro y hy
  unfold first at hy
  rw [runAt_bind] at hy
  obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨e1, e2, e3⟩ := early_each (γ := γ) (W := W) (I := I) U (a, .empty)
    ⟨rfl, Nat.zero_le _, fun _ _ => rfl, fun _ l => absurd l (Nat.not_lt_zero _), fun _ l => absurd l (Nat.not_lt_zero _)⟩ r hr
  simp only [Many.Desk.empty, zero_add, min_self] at e2
  rw [runAt_bind] at hy
  obtain ⟨v, hv, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  rw [runAt_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  have keep := runAt_keeps (manyHost P U W (u + 1)) (γ := γ) (fun t => Early (U := U) u t ∧ t.2.next = U ∧ t.1 = a)
    (fun t ht r hr => by
      obtain ⟨f1, f2, f3⟩ := early_new (γ := γ) (W := W) ht.1 r hr
      exact ⟨f1, by rw [f2, ht.2.1]; omega, f3.trans ht.2.2⟩)
    (fun y t ht r hr => by
      rw [manyHost_hash, fixed_map] at hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ht) (NewHash.each fun _ => NewHash.viaHash _) r.2 ⟨e1, e2, e3⟩ v hv
  exact ⟨keep.1, keep.2.1, keep.2.2, _, List.length_ofFn, rfl⟩
theorem same_start (hu : u < U) (n : ℕ) (a : Rho × Mat) (keys : List (I.PK × I.SK)) (t : Signers P)
    (h : Early (U := U) u t) (hn : t.2.next = U) (ha : t.1 = a) (hk : keys.length = n) :
    Same n u γ (startDesk (U := U) a keys) (startDesk a keys) t (erase u t) := by
  have low (ℓ) (k : u < ℓ) : (erase u t).2.slots ℓ = t.2.slots ℓ := if_neg (by omega)
  obtain ⟨s, hs⟩ := h.real u (by omega) le_rfl
  refine Same.mk rfl ⟨ha, ha⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl
    ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, fun ℓ k => (low ℓ k).symm⟩ (fun _ => rfl) (fun g e => nomatch e)
    (fun h x d body p f e => nomatch e) (fun ℓ r e => nomatch e) (fun ⟨_, _, _, _, e, _⟩ => nomatch e)
    ⟨⟨0, none, 0, fun _ => none⟩, ?_, fun _ => ⟨rfl, fun _ => rfl, rfl⟩, fun r e => nomatch e⟩
    (fun ℓ k => ⟨fun st e => ?_, fun p t' ss e => ?_, fun r key g => ?_⟩) (fun r e => nomatch e) (fun _ _ => rfl) ?_
    (fun h m => nomatch m) (fun ℓ r e => nomatch e) (fun x n dg pd e => nomatch e)
  · show (if u ≤ u then (t.2.slots u).map (Many.Slot.withShare 0) else _) = _
    rw [if_pos le_rfl, hs]; rfl
  · rw [low ℓ k] at e
    by_cases l : ℓ < t.2.next
    · obtain ⟨p, hp⟩ := h.sim ℓ l k; rw [hp] at e; cases e
    · rw [h.unmade ℓ (by omega)] at e; cases e
  · rw [low ℓ k] at e
    by_cases l : ℓ < t.2.next
    · exact nofun
    · rw [h.unmade ℓ (by omega)] at e; cases e
  · obtain ⟨_, _, e⟩ := g; cases e
  · exact hk
theorem firstSame : FirstSame P I U := by
  intro W n u γ hu F F' H
  have eL : fixed γ (startAt P I U W n none (u + 1)) = (unif (Rho × Mat)).bind fun a =>
      (runAt (manyHost P U W (u + 1)) γ (first P I U n none a) (a, .empty)).map fun r => (r.1.1, r.1.2, r.2) := by
    have m : fixed (fun z => γ (.inr z)) (manyFirst P) = (unif (Rho × Mat)).bind fun a => PMF.pure (a, a, .empty) := rfl
    unfold startAt
    rw [fixed_bind, fixed_second, m, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.pure_bind, fixed_map]
    rfl
  have eR : fixed γ (startAtL P I U W n none (u + 1)) = (unif (Rho × Mat)).bind fun a =>
      (runAt (manyHostL P U W (u + 1)) γ (first P I U n none a) (a, .empty)).map fun r => (r.1.1, r.1.2, r.2) := by
    have m : fixed (fun z => γ (.inr z)) (manyFirst P) = (unif (Rho × Mat)).bind fun a => PMF.pure (a, a, .empty) := rfl
    unfold startAtL
    rw [fixed_bind, fixed_second, m, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.pure_bind, fixed_map]
    rfl
  rw [eL, eR, avg_bind', avg_bind']
  refine avg_le_avg fun a _ => ?_
  rw [← erase_empty u a, runAt_newHash (manyHost P U W (u + 1)) (manyHostL P U W (u + 1)) (erase u) (erase_new (γ := γ))
    (erase_hash (γ := γ)) (newHash_first n a), erase_empty, PMF.map_comp, avg_map, avg_map]
  refine avg_le_avg fun y hy => H _ _ _ (.inl ?_)
  obtain ⟨e1, e2, e3, keys, hk, e4⟩ := first_support (γ := γ) (W := W) n a y hy
  rw [e4]
  exact same_start hu n a keys y.2 e1 e2 e3 hk
end Nilas.U.Hands
