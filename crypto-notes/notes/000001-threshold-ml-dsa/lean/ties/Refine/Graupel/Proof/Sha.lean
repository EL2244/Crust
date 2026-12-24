import Refine.Graupel.Statement.Sha
import Refine.Graupel.Proof.HashSha
import Common.Threshold.Proof.Guess
import Common.Threshold.Proof.Fixed
/-! # The inputs that honest parties hash are well formed -/
noncomputable section
namespace Refine.Graupel.Sha
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel
open Refine.Graupel.Hash
open Fips204.Keccak (sha3)
variable {E : Evaluator} {α β γ : Type} {n : ℕ}

/-- Each input of the hash meets P, and each result meets Q. -/
def Tells (P : HashInput E → Prop) (Q : α → Prop) : Code E α → Prop
  | .ret a => Q a
  | .draw _ k => ∀ b, Tells P Q (k b)
  | .ask x k => (∀ y, x = .hash y → P y) ∧ ∀ r, Tells P Q (k r)
abbrev Any (P : HashInput E → Prop) (p : Code E α) : Prop := Tells P (fun _ => True) p
variable {P : HashInput E → Prop}
theorem Tells.bind {Q : α → Prop} {Q' : β → Prop} {p : Code E α} {k : α → Code E β} (hp : Tells P Q p)
    (hk : ∀ a, Q a → Tells P Q' (k a)) : Tells P Q' (p >>= k) := by
  induction p with
  | ret a => exact hk a hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Any.bind {Q' : β → Prop} {p : Code E α} {k : α → Code E β} (hp : Any P p) (hk : ∀ a, Tells P Q' (k a)) :
    Tells P Q' (p >>= k) := Tells.bind hp fun a _ => hk a
theorem Any.map {Q' : β → Prop} {p : Code E α} {f : α → β} (hp : Any P p) (hk : ∀ a, Q' (f a)) : Tells P Q' (f <$> p) :=
  Any.bind (k := fun a => pure (f a)) hp hk
theorem any_map {p : Code E α} {f : α → β} (hp : Any P p) : Any P (f <$> p) := hp.map fun _ => trivial
theorem any_pure (a : α) : Any P (pure a : Code E α) := trivial
theorem any_oracle (z : Oracle) : Any P (oracle z : Code E _) := ⟨fun _ h => (nomatch h), fun _ => trivial⟩
theorem any_prf (j x) : Any P (call (Call.prf j x) : Code E _) := ⟨fun _ h => (nomatch h), fun _ => trivial⟩
theorem any_hash {x} (h : P x) : Any P (_root_.Graupel.hash x) := ⟨fun _ e => by cases e; exact h, fun _ => trivial⟩
theorem any_sample (p : PMF α) : Any P (sample p : Code E α) := fun _ => trivial
theorem any_each : ∀ (n : ℕ) (f : Fin n → Code E α), (∀ i, Any P (f i)) → Any P (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => Any.bind (any_each n _ fun i => h i.succ) fun _ => trivial
theorem any_forEach (L : Fin n → Option β) (f : Fin n → β → Code E γ) (h : ∀ k v, Any P (f k v)) : Any P (forEach L f) :=
  any_each _ _ fun k => by cases L k; exacts [trivial, any_map (h _ _)]
theorem any_mapM (f : α → Code E β) : ∀ l : List α, (∀ a ∈ l, Any P (f a)) → Any P (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => Any.bind (any_mapM f l fun b hb => h b (by simp [hb])) fun _ => trivial
theorem any_ite {c : Prop} [Decidable c] {p q : Code E α} (a : Any P p) (b : Any P q) : Any P (if c then p else q) := by
  split <;> assumption
variable (p : Secrets) (S : Finset Party)
theorem any_pad (m x) : Any P (pad p S m x : Code E _) := any_map (any_each _ _ fun _ => any_ite (any_prf ..) trivial)
theorem any_coins (s u x) : Any P (coins p s u x : Code E _) := any_prf ..
theorem any_openAll (c : Party → Opener → Code E (Digest × β)) (h : ∀ j o, Any P (c j o)) (L r) : Any P (openAll S c L r) :=
  any_map (any_each _ _ fun _ => any_ite (any_map (h ..)) trivial)
theorem any_commitW (s rid a b) : Any P (commitW p S s rid a b : Code E _) :=
  Any.bind (any_coins ..) fun _ => Any.bind (any_coins ..) fun _ => Any.bind (any_pad ..) fun _ => Any.bind (any_coins ..) fun _ =>
    Any.bind (any_oracle _) fun _ => trivial
theorem any_gated (view r) : Any P (gated p S view r : Code E _) := by
  unfold gated
  refine Any.bind ?_ fun _ => Any.bind ?_ fun _ => any_map (any_forEach _ _ fun _ _ => any_map (any_oracle _)) <;>
    exact any_forEach _ _ fun _ _ => any_prf ..
theorem any_pick (A μ w) : Any P (pickChallenge A μ w : Code E _) := by
  unfold pickChallenge
  refine Any.bind (any_each _ _ fun _ => ?_) fun _ => Any.bind (any_each _ _ fun _ => any_map ?_) fun _ => any_pure _ <;>
    exact any_oracle _

/-- The input has a string of the standard hash, or it is a block of the table T. -/
def Formed (T : Table) (x : HashInput E) : Prop := (hashInput x).isSome ∨ ∃ a, x = .block (E.eval T a)
variable {T : Table}
theorem any_value (view a k) : Any (Formed T) (shareValue p S view a k : Code E _) :=
  Any.bind (any_hash (.inl rfl)) fun _ => Any.bind (any_coins ..) fun _ => any_map (any_pad ..)
theorem any_response (rid view a k) : Any (Formed T) (shareResponse p S rid view a k : Code E _) := by
  obtain ⟨⟨kept, ct, c⟩, v⟩ := k
  unfold shareResponse
  refine Any.bind (any_hash (.inl rfl)) fun _ => Any.bind (any_each _ _ fun _ => any_hash (.inl rfl)) fun _ => ?_
  refine Any.bind (any_hash (.inl rfl)) fun _ => Any.bind (any_hash (.inl rfl)) fun _ => ?_
  refine Any.bind (any_each _ _ fun _ => any_oracle _) fun _ => Any.bind (any_coins ..) fun _ => ?_
  refine Any.bind (any_coins ..) fun _ => Any.bind (any_coins ..) fun _ => Any.bind (any_oracle _) fun _ => ?_
  exact Any.bind (any_pad ..) fun _ => Any.bind (any_pad ..) fun _ => any_pure _
/-- The party holds the table, and each batch that awaits its bodies has a signer. -/
def Good (T : Table) (s : State E) : Prop :=
  s.secrets.table = T ∧ ∀ rid t kept, s.batch rid = some (.committed t kept) → t.signers.Nonempty
theorem Good.put {s : State E} (h : Good T s) (r x) : Good T (s.put r x) := h
theorem Good.store {s : State E} (h : Good T s) (rid b) (hb : ∀ t kept, b = .committed t kept → t.signers.Nonempty) :
    Good T (s.store rid b) := ⟨h.1, fun rid' t kept e => by
  by_cases c : rid' = rid
  · subst c; simp only [State.store, update_self, Option.some.injEq] at e; exact hb _ _ e
  · simp only [State.store, update_of_ne c] at e; exact h.2 _ _ _ e⟩
theorem openers_formed (view) {t : Task} {kept : ByAttempt (Kept E)} {o : Attempt → ByParty Opener}
    (h : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a)) : Formed (E := E) T (.openers view o) := by
  refine .inl ?_
  simp only [hashInput]
  rw [if_pos]; · rfl
  intro a j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun c => ⟨⟨a, c⟩, j, c⟩, fun ⟨⟨a', c⟩, j', c'⟩ => (h a j).2 ⟨((h a' j).1 c).1, ((h a j').1 c').2⟩⟩
theorem steps (s : State E) (g : Good T s) (r : ℕ) (x : Input) : Tells (Formed T) (fun y => Good T y.2) (step s r x) := by
  have stop : Good T (s.put r .idle) := g
  have drop (rid) : Good T ((s.put r .idle).store rid .dropped) := stop.store _ _ fun _ _ e => by cases e
  unfold step
  dsimp only
  split
  · split
    · exact Any.bind (any_sample _) fun _ => Any.bind (any_hash (.inl rfl)) fun _ => Any.bind (any_coins ..) fun _ =>
        Any.bind (any_oracle _) fun _ => g
    · exact g
  · split <;> exact g
  · split
    · exact stop
    · rename_i h
      rw [not_not] at h
      refine Any.bind (any_openAll _ _ (fun _ _ => any_oracle _) _ _) fun y => ?_
      cases y with
      | none => exact stop
      | some pieces =>
        refine Any.bind (any_oracle _) fun _ => Any.bind (any_each _ _ fun _ => Any.bind (any_oracle _) fun _ => any_oracle _) fun a => ?_
        refine Any.bind (any_hash (.inl rfl)) fun _ => Any.bind (any_mapM _ _ fun b hb => any_hash ?_) fun _ =>
          Any.bind (any_hash (.inl rfl)) fun _ => ?_
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
          exact .inr ⟨_, by rw [g.1]⟩
        · split
          · refine Any.bind (any_forEach _ _ fun _ _ => any_commitW ..) fun _ => (g.put _ _).store _ _ fun _ _ e => ?_
            cases e
            exact ⟨_, (h.1 _).1 (by rw [h.2]; rfl)⟩
          · exact stop
  · split
    · rename_i x _ _ t kept e
      split
      · rename_i h
        refine Any.map (any_hash (.inl ?_)) fun _ => stop.store _ _ fun _ _ e => by cases e
        have shaped : Shaped t x := fun a => ⟨(h a).1, fun c => by
          have := (h a).2
          cases k : kept a with
          | none => simpa [k] using this
          | some v =>
            rw [k] at this
            exact (c (((h a).1 _).1 (by rw [show (x a).2 _ = _ from this]; rfl)).2).elim⟩
        rw [Option.mem_def.1 (bodies_input _ (g.2 _ _ _ e) shaped)]; rfl
      · exact drop _
    · exact g
  · split
    · split
      · refine Tells.bind (Q := fun μ => μ.length = 64) (Any.bind (any_oracle _) fun _ => Any.bind (any_oracle _) fun _ => ?_) fun μ h =>
          Any.bind (any_hash (.inl ?_)) fun _ => Any.bind (any_gated ..) fun _ => (g.put _ _).store _ _ fun _ _ e => by cases e
        · show List.length _ = 64
          rw [take, List.length_take, List.length_ofFn]; rfl
        · simp [hashInput, h]
      · exact g
    · exact g
  · split
    · exact g
    · split
      · exact drop _
      · rename_i h
        rw [not_not] at h
        refine Any.bind (any_forEach _ _ fun _ _ => (any_openAll _ _ (fun _ _ => any_oracle _) _ _).bind fun y => ?_) fun c => ?_
        · cases y; exacts [trivial, any_map (any_pick ..)]
        · split
          · exact drop _
          · exact Any.bind (any_hash (openers_formed _ fun a => (h a).1)) fun _ =>
              Any.map (any_forEach _ _ fun _ _ => any_value ..) fun _ => g
  · split
    · exact g
    · split
      · exact drop _
      · exact Any.bind (any_hash (.inl rfl)) fun _ => Any.map (any_forEach _ _ fun _ _ => any_response ..) fun _ => g
  · exact g

variable (F : Primitives E) (C : Finset Party) {Z : Type} {V : Z → Type}
theorem listed {Q : α → Prop} (ora : (z : Oracle) → Prog Z V z.Ans) (hidden) {c : Code E α} (h : Tells P Q c) :
    ∀ l, (∀ x ∈ l, P x) → Leaves (fun r => Q r.1 ∧ ∀ x ∈ r.2, P x) (c.serve (listing F C ora hidden p) l) := by
  induction c with
  | ret a => exact fun l hl => ⟨h, hl⟩
  | draw d k ih => exact fun l hl b => ih b (h b) l hl
  | ask x k ih =>
    intro l hl
    refine Leaves.bind (P := fun r => ∀ y ∈ r.2, P y) ?_ fun r hr => ih _ (h.2 _) _ hr
    cases x with
    | oracle z => exact Leaves.map _ (Leaves.of_forall (fun _ => hl) _)
    | hash y => exact List.forall_mem_cons.2 ⟨h.1 _ rfl, hl⟩
    | prf j y => exact Leaves.map _ (Leaves.of_forall (fun _ => hl) _)
theorem via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {I : α → Prop} (v : (x : Q) → Prog Q' R' (R x)) {c : Prog Q R α}
    (h : Leaves I c) : Leaves I (c.via v) := by
  induction c with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r (h r)
/-- Each pair that the reduction returns is a collision of two well-formed inputs. -/
theorem returned (t N : ℕ) (A : Adversary F t N) : Leaves (fun o => ∀ x ∈ o, ∃ T, Formed T x.1 ∧ Formed T x.2)
    ((toCollision F t N C).run A ()) := by
  let I (g : Config (scheme F t N) × List (HashInput E)) : Prop := ∃ T, (∀ i, Good T (g.1.state i)) ∧ ∀ x ∈ g.2, Formed T x
  refine Leaves.map _ (Leaves.serve_fst (P := fun o : Option (HashInput E × HashInput E) =>
    ∀ x ∈ o, ∃ T, Formed T x.1 ∧ Formed T x.2) _ _ ?_ _)
  refine Leaves.bind (P := fun y : Given E × _ => I y.2) ?_ fun y hy => Leaves.bind (Leaves.serve (B := I) _ ?_ _ _ hy) ?_
  · refine Leaves.map _ (Leaves.map _ (via _ ?_))
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun κ _ a K => ⟨κ.table, fun i => ⟨rfl, fun _ _ _ e => ?_⟩, by simp⟩
    cases e
  · rintro x ⟨g, l⟩ ⟨T, hg, hl⟩
    cases x with
    | oracle z => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨T, hg, hl⟩) _)
    | corrupt i => exact ⟨T, hg, hl⟩
    | ideal _ x => exact x.elim
    | step i run x =>
      simp only [toCollision, hosting]
      split
      · refine Leaves.map _ (Leaves.mono (P := fun y : (Output × State E) × List (HashInput E) => Good T y.1.2 ∧ ∀ x ∈ y.2, Formed T x) ?_ fun y hy => ⟨T, fun j => ?_, hy.2⟩)
        · cases input (g.state i).secrets x with
          | none => exact ⟨hg i, hl⟩
          | some x => exact listed _ F C _ _ (steps _ (hg i) _ _) l hl
        · by_cases c : j = i
          · subst c; exact (congrArg (Good T) (update_self j y.1.2 g.state)).mpr hy.1
          · exact (congrArg (Good T) (update_of_ne c y.1.2 g.state)).mpr (hg j)
      · exact ⟨T, hg, hl⟩
  · rintro ⟨a, g, l⟩ ⟨T, -, hl⟩ x hx
    have := List.mem_of_find?_eq_some hx
    obtain ⟨u, v⟩ := List.mem_product.1 this
    exact ⟨T, hl _ u, hl _ v⟩

/-! ## From two inputs to two strings -/
theorem sha_length (x : Bytes) : (sha3 64 x).length = 64 := by simp [sha3]
theorem fix_inj {x y : Bytes} (h : fix 64 (sha3 64 x) = fix 64 (sha3 64 y)) : sha3 64 x = sha3 64 y := by
  rw [← ofFn_fix 64 _ (sha_length x), h, ofFn_fix 64 _ (sha_length y)]
theorem differ (f : α → Bytes) (hf : ∀ a, (f a).length = 64) : ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l ≠ l' →
    ∃ a ∈ l, ∃ b ∈ l', a ≠ b ∧ f a = f b
  | [], [], _, h => (h rfl).elim
  | [], a :: l, e, _ => by have := congrArg List.length e; simp [hf] at this
  | a :: l, [], e, _ => by have := congrArg List.length e; simp [hf] at this
  | a :: l, b :: l', e, h => by
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hf, hf])
    by_cases c : a = b
    · obtain ⟨x, hx, y, hy, k⟩ := differ f hf e2 fun d => h (by rw [c, d])
      exact ⟨x, by simp [hx], y, by simp [hy], k⟩
    · exact ⟨a, by simp, b, by simp, c, e1⟩
theorem other_label : ∀ i, ascii (labels i) ≠ ascii "graupel/ciphertexts" := by decide
variable {F} (W : Blocks F)
theorem outer_short (a) : ∀ y ∈ [ascii "graupel/ciphertexts", (W.words (E.eval T a)).flatMap fun c => sha3 64 (inner c),
    W.bounds (E.eval T a)], y.length < 2 ^ 61 := by
  obtain ⟨a1, a2, -⟩ := W.short T a
  have := flatMap_length (fun c => sha3 64 (inner c)) 64 (W.words (E.eval T a)) fun _ _ => sha_length _
  simp only [List.forall_mem_cons]
  exact ⟨by decide, by omega, by omega, by simp⟩
theorem mixed {x : HashInput E} {y} (h : y ∈ hashInput x) (a) :
    hashBytes y ≠ outer (W.words (E.eval T a)) (W.bounds (E.eval T a)) := fun e => by
  obtain ⟨k, s⟩ := short x y h
  have := (List.cons.inj (flat_inj s (outer_short W a) e)).1
  rw [k, kind_eq] at this
  exact other_label _ this
theorem strings_of {x : HashInput E} {y} (h : y ∈ hashInput x) : hashBytes y ∈ W.strings x := by
  cases x <;> first | (simp [hashInput] at h; done) | (simp only [Blocks.strings, Option.mem_def.1 h]; simp)
theorem found (std : StandardHash F.hash) {x x' : HashInput E} (a : Formed T x) (b : Formed T x') (ne : x ≠ x')
    (e : F.hash x = F.hash x') : ∃ y ∈ W.strings x ×ˢ W.strings x', y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2 := by
  rcases a with a | ⟨u, rfl⟩ <;> rcases b with b | ⟨v, rfl⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a; obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 b
    exact ⟨(_, _), List.mem_product.2 ⟨strings_of W hy, strings_of W hy'⟩, fun c => ne (hash_separates _ _ _ hy _ hy' c),
      fix_inj (by rw [← std _ _ hy, ← std _ _ hy', e])⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a
    exact ⟨(_, _), List.mem_product.2 ⟨strings_of W hy, List.mem_cons_self⟩, mixed W hy v,
      fix_inj (by rw [← std _ _ hy, ← W.digest, e])⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 b
    exact ⟨(_, _), List.mem_product.2 ⟨List.mem_cons_self, strings_of W hy⟩, (mixed W hy u).symm,
      fix_inj (by rw [← std _ _ hy, ← W.digest, e])⟩
  · by_cases c : outer (W.words (E.eval T u)) (W.bounds (E.eval T u)) = outer (W.words (E.eval T v)) (W.bounds (E.eval T v))
    · have same := flat_inj (outer_short W u) (outer_short W v) c
      simp only [List.cons.injEq, true_and, and_true] at same
      obtain ⟨y, hy, y', hy', k, s⟩ := differ _ (fun _ => sha_length _) same.1 fun d => ne (by rw [W.fixes T u v d same.2])
      refine ⟨(inner y, inner y'), List.mem_product.2 ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hy),
        List.mem_cons_of_mem _ (List.mem_map_of_mem hy')⟩, fun d => k ?_, s⟩
      have h1 := (W.short T u).2.2 y hy; have h2 := (W.short T v).2.2 y' hy'
      have small (z : Bytes × Bytes) (h : z.1.length ≤ 2 ^ 24 ∧ z.2.length ≤ 2 ^ 24) :
          ∀ w ∈ [ascii "graupel/ciphertext", z.1, z.2], w.length < 2 ^ 61 := by
        simp only [List.forall_mem_cons]
        exact ⟨by decide, by omega, by omega, by simp⟩
      have := flat_inj (small y h1) (small y' h2) d
      simp only [List.cons.injEq, true_and, and_true] at this
      exact Prod.ext this.1 this.2
    · exact ⟨(_, _), List.mem_product.2 ⟨List.mem_cons_self, List.mem_cons_self⟩, c, fix_inj (by rw [← W.digest, ← W.digest, e])⟩
theorem odds_le {f g : α → Bool} {c : Closed α} (h : Leaves (fun a => f a → g a) c) : odds (f <$> c) ≤ odds (g <$> c) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  induction c with
  | ret a =>
    show PMF.pure (f a) true ≤ PMF.pure (g a) true
    cases e : f a
    · simp
    · rw [show g a = true from h e]
  | draw d k ih =>
    show (d.bind _) true ≤ (d.bind _) true
    simp only [PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b (h b)) _
  | ask x => exact x.elim
theorem step : Step := fun E F W t N C A std => by
  have e : (fun o : Option (Bytes × Bytes) => decide (∃ y ∈ o, y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2)) <$> W.finder t N C A =
      (fun o => decide (∃ y ∈ o.bind W.find, y.1 ≠ y.2 ∧ sha3 64 y.1 = sha3 64 y.2)) <$> (toCollision F t N C).run A () := by
    rw [Blocks.finder, Functor.map_map]
  unfold advCollision _root_.Graupel.collision collision
  rw [e]
  refine odds_le ((returned F C t N A).mono fun o ho h => ?_)
  obtain ⟨x, hx, ne, same⟩ := of_decide_eq_true h
  obtain ⟨T, a, b⟩ := ho x hx
  obtain ⟨y, hy, k⟩ := found W std a b ne same
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, decide_eq_true k⟩ :
    (W.find x).isSome)
  have hit := List.find?_some hz
  exact decide_eq_true ⟨z, by rw [Option.mem_def.1 hx]; exact hz, of_decide_eq_true hit⟩
end Refine.Graupel.Sha
