import Gyre.Keyed.Witness.TypedRun
import Gyre.Keyed.Witness.Toys
/-! # Witnesses and a control for the party with typed inputs

A courier sets a record and carries the messages of the honest parties, who then start, deal and pass the test. With digests of one
value the same courier moves an item after it has read the challenge, and the members pass on points that fit no polynomial. With
real digests the member refuses, but for a collision. -/
noncomputable section
namespace Gyre.Keyed.Typed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-! ## The premises can be met -/
instance : Countable Use := Function.Injective.countable (β := ℕ) (f := fun
  | .link => 0 | .hello => 1 | .header => 2 | .objection => 3 | .statement => 4 | .approval => 5 | .certificate => 6)
  fun a b e => by cases a <;> cases b <;> simp_all
/-- If keys and ciphertexts are countable, the signed texts of both games have one-to-one encodings. -/
theorem encodes [Countable π.kem.EK] [Countable π.kem.CT] : (∃ enc : Use × Digest → Bytes, Function.Injective enc) ∧
    ∃ enc₀ : Keyed.Text p π.bare → Bytes, Function.Injective enc₀ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Use × Digest)
  have : Countable π.bare.kem.EK := ‹Countable π.kem.EK›
  have : Countable π.bare.kem.CT := ‹Countable π.kem.CT›
  exact ⟨⟨fun t => List.replicate (f t) 0, fun a b e => hf (by simpa using congrArg List.length e)⟩, Keyed.Witness.encodes⟩
/-- Signatures and encapsulations that never fail. -/
structure Perfect (π : Primitives) : Prop where
  sig : ∀ k ∈ (dist π.sig.keygen).support, ∀ m, ∀ σ ∈ (dist (π.sig.sign k.2 m)).support, ∃ a, σ = some a ∧ π.checks k.1 m a
  kem : ∀ k ∈ (dist π.kem.keygen).support, ∀ c ∈ (dist (π.kem.encaps k.1)).support, π.opens k.2 c.1 = c.2
/-- The chance that the keys of the record are not apart. -/
def clash (z₀ : Seeds p.N π) : ℝ := Env.closed.Pr ((fun z => ¬ Apart z₀ z.public) <$> seeds π)
/-- Toy primitives with uniform public keys: each signature passes, and a ciphertext is its key. -/
def toy : Primitives where
  sig := ⟨Key, Unit, Unit, (·, ()) <$> sample (unif Key), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  kem := ⟨Key, Unit, Key, (·, ()) <$> sample (unif Key), fun _ => (fun k => (k, k)) <$> sample (unif Key), fun _ c => pure c⟩
  checks _ _ _ := True
  opens _ c := c
  wrap _ r := (r, r)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
theorem toy_perfect : Perfect toy :=
  ⟨fun _ _ _ _ h => ⟨(), (PMF.mem_support_pure_iff _ _).1 h, trivial⟩, fun _ _ c h => by
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((dist_map (fun k : Key => (k, k)) (sample (unif Key))) ▸ h)
    rfl⟩
/-- The courier's keys on the toy primitives: party `i` has the bit `i` set. -/
def toyKeys (n : ℕ) : Seeds n toy :=
  ⟨fun i => (fun b => if b.val = i.val then 1 else 0, ()), fun i => (fun b => if b.val = i.val then 1 else 0, ()), fun _ _ => ((0 : Key), 0), 0⟩
theorem toy_sound (n) : (∀ i m, ∀ σ ∈ (dist (toy.sig.sign ((toyKeys n).id i).2 m)).support, ∃ a, σ = some a ∧
    toy.checks ((toyKeys n).id i).1 m a) ∧ ∀ i l, toy.opens ((toyKeys n).kem l).2 ((toyKeys n).link i l).1 = ((toyKeys n).link i l).2 :=
  ⟨fun _ _ _ h => ⟨(), (PMF.mem_support_pure_iff _ _).1 h, trivial⟩, fun _ _ => rfl⟩
theorem one_key {n : ℕ} (i : Fin n) (c : (Fin n → Key × Unit) → Key) (hc : ∀ v x, c (Function.update v i x) = c v) :
    mean (each n fun _ => (unif Key).map (·, ())) (fun v => Common.ind ((v i).1 = c v)) ≤ (2 ^ 256)⁻¹ := by
  rw [← Function.update_eq_self i fun _ : Fin n => (unif Key).map (·, ()), Ladder.each_update, mean_bind]
  simp only [mean_map, Function.update_self, hc]
  rw [mean_comm]
  refine mean_le _ fun v _ => (mean_ind_eq _ _).le.trans ((unif_apply _).le.trans ?_)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem toy_clash (ok : p.Ok) : clash (toyKeys p.N) ≤ 2 * p.N ^ 2 / 2 ^ 256 := by
  have key : dist toy.sig.keygen = (unif Key).map (·, ()) := (dist_map _ _).trans (by rw [dist_sample]; rfl)
  have bound : mean (dist (seeds (n := p.N) toy)) (fun z => Common.ind (¬ Apart (toyKeys p.N) z.public)) ≤
      (p.N * p.N : ℕ) * (2 ^ 256)⁻¹ + (p.N * p.N : ℕ) * (2 ^ 256)⁻¹ := by
    let A (id : Party p → Key × Unit) (x : Party p × Party p) : Prop :=
      x.1 ≠ x.2 ∧ (id x.1).1 = if x.2 ∈ p.C then ((toyKeys p.N).id x.2).1 else (id x.2).1
    let B (kem : Party p → Key × Unit) (x : Party p × Party p) : Prop := (kem x.1).1 = ((toyKeys p.N).kem x.2).1
    have split (z : Seeds p.N toy) : Common.ind (¬ Apart (toyKeys p.N) z.public) ≤
        ∑ x, Common.ind (A z.id x) + ∑ x, Common.ind (B z.kem x) := by
      refine le_trans (ind_mono fun h => ?_) ((ind_or_le (∃ x ∈ univ, A z.id x) (∃ x ∈ univ, B z.kem x)).trans
        (add_le_add (ind_exists_mem_le _ _) (ind_exists_mem_le _ _)))
      by_contra no
      simp only [not_or, not_exists, not_and, mem_univ, forall_const] at no
      refine h ⟨fun i l e => by_contra fun ne => ?_, fun i _ j _ e => no.2 (j, i) e⟩
      by_cases hi : i ∈ p.C <;> by_cases hl : l ∈ p.C <;> simp only [mixed, hi, hl, if_true, if_false] at e
      · have := congrFun e ⟨i, by have := i.isLt; have := ok.1; omega⟩
        simp [Seeds.public, toyKeys, Fin.val_ne_of_ne ne] at this
      · exact no.1 (l, i) ⟨Ne.symm ne, by rw [if_pos hi]; exact e.symm⟩
      · exact no.1 (i, l) ⟨ne, by rw [if_pos hl]; exact e⟩
      · exact no.1 (i, l) ⟨ne, by rw [if_neg hl]; exact e⟩
    refine (mean_mono _ fun z _ => split z).trans ?_
    simp only [seeds, dist_bind, dist_each, mean_bind, dist_pure, mean_pure, mean_const, mean_add, mean_sum]
    have card : ((p.N * p.N : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹ = ∑ _x : Party p × Party p, (2 ^ 256 : ℝ≥0∞)⁻¹ := by simp
    rw [card]
    refine add_le_add (sum_le_sum fun x _ => ?_) (sum_le_sum fun x _ => ?_)
    · by_cases ne : x.1 = x.2
      · exact mean_le _ fun _ _ => (ind_neg fun k => k.1 ne).trans_le zero_le
      · exact key ▸ (mean_mono _ fun _ _ => ind_mono And.right).trans (one_key x.1 _ fun v y => by
          rw [Function.update_of_ne (Ne.symm ne)])
    · exact key ▸ one_key x.1 _ fun _ _ => rfl
  rw [clash, pr_closed, dist_map, mean_map]
  refine (ENNReal.toReal_mono (by finiteness) bound).trans_eq ?_
  rw [← add_mul, ← Nat.cast_add, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    div_eq_mul_inv]
  congr 1; push_cast; ring
theorem tidy_four : Tidy Engine.Witness.four := by
  have : #Engine.Witness.four.Cᶜ = 3 := by decide
  exact ⟨Engine.Witness.roomy_four.1, by rw [this]; decide, by rw [this]; decide, by rw [this]; decide, le_rfl⟩
theorem tidy_five : Tidy Engine.Witness.five := by
  have : #Engine.Witness.five.Cᶜ = 4 := by decide
  exact ⟨Engine.Witness.roomy_five.1, by rw [this]; decide, by rw [this]; decide, by rw [this]; decide, le_rfl⟩
theorem tidy_large : Tidy Engine.Witness.large := by
  have : #Engine.Witness.large.Cᶜ = 17 := by decide
  exact ⟨Engine.Witness.roomy_large.1, by rw [this]; decide, by rw [this]; decide, by rw [this]; decide, le_rfl⟩

/-! ## Counts -/
section Counts
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem calls_closed {Q : Type} {R : Q → Type} {o} (c : Prog Empty Nil α) : (closed c : Prog Q R α).Calls o 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem calls_ask (x : In p π) : (ask x).Calls Sum.isRight 1 := .call_one _
theorem calls_use (x : Service p.N π) (m) : (use x).Calls Sum.isRight m := .call_zero rfl m
theorem calls_elim {Q γ : Type} {R : Q → Type} {o} {a : Option γ} {v : α} {f : γ → Prog Q R α} {m} (h : ∀ x, (f x).Calls o m) :
    (a.elim (pure v) f).Calls o m := by cases a; exacts [trivial, h _]
theorem calls_none {Q : Type} {R : Q → Type} {o n} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := .each h
theorem calls_signedBy (i u s) (x : Node p π) : (signedBy enc i u x s).Calls Sum.isRight 1 :=
  .bind (b := 0) (calls_ask _) fun _ => calls_elim fun _ => calls_use ..
theorem calls_signOn (i u) (x : Node p π) : (signOn enc i u x).Calls Sum.isRight 1 := .bind (b := 0) (calls_ask _) fun _ => calls_use ..
theorem calls_gamma (sid i d) : (gamma (p := p) (π := π) sid i d).Calls Sum.isRight 2 := .bind (b := 1) (calls_ask _) fun _ => calls_ask _
theorem calls_hashes {γ : Type} (f : γ → Node p π) (l : List γ) : (l.mapM fun x => hash (f x)).Calls Sum.isRight l.length := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact .bind_le (b := l.length + 0) (calls_ask _) (fun _ => ih.bind fun _ => trivial) (by simp; omega)
theorem calls_deal (c x M a) : (deal enc c x M a fun _ _ => none : Code p π _).Calls Sum.isRight (5 * p.N + 4) := by
  refine .bind_le (a := p.N * 1 + 0) (b := 4 * p.N + 4) (.bind (.each fun _ => calls_elim fun _ => calls_signedBy ..) fun _ =>
    .bind (a := 0) (b := 0) (calls_none fun _ => calls_none fun _ => trivial) fun _ => trivial) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 3) (calls_ask _) (fun _ => .sample_bind fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 3) (calls_none fun l => by split; exacts [trivial, calls_use ..]) (fun _ => .ite trivial ?_) (by omega)
  have : (roll (listed M)).length ≤ p.N := (List.length_filter_le _ _).trans (by simp)
  exact .mono (.bind (.each fun _ => calls_ask _) fun _ => .bind (.each fun _ => .map (calls_ask _)) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => .map (.map (calls_ask _))) fun _ => .bind (calls_hashes _ _) fun _ =>
    .bind (calls_gamma ..) fun _ => .bind (calls_signOn ..) fun _ => .pure _ 0) (by omega)
theorem calls_test (c x b D h w s a) : (test enc mat c x b D h w s a : Code p π _).Calls Sum.isRight (7 * p.N + 2) := by
  refine .bind_le (b := 6 * p.N + 2) (.map (.each fun _ => calls_elim fun _ => calls_signedBy ..)) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (a := p.N * 1 + (p.N * 2 + 0)) (b := 3 * p.N + 2) (.bind (.each fun _ => calls_ask _) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => calls_gamma ..) fun _ => .pure _ 0) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := p.N + 2) (.each (a := 2) fun _ => calls_elim fun _ => ?_) (fun _ => .ite ?_ ?_) (by omega)
  · unfold unmask
    dsimp only
    split <;> exact .bind (a := 0) (b := 2) (by first | exact calls_use .. | trivial) fun _ => .bind (b := 1) (calls_ask _) fun _ =>
      .bind (b := 0) (calls_ask _) fun _ => trivial
  · exact .bind_le (b := 0) (.each (a := 1) fun _ => .ite (calls_signOn ..) trivial) (fun _ => trivial) (by omega)
  · refine .bind_le (b := 2) (.each (a := 1) fun _ => by split; exacts [.map (calls_ask _), trivial]) (fun _ => .ite ?_ trivial) (by omega)
    split
    exacts [.mono (.map (calls_ask _)) one_le_two, .bind (b := 1) (.map (calls_ask _)) fun _ => .map (calls_ask _)]
theorem calls_each {σ : Type} {h : (x : In p π ⊕ Move p π) → σ → Code p π (Two In.Out (fun _ => Sent p π) x × σ)} {n m}
    {f : Fin n → Outside p π α} (hf : ∀ i s, ((f i).serve h s).Calls Sum.isRight m) (s) :
    ((each n f).serve h s).Calls Sum.isRight (n * m) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [each_succ, serve_seq]
    refine .bind_le (b := n * m) (hf 0 s) (fun r => ?_) (by rw [Nat.succ_mul]; omega)
    rw [serve_seq]
    exact .bind (b := 0) (ih (fun i => hf i.succ) _) fun _ => trivial
theorem counted [Inhabited π.kem.CT] (z₀ δ) :
    Counted enc mat Γ H E (courier (p := p) (π := π) enc z₀ δ) (13 * p.N ^ 2 + 12 * p.N + 2) (4 * p.N + 1) := fun k => by
  refine ⟨?_, .mono (.bind (.each (a := 1) fun _ => .ite (.bind (b := 0) (.call_one _) fun _ => calls_closed _) (.map (.call_zero rfl 1)))
      fun _ => .bind (.call_zero rfl 0) fun _ => .bind (calls_none fun _ => .call_zero rfl 0) fun _ =>
      .bind (calls_none fun _ => .call_zero rfl 0) fun _ => .bind (.call_one _) fun _ => .bind (.call_one _) fun _ =>
      .bind (.each (a := 2) fun _ => calls_elim fun _ => .bind (b := 1) (.call_one _) fun _ => .call_one _) fun _ =>
      .bind (calls_none fun _ => .call_zero rfl 0) fun _ => .pure _ 0) (by omega),
    .mono (.bind (.each (a := 1) fun _ => .ite (.bind (a := 0) (b := 1) (.call_zero rfl 0) fun _ => (calls_closed _).mono zero_le_one)
      (.map (.call_one _))) fun _ => .bind (.call_one _) fun _ => .bind (.each fun _ => .call_one _) fun _ =>
      .bind (.each fun _ => .call_one _) fun _ => .bind (.call_zero rfl 0) fun _ => .bind (.call_zero rfl 0) fun _ =>
      .bind (calls_none fun _ => calls_elim fun _ => .bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ => .call_zero rfl 0) fun _ =>
      .bind (.each fun _ => .call_one _) fun _ => .pure _ 0) (by omega)⟩
  have q (x : In p π) (s) (hx : answer enc mat Γ H E k (.inl x) s = (·, s) <$> ask x := by rfl) :
      ((query x).serve (answer enc mat Γ H E k) s).Calls Sum.isRight 1 := by rw [query, serve_call, hx]; exact .map (calls_ask _)
  simp only [served, courier, serve_seq]
  refine .mono (.bind (calls_each (m := 1) (fun i s => ?_) _) fun _ => .bind (a := 0) ?_ fun _ =>
    .bind (calls_each (m := p.N + 3) (fun i s => ?_) _) fun _ => .bind (calls_each (m := 5 * p.N + 4) (fun i s => ?_) _) fun _ =>
    .bind (q _ _) fun _ => .bind (q _ _) fun _ => .bind (calls_each (m := 2) (fun i s => ?_) _) fun _ =>
    .bind (calls_each (m := 7 * p.N + 2) (fun i s => ?_) _) fun _ => .pure _ 0) (le_of_eq (by ring))
  · split
    · rw [serve_seq]; exact .bind (b := 0) (q _ _) fun _ => by rw [closed_serve]; exact .map (calls_closed _)
    · rw [serve_map]
      simp only [order, serve_call, answer, drive]
      exact .map (.ite (.map (calls_signOn ..)) trivial)
  · rename_i r
    simp only [order, serve_call, answer]
    rcases hc : r.2.record with _ | c
    · simp only [drive, hc]; exact .ite (.map (calls_none fun _ => calls_use ..)) trivial
    rcases hx : r.2.procs[0]? with _ | x <;> simp only [drive, Move.proc, hx, hc]
    · trivial
    · refine calls_elim fun _ => ?_
      simp only [step]
      split <;> trivial
  · simp only [order, serve_call, answer]
    rcases hc : s.record with _ | c <;> simp only [drive, hc]
    · trivial
    · exact .bind_le (b := 3) (.each fun _ => calls_signedBy ..) (fun _ => .ite trivial (.bind (b := 2) (.map (calls_ask _)) fun _ =>
        .bind (a := 0) (b := 2) (calls_closed _) fun _ => .bind (b := 1) (calls_ask _) fun _ => .bind (b := 0) (calls_signOn ..) fun _ =>
          trivial)) (by omega)
  · simp only [order, serve_call, answer]
    rcases hc : s.record with _ | c <;> rcases hx : s.procs[i.val]? with _ | x <;> simp only [drive, Move.proc, hx, hc]
    exacts [trivial, trivial, trivial, .map (calls_deal ..)]
  · generalize Sent.head _ = o
    cases o
    · trivial
    · rw [Option.elim_some, serve_seq]; exact .bind (b := 1) (q _ _) fun _ => q _ _
  · simp only [order, serve_call, answer]
    rcases hc : s.record with _ | c <;> rcases hx : s.procs[i.val]? with _ | x <;> simp only [drive, Move.proc, hx, hc]
    any_goals trivial
    refine calls_elim fun _ => ?_
    simp only [step]
    exact .ite trivial (.map (calls_test ..))
end Counts

/-! ## The runs -/
variable (S : Prop) (ν : (x : In p π) → PMF x.Out) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite)
  (H : Bytes → Out) (E : Rho → Mat)
/-- The chance of an event of the parties' last state, with the real or the ideal service and the oracle `ν`. -/
def odds (𝒜 : Adversary p π) (φ : State p π → Prop) : ℝ := chance p.C S fun keys => (φ ·.2) <$> aside ν (served enc mat Γ H E 𝒜 keys)
/-- Party `j` has passed the test. -/
def Passed (s : State p π) (j : Party p) : Prop := ∃ x ∈ s.procs, x.party = j ∧ x.seen.isSome
/-- The points from dealer `i` that passed the test lie on polynomials of degree `f`. -/
def Fits (s : State p π) (i : Party p) : Prop :=
  ∃ c : Rows p (Poly p), ∀ x ∈ s.procs, x.seen.isSome → x.points i = fun t => (c t).at x.party
/-- The oracle with digests of one value. -/
def blunt : (x : In p π) → PMF x.Out | .hash _ => .pure 0 | x => x.law
/-- A move of the item from `i` to `j` by 1 in the first row, which the mask rows cancel under the challenge. -/
def shift (i j i' j' : Party p) (γ : Ext Fq) : Rows p Fq := if i' = i ∧ j' = j then balanced γ fun u => if u = 0 then 1 else 0 else 0
variable {S ν enc mat Γ H E} {z₀ : Seeds p.N π}

theorem odds_eq (𝒜 φ) : odds S ν enc mat Γ H E 𝒜 φ = (mean (dist (seeds π)) fun z => mean (lawWith (lazily ν fun x b =>
    dist (service p.C S S z x b)) (served enc mat Γ H E 𝒜 z.public) (.empty, fun _ => none)) fun r => Common.ind (φ r.1.2)).toReal := by
  rw [odds, chance, pr_closed, dist_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [dist_map, dist_serve, mean_map, mean_lawWith_map, asideLazily, mean_map]
theorem clash_eq : clash z₀ = (mean (dist (seeds π)) fun z => Common.ind (¬ Apart z₀ z.public)).toReal := by
  rw [clash, pr_closed, dist_map, mean_map]
theorem Perfect.sound (h : Perfect π) {z : Seeds p.N π} (hz : z ∈ (dist (seeds π)).support) : Sound z := by
  simp only [seeds, dist_bind, dist_each, PMF.mem_support_bind_iff, dist_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, h₁, _, h₂, _, h₃, _, -, rfl⟩ := hz
  exact ⟨fun i => h.sig _ (Ladder.each_support h₁ i), fun i l =>
    h.kem _ (Ladder.each_support h₂ l) _ (Ladder.each_support (Ladder.each_support h₃ i) l)⟩
theorem odds_one (hπ : Perfect π) {𝒜 φ} (h : ∀ z, Sound z → Apart z₀ z.public → ∀ g : (x : In p π) → x.Out, (∀ x, g x ∈ (ν x).support) →
    Sure S g z (served enc mat Γ H E 𝒜 z.public) .empty fun o _ => φ o.2) : 1 ≤ odds S ν enc mat Γ H E 𝒜 φ + clash z₀ := by
  have fin {f : Seeds p.N π → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) : mean (dist (seeds π)) f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun z _ => hf z)
  have f₁ := fin fun z => mean_le (lawWith (lazily ν fun x b => dist (service p.C S S z x b)) (served enc mat Γ H E 𝒜 z.public)
    (.empty, fun _ => none)) fun r _ => ind_le_one (φ r.1.2)
  have f₂ := fin fun z => ind_le_one (¬ Apart z₀ z.public)
  rw [odds_eq, clash_eq, ← ENNReal.toReal_add f₁ f₂, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f₁, f₂⟩) ?_
  rw [← mean_add]
  refine le_mean _ fun z hz => ?_
  by_cases ha : Apart z₀ z.public
  swap
  · rw [ind_pos ha]; exact le_add_self
  refine le_add_right (le_mean _ fun r hr => (ind_pos ?_).ge)
  obtain ⟨h₁, h₂⟩ := lazily_support _ _ _ _ _ r hr
  refine h z (hπ.sound hz) ha (fun x => (r.2.2 x).getD (ν x).support_nonempty.some) (fun x => ?_) _
    (h₂ _ fun x v e => by rw [Option.mem_def.1 e]; rfl)
  rcases e : r.2.2 x with _ | v
  exacts [(ν x).support_nonempty.some_mem, h₁ x v e]
theorem Tidy.every (hp : Tidy p) {s : State p π} {T : Proc p π → Party p → Prop} (hl : s.procs.length = #p.Cᶜ)
    (h : ∀ j ∉ p.C, ∃ x, s.procs[j.val]? = some x ∧ T x j) : ∀ x ∈ s.procs, ∃ j ∉ p.C, T x j := fun x hx => by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have hN : #p.Cᶜ ≤ p.N := (card_le_univ _).trans (by simp)
  have hj : (⟨n, by omega⟩ : Party p) ∉ p.C := fun k => by have := (hp.first _).1 k; dsimp only at this; omega
  obtain ⟨y, hy, k⟩ := h _ hj
  rw [List.getElem?_eq_getElem hn] at hy
  cases hy; exact ⟨_, hj, k⟩
theorem shift_fits {i j : Party p} (ne : j ≠ i) (hs : j ∉ seeded (honest p) i) (i' j' : Party p) (γ) :
    total γ (shift i j i' j' γ) = 0 ∧ (j' = i' ∨ j' ∈ seeded (honest p) i' → shift i j i' j' γ = 0) := by
  unfold shift; split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨by simpa using total_balanced (p := p) γ (fun u => if u = 0 then 1 else 0) 1, fun k => (k.elim ne hs).elim⟩
  · exact ⟨by simpa [Pi.zero_def] using total_balanced (p := p) γ 0 0, fun _ => rfl⟩
theorem shift_first (hr : 0 < p.rows) (i j : Party p) (γ) : shift i j i j γ ⟨0, by omega⟩ = 1 := by simp [shift, balanced, hr]
theorem moved_zero (a : Parcel π) : moved (0 : Rows p Fq) a = a :=
  congrArg (Parcel.mk _ _ _) (List.ext_getElem (by simp) fun n _ _ => by simp [nth])

/-- Witness: all honest parties start, deal and pass the test, on points that fit the dealers' polynomials. -/
theorem passes [Inhabited π.kem.CT] (hp : Tidy p) (hπ : Perfect π) (h₀ : Sound z₀) (S enc mat Γ H E) :
    Counted enc mat Γ H E (courier enc z₀ 0) (13 * p.N ^ 2 + 12 * p.N + 2) (4 * p.N + 1) ∧
    1 ≤ odds S In.law enc mat Γ H E (courier enc z₀ 0) (fun s => ∀ j ∉ p.C, Passed s j ∧ Fits s j) + clash z₀ := by
  refine ⟨counted enc mat Γ H E z₀ 0, odds_one hπ fun z hz ha g _ r hr => ?_⟩
  obtain ⟨hl, task, M, K, -, h⟩ := courier_runs hp hz h₀ ha
    (fun _ _ γ => ⟨by simpa [Pi.zero_def] using total_balanced (p := p) γ 0 0, fun _ => rfl⟩) r hr
  have T {x j} (k : Tested S g z task M K 0 x j) := (if_pos fun _ _ _ => by
    exact congrArg (fun u => g (.hash (.parcel (some u)))) (moved_zero _)).mp k.2.2
  refine fun j hj => ⟨?_, polys g task M j (K j), fun x hx _ => ?_⟩
  · obtain ⟨x, hx, k⟩ := h j hj
    exact ⟨x, List.mem_of_getElem? hx, k.1, (T k).1⟩
  · obtain ⟨l, -, k⟩ := hp.every hl h x hx
    rw [(T k).2 j hj, k.1]; exact add_zero _
/-- Control: with digests of one value, all members pass the test although the points from `i` fit no polynomials. -/
theorem shifted (hp : Tidy p) (hπ : Perfect π) (h₀ : Sound z₀) (hf : p.f + 2 ≤ #p.Cᶜ) (hr : 0 < p.rows) {i j} (hi : i ∉ p.C) (hj : j ∉ p.C)
    (ne : j ≠ i) (hs : j ∉ seeded (honest p) i) (S enc mat Γ H E) :
    1 ≤ odds S blunt enc mat Γ H E (courier enc z₀ (shift i j)) (fun s => (∀ l ∉ p.C, Passed s l) ∧ ¬ Fits s i) + clash z₀ := by
  refine odds_one hπ fun z hz ha g hg r hr' => ?_
  obtain ⟨hl, task, M, K, -, h⟩ := courier_runs hp hz h₀ ha (shift_fits ne hs) r hr'
  have zero (x) : g (.hash x) = 0 := (PMF.mem_support_pure_iff _ _).1 (hg (.hash x))
  have T {x l} (k : Tested S g z task M K (shift i j) x l) := (if_pos fun _ _ _ => by rw [zero, zero]).mp k.2.2
  refine ⟨fun l hl => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨x, hx, k⟩ := h l hl
    exact ⟨x, List.mem_of_getElem? hx, k.1, (T k).1⟩
  let t : Fin (p.rows + 16) := ⟨0, by omega⟩
  have e (l) (hl : l ∉ p.C) : (c t).at l = (polys g task M i (K i) t).at l + shift i j i l (gammaOf S g z task M i (K i)) t := by
    obtain ⟨x, hx, k⟩ := h l hl
    have := congrFun ((hc x (List.mem_of_getElem? hx) (T k).1).symm.trans ((T k).2 i hi)) t
    rwa [k.1] at this
  have same : (c t).poly - (polys g task M i (K i) t).poly = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((p.Cᶜ.erase j).image point) (fun u hu => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hu
      rw [Polynomial.eval_sub, Poly.eval_poly, Poly.eval_poly, e l (mem_compl.1 (mem_erase.1 hl).2), shift,
        if_neg fun k => (mem_erase.1 hl).1 k.2]
      simp
    · rw [card_image_of_injective _ (point_injective hp.ok.1), card_erase_of_mem (mem_compl.2 hj)]
      have := (Polynomial.natDegree_sub_le _ _).trans (max_le (c t).natDegree_poly (polys g task M i (K i) t).natDegree_poly)
      omega
  have := congrArg (Polynomial.eval (point j)) same
  rw [Polynomial.eval_sub, Poly.eval_poly, Poly.eval_poly, e j hj, shift_first hr] at this
  simp at this
/-- Twin: with real digests, member `j` passes the test on the moved item only if two inputs of the hash collide. -/
theorem caught [Inhabited π.kem.CT] (hp : Tidy p) (hπ : Perfect π) (h₀ : Sound z₀) (hr : 0 < p.rows) {i j} (hi : i ∉ p.C) (ne : j ≠ i)
    (hs : j ∉ seeded (honest p) i) (S enc mat Γ H E) :
    odds S In.law enc mat Γ H E (courier enc z₀ (shift i j)) (Passed · j) ≤ (13 * p.N ^ 2 + 12 * p.N + 2) ^ 2 / 2 ^ 512 + clash z₀ := by
  let f : (x : In p π) → x.Out → Digest ⊕ In p π := fun x v => match x, v with | .hash _, v => .inl v | x, _ => .inr x
  let n := 13 * p.N ^ 2 + 12 * p.N + 2
  have bound (z : Seeds p.N π) (hz : Sound z) (ha : Apart z₀ z.public) : mean (lawWith (lazily In.law fun x b => dist (service p.C S S z x b))
      (served enc mat Γ H E (courier enc z₀ (shift i j)) z.public) (.empty, fun _ => none)) (fun r => Common.ind (Passed r.1.2 j)) ≤
      n * (n * (2 ^ 512)⁻¹) := by
    have b := ro_birthday In.law f (γ := (2 ^ 512)⁻¹) (fun x y w ne => ?_) ((served enc mat Γ H E (courier enc z₀ (shift i j)) z.public).serve
      (drawing fun x b => dist (service p.C S S z x b)) .empty) (n := n) (s₀ := 0) (Prog.Calls.law (by
        simpa using Prog.Calls.serve (k := 1) (fun x _ => by
          rcases x with x | x; exacts [.sample _ _, .map (.call_one _)]) (counted enc mat Γ H E z₀ (shift i j) z.public).1 Book.empty))
      (fun _ => none) (by simp [Tab.size, Tab.dom])
    swap
    · by_cases hx : ∃ u, x = .hash u
      · obtain ⟨u, rfl⟩ := hx
        refine le_trans (mean_mono _ fun v _ => ind_mono (p' := v = (f y w).elim id 0) fun e => by rw [← e]; rfl)
          ((mean_ind_eq _ _).le.trans ((unif_apply _).le.trans ?_))
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have apart (v) : f x v ≠ f y w := by
          have : f x v = .inr x := by cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ hx
          rw [this]; cases y <;> simp_all [f]
        exact mean_le _ fun v _ => (ind_neg (apart v)).trans_le zero_le
    dsimp only at b
    rw [mean_lawWith_serve, under_drawing, ind_neg (by simp), zero_add, Nat.cast_zero, zero_add] at b
    refine (mean_mono _ fun r hr' => ind_mono fun ⟨x, hx, hj, seen⟩ => ?_).trans b
    let g₀ : (x : In p π) → x.Out := fun x => (r.2.2 x).getD x.law.support_nonempty.some
    have above (y) (v) (e : v ∈ r.2.2 y) : g₀ y = v := by simp only [g₀, Option.mem_def.1 e]; rfl
    have run (g) (hg) := courier_runs hp hz h₀ ha (shift_fits ne hs) _ ((lazily_support _ _ _ _ _ r hr').2 g hg)
    obtain ⟨hl, task, M, K, hM, h⟩ := run g₀ above
    obtain ⟨y, hy, ty⟩ := h i hi
    have hj' : j ∉ p.C := by obtain ⟨l, hl, k⟩ := hp.every hl h x hx; exact hj ▸ k.1 ▸ hl
    let a := parcel S g₀ z task M i (K i) j
    let A (γ) : Node p π := .parcel (some (moved (shift i j i j γ) a))
    let x₀ : Node p π := .gamma (sidOf g₀ task M) i (digests S g₀ z task M i (K i))
    have all (g : (x : In p π) → x.Out) (hg : ∀ x, ∀ v ∈ r.2.2 x, g x = v) :
        g (.hash (A (g (.coin (g (.hash x₀)))))) = g (.hash (.parcel (some a))) := by
      obtain ⟨hl, task', M', K', -, h'⟩ := run g hg
      obtain ⟨y', hy', ty'⟩ := h' i hi
      cases hy.symm.trans hy'
      obtain ⟨l, -, k⟩ := hp.every hl h' x hx
      cases hj.symm.trans k.1
      have e₁ := (Batch.mk.inj (Option.some.inj (ty.2.1.1.symm.trans ty'.2.1.1))).1
      have e₂ := Prod.mk.inj (Option.some.inj (ty.2.1.2.1.symm.trans ty'.2.1.2.1))
      have e₃ : parcel S g z task' M' i (K' i) j = a := by
        have := congrFun e₂.2 j
        rw [parcels, parcels, if_pos ⟨hj', ne⟩, if_pos ⟨hj', ne⟩] at this
        exact (Option.some.inj this).symm
      have c := k.2.2
      split_ifs at c with c'
      · have := c' i hi ne.symm
        rwa [e₃, gammaOf, ← e₁, show digests S g z task' M' i (K' i) = _ from (congrArg Head.digests e₂.1).symm] at this
      · rw [c] at seen; cases seen
    have apart : In.hash (A (g₀ (.coin (g₀ (.hash x₀))))) ≠ .hash (.parcel (some a)) := fun e => by
      have e := congrArg Parcel.item (Option.some.inj (Node.parcel.inj (In.hash.inj e)))
      have len : 0 < a.item.length := by simp [a, parcel, hM, hs, flat]
      have := congrArg (·[0]?) e
      simp only [moved, List.getElem?_mapIdx, List.getElem?_eq_getElem len, Option.map_some, Option.some.injEq, add_eq_left] at this
      exact one_ne_zero ((shift_first hr i j _).symm.trans ((nth_lt _ 0 (by omega)).symm.trans this))
    have one (v : Digest) : v + 1 ≠ v := fun e => absurd (congrFun (add_eq_left.1 e) 0) (by decide)
    have upd (u) (v) (e : r.2.2 (.hash u) = none) (y) (w) (hw : w ∈ r.2.2 y) : Function.update g₀ (.hash u) v y = w := by
      rw [Function.update_of_ne (by rintro rfl; rw [e] at hw; cases hw)]; exact above y w hw
    rcases e₁ : r.2.2 (.hash (A (g₀ (.coin (g₀ (.hash x₀)))))) with _ | v₁
    · have := all _ (upd _ (g₀ (.hash (.parcel (some a))) + 1) e₁)
      rw [Function.update_of_ne (a := In.hash x₀) (by simp [x₀, A]), Function.update_of_ne (a := In.coin _) (by simp),
        Function.update_of_ne apart.symm] at this
      exact absurd ((Function.update_self ..).symm.trans this) (one _)
    rcases e₂ : r.2.2 (.hash (.parcel (some a))) with _ | v₂
    · have := all _ (upd _ (g₀ (.hash (A (g₀ (.coin (g₀ (.hash x₀)))))) + 1) e₂)
      rw [Function.update_of_ne (a := In.hash x₀) (by simp [x₀]), Function.update_of_ne (a := In.coin _) (by simp),
        Function.update_of_ne apart, Function.update_self] at this
      exact absurd this.symm (one _)
    exact ⟨_, _, v₁, v₂, apart, e₁, e₂, congrArg Sum.inl ((above _ _ e₁).symm.trans ((all g₀ above).trans (above _ _ e₂)))⟩
  have f₂ : mean (dist (seeds π)) (fun z : Seeds p.N π => Common.ind (¬ Apart z₀ z.public)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
  rw [odds_eq, clash_eq]
  refine (ENNReal.toReal_mono (b := n * (n * (2 ^ 512)⁻¹) + mean (dist (seeds π)) fun z : Seeds p.N π => Common.ind (¬ Apart z₀ z.public))
    (ENNReal.add_ne_top.2 ⟨by finiteness, f₂⟩) ?_).trans_eq ?_
  · rw [← mean_const (dist (seeds π)) (n * _ : ℝ≥0∞), ← mean_add]
    refine mean_mono _ fun z hz => ?_
    by_cases ha : Apart z₀ z.public
    · exact le_add_right (bound z (hπ.sound hz) ha)
    · rw [ind_pos ha]; exact le_add_left (mean_le _ fun _ _ => ind_le_one _)
  · rw [ENNReal.toReal_add (by finiteness) f₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← mul_assoc, ← sq, div_eq_mul_inv]
    simp only [n]; push_cast; rfl
/-- The three runs at 3 of 5 with one corrupt party, on toy primitives, for the real and the ideal service. -/
theorem at_five (S enc mat Γ H E) : let p := Engine.Witness.five; let z₀ := toyKeys 5
    1 ≤ odds (p := p) S In.law enc mat Γ H E (courier enc z₀ 0) (fun s => ∀ j ∉ p.C, Passed s j ∧ Fits s j) + 50 / 2 ^ 256 ∧
    1 ≤ odds (p := p) S blunt enc mat Γ H E (courier enc z₀ (shift 0 3)) (fun s => (∀ l ∉ p.C, Passed s l) ∧ ¬ Fits s 0) + 50 / 2 ^ 256 ∧
    odds (p := p) S In.law enc mat Γ H E (courier enc z₀ (shift 0 3)) (Passed · 3) ≤ 387 ^ 2 / 2 ^ 512 + 50 / 2 ^ 256 := by
  have : Inhabited toy.kem.CT := ⟨(0 : Key)⟩
  have h₀ : Sound (p := Engine.Witness.five) (toyKeys 5) := ⟨(toy_sound 5).1, (toy_sound 5).2⟩
  have c : clash (p := Engine.Witness.five) (toyKeys 5) ≤ 50 / 2 ^ 256 := (toy_clash tidy_five.ok).trans_eq (by congr 1; norm_num)
  have hs : (3 : Party Engine.Witness.five) ∉ seeded (honest Engine.Witness.five) 0 := by decide
  refine ⟨(passes tidy_five toy_perfect h₀ ..).2.trans (add_le_add le_rfl c), (shifted tidy_five toy_perfect h₀ (by decide) (by decide)
    (by decide) (by decide) (by decide) hs ..).trans (add_le_add le_rfl c),
    (caught tidy_five toy_perfect h₀ (by decide) (by decide) (by decide) hs ..).trans (add_le_add (le_of_eq ?_) c)⟩
  congr 2; norm_num
end Gyre.Keyed.Typed.Witness
