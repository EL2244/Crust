import Gyre.Links.Witness.HashedRun
import Gyre.Links.Witness.Toys
/-! # Witnesses and a control for the game with real digests

A courier carries the messages of the honest parties, who then start, deal and pass the test. With digests of one value the same
courier moves an item after it has read the challenge, and the members pass on points that fit no polynomial. With real digests the
member refuses, but for a collision. -/
noncomputable section
namespace Gyre.Links.Hashed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-! ## The premises can be met -/
instance : Countable (Head p) := Function.Injective.countable (f := fun h => (h.digests, h.sigma)) fun ⟨_, _⟩ ⟨_, _⟩ e => by simp_all
instance : Countable Job := Function.Injective.countable (β := Option (Digest × ℕ × ℕ))
  (f := fun | .keygen => none | .sign a w B => some (a, w, B)) fun a b e => by cases a <;> cases b <;> simp_all
instance : Countable Claim := Function.Injective.countable (β := Option (Digest × Option Digest))
  (f := fun | .vote => none | .vouch V => some (V, none) | .shares V v => some (V, some v))
  fun a b e => by cases a <;> cases b <;> simp_all
instance [Countable π.kem.EK] : Countable (Text p π) := Function.Injective.countable
  (β := ((Job × Digest × π.kem.EK) ⊕ (Digest × Head p)) ⊕ Party p ⊕ (Digest × Claim)) (f := fun
    | .hello j n e => .inl (.inl (j, n, e)) | .head s h => .inl (.inr (s, h)) | .objection i => .inr (.inl i)
    | .claim s y => .inr (.inr (s, y))) fun a b e => by cases a <;> cases b <;> simp_all
/-- If keys and ciphertexts are countable, the signed texts of both games have one-to-one encodings. -/
theorem encodes [Countable π.kem.EK] [Countable π.kem.CT] : (∃ enc : Text p π → Bytes, Function.Injective enc) ∧
    ∃ enc₀ : Links.Text p π.bare → Bytes, Function.Injective enc₀ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Text p π)
  have : Countable π.bare.kem.EK := ‹Countable π.kem.EK›
  have : Countable π.bare.kem.CT := ‹Countable π.kem.CT›
  exact ⟨⟨fun t => List.replicate (f t) 0, fun a b e => hf (by simpa using congrArg List.length e)⟩, Links.Witness.encodes⟩
/-- Signatures and encapsulations that never fail. -/
structure Perfect (π : Primitives) : Prop where
  sig : ∀ k ∈ (dist π.sig.keygen).support, ∀ m, ∀ σ ∈ (dist (π.sig.sign k.2 m)).support, ∃ a, σ = some a ∧ π.checks k.1 m a
  kem : ∀ k ∈ (dist π.kem.keygen).support, ∀ c ∈ (dist (π.kem.encaps k.1)).support, π.opens k.2 c.1 = c.2
theorem toy_perfect : Perfect (Links.Witness.toy True 0) :=
  ⟨fun _ _ _ _ h => ⟨(), (PMF.mem_support_pure_iff _ _).1 h, trivial⟩, fun _ _ c h => by
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((dist_map (fun k : Key => (k, k)) (sample (unif Key))) ▸ h)
    exact add_zero k⟩
theorem tidy_four : Tidy Engine.Witness.four ∧ Engine.Witness.four.f + 2 ≤ #Engine.Witness.four.Cᶜ := by
  have : #Engine.Witness.four.Cᶜ = 3 := by decide
  exact ⟨⟨Engine.Witness.roomy_four.1, by rw [this]; decide, by rw [this]; decide, by rw [this]; decide, le_rfl⟩, this.ge⟩
theorem tidy_large : Tidy Engine.Witness.large ∧ Engine.Witness.large.f + 2 ≤ #Engine.Witness.large.Cᶜ := by
  have : #Engine.Witness.large.Cᶜ = 17 := by decide
  exact ⟨⟨Engine.Witness.roomy_large.1, by rw [this]; decide, by rw [this]; decide, by rw [this]; decide, le_rfl⟩, by rw [this]; decide⟩

/-! ## Counts -/
section Counts
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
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
theorem calls_signedBy (i m s) : (signedBy enc i m s).Calls Sum.isRight 0 := calls_elim fun _ => calls_use ..
theorem calls_deal (x M a o) : (deal enc x M a o).Calls Sum.isRight (4 * p.N + 2) := by
  refine .bind_le (a := 0) (b := 4 * p.N + 2) (.bind (a := 0) (b := 0) (calls_none fun _ => calls_elim fun _ => calls_signedBy ..) fun _ =>
    .bind (a := 0) (b := 0) (calls_none fun _ => calls_none fun _ => calls_elim fun _ => .map (calls_signedBy ..)) fun _ => trivial)
    (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 1) (calls_ask _) (fun _ => ?_) (by omega)
  refine .bind_le (b := 4 * p.N + 1) (calls_none fun l => by split; exacts [.map (calls_closed _), calls_use ..])
    (fun _ => .ite trivial (.sample_bind fun _ => ?_)) (by omega)
  exact .mono (.bind (.each fun _ => calls_ask _) fun _ => .bind (.each fun _ => .map (calls_ask _)) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => .map (.map (calls_ask _))) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => .map (calls_ask _)) fun _ =>
    .bind (calls_ask _) fun _ => .bind (calls_use _ 0) fun _ => .pure _ 0) (by omega)
theorem calls_test (x sid M D h w s a) : (test enc x sid M D h w s a).Calls Sum.isRight (5 * p.N + 1) := by
  refine .bind_le (b := 5 * p.N + 1) (.map (calls_none fun _ => calls_elim fun _ => calls_signedBy ..)) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (a := p.N * 1 + (p.N * 1 + 0)) (b := 3 * p.N + 1) (.bind (.each fun _ => calls_elim fun _ => .map (calls_ask _)) fun _ =>
    .bind (.each fun _ => calls_elim fun _ => calls_ask _) fun _ => .pure _ 0) (fun _ => .ite trivial ?_) (by omega)
  refine .bind_le (b := p.N + 1) (.each (a := 2) fun _ => calls_elim fun _ => ?_) (fun _ => .ite ?_ ?_) (by omega)
  · unfold unmask
    dsimp only
    split <;> exact .bind (a := 0) (b := 2) (by first | exact calls_use .. | trivial) fun _ => .bind (b := 1) (calls_ask _) fun _ =>
      .bind (b := 0) (calls_ask _) fun _ => trivial
  · exact .bind_le (b := 0) (calls_none fun _ => .ite (calls_use ..) trivial) (fun _ => trivial) (by omega)
  · exact .bind_le (b := 1) (.each (a := 1) fun _ => by split; exacts [.map (calls_ask _), trivial])
      (fun _ => .ite (.map (calls_ask _)) trivial) (by omega)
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
theorem counted [Inhabited π.kem.CT] (δ) : Counted enc Γ H E (courier δ) (9 * p.N ^ 2 + 5 * p.N + 1) (3 * p.N) := fun k => by
  refine ⟨?_, .mono (.bind (calls_none fun _ => .call_zero rfl 0) fun _ => .bind (calls_none fun _ => .call_zero rfl 0) fun _ =>
      .bind (.call_one _) fun _ => .bind (.each fun _ => calls_elim fun _ => .call_one _) fun _ =>
      .bind (calls_none fun _ => .call_zero rfl 0) fun _ => .pure _ 0) (by omega),
    .mono (.bind (.each fun _ => .call_one _) fun _ => .bind (.each fun _ => .call_one _) fun _ => .bind (.call_zero rfl 0) fun _ =>
      .bind (calls_none fun _ => calls_elim fun _ => .call_zero rfl 0) fun _ =>
      .bind (.each fun _ => .call_one _) fun _ => .pure _ 0) (by omega)⟩
  simp only [served, courier, serve_seq]
  refine .mono (.bind (calls_each (m := 1) (fun i s => ?_) _) fun _ => .bind (calls_each (m := 4 * p.N + 2) (fun i s => ?_) _) fun _ =>
    .bind (a := 1) ?_ fun _ => .bind (calls_each (m := 1) (fun i s => ?_) _) fun _ =>
    .bind (calls_each (m := 5 * p.N + 1) (fun i s => ?_) _) fun _ => .pure _ 0) (le_of_eq (by ring))
  · simp only [order, serve_call, answer, drive]
    split
    exacts [.bind (b := 1) (calls_closed _) fun _ => .bind (b := 0) (calls_ask _) fun _ => .bind (b := 0) (calls_use _ 0) fun _ => trivial,
      trivial]
  · simp only [order, serve_call, answer]
    rcases hx : s.procs[i.val]? with _ | x <;> simp only [drive, Move.proc, hx]
    exacts [trivial, .map (calls_deal ..)]
  · rw [query, serve_call]; exact .map (calls_ask _)
  · generalize Sent.head _ = o
    cases o
    · trivial
    · rw [Option.elim_some, query, serve_call]; exact .map (calls_ask _)
  · simp only [order, serve_call, answer]
    rcases hx : s.procs[i.val]? with _ | x <;> simp only [drive, Move.proc, hx]
    · trivial
    · refine calls_elim fun _ => ?_
      simp only [step]
      exact .ite trivial (.map (calls_test ..))
end Counts

/-! ## The runs -/
variable (S : Prop) (ν : (x : In p π) → PMF x.Out) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The chance of an event of the parties' last state, with the real or the ideal service and the oracle `ν`. -/
def odds (𝒜 : Adversary p π) (φ : State p π → Prop) : ℝ := chance p.C S fun keys => (φ ·.2) <$> aside ν (served enc Γ H E 𝒜 keys)
/-- Party `j` has passed the test. -/
def Passed (s : State p π) (j : Party p) : Prop := ∃ x ∈ s.procs, x.party = j ∧ x.seen.isSome
/-- The points from dealer `i` that passed the test lie on polynomials of degree `f`. -/
def Fits (s : State p π) (i : Party p) : Prop :=
  ∃ c : Rows p (Poly p), ∀ x ∈ s.procs, x.seen.isSome → x.points i = fun t => (c t).at x.party
/-- The oracle with digests of one value. -/
def blunt : (x : In p π) → PMF x.Out | .hash _ => .pure 0 | x => x.law
/-- A move of the item from `i` to `j` by 1 in the first row, which the mask rows cancel under the challenge. -/
def shift (i j i' j' : Party p) (γ : Ext Fq) : Rows p Fq := if i' = i ∧ j' = j then balanced γ fun u => if u = 0 then 1 else 0 else 0
variable {S ν enc Γ H E}

theorem odds_eq (𝒜 φ) : odds S ν enc Γ H E 𝒜 φ = (mean (dist (seeds π)) fun z => mean (lawWith (lazily ν fun x b =>
    dist (service p.C S S z x b)) (served enc Γ H E 𝒜 z.public) (.empty, fun _ => none)) fun r => Common.ind (φ r.1.2)).toReal := by
  rw [odds, chance, pr_closed, dist_bind, mean_bind]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [dist_map, dist_serve, mean_map, mean_lawWith_map, asideLazily, mean_map]
theorem Perfect.sound (h : Perfect π) {z : Seeds p.N π} (hz : z ∈ (dist (seeds π)).support) : Sound z := by
  simp only [seeds, dist_bind, dist_each, PMF.mem_support_bind_iff, dist_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, h₁, _, h₂, _, h₃, _, -, rfl⟩ := hz
  exact ⟨fun i => h.sig _ (Ladder.each_support h₁ i), fun i l =>
    h.kem _ (Ladder.each_support h₂ l) _ (Ladder.each_support (Ladder.each_support h₃ i) l)⟩
theorem odds_one (hπ : Perfect π) {𝒜 φ} (h : ∀ z, Sound z → ∀ g : (x : In p π) → x.Out, (∀ x, g x ∈ (ν x).support) →
    Sure S g z (served enc Γ H E 𝒜 z.public) .empty fun o _ => φ o.2) : odds S ν enc Γ H E 𝒜 φ = 1 := by
  rw [odds_eq, Links.Witness.mean_one _ fun z hz => Links.Witness.mean_one _ fun r hr => ind_pos ?_, ENNReal.toReal_one]
  obtain ⟨h₁, h₂⟩ := lazily_support _ _ _ _ _ r hr
  refine h z (hπ.sound hz) (fun x => (r.2.2 x).getD (ν x).support_nonempty.some) (fun x => ?_) _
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
theorem total_shift (i j i' j' : Party p) (γ) : total γ (shift i j i' j' γ) = 0 := by
  unfold shift; split
  · simpa using total_balanced (p := p) γ (fun u => if u = 0 then 1 else 0) 1
  · simpa [Pi.zero_def] using total_balanced (p := p) γ 0 0
theorem shift_first (hr : 0 < p.rows) (i j : Party p) (γ) : shift i j i j γ ⟨0, by omega⟩ = 1 := by simp [shift, balanced, hr]

/-- Witness: all honest parties start, deal and pass the test, on points that fit the dealers' polynomials. -/
theorem passes [Inhabited π.kem.CT] (hp : Tidy p) (hπ : Perfect π) (S enc Γ H E) :
    Counted enc Γ H E (courier (p := p) (π := π) 0) (9 * p.N ^ 2 + 5 * p.N + 1) (3 * p.N) ∧
    odds S In.law enc Γ H E (courier 0) (fun s => ∀ j ∉ p.C, Passed s j ∧ Fits s j) = 1 := by
  refine ⟨counted enc Γ H E 0, odds_one hπ fun z hz g _ r hr => ?_⟩
  obtain ⟨hl, M, K, -, h⟩ := courier_runs hp hz (fun _ _ γ => by simpa [Pi.zero_def] using total_balanced (p := p) γ 0 0) _ r hr
  have T {x j} (k : Tested S g z M K 0 x j) := (if_pos fun _ _ a _ => by
    exact congrArg (fun u => g (.hash (.parcel u))) (congrArg (Wire.mk _ _ _ _) (add_zero _))).mp k.2.2.2
  refine fun j hj => ⟨?_, polys g M j (K j), fun x hx _ => ?_⟩
  · obtain ⟨x, hx, k⟩ := h j hj
    exact ⟨x, List.mem_of_getElem? hx, k.1, (T k).1⟩
  · obtain ⟨l, -, k⟩ := hp.every hl h x hx
    rw [(T k).2 j hj, k.1]; exact add_zero _
/-- Control: with digests of one value, all members pass the test although the points from `i` fit no polynomials. -/
theorem shifted (hp : Tidy p) (hπ : Perfect π) (hf : p.f + 2 ≤ #p.Cᶜ) (hr : 0 < p.rows) {i j} (hi : i ∉ p.C) (hj : j ∉ p.C) (S enc Γ H E) :
    odds (π := π) S blunt enc Γ H E (courier (shift i j)) (fun s => (∀ l ∉ p.C, Passed s l) ∧ ¬ Fits s i) = 1 := by
  refine odds_one hπ fun z hz g hg r hr' => ?_
  obtain ⟨hl, M, K, -, h⟩ := courier_runs hp hz (total_shift i j) _ r hr'
  have zero (x) : g (.hash x) = 0 := (PMF.mem_support_pure_iff _ _).1 (hg (.hash x))
  have T {x l} (k : Tested S g z M K (shift i j) x l) := (if_pos fun _ _ _ _ => by rw [zero, zero]).mp k.2.2.2
  refine ⟨fun l hl => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨x, hx, k⟩ := h l hl
    exact ⟨x, List.mem_of_getElem? hx, k.1, (T k).1⟩
  let t : Fin (p.rows + 16) := ⟨0, by omega⟩
  have e (l) (hl : l ∉ p.C) : (c t).at l = (polys g M i (K i) t).at l + shift i j i l (gamma S g z M i (K i)) t := by
    obtain ⟨x, hx, k⟩ := h l hl
    have := congrFun ((hc x (List.mem_of_getElem? hx) (T k).1).symm.trans ((T k).2 i hi)) t
    rwa [k.1] at this
  have same : (c t).poly - (polys g M i (K i) t).poly = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((p.Cᶜ.erase j).image point) (fun u hu => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hu
      rw [Polynomial.eval_sub, Poly.eval_poly, Poly.eval_poly, e l (mem_compl.1 (mem_erase.1 hl).2), shift,
        if_neg fun k => (mem_erase.1 hl).1 k.2]
      simp
    · rw [card_image_of_injective _ (point_injective hp.ok.1), card_erase_of_mem (mem_compl.2 hj)]
      have := (Polynomial.natDegree_sub_le _ _).trans (max_le (c t).natDegree_poly (polys g M i (K i) t).natDegree_poly)
      omega
  have := congrArg (Polynomial.eval (point j)) same
  rw [Polynomial.eval_sub, Poly.eval_poly, Poly.eval_poly, e j hj, shift_first hr] at this
  simp at this
/-- Twin: with real digests, member `j` passes the test on the moved item only if two inputs of the hash collide. -/
theorem caught [Inhabited π.kem.CT] (hp : Tidy p) (hπ : Perfect π) (hr : 0 < p.rows) {i j} (hi : i ∉ p.C) (S enc Γ H E) :
    odds (π := π) S In.law enc Γ H E (courier (shift i j)) (Passed · j) ≤ (9 * p.N ^ 2 + 5 * p.N + 1) ^ 2 / 2 ^ 512 := by
  let f : (x : In p π) → x.Out → Digest ⊕ In p π := fun x v => match x, v with | .hash _, v => .inl v | x, _ => .inr x
  let n := 9 * p.N ^ 2 + 5 * p.N + 1
  have bound (z : Seeds p.N π) (hz : Sound z) : mean (lawWith (lazily In.law fun x b => dist (service p.C S S z x b))
      (served enc Γ H E (courier (shift i j)) z.public) (.empty, fun _ => none)) (fun r => Common.ind (Passed r.1.2 j)) ≤
      n * (n * (2 ^ 512)⁻¹) := by
    have b := ro_birthday In.law f (γ := (2 ^ 512)⁻¹) (fun x y w ne => ?_) ((served enc Γ H E (courier (shift i j)) z.public).serve
      (drawing fun x b => dist (service p.C S S z x b)) .empty) (n := n) (s₀ := 0) (Prog.Calls.law (by
        simpa using Prog.Calls.serve (k := 1) (fun x _ => by
          rcases x with x | x; exacts [.sample _ _, .map (.call_one _)]) (counted enc Γ H E (shift i j) z.public).1 Book.empty))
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
    have run (g) (hg) := courier_runs hp hz (total_shift i j) _ _ ((lazily_support _ _ _ _ _ r hr').2 g hg)
    obtain ⟨hl, M, K, hC, h⟩ := run g₀ above
    obtain ⟨y, hy, ty⟩ := h i hi
    have hj' : j ∉ p.C := by obtain ⟨l, hl, k⟩ := hp.every hl h x hx; exact hj ▸ k.1 ▸ hl
    obtain ⟨a, ha⟩ : ∃ a, parcels S g₀ z M i (K i) j = some a := by
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((hC j).2 hj')
      exact ⟨_, by simp only [parcels, hm, link, hj', if_false]; rfl⟩
    let A (γ) : In p π := .hash (.parcel (moved (shift i j i j γ) a))
    let x₀ : In p π := .deal (sidOf g₀ M) i (digests S g₀ z M i (K i))
    have all (g : (x : In p π) → x.Out) (hg : ∀ x, ∀ v ∈ r.2.2 x, g x = v) : g (A (g x₀)) = g (.hash (.parcel a)) := by
      obtain ⟨hl, M', K', -, h'⟩ := run g hg
      obtain ⟨y', hy', ty'⟩ := h' i hi
      cases hy.symm.trans hy'
      obtain ⟨l, -, k⟩ := hp.every hl h' x hx
      cases hj.symm.trans k.1
      have e₁ := Prod.mk.inj (Option.some.inj (ty.2.1.symm.trans ty'.2.1))
      have e₂ := Prod.mk.inj (Option.some.inj (ty.2.2.1.symm.trans ty'.2.2.1))
      have c := k.2.2.2
      split_ifs at c with c'
      · have := c' i hi a (e₂.2 ▸ ha)
        rwa [gamma, ← e₁.1, show digests S g z M' i (K' i) = _ from (congrArg Head.digests e₂.1).symm] at this
      · rw [c] at seen; cases seen
    have ne : A (g₀ x₀) ≠ .hash (.parcel a) := fun e => by
      have := congrFun (congrArg Wire.item (Node.parcel.inj (In.hash.inj e))) ⟨0, by omega⟩
      exact one_ne_zero ((shift_first hr i j _).symm.trans (add_eq_left.1 this))
    have one (v : Digest) : v + 1 ≠ v := fun e => absurd (congrFun (add_eq_left.1 e) 0) (by decide)
    have upd (u) (v) (e : r.2.2 (.hash u) = none) (y) (w) (hw : w ∈ r.2.2 y) : Function.update g₀ (.hash u) v y = w := by
      rw [Function.update_of_ne (by rintro rfl; rw [e] at hw; cases hw)]; exact above y w hw
    rcases e₁ : r.2.2 (A (g₀ x₀)) with _ | v₁
    · have := all _ (upd _ (g₀ (.hash (.parcel a)) + 1) e₁)
      rw [Function.update_of_ne (a := x₀) (by simp [x₀]), Function.update_of_ne ne.symm] at this
      exact absurd ((Function.update_self ..).symm.trans this) (one _)
    rcases e₂ : r.2.2 (.hash (.parcel a)) with _ | v₂
    · have := all _ (upd _ (g₀ (A (g₀ x₀)) + 1) e₂)
      rw [Function.update_of_ne (a := x₀) (by simp [x₀]), Function.update_of_ne ne, Function.update_self] at this
      exact absurd this.symm (one _)
    exact ⟨_, _, v₁, v₂, ne, e₁, e₂, congrArg Sum.inl ((above _ _ e₁).symm.trans ((all g₀ above).trans (above _ _ e₂)))⟩
  rw [odds_eq]
  refine (ENNReal.toReal_mono (by finiteness) (mean_le _ fun z hz => bound z (hπ.sound hz))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← mul_assoc, ← sq, div_eq_mul_inv]
  simp only [n]; push_cast; rfl
/-- The three runs at 3 of 4 with one corrupt party, on toy primitives, for the real and the ideal service. -/
theorem at_four (S enc Γ H E) : let p := Engine.Witness.four; let π := Links.Witness.toy True 0
    odds (p := p) (π := π) S In.law enc Γ H E (courier 0) (fun s => ∀ j ∉ p.C, Passed s j ∧ Fits s j) = 1 ∧
    odds (p := p) (π := π) S blunt enc Γ H E (courier (shift 0 1)) (fun s => (∀ l ∉ p.C, Passed s l) ∧ ¬ Fits s 0) = 1 ∧
    odds (p := p) (π := π) S In.law enc Γ H E (courier (shift 0 1)) (Passed · 1) ≤ 165 ^ 2 / 2 ^ 512 := by
  have : Inhabited (Links.Witness.toy True 0).kem.CT := ⟨(0 : Key)⟩
  refine ⟨(passes tidy_four.1 toy_perfect ..).2, shifted tidy_four.1 toy_perfect tidy_four.2 (by decide) (by decide) (by decide) ..,
    (caught tidy_four.1 toy_perfect (by decide) (by decide) ..).trans_eq ?_⟩
  congr 2; norm_num
end Gyre.Links.Hashed.Witness
