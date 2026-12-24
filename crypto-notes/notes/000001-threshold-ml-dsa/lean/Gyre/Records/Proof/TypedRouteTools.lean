import Gyre.Records.Proof.TypedTop
/-! # Tools for routes: couplings of short programs, counts of names and entries, and the order of small steps -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal

section General
variable {Q Q' σ τ α β α' β' γ : Type} {R : Q → Type} {R' : Q' → Type}
  {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}

/-- Two images of one draw that are related outside a set of mass at most ε. -/
theorem coupled_maps {Rel : α → β → Prop} (μ : PMF γ) (B : γ → Prop) {ε : ℝ≥0∞} (hB : mean μ (fun a => ind (B a)) ≤ ε)
    (f : γ → α) (g : γ → β) (hR : ∀ a, ¬ B a → Rel (f a) (g a)) : Coupled Rel 1 ε (μ.map f) (μ.map g) := fun F F' h1 hF => by
  rw [mean_map, mean_map, one_mul]
  calc mean μ (fun a => F (f a)) ≤ mean μ (fun a => F' (g a) + ind (B a)) := mean_mono μ fun a _ => by
        by_cases hb : B a
        · rw [ind_pos hb]; exact (h1 _).trans le_add_self
        · exact (hF _ _ (hR a hb)).trans le_self_add
    _ ≤ _ := by rw [mean_add]; gcongr

theorem mean_never (μ : PMF γ) : mean μ (fun _ => ind False) ≤ 0 := by rw [mean_const, ind_neg id]

theorem coupled_seq {Rel : α × σ → α' × τ → Prop} {Rel₂ : β × σ → β' × τ → Prop} {ε ε₂ : ℝ≥0∞} {P : Prog Q R α}
    {P' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} {s : σ} {t : τ}
    (c : Coupled Rel 1 ε (lawWith h P s) (lawWith h' P' t))
    (c₂ : ∀ r r', Rel r r' → Coupled Rel₂ 1 ε₂ (lawWith h (f r.1) r.2) (lawWith h' (f' r'.1) r'.2)) :
    Coupled Rel₂ 1 (ε + ε₂) (lawWith h (P >>= f) s) (lawWith h' (P' >>= f') t) := by
  rw [lawWith_seq, lawWith_seq]
  simpa using c.bind c₂

theorem spent_zero (P : Prog Q R α) : P.Spent (fun _ => 0) 0 := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
end General

variable {p : Setup} {π : Primitives}

theorem digest_isSome (x : In p π) (v : x.Out) : (x.digest v).isSome = x.loud := by cases x <;> rfl
theorem card_option (d : Option Digest) : #d.toFinset ≤ 1 := by cases d <;> simp
theorem card_gamma (sid i d) : #(In.hash (p := p) (π := π) (.gamma sid i d)).names ≤ p.T + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans (List.length_take_le _ _)))
/-- The names that an input reads. -/
theorem card_names (x : In p π) : #x.names ≤ p.T + 4 := by
  have two : ∀ a b : Digest, #({a, b} : Finset Digest) ≤ p.T + 4 := fun _ _ => card_le_two.trans (by omega)
  have three : ∀ a b c : Digest, #({a, b, c} : Finset Digest) ≤ p.T + 4 := fun _ _ _ => card_le_three.trans (by omega)
  cases x with
  | tag => exact two ..
  | pad => exact two ..
  | give => exact two ..
  | hash y =>
    cases y with
    | purpose => exact two ..
    | approval => exact two ..
    | task job c k next =>
      have := card_option k
      have := card_option next
      have := card_union_le k.toFinset next.toFinset
      refine (card_insert_le _ _).trans ((Nat.succ_le_succ (card_union_le _ _)).trans ?_)
      cases job <;> simp only [card_empty, card_singleton] <;> omega
    | given task sid V d =>
      have := (List.toFinset_card_le (d.take p.T)).trans (List.length_take_le _ _)
      have := card_le_three (a := task) (b := sid) (c := V)
      exact (card_union_le _ _).trans (by omega)
    | list task M o =>
      have := (List.toFinset_card_le ((M.take p.T).map (·.2.1))).trans ((List.length_map _).trans_le (List.length_take_le _ _))
      exact (card_insert_le _ _).trans (by omega)
    | gamma sid i d => exact (card_gamma ..).trans (by omega)
    | first => exact two ..
    | name => exact three ..
    | statement => exact three ..
    | _ => simp [In.names]
  | _ => simp [In.names]

/-- A new digest falls into a given set with probability at most its size over the number of digests. -/
theorem digest_falls (x : In p π) (S : Finset Digest) :
    mean x.law (fun v => ind (∃ d ∈ x.digest v, d ∈ S)) ≤ #S / 2 ^ 512 := by
  have key : mean (unif Digest) (fun v => ind (v ∈ S)) ≤ #S / 2 ^ 512 := by
    have := mean_ind_mem_le (unif Digest) (ε := (2 ^ 512)⁻¹) (fun a => by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul,
        Nat.cast_pow, Nat.cast_ofNat]) S #S (Set.encard_coe_eq_coe_finsetCard S).le
    simpa [div_eq_mul_inv] using this
  cases x with
  | hash y => simpa [In.digest, In.law] using key
  | nonce n i job ek => simpa [In.digest, In.law] using key
  | _ => simp [In.digest, ind, mean_const]

/-- A routed input has the distribution of its route. -/
theorem law_route {c : Core p π} {x : In p π} {y} (e : c.route x = some y) :
    (Records.In.law y.1).map (c.turn x ∘ cast y.2) = x.law := by
  cases x <;> simp only [Core.route, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq] at e
  case tag => obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
  case give =>
    obtain ⟨_, _, e⟩ := e
    split at e
    · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
      obtain ⟨_, _, _, _, rfl⟩ := e; exact PMF.map_id _
    · cases e
  case pad k sid i l d n =>
    obtain ⟨_, _, m, _, e⟩ := e
    cases m <;> simp only [reduceCtorEq] at e
    split_ifs at e; cases e
    show (unif Long).map (fun w => if ∃ y ∈ c.pair sid i l, y.2.2 < y.2.1 then -w else w) = unif Long
    split_ifs
    · exact unif_map_equiv (Equiv.neg Long)
    · exact PMF.map_id _
  case coin =>
    obtain ⟨m, _, e⟩ := e
    cases m <;> simp only [reduceCtorEq] at e <;> cases e <;> exact PMF.map_id _
  all_goals obtain ⟨_, _, rfl⟩ := e; exact PMF.map_id _

/-! ## The order of small steps -/
abbrev Small (p : Setup) (π : Primitives) := Prog (In p π × (ℕ → Ext Fq)) (fun y => y.1.Out)
/-- The record `c'` keeps the meanings and the inputs of `c`. -/
def Grown (c c' : Core p π) : Prop := (∀ d, ∀ m ∈ c.get d, c'.get d = some m) ∧ ∀ y ∈ c.seen, y ∈ c'.seen
/-- Each step is in order, and the steps stay within a budget of steps and one of names. `I` holds of the record so far. -/
def Orderly {α : Type} : Small p π α → (Core p π → Prop) → ℕ → ℕ → ((Core p π → Prop) → ℕ → ℕ → Prop) → Prop
  | .ret _, I, n, w, P => P I n w
  | .draw .., _, _, _, _ => False
  | .ask y k, I, n, w, P => 1 ≤ n ∧ #y.1.names + 1 ≤ w ∧ (∀ c, I c → Ready c y.1) ∧
    ∀ v, Orderly (k v) (fun c' => (∃ c, I c ∧ Grown c c') ∧ (y.1.loud → y.1 ∈ c'.seen)) (n - 1) (w - (#y.1.names + 1)) P
theorem Orderly.bind {α β : Type} {c : Small p π α} {f : α → Small p π β} {I n w P₀ P} (h : Orderly c I n w P₀)
    (hf : ∀ a I n w, P₀ I n w → Orderly (f a) I n w P) : Orderly (c >>= f) I n w P := by
  induction c generalizing I n w with
  | ret a => exact hf a I n w h
  | draw => exact h.elim
  | ask y k ih => exact ⟨h.1, h.2.1, h.2.2.1, fun v => ih v (h.2.2.2 v)⟩
theorem Grown.trans {c c' c'' : Core p π} (h : Grown c c') (h' : Grown c' c'') : Grown c c'' :=
  ⟨fun d m k => h'.1 d m (h.1 d m k), fun y k => h'.2 y (h.2 y k)⟩
theorem orderly_list (sid : Digest) (l : List (ℕ × List Digest)) (I : Core p π → Prop) (n w n' w' : ℕ)
    (hn : n' + 2 * l.length ≤ n) (hw : w' + (p.T + 4) * l.length ≤ w) :
    Orderly (l.mapM fun y => do
      let d : Digest ← call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.hash (.gamma sid y.1 y.2), 0)
      call (R := fun y : In p π × (ℕ → Ext Fq) => y.1.Out) (.coin d, 0)) I n w
      fun I' a b => n' ≤ a ∧ w' ≤ b ∧ ∀ c', I' c' → (∃ c, I c ∧ Grown c c' ∧ (l = [] → c' = c)) ∧
        ∀ y ∈ l, .hash (.gamma sid y.1 y.2) ∈ c'.seen := by
  induction l generalizing I n w with
  | nil => exact ⟨by omega, by omega, fun c k => ⟨⟨c, k, ⟨fun _ _ => id, fun _ => id⟩, fun _ => rfl⟩, nofun⟩⟩
  | cons y l ih =>
    rw [List.mapM_cons]
    rw [List.length_cons, Nat.mul_succ] at hn hw
    refine Orderly.bind (P₀ := fun I' a b => n' + 2 * l.length ≤ a ∧ w' + (p.T + 4) * l.length ≤ b ∧
      ∀ c', I' c' → (∃ c, I c ∧ Grown c c') ∧ .hash (.gamma sid y.1 y.2) ∈ c'.seen) ?_ fun _ I₁ a b ⟨a₁, b₁, c₁⟩ =>
      (ih I₁ a b a₁ b₁).bind fun _ I₂ _ _ ⟨a₂, b₂, c₂⟩ => ⟨a₂, b₂, fun c' k => ?_⟩
    · have := card_gamma (p := p) (π := π) sid y.1 y.2
      refine ⟨by omega, by dsimp only; omega, fun _ _ => trivial, fun d => ?_⟩
      have one : #(In.coin (p := p) (π := π) d).names = 1 := card_singleton _
      exact ⟨by omega, by dsimp only; omega, fun _ _ => trivial, fun _ => ⟨by omega, by dsimp only; omega,
        fun c' ⟨⟨c, ⟨⟨c₀, k, g⟩, s⟩, g'⟩, _⟩ => ⟨⟨c₀, k, g.trans g'⟩, g'.2 _ (s rfl)⟩⟩⟩
    · obtain ⟨⟨c, k₁, g, -⟩, rest⟩ := c₂ c' k
      obtain ⟨⟨c₀, k₀, g₀⟩, s⟩ := c₁ c k₁
      exact ⟨⟨c₀, k₀, g₀.trans g, nofun⟩, List.forall_mem_cons.2 ⟨g.2 _ s, rest⟩⟩
/-- The headers of a first view are read by its batch alone. -/
theorem Grown.due {c c' : Core p π} (h : Grown c c') {sid L rest} (ne : c.due sid L rest ≠ []) : c'.due sid L rest = c.due sid L rest := by
  rcases e : c.get sid with _ | m
  · simp [Core.due, Core.parse, Core.batch, Core.listing, e] at ne
  · simp only [Core.due, Core.parse, Core.batch, Core.listing, e, h.1 sid m e]
/-- The names that one call may add. -/
def load (p : Setup) : ℕ := p.T ^ 2 + 5 * p.T + 5
theorem orderly_expand (c : Core p π) (x : In p π) (n w : ℕ) :
    Orderly (expand c x) (· = c) (n + (2 * p.T + 1)) (w + load p) fun _ a b => n ≤ a ∧ w ≤ b := by
  have := card_names x
  unfold expand load
  split
  · rename_i sid L rest
    have short : (c.due sid L rest).length ≤ p.T := List.length_take_le _ _
    have wide := Nat.mul_le_mul_left (p.T + 4) short
    refine (orderly_list sid (c.due sid L rest) _ _ _ (n + 1) (w + (p.T + 5)) (by omega) (by nlinarith)).bind
      fun γ I a b ⟨a₁, b₁, c₁⟩ => ⟨by omega, by dsimp only; omega, fun c' k => ?_, fun _ => ⟨by omega, by dsimp only; omega⟩⟩
    obtain ⟨⟨c₀, e₀, g, same⟩, seen⟩ := c₁ c' k
    rw [show c₀ = c from e₀] at g same
    by_cases e : c.due sid L rest = []
    · obtain rfl := same e
      exact seen
    · exact fun y hy => seen y (g.due e ▸ hy)
  · rename_i hx
    refine ⟨by omega, by dsimp only; omega, fun _ _ => ?_, fun _ => ⟨by omega, by dsimp only; omega⟩⟩
    unfold Ready; split
    · exact absurd (by assumption) (hx _ _ _)
    · trivial

variable [Inhabited π.kem.CT] [Inhabited π.kem.EK] {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out}
  {E : Rho → Mat}
theorem wf_empty : Wf pub mat Γ H E (Rec.empty (p := p) (π := π)).1 Rec.empty.2 := by
  constructor
  case short => exact Nat.zero_le _
  all_goals simp [Rec.empty, Core.get, Core.batch, Core.listing]
theorem before_size (c : Core p π) (x : In p π) : (c.before x).entries.length ≤ c.entries.length + 1 ∧ (c.before x).seen = c.seen := by
  unfold Core.before; split
  · generalize Option.bind _ _ = o
    cases o
    · simp
    · simp only [Option.elim_some, Core.sight]; split_ifs <;> simp
  · simp
end Gyre.Records.Typed
