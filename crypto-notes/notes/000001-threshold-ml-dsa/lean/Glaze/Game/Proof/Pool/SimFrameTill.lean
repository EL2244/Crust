import Glaze.Game.Proof.Pool.SimTools
/-! # Two programs under two hosts, until a flag is up, and the values of the hosts below the upper layer -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
section
variable {Q Q' α β α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem coupled_maps {Rel : α' → β' → Prop} (μ : PMF α) {f : α → α'} {g : α → β'} (h : ∀ v ∈ μ.support, Rel (f v) (g v)) :
    Coupled Rel 1 0 (μ.map f) (μ.map g) := fun F F' _ hF => by
  rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono _ fun v hv => hF _ _ (h v hv)
theorem coupled_mono {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') (h : ∀ a b, Rel a b → Rel' a b) :
    Coupled Rel' 1 0 p p' := c.mono h le_rfl le_rfl
/-- A coupling may read the support of its left side. -/
theorem coupled_support {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, ∀ b, Rel a b → Rel' a b) : Coupled Rel' 1 0 p p' := fun F F' h1 hF => by
  have e : mean p F = mean p fun a => if a ∈ p.support then F a else 0 := mean_congr _ fun a ha => by rw [if_pos ha]
  rw [e]
  refine c _ _ (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => ?_
  split_ifs with ha
  exacts [hF a b (h a ha b r), zero_le]
/-- The value in a cell, or a draw if the cell is empty. -/
def peek (o : Option α) (μ : PMF α) : PMF α := o.elim μ PMF.pure
theorem mem_peek {o : Option α} {μ : PMF α} {v : α} (h : v ∈ (peek o μ).support) : o = none ∨ o = some v := by
  cases o
  · exact .inl rfl
  · exact .inr (congrArg some ((PMF.mem_support_pure_iff ..).1 h).symm)
variable {Z : Type} {V : Z → Type}
theorem ro_peek [d : DecidableEq Z] (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (peek (T z) (ν z)).map fun v => (v, update T z (some v)) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, peek, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
/-- Each value of the first table is in the second. -/
def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.refl (T : Tab V) : Grows T T := fun _ _ h => h
theorem Grows.put [DecidableEq Z] {T : Tab V} {z : Z} {v : V z} (h : T z = none ∨ T z = some v) :
    Grows T (update T z (some v)) := fun y w e => by
  by_cases c : y = z
  · subst c; rw [update_self]; rcases h with h | h <;> simp_all
  · rwa [update_of_ne c]
theorem Grows.eq {T T' : Tab V} (h : Grows T T') {z : Z} (e : T z ≠ none) : T' z = T z := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e; rw [h z v e, e]

variable (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → τ → PMF (R' x × τ)) (Bad : σ → Prop)
/-- The runs of `p` from `s` and of `p'` from `t` end in `Post`, or with a flag up. -/
def Till (p : Prog Q R α) (s : σ) (p' : Prog Q' R' β) (t : τ) (Post : α × σ → β × τ → Prop) : Prop :=
  Coupled (fun r r' => Bad r.2 ∨ Post r r') 1 0 (lawWith h p s) (lawWith h' p' t)
/-- No answer takes a flag down. -/
def Stays : Prop := ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2
variable {h h' Bad} {p : Prog Q R α} {p' : Prog Q' R' β} {s : σ} {t : τ} {Mid Post : α × σ → β × τ → Prop}
theorem Till.mono (c : Till h h' Bad p s p' t Mid) (e : ∀ r r', Mid r r' → Post r r') : Till h h' Bad p s p' t Post :=
  coupled_mono c fun r r' m => m.imp_right (e r r')
theorem Till.support (c : Till h h' Bad p s p' t Mid) (e : ∀ r ∈ (lawWith h p s).support, ∀ r', Mid r r' → Post r r') :
    Till h h' Bad p s p' t Post := coupled_support c fun r hr r' m => m.imp_right (e r hr r')
theorem Till.pure {a : α} {b : β} (e : Post (a, s) (b, t)) : Till h h' Bad (pure a) s (pure b) t Post := Coupled.pure (.inr e)
theorem Till.bad (stays : Stays h Bad) (e : Bad s) : Till h h' Bad p s p' t Post :=
  coupled_of_left _ fun a ha _ => .inl (lawWith_inv stays _ e a ha)
theorem Till.seq (stays : Stays h Bad) {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} {Post : α' × σ → β' × τ → Prop}
    (c : Till h h' Bad p s p' t Mid) (c₂ : ∀ r r', Mid r r' → Till h h' Bad (f r.1) r.2 (f' r'.1) r'.2 Post) :
    Till h h' Bad (p >>= f) s (p' >>= f') t Post := by
  unfold Till; rw [lawWith_seq, lawWith_seq]
  exact Coupled.bind' c fun r r' e => e.elim (Till.bad stays) (c₂ r r')
theorem Till.map {f : α → α'} {f' : β → β'} {Post : α' × σ → β' × τ → Prop}
    (c : Till h h' Bad p s p' t fun r r' => Post (f r.1, r.2) (f' r'.1, r'.2)) : Till h h' Bad (f <$> p) s (f' <$> p') t Post := by
  unfold Till; rw [lawWith_map, lawWith_map]; exact Coupled.map c
theorem Till.map_left {f : α → α'} {Post : α' × σ → β × τ → Prop}
    (c : Till h h' Bad p s p' t fun r r' => Post (f r.1, r.2) r') : Till h h' Bad (f <$> p) s p' t Post := by
  simpa using Till.map (f' := id) (Post := Post) c
theorem Till.map_right {f' : β → β'} {Post : α × σ → β' × τ → Prop}
    (c : Till h h' Bad p s p' t fun r r' => Post r (f' r'.1, r'.2)) : Till h h' Bad p s (f' <$> p') t Post := by
  simpa using Till.map (f := id) (Post := Post) c
/-- A part of the left run with one outcome. -/
theorem Till.left {f : α → Prog Q R α'} {Post : α' × σ → β × τ → Prop} {a : α} {s' : σ} (e : lawWith h p s = .pure (a, s'))
    (c : Till h h' Bad (f a) s' p' t Post) : Till h h' Bad (p >>= f) s p' t Post := by
  unfold Till; rw [lawWith_seq, e, PMF.pure_bind]; exact c
/-- A part of the right run with one outcome. -/
theorem Till.right {f' : β → Prog Q' R' β'} {Post : α × σ → β' × τ → Prop} {b : β} {t' : τ} (e : lawWith h' p' t = .pure (b, t'))
    (c : Till h h' Bad p s (f' b) t' Post) : Till h h' Bad p s (p' >>= f') t Post := by
  unfold Till; rw [lawWith_seq, e, PMF.pure_bind]; exact c
theorem Till.of_eq {μ : PMF α'} {f : α' → α × σ} {g : α' → β × τ} (e : lawWith h p s = μ.map f) (e' : lawWith h' p' t = μ.map g)
    (c : ∀ v ∈ μ.support, Bad (f v).2 ∨ Post (f v) (g v)) : Till h h' Bad p s p' t Post := by
  unfold Till; rw [e, e']; exact coupled_maps μ c
theorem Till.of_pure {r : α × σ} {r' : β × τ} (e : lawWith h p s = .pure r) (e' : lawWith h' p' t = .pure r')
    (c : Bad r.2 ∨ Post r r') : Till h h' Bad p s p' t Post := by
  unfold Till; rw [e, e']; exact Coupled.pure c
variable (h h' Bad)
/-- Two programs give one result and keep `Inv`. -/
def Sim (Inv : σ → τ → Prop) (p : Prog Q R α) (p' : Prog Q' R' α) : Prop :=
  ∀ s t, Inv s t → Till h h' Bad p s p' t fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2
variable {h h' Bad} {Inv : σ → τ → Prop}
theorem Sim.pure (a : α) : Sim h h' Bad Inv (pure a) (pure a) := fun _ _ e => Till.pure ⟨rfl, e⟩
theorem Sim.sample (l : PMF α) : Sim h h' Bad Inv (sample l) (sample l) := fun _ _ e =>
  Till.of_eq (lawWith_sample ..) (lawWith_sample ..) fun _ _ => .inr ⟨rfl, e⟩
theorem Sim.seq (stays : Stays h Bad) {p' : Prog Q' R' α} {f : α → Prog Q R α'} {f' : α → Prog Q' R' α'} (c : Sim h h' Bad Inv p p')
    (c₂ : ∀ a, Sim h h' Bad Inv (f a) (f' a)) : Sim h h' Bad Inv (p >>= f) (p' >>= f') := fun s t e =>
  (c s t e).seq stays fun r r' m => by rw [← m.1]; exact c₂ r.1 _ _ m.2
theorem Sim.each (stays : Stays h Bad) {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α}
    (c : ∀ j, Sim h h' Bad Inv (f j) (f' j)) : Sim h h' Bad Inv (each n f) (each n f') := by
  induction n with
  | zero => exact Sim.pure _
  | succ n ih => exact (c 0).seq stays fun _ => (ih fun j => c j.succ).seq stays fun _ => Sim.pure _
theorem Sim.members (stays : Stays h Bad) {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    {f' : Party Γ.ρ → Prog Q' R' α} (c : ∀ l ∈ S, Sim h h' Bad Inv (f l) (f' l)) :
    Sim h h' Bad Inv (forMembers S d f) (forMembers S d f') := Sim.each stays fun l => by
  by_cases e : l ∈ S
  · simpa only [if_pos e] using c l e
  · simpa only [if_neg e] using Sim.pure d
/-- A run of both programs, and then the rest. -/
theorem Sim.next (stays : Stays h Bad) {p' : Prog Q' R' α} {f : α → Prog Q R α'} {f' : α → Prog Q' R' β'}
    {Post : α' × σ → β' × τ → Prop} (c : Sim h h' Bad Inv p p') (e : Inv s t)
    (c₂ : ∀ a s' t', (a, s') ∈ (lawWith h p s).support → Inv s' t' → Till h h' Bad (f a) s' (f' a) t' Post) :
    Till h h' Bad (p >>= f) s (p' >>= f') t Post :=
  ((c s t e).support (Post := fun r r' => r ∈ (lawWith h p s).support ∧ r.1 = r'.1 ∧ Inv r.2 r'.2) fun _ hr _ m => ⟨hr, m⟩).seq stays
    fun r r' m => by rw [← m.2.1]; exact c₂ _ _ _ m.1 m.2.2
/-- Calls that each have one outcome and keep the state. -/
theorem lawWith_each_pure {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (e : ∀ j, lawWith h (f j) s = .pure (v j, s)) :
    lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun j => e j.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)
end

/-! ## The hosts -/
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ)
abbrev LowSt (Γ : Setting) := CoinSt Γ × BaseSt Γ
/-- The coins and the base of the last hybrid. -/
abbrev lowL := lower C true true true
/-- The oracles and resources of the simulator, for the caller `c`. -/
def lowR (c : Option (Party Γ.ρ)) := under (checkHost Qa Qs) (below C c)
def LowSt.Bad (a : LowSt Γ) : Prop := a.2.2.2.Bad
theorem low_stays : Stays (lowL C) LowSt.Bad := fun y t ht =>
  under_keeps (P := fun t : BaseSt Γ => t.2.2.Bad) (base_stays C true true) y t ht
theorem lowL_keyed (x : KeyOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (keyed x) a = (keyHost C true x a.2.1).map fun r => (r.1, a.1, r.2, a.2.2) := by
  simp only [keyed, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_sec (x : SecOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (sec x) a = (secHost x a.2.2.1).map fun r => (r.1, a.1, a.2.1, r.2, a.2.2.2) := by
  simp only [sec, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_toss (x : TossOp Γ) (a : LowSt Γ) :
    lawWith (lowL C) (toss x) a = (tossHost true x a.2.2.2).map fun r => (r.1, a.1, a.2.1, a.2.2.1, r.2) := by
  simp only [toss, lawWith_call, lower, under, coinLayer, lawWith_map, base, PMF.map_comp]; rfl
theorem lowL_coin (x : CoinOp Γ) (a : LowSt Γ) : lawWith (lowL C) (coin x) a =
    (lawWith (base C true true) (coinLayer (R := Rest.Ans) C true (.inl x) a.1) a.2).map fun r => (r.1.1, r.1.2, r.2) :=
  lawWith_call ..
section
variable {σ : Type} (h : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ)) (z : Ora₂ Γ) (g : Stand Γ) (γ : σ)
theorem law_read : lawWith h (g.read z) γ =
    (peek (g.table z) z.law).map fun v => ((v, { g with table := update g.table z (some v) }), γ) := by
  unfold Stand.read peek
  rcases e : g.table z with _ | v
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
theorem law_readHidden : lawWith h (g.readHidden z) γ =
    (peek (g.hidden z) z.law).map fun v => ((v, { g with hidden := update g.hidden z (some v) }), γ) := by
  unfold Stand.readHidden peek
  rcases e : g.hidden z with _ | v
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
end
theorem lowR_ora₂ (c) (z : Ora₂ Γ) (b : Stand Γ × Game₁ Γ) : lawWith (lowR C Qa Qs c) (ora₂ z) b =
    (lawWith (checkHost Qa Qs) (below C c (.inl (.inr (.inr z))) b.1) b.2).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem lowR_ask₂ (c) (x : Ask₂ Γ) (b : Stand Γ × Game₁ Γ) : lawWith (lowR C Qa Qs c) (ask₂ x) b =
    (ideal₂ (· ∈ C) c x b.1.ideal).map fun r => (r.1, { b.1 with ideal := r.2 }, b.2) := by
  simp only [ask₂, lawWith_call, lowR, under, below, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

end Glaze.Game.Hybrid
