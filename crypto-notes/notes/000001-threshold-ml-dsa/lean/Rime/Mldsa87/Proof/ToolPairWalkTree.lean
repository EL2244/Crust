import Rime.Mldsa87.Proof.ToolLookClash
import Rime.Mldsa87.Proof.ToolLookTurn
import Rime.Mldsa87.Proof.ToolPairGrow
import Rime.Mldsa87.Proof.ToolPairWalkNode
open Quantum.Deep.Walk
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Pairs
open Classical Common Matrix Finset Function Quantum.Deep.Looks
open Quantum.Deep.Walk (P P_draw P_act P_ask P_layer P_mem draws roots local_act local_move move test)
variable {C Y A W α : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype A] {S : Regs}

namespace Walking
theorem support_actF {B : Type} [Fintype B] (a : C → Y → A) (κ : DB C (Y × Unit) → Matrix B B ℂ)
    {Ψ : Joint B C Y Unit A} {b w} (h : actF a κ Ψ b w ≠ 0) : ∃ b', Ψ b' w ≠ 0 := by
  unfold actF mulVec dotProduct at h
  obtain ⟨b', _, hb⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b', right_ne_zero_of_mul hb⟩
theorem agrees_actF {B : Type} [Fintype B] (a : C → Y → A) (κ : DB C (Y × Unit) → Matrix B B ℂ) {R : C → Option Y}
    {Ψ : Joint B C Y Unit A} (h : Agrees R Ψ) : Agrees R (actF a κ Ψ) := fun _ w hz c u hu =>
  let ⟨b', hb'⟩ := support_actF a κ hz; h b' w hb' c u hu
theorem keeps_actF {B : Type} [Fintype B] (a : C → Y → A) (κ : DB C (Y × Unit) → Matrix B B ℂ) {mk : C → Y → W}
    {E : α → Prop} {p R} {Ψ : Joint B C Y Unit A} (h : Keeps mk E p R Ψ) : Keeps mk E p R (actF a κ Ψ) := fun _ w hz =>
  let ⟨b', hb'⟩ := support_actF a κ hz; h b' w hb'
theorem probe_apply {B : Type} [Fintype B] (a : C → Y → A) (x : C) (r : Y × Unit) (Ψ : Joint B C Y Unit A) (b w) :
    actF a (probe x r) Ψ b w = if w.1 x = r.1 then Ψ b w else 0 := by
  have e : (answers a w x = r) ↔ w.1 x = r.1 := ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
  unfold actF probe
  by_cases h : w.1 x = r.1
  · rw [if_pos (by simpa [Function.comp] using e.2 h), one_mulVec, if_pos h]
  · rw [if_neg (by simpa [Function.comp] using mt e.1 h), zero_mulVec, if_neg h]; rfl
theorem keeps_draw {β : Type} {B : Type} [Fintype B] {mk : C → Y → W} {E : α → Prop} {p : PMF β}
    {k : β → Prog C (fun _ => Y × Unit) α} {R : C → Option Y} {Ψ : Joint B C Y Unit A} (h : Keeps mk E (.draw p k) R Ψ)
    {o : β} (ho : o ∈ p.support) : Keeps mk E (k o) R Ψ := fun b w hz r hr => by
  have e : lawWith (note w.1) (.draw p k) R = p.bind fun o => lawWith (note w.1) (k o) R := rfl
  exact h b w hz r (by rw [e]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, hr⟩)
theorem agrees_ask {B : Type} [Fintype B] (a : C → Y → A) {R : C → Option Y} {Ψ : Joint B C Y Unit A} (h : Agrees R Ψ)
    (x : C) (r : Y × Unit) : Agrees (update R x (some r.1)) (actF a (probe x r) Ψ) := fun b w hz c u hu => by
  rw [probe_apply] at hz
  split_ifs at hz with e
  · by_cases v : c = x
    · subst v; rw [update_self] at hu; exact e.trans (Option.some.inj hu)
    · rw [update_of_ne v] at hu; exact h b w hz c u hu
  · exact absurd rfl hz
theorem keeps_ask {B : Type} [Fintype B] (a : C → Y → A) {mk : C → Y → W} {E : α → Prop} {x : C}
    {k : Y × Unit → Prog C (fun _ => Y × Unit) α} {R : C → Option Y} {Ψ : Joint B C Y Unit A} (h : Keeps mk E (.ask x k) R Ψ)
    (r : Y × Unit) : Keeps mk E (k r) (update R x (some r.1)) (actF a (probe x r) Ψ) := fun b w hz s hs => by
  rw [probe_apply] at hz
  split_ifs at hz with e
  · have l : lawWith (note w.1) (.ask x k) R = lawWith (note w.1) (k (w.1 x, ())) (update R x (some (w.1 x))) :=
      PMF.pure_bind _ _
    refine h b w hz s ?_
    rw [l, e]; exact hs
  · exact absurd rfl hz
theorem weight_nonneg {B U : Type} [Fintype B] [Fintype U] {mk : C → Y → W} {L : Finset C} {β : ℝ}
    {ψ : Real B C Y U A → ℂ} (h : 0 ≤ β) : 0 ≤ weight mk L β ψ := by unfold weight; positivity
theorem weight_mono {B U : Type} [Fintype B] [Fintype U] {mk : C → Y → W} {L : Finset C} {β β' : ℝ}
    {ψ : Real B C Y U A → ℂ} (h : β ≤ β') : weight mk L β ψ ≤ weight mk L β' ψ := by
  unfold weight; have := mul_le_mul_of_nonneg_right h (sq_nonneg (len ψ)); linarith
end Walking
open Quantum.Deep.Pairs.Walking
variable (a : C → Y → A) (mk : C → Y → W) (E : α → Prop) (s₀ s₁ : ℕ) (β₁ G : ℝ)
def Holds (t : Tree S C (fun _ => Y × Unit) α) (q d N : ℕ) : Prop :=
  ∀ (m₀ : ℕ) (L : Finset C) (R : C → Option Y) (Ψ : Joint S.Basis C Y Unit A), (∀ c, R c ≠ none ↔ c ∈ L) → m₀ + q ≤ s₀ →
    #L + N ≤ s₁ → On (Few (fun _ => ∅) L m₀) (real L Ψ) → Agrees R Ψ → Keeps mk E t.skel R Ψ →
    √(Walk.P a E t Ψ) ≤ √(weight mk L (N * β₁) (real L Ψ)) + G * √(d * q) * len (real L Ψ)
variable {a mk E s₀ s₁ β₁ G} {γ : ℝ} {q d N : ℕ} (hγ : 0 ≤ γ) (hs : Spread mk γ) (hb : β₁ = (12 * s₀ + 4 * s₁) * γ)
  (hG : G = 3 * (Real.pi * √(2 * ((s₀ + s₁ : ℕ) : ℝ) * γ))) {ok : Prog C (fun _ => Y × Unit) S.V → Prop}
include hγ hs hb hG
theorem signs : 0 ≤ β₁ ∧ 0 ≤ G := ⟨by rw [hb]; positivity, by rw [hG]; positivity⟩
theorem holds_ret (x : α) : Holds (S := S) a mk E s₀ s₁ β₁ G (.ret x) q d N := by
  intro m₀ L R Ψ hR _ _ _ ag kp
  have n₁ : 0 ≤ N * β₁ := mul_nonneg (Nat.cast_nonneg _) (signs hγ hs hb hG).1
  have w : Looks.size (Met mk) (real L Ψ) ≤ √(weight mk L (N * β₁) (real L Ψ)) := Real.le_sqrt_of_sq_le (by
    unfold weight; nlinarith [sq_nonneg (Looks.size (One mk L) (real L Ψ)), sq_nonneg (Looks.size (Both mk L) (real L Ψ)),
      mul_nonneg n₁ (sq_nonneg (len (real L Ψ)))])
  have := Rot.len_nonneg (real L Ψ)
  have : 0 ≤ G * √(d * q) * len (real L Ψ) := mul_nonneg (mul_nonneg (signs hγ hs hb hG).2 (Real.sqrt_nonneg _)) this
  linarith [Walking.leaf a mk E x hR ag kp]
theorem holds_draw {β : Type} (p : PMF β) (k : β → Tree S C (fun _ => Y × Unit) α)
    (c : ∀ o ∈ p.support, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o ∈ p.support, Holds a mk E s₀ s₁ β₁ G (k o) q d N) :
    Holds a mk E s₀ s₁ β₁ G (.draw p k) q d N := by
  intro m₀ L R Ψ hR h₀ h₁ few ag kp
  have n₁ : 0 ≤ N * β₁ := mul_nonneg (Nat.cast_nonneg _) (signs hγ hs hb hG).1
  have X0 : 0 ≤ √(weight mk L (N * β₁) (real L Ψ)) + G * √(d * q) * len (real L Ψ) :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (signs hγ hs hb hG).2 (Real.sqrt_nonneg _)) (Rot.len_nonneg _))
  have sk : (Tree.draw p k).skel = .draw p fun o => (k o).skel := rfl
  rw [sk] at kp
  rw [P_draw a E p k c]
  have := draws p (fun o => Walk.P a E (k o) Ψ) (fun _ => 0) X0 (fun o ho => P_mem a E (c o ho) Ψ) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    fun o ho => (ih o ho m₀ L R Ψ hR h₀ h₁ few ag (keeps_draw kp ho)).trans (le_of_eq (by simp))
  simpa using this
theorem holds_quiet {O : Type} [Fintype O] (k : O → Tree S C (fun _ => Y × Unit) α)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a mk E s₀ s₁ β₁ G (k o) q d N) {L : Finset C}
    {κ : O → DB C (Y × Unit) → Matrix S.Basis S.Basis ℂ} (loc : Local (fun _ => L) κ) {m₀ : ℕ} {R : O → C → Option Y}
    (Ψ : Joint S.Basis C Y Unit A) (hR : ∀ o c, R o c ≠ none ↔ c ∈ L) (h₀ : m₀ + q ≤ s₀) (h₁ : #L + N ≤ s₁)
    (few : On (Few (fun _ => ∅) L m₀) (real L Ψ)) (ag : ∀ o, Agrees (R o) (actF a (κ o) Ψ))
    (kp : ∀ o, Keeps mk E (k o).skel (R o) (actF a (κ o) Ψ)) :
    √(∑ o, Walk.P a E (k o) (actF a (κ o) Ψ)) ≤ √(weight mk L (N * β₁) (real L Ψ)) + G * √(d * q) * len (real L Ψ) := by
  obtain ⟨e, keep, -, -, -, -⟩ := quiet S.Basis C Y Unit A O a L κ loc
  have n₁ : 0 ≤ N * β₁ := mul_nonneg (Nat.cast_nonneg _) (signs hγ hs hb hG).1
  obtain ⟨sw, sl⟩ := weight_quiet a mk L L loc n₁ (real L Ψ)
  simp only [← e] at sw sl
  have step (o : O) : √(Walk.P a E (k o) (actF a (κ o) Ψ)) ≤ √(weight mk L (N * β₁) (real L (actF a (κ o) Ψ))) +
      G * √(d * q) * len (real L (actF a (κ o) Ψ)) :=
    ih o m₀ L (R o) (actF a (κ o) Ψ) (hR o) h₀ h₁ (by rw [e o Ψ]; exact keep m₀ o _ few) (ag o) (kp o)
  exact combine (fun o => Walk.P a E (k o) (actF a (κ o) Ψ)) (fun o => weight mk L (N * β₁) (real L (actF a (κ o) Ψ)))
    (fun o => len (real L (actF a (κ o) Ψ))) (fun o => (P_mem a E (c o) _).1) (fun _ => Walking.weight_nonneg n₁)
    (mul_nonneg (signs hγ hs hb hG).2 (Real.sqrt_nonneg _)) step sw sl (Rot.len_nonneg _)
theorem holds_act {n : ℕ} (op) (k : Fin (n + 1) → Tree S C (fun _ => Y × Unit) α) (h : ∑ i, (op i)ᴴ * op i = 1)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a mk E s₀ s₁ β₁ G (k o) q d N) :
    Holds a mk E s₀ s₁ β₁ G (.act n op k) q d N := by
  intro m₀ L R Ψ hR h₀ h₁ few ag kp
  have sk : (Tree.act n op k).skel = .draw (unif (Fin (n + 1))) fun o => (k o).skel := rfl
  rw [sk] at kp
  rw [P_act]
  exact holds_quiet hγ hs hb hG k c ih (κ := fun o _ => op o)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, (local_act (C := C) (Y := Y) (U := Unit) h).norm⟩ (R := fun _ => R) Ψ
    (fun _ => hR) h₀ h₁ few (fun _ => agrees_actF a _ ag)
    fun o => keeps_actF a _ (keeps_draw kp (PMF.mem_support_uniformOfFintype o))
theorem holds_ask (hC : Calls) (x : C) (k : Y × Unit → Tree S C (fun _ => Y × Unit) α)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a mk E s₀ s₁ β₁ G (k o) q d N) :
    Holds a mk E s₀ s₁ β₁ G (.ask x k) q d (N + 1) := by
  intro m₀ L R Ψ hR h₀ h₁ few ag kp
  have e₀ : test (S := S) (Y := Y) (U := Unit) x = probe x := by
    funext r D; unfold Walk.test probe; convert rfl
  have sk : (Tree.ask x k).skel = .ask x fun o => (k o).skel := rfl
  rw [sk] at kp
  have b0 := (signs hγ hs hb hG).1
  have n₁ : 0 ≤ N * β₁ := mul_nonneg (Nat.cast_nonneg _) b0
  have dom (r : Y × Unit) (c : C) : update R x (some r.1) c ≠ none ↔ c ∈ insert x L := by
    by_cases u : c = x
    · subst u; simp
    · rw [update_of_ne u, hR, mem_insert, or_iff_right u]
  have e₁ : ((N + 1 : ℕ) : ℝ) * β₁ = N * β₁ + β₁ := by push_cast; ring
  rw [P_ask, e₀, e₁]
  by_cases hx : x ∈ L
  · rw [insert_eq_of_mem hx] at dom
    refine (holds_quiet hγ hs hb hG k c ih (local_probe hx) (R := fun r => update R x (some r.1)) Ψ dom h₀ (by omega) few
      (fun r => agrees_ask a ag x r) fun r => keeps_ask a kp r).trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)
    exact Walking.weight_mono (le_add_of_nonneg_right b0)
  · obtain ⟨few', lR, -⟩ := clashes shrinks S.Basis C Y Unit A L x m₀ (real L Ψ) hx few
    have loc := local_probe (B := S.Basis) (Y := Y) (U := Unit) (mem_insert_self x L)
    obtain ⟨-, keep, -, -, -, -⟩ := quiet S.Basis C Y Unit A (Y × Unit) a (insert x L) (probe x) loc
    obtain ⟨sw, sl⟩ := weight_quiet a mk (insert x L) (insert x L) loc n₁ (openR x (real L Ψ))
    have e (r : Y × Unit) := Looks.turn S.Basis C Y Unit A a L x r Ψ hx
    have room : N * β₁ + (12 * m₀ + 4 * #L) * γ ≤ N * β₁ + β₁ := by
      have : (m₀ : ℝ) ≤ s₀ := by exact_mod_cast (by omega : m₀ ≤ s₀)
      have : (#L : ℝ) ≤ s₁ := by exact_mod_cast (by omega : #L ≤ s₁)
      rw [add_le_add_iff_left, hb]; gcongr
    replace sw := (sw.trans (hC S.Basis C Y Unit A W mk γ _ L x m₀ _ hγ n₁ hs hx few)).trans (Walking.weight_mono room)
    replace sl := sl.trans (pow_le_pow_left₀ (Rot.len_nonneg _) lR 2)
    simp only [← e] at sw sl
    have card := card_insert_le x L
    have step (r : Y × Unit) : √(Walk.P a E (k r) (actF a (probe x r) Ψ)) ≤
        √(weight mk (insert x L) (N * β₁) (real (insert x L) (actF a (probe x r) Ψ))) +
          G * √(d * q) * len (real (insert x L) (actF a (probe x r) Ψ)) :=
      ih r m₀ (insert x L) _ _ (dom r) h₀ (by omega) (by rw [e r]; exact keep m₀ r _ few') (agrees_ask a ag x r) (keeps_ask a kp r)
    exact combine (fun r => Walk.P a E (k r) (actF a (probe x r) Ψ))
      (fun r => weight mk (insert x L) (N * β₁) (real (insert x L) (actF a (probe x r) Ψ)))
      (fun r => len (real (insert x L) (actF a (probe x r) Ψ))) (fun r => (P_mem a E (c r) _).1) (fun _ => Walking.weight_nonneg n₁)
      (mul_nonneg (signs hγ hs hb hG).2 (Real.sqrt_nonneg _)) step sw sl (Rot.len_nonneg _)
theorem holds_layer (hE : Enters) (l : Finset (Fin S.K)) (pt : S.X → C) (enc : C → Y × Unit → S.V) (f)
    (hf : ∀ x, f x = .ask (pt x) fun r => .ret (enc (pt x) r)) (k : Tree S C (fun _ => Y × Unit) α)
    (hq : l.card ≤ q) (hd : 1 ≤ d) (ih : Holds a mk E s₀ s₁ β₁ G k (q - l.card) (d - 1) N) :
    Holds a mk E s₀ s₁ β₁ G (.layer l f k) q d N := by
  intro m₀ L R Ψ hR h₀ h₁ few ag kp
  have sk : (Tree.layer l f k).skel = k.skel := rfl
  rw [sk] at kp
  have n₁ : 0 ≤ N * β₁ := mul_nonneg (Nat.cast_nonneg _) (signs hγ hs hb hG).1
  have g0 := (signs hγ hs hb hG).2
  obtain ⟨v1, v2, v3⟩ := weight_layer a hE (local_move l pt enc) mk hγ n₁ hs (k := l.card) (s := s₀ + s₁)
    (fun _ => card_image_le) (by omega) Ψ few
  have u := ih (m₀ + l.card) L R _ hR (by omega) h₁ v1 (agrees_actF a _ ag) (keeps_actF a _ kp)
  rw [P_layer a E l pt enc f hf, Fintype.sum_unique]
  have r : √(2 * (l.card : ℝ) * (s₀ + s₁ : ℕ) * γ) = √(2 * ((s₀ + s₁ : ℕ) : ℝ) * γ) * √l.card := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have r' (p : ℝ) : 3 * (Real.pi * √(2 * (l.card : ℝ) * (s₀ + s₁ : ℕ) * γ) * p) = G * √l.card * p := by rw [r, hG]; ring
  rw [r'] at v3
  generalize real L (actF a (move l pt enc) Ψ) = ψ' at *
  generalize real L Ψ = ψ at *
  have w2 := mul_le_mul_of_nonneg_left v2 (show 0 ≤ G * √((d - 1 : ℕ) * (q - l.card : ℕ)) by positivity)
  have w3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roots hq hd) g0) (Rot.len_nonneg ψ)
  rw [mul_add G, add_mul] at w3
  linarith
theorem walk (hC : Calls) (hE : Enters) (enc : C → Y × Unit → S.V) (t : Tree S C (fun _ => Y × Unit) α)
    (c : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) : Holds a mk E s₀ s₁ β₁ G t q d N := by
  induction t generalizing q d N with
  | ret x => exact holds_ret hγ hs hb hG x
  | draw p k ih => exact holds_draw hγ hs hb hG p k c fun o ho => ih o (c o ho)
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel c.1).symm⟩
    exact holds_ask hγ hs hb hG hC x k c.2 fun o => ih o (c.2 o)
  | act n op k ih => exact holds_act hγ hs hb hG op k c.1 c.2 fun o => ih o (c.2 o)
  | layer l f k ih =>
    choose pt _ hf using c.1
    exact holds_layer hγ hs hb hG hE l pt enc f hf k c.2.1 c.2.2.1 (ih c.2.2.2)
end Quantum.Deep.Pairs
