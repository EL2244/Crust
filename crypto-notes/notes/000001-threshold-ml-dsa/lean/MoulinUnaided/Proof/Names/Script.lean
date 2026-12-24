import MoulinUnaided.Proof.Names.Replay
open Moulin
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box Shared.Games Common
open scoped ENNReal
variable {Ω X S A B D : Type} [AddCommGroup S] [Module Fp S] {G : Setup}

theorem law_of_joint [Fintype A] [Fintype B] {p : A → Prop} {p' : B → Prop} {a₀ : A} {b₀ : B} (ha : p a₀) (hb : p' b₀)
    (J : A → B → Prop) {f : A → D} {f' : B → D} (hJ : ∀ a b, J a b → p a ∧ p' b ∧ f a = f' b) {m n : ℕ} (hm : m ≠ 0)
    (h : ∀ a, p a → #{b | J a b} = m) (h' : ∀ b, p' b → #{a | J a b} = n) : (pick p a₀).map f = (pick p' b₀).map f' := by
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty B := ⟨b₀⟩
  refine pick_law ha f (c := (Fintype.card A : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞)⁻¹ * n * Fintype.card B *
    avg (unif B) fun b => if p' b then 1 else 0)) fun F => ?_
  have e : (m : ℝ≥0∞) * ∑ a, (if p a then F (f a) else 0) = n * ∑ b, if p' b then F (f' b) else 0 := by
    have e1 (a) : (m : ℝ≥0∞) * (if p a then F (f a) else 0) = ∑ b, if J a b then F (f a) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      split_ifs with hp
      · rw [h a hp]
      · rw [filter_eq_empty_iff.2 fun b _ hj => hp (hJ a b hj).1, card_empty, Nat.cast_zero, zero_mul, mul_zero]
    have e2 (b) : (n : ℝ≥0∞) * (if p' b then F (f' b) else 0) = ∑ a, if J a b then F (f' b) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      split_ifs with hp
      · rw [h' b hp]
      · rw [filter_eq_empty_iff.2 fun a _ hj => hp (hJ a b hj).2.1, card_empty, Nat.cast_zero, zero_mul, mul_zero]
    rw [mul_sum, mul_sum, sum_congr rfl fun a _ => e1 a, sum_congr rfl fun b _ => e2 b, sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    split_ifs with hj
    · rw [(hJ a b hj).2.2]
    · rfl
  have m0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [mean_map, mean_unif, mul_assoc, mul_assoc, mul_comm (avg _ _), mean_pick hb, mul_assoc, ← sum_eq_mean, mul_assoc, ← e,
    ← mul_assoc (m : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel m0 (ENNReal.natCast_ne_top _), one_mul]
def Agrees (w : ℕ) (g τ : Tape) : Prop := ∀ k : Fin (2 ^ 24), k.val < w → τ k = g k
theorem card_agree {_ : Fintype Tape} {p : Tape → Prop} {_ : DecidablePred p} (w : ℕ) (g : Tape)
    (hp : ∀ τ, p τ ↔ Agrees w g τ) : #{τ | p τ} = Nat.card {τ // Agrees w 0 τ} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subRight g).subtypeEquiv fun τ => (hp τ).trans ?_)
  exact forall₂_congr fun k _ => sub_eq_zero.symm

def Parts (_ : Finset (Party G)) : Type := Option (Party G) → Fp
variable {P : Finset (Party G)} {h : Party G}
instance : AddCommGroup (Parts P) := inferInstanceAs (AddCommGroup (_ → _))
instance : Module Fp (Parts P) := inferInstanceAs (Module Fp (_ → _))
instance : One (Parts P) := ⟨fun o => o.elim 0 fun j => if Least P j then 1 else 0⟩
def part (P : Finset (Party G)) (o : Option (Party G)) : Parts P →ₗ[Fp] Fp := LinearMap.proj o
def parts (P : Finset (Party G)) : Sh G →ₗ[Fp] Parts P := LinearMap.pi fun o => o.elim (holding none) (share P)
def total (P : Finset (Party G)) : Parts P →ₗ[Fp] Fp := ∑ j ∈ P, part P (some j) + part P none
theorem parts_one : parts P 1 = 1 := funext fun o => by
  cases o with
  | none => rfl
  | some j => show share P j 1 = if Least P j then 1 else 0; unfold share; split_ifs; exacts [zero_add (1 : Fp), add_zero (0 : Fp)]
theorem part_parts (j : Party G) (v : Sh G) : part P (some j) (parts P v) = share P j v := rfl
theorem total_parts (hP : h ∈ P) (v : Sh G) : total P (parts P v) = value P v := by
  obtain ⟨m, hm, hl⟩ := P.exists_min_image id ⟨h, hP⟩
  have e (j) (hj : j ∈ P) : share P j v = holding (some j) v + if j = m then constant v else 0 := by
    have : Least P j ↔ j = m := ⟨fun h => le_antisymm (h m hm) (hl j hj), fun e => e ▸ hl⟩
    unfold share
    simp only [this]
    split_ifs <;> rfl
  simp only [total, value, LinearMap.add_apply, LinearMap.sum_apply, part_parts]
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq' P m, if_pos hm, add_right_comm]
  rfl
theorem parts_supply (x : Script G) (k : ℕ) (o) : part P o (parts P (x.supply k)) = nth (x.tape o) k := by
  cases o with
  | none => rfl
  | some j => rw [part_parts]; unfold share; split_ifs <;> exact add_zero _
theorem parts_ext (hP : h ∈ P) {v v' : Parts P} (e : total P v = total P v') (e' : ∀ o ≠ some h, part P o v = part P o v') :
    v = v' := funext fun o => by
  by_cases ho : o = some h
  · subst ho
    simp only [total, LinearMap.add_apply, LinearMap.sum_apply, ← add_sum_erase P _ hP] at e
    rw [e' none nofun, sum_congr rfl fun j hj => e' (some j) (by simpa using ne_of_mem_erase hj)] at e
    exact add_right_cancel (add_right_cancel e)
  · exact e' o ho
def Even (r : Reading Ω X S) (Q : Set Ω) (R : Set X) : Prop := ∀ δ : X → Fp, ∃ Θ : Ω → Ω, Set.InjOn Θ Q ∧
  ∀ ω ∈ Q, Θ ω ∈ Q ∧ ∀ x ∈ R, r.φ (Θ ω) (r.nm x) = r.φ ω (r.nm x) + δ x

theorem Replays.script [Fintype Ω] (hP : h ∈ P) {r : Reading Ω X S} (ν : Ω → S →ₗ[Fp] Parts P)
    (hφ : ∀ ω s, r.φ ω s = total P (ν ω s)) (hs : ∀ ω ω' s, ∀ o ≠ some h, part P o (ν ω s) = part P o (ν ω' s))
    {β₀ β β₁ β' : Type} {c₀ : Program S β₀} {c : Program (Sh G) β} {c₁ : Program (Parts P) β₁} {c' : Program Fp β'} {ψ : Ω → β₀ → β₁}
    {χ : β → β₁} {χ' : β → β'} {χ₀ : Ω → β₀ → β'} (i₁ : ∀ ω, Program.Image (ν ω) (ψ ω) c₀ c₁)
    (i₂ : Program.Image (parts P) χ c c₁) (i₃ : Program.Image (value P) χ' c c') (i₄ : ∀ ω, Program.Image (r.φ ω) (χ₀ ω) c₀ c')
    (hf : c₀.Takes (2 ^ 24)) {Bl post : Set Ω} {R : Set X} {o : β₀} {t} (hr : Replays r Bl c₀ R o post t) (he : Even r Bl R)
    {ω₀ : Ω} (h₀ : ω₀ ∈ post) : let x : Script G := ⟨fun o k => part P o (ν ω₀ (t.took.getD k 0)), (t.shown.getD · 0)⟩
    x.True P c ∧ ∃ b₀, x.out c = some b₀ ∧ χ b₀ = ψ ω₀ o ∧
      ∀ (extra : β₁ → Prop) (test : Script G → Prop), extra (ψ ω₀ o) → (∀ x', test x' → x'.True P c) →
        (∀ x' b, x'.True P c → x'.out c = some b → (test x' ↔ extra (χ b))) →
        ((x.redraw h test).map fun x' => (x'.out c).getD b₀).map χ =
          (pick (fun ω => ω ∈ post ∧ extra (ψ ω o)) ω₀).map fun ω => ψ ω o := by
  obtain ⟨w, w', M, hp⟩ := hr.played 0 0
  replace hp := hp.cast (F' := (t.took.getD · 0)) (V' := (t.shown.getD · 0)) (funext fun _ => if_pos (Nat.zero_le _))
    (funext fun _ => if_pos (Nat.zero_le _))
  show _ ∧ _
  generalize hF : (t.took.getD · 0) = F at hp
  generalize (t.shown.getD · 0) = V at hp ⊢
  simp only [show ∀ k, t.took.getD k 0 = F k from congrFun hF]
  have hw : w ≤ 2 ^ 24 := by simpa using hp.short _ hf
  let x₀ : Script G := ⟨fun o k => part P o (ν ω₀ (F k)), V⟩
  let put (τ : Tape) : Script G := ⟨update x₀.tape (some h) τ, x₀.view⟩
  have put₀ : put (x₀.tape (some h)) = x₀ := by simp only [put, update_eq_self]
  have off (τ ω k) (hk : k < w) : ∀ o ≠ some h, part P o (parts P ((put τ).supply k)) = part P o (ν ω (F k)) := fun o ho => by
    rw [parts_supply, show (put τ).tape o = x₀.tape o from update_of_ne ho _ _, nth, dif_pos (by omega)]
    exact hs _ _ _ o ho
  have own (τ) (k : Fin (2 ^ 24)) : part P (some h) (parts P ((put τ).supply k)) = τ k := by
    rw [parts_supply, show (put τ).tape (some h) = τ from update_self .., nth, dif_pos k.2]
  have key {τ ω} (hJ : Agrees w (fun k => part P (some h) (ν ω (F k))) τ) :
      (∃ b, (put τ).out c = some b ∧ χ b = ψ ω o) ∧ (ω ∈ post ↔ ω ∈ Bl ∧ (put τ).True P c) ∧
        ∀ k < w, value P ((put τ).supply k) = r.φ ω (F k) := by
    have e (k) (hk : k < w) : parts P ((put τ).supply k) = ν ω (F k) := funext fun o => by
      by_cases ho : o = some h
      · exact ho ▸ (own τ ⟨k, by omega⟩).trans (hJ ⟨k, _⟩ hk)
      · exact off τ ω k hk o ho
    have e' (k) (hk : k < w) : value P ((put τ).supply k) = r.φ ω (F k) := by rw [← total_parts hP, e k hk, hφ]
    refine ⟨?_, ?_, e'⟩
    · have := hp.ends _ _ (ν ω) (ψ ω) c₁ (i₁ ω) (parts P ∘ (put τ).supply) V (fun k _ hk => e k hk) fun _ _ _ => rfl
      rw [i₂.out] at this
      exact Option.map_eq_some_iff.1 this
    · rw [Script.True, i₃.exact]
      exact hp.exact ω _ _ c' (i₄ ω) _ V (fun k _ hk => e' k hk) fun _ _ _ => rfl
  have key₀ := key (τ := x₀.tape (some h)) (ω := ω₀) fun _ _ => rfl
  rw [put₀] at key₀
  obtain ⟨b₀, out₀, e₀⟩ := key₀.1
  refine ⟨(key₀.2.1.1 h₀).2, b₀, out₀, e₀, fun extra test x0 htrue htest => ?_⟩
  have test₀ : test (put (x₀.tape (some h))) := by rw [put₀]; exact (htest x₀ _ (key₀.2.1.1 h₀).2 out₀).2 (e₀ ▸ x0)
  let J (τ : Tape) (ω : Ω) : Prop := (ω ∈ post ∧ extra (ψ ω o)) ∧ Agrees w (fun k => part P (some h) (ν ω (F k))) τ
  let sv (τ : Tape) (k : ℕ) : Fp := value P ((put τ).supply k)
  let Fib (s : ℕ → Fp) : Set Ω := {ω | ω ∈ Bl ∧ ∀ k x, k < w → M k = some x → r.φ ω (r.nm x) = s k}
  have fib {τ} (ht : test (put τ)) (ω : Ω) : J τ ω ↔ ω ∈ Fib (sv τ) := by
    constructor
    · rintro ⟨⟨hω, -⟩, hJ⟩
      refine ⟨((key hJ).2.1.1 hω).1, fun k x hk hx => ?_⟩
      rw [← (hp.names k x (Nat.zero_le _) hk hx).2, ← (key hJ).2.2 k hk]
    · rintro ⟨hω, hn⟩
      have hc := htrue _ ht
      rw [Script.True, i₃.exact] at hc
      have hs' := hp.fixed ω hω _ _ c' (i₄ ω) (sv τ) V (fun k x _ hk hx => by
        rw [(hp.names k x (Nat.zero_le _) hk hx).2, hn k x hk hx]) (fun _ _ _ => rfl) hc
      have hJ : Agrees w (fun k => part P (some h) (ν ω (F k))) τ := fun k hk => by
        rw [← own τ k, parts_ext hP (((total_parts hP _).trans (hs' k (Nat.zero_le _) hk)).trans (hφ _ _)) (off τ ω k hk)]
      obtain ⟨⟨b, hb, eb⟩, h2, -⟩ := key hJ
      exact ⟨⟨h2.2 ⟨hω, htrue _ ht⟩, eb ▸ (htest _ _ (htrue _ ht) hb).1 ht⟩, hJ⟩
  have fib_card {s s' : ℕ → Fp} : #{ω | ω ∈ Fib s} ≤ #{ω | ω ∈ Fib s'} := by
    let δ (x : X) : Fp := if hx : ∃ k < w, M k = some x then s' hx.choose - s hx.choose else 0
    obtain ⟨Θ, hΘ, hmap⟩ := he δ
    refine card_le_card_of_injOn Θ (fun ω hω => ?_) fun a ha b hb e => hΘ (mem_filter.1 ha).2.1 (mem_filter.1 hb).2.1 e
    obtain ⟨hω, hn⟩ := (mem_filter.1 hω).2
    refine mem_filter.2 ⟨mem_univ _, (hmap ω hω).1, fun k x hk hx => ?_⟩
    have ex : ∃ k < w, M k = some x := ⟨k, hk, hx⟩
    have ek : ex.choose = k := hp.apart _ _ x (Nat.zero_le _) ex.choose_spec.1 (Nat.zero_le _) hk ex.choose_spec.2 hx
    rw [(hmap ω hω).2 x (hp.names k x (Nat.zero_le _) hk hx).1, hn k x hk hx]
    simp only [δ, dif_pos ex, ek]
    ring
  rw [Script.redraw, PMF.map_comp, PMF.map_comp]
  refine law_of_joint (p := fun τ => test (put τ)) (p' := fun ω => ω ∈ post ∧ extra (ψ ω o)) test₀ ⟨h₀, x0⟩ J (fun τ ω hJ => ?_) (m := #{ω | ω ∈ Fib (sv (x₀.tape (some h)))})
    (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ ω₀, (fib test₀ ω₀).1 ⟨⟨h₀, x0⟩, fun _ _ => rfl⟩⟩)) (fun τ ht => ?_)
    (n := Nat.card {τ // Agrees w 0 τ}) fun ω hω => ?_
  · obtain ⟨⟨b, hb, eb⟩, h2, -⟩ := key hJ.2
    refine ⟨(htest _ _ (h2.1 hJ.1.1).2 hb).2 (eb ▸ hJ.1.2), hJ.1, ?_⟩
    show χ (((put τ).out c).getD b₀) = _
    rw [hb, Option.getD_some, eb]
  · exact Eq.trans (congrArg card (Finset.ext fun ω => by simp only [mem_filter, fib ht ω]))
      (le_antisymm (fib_card (s := sv τ)) fib_card)
  · have e (τ) : J τ ω ↔ Agrees w (fun k => part P (some h) (ν ω (F k))) τ := and_iff_right hω
    clear_value J
    exact @card_agree _ (J · ω) _ w _ e
end MoulinUnaided.Proof.Names
