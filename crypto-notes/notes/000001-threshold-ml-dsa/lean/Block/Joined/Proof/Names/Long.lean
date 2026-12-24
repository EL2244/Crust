import MoulinUnaided.Proof.Names.Script
import Block.Joined.Statement.Programs
/-! # A replay gives a script on long tapes with the same new draw -/
open Moulin
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Shared.Games Common
open MoulinUnaided.Proof.Names (Reading Replays Parts part parts total Even law_of_joint part_parts total_parts parts_ext)
open Block.Joined.Box (Long)
open scoped ENNReal
variable {Ω X S : Type} [AddCommGroup S] [Module Fp S] {G : Setup} {P : Finset (Party G)} {h : Party G}

abbrev LongTape := Fin (2 ^ 25) → Fp
def LongAgrees (w : ℕ) (g τ : LongTape) : Prop := ∀ k : Fin (2 ^ 25), k.val < w → τ k = g k
theorem card_long_agree {_ : Fintype LongTape} {p : LongTape → Prop} {_ : DecidablePred p} (w : ℕ) (g : LongTape)
    (hp : ∀ τ, p τ ↔ LongAgrees w g τ) : #{τ | p τ} = Nat.card {τ // LongAgrees w 0 τ} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subRight g).subtypeEquiv fun τ => (hp τ).trans ?_)
  exact forall₂_congr fun k _ => sub_eq_zero.symm
theorem parts_long (x : Long G) (k : ℕ) (o) : part P o (parts P (x.supply k)) = nth (x.tape o) k := by
  cases o with
  | none => rfl
  | some j => rw [part_parts]; unfold share; split_ifs <;> exact add_zero _

theorem replays_long [Fintype Ω] (hP : h ∈ P) {r : Reading Ω X S} (ν : Ω → S →ₗ[Fp] Parts P)
    (hφ : ∀ ω s, r.φ ω s = total P (ν ω s)) (hs : ∀ ω ω' s, ∀ o ≠ some h, part P o (ν ω s) = part P o (ν ω' s))
    {β₀ β β₁ β' : Type} {c₀ : Program S β₀} {c : Program (Sh G) β} {c₁ : Program (Parts P) β₁} {c' : Program Fp β'} {ψ : Ω → β₀ → β₁}
    {χ : β → β₁} {χ' : β → β'} {χ₀ : Ω → β₀ → β'} (i₁ : ∀ ω, Program.Image (ν ω) (ψ ω) c₀ c₁)
    (i₂ : Program.Image (parts P) χ c c₁) (i₃ : Program.Image (value P) χ' c c') (i₄ : ∀ ω, Program.Image (r.φ ω) (χ₀ ω) c₀ c')
    (hf : c₀.Takes (2 ^ 25)) {Bl post : Set Ω} {R : Set X} {o : β₀} {t} (hr : Replays r Bl c₀ R o post t) (he : Even r Bl R)
    {ω₀ : Ω} (h₀ : ω₀ ∈ post) : let x : Long G := ⟨fun o k => part P o (ν ω₀ (t.took.getD k 0)), (t.shown.getD · 0)⟩
    x.True P c ∧ ∃ b₀, x.out c = some b₀ ∧ χ b₀ = ψ ω₀ o ∧
      ∀ (extra : β₁ → Prop) (test : Long G → Prop), extra (ψ ω₀ o) → (∀ x', test x' → x'.True P c) →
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
  have hw : w ≤ 2 ^ 25 := by simpa using hp.short _ hf
  let x₀ : Long G := ⟨fun o k => part P o (ν ω₀ (F k)), V⟩
  let put (τ : LongTape) : Long G := ⟨update x₀.tape (some h) τ, x₀.view⟩
  have put₀ : put (x₀.tape (some h)) = x₀ := by simp only [put, update_eq_self]
  have off (τ ω k) (hk : k < w) : ∀ o ≠ some h, part P o (parts P ((put τ).supply k)) = part P o (ν ω (F k)) := fun o ho => by
    rw [parts_long, show (put τ).tape o = x₀.tape o from update_of_ne ho _ _, nth, dif_pos (by omega)]
    exact hs _ _ _ o ho
  have own (τ) (k : Fin (2 ^ 25)) : part P (some h) (parts P ((put τ).supply k)) = τ k := by
    rw [parts_long, show (put τ).tape (some h) = τ from update_self .., nth, dif_pos k.2]
  have key {τ ω} (hJ : LongAgrees w (fun k => part P (some h) (ν ω (F k))) τ) :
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
    · rw [Box.Long.True, i₃.exact]
      exact hp.exact ω _ _ c' (i₄ ω) _ V (fun k _ hk => e' k hk) fun _ _ _ => rfl
  have key₀ := key (τ := x₀.tape (some h)) (ω := ω₀) fun _ _ => rfl
  rw [put₀] at key₀
  obtain ⟨b₀, out₀, e₀⟩ := key₀.1
  refine ⟨(key₀.2.1.1 h₀).2, b₀, out₀, e₀, fun extra test x0 htrue htest => ?_⟩
  have test₀ : test (put (x₀.tape (some h))) := by rw [put₀]; exact (htest x₀ _ (key₀.2.1.1 h₀).2 out₀).2 (e₀ ▸ x0)
  let J (τ : LongTape) (ω : Ω) : Prop := (ω ∈ post ∧ extra (ψ ω o)) ∧ LongAgrees w (fun k => part P (some h) (ν ω (F k))) τ
  let sv (τ : LongTape) (k : ℕ) : Fp := value P ((put τ).supply k)
  let Fib (s : ℕ → Fp) : Set Ω := {ω | ω ∈ Bl ∧ ∀ k x, k < w → M k = some x → r.φ ω (r.nm x) = s k}
  have fib {τ} (ht : test (put τ)) (ω : Ω) : J τ ω ↔ ω ∈ Fib (sv τ) := by
    constructor
    · rintro ⟨⟨hω, -⟩, hJ⟩
      refine ⟨((key hJ).2.1.1 hω).1, fun k x hk hx => ?_⟩
      rw [← (hp.names k x (Nat.zero_le _) hk hx).2, ← (key hJ).2.2 k hk]
    · rintro ⟨hω, hn⟩
      have hc := htrue _ ht
      rw [Box.Long.True, i₃.exact] at hc
      have hs' := hp.fixed ω hω _ _ c' (i₄ ω) (sv τ) V (fun k x _ hk hx => by
        rw [(hp.names k x (Nat.zero_le _) hk hx).2, hn k x hk hx]) (fun _ _ _ => rfl) hc
      have hJ : LongAgrees w (fun k => part P (some h) (ν ω (F k))) τ := fun k hk => by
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
  rw [Box.Long.redraw, PMF.map_comp, PMF.map_comp]
  refine law_of_joint (p := fun τ => test (put τ)) (p' := fun ω => ω ∈ post ∧ extra (ψ ω o)) test₀ ⟨h₀, x0⟩ J (fun τ ω hJ => ?_) (m := #{ω | ω ∈ Fib (sv (x₀.tape (some h)))})
    (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ ω₀, (fib test₀ ω₀).1 ⟨⟨h₀, x0⟩, fun _ _ => rfl⟩⟩)) (fun τ ht => ?_)
    (n := Nat.card {τ // LongAgrees w 0 τ}) fun ω hω => ?_
  · obtain ⟨⟨b, hb, eb⟩, h2, -⟩ := key hJ.2
    refine ⟨(htest _ _ (h2.1 hJ.1.1).2 hb).2 (eb ▸ hJ.1.2), hJ.1, ?_⟩
    show χ (((put τ).out c).getD b₀) = _
    rw [hb, Option.getD_some, eb]
  · exact Eq.trans (congrArg card (Finset.ext fun ω => by simp only [mem_filter, fib ht ω]))
      (le_antisymm (fib_card (s := sv τ)) fib_card)
  · have e (τ) : J τ ω ↔ LongAgrees w (fun k => part P (some h) (ν ω (F k))) τ := and_iff_right hω
    clear_value J
    exact @card_long_agree _ (J · ω) _ w _ e
end Block.Joined.Names
