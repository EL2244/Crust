import Rime.Estimates.Repair.Proof.MoveKemGiveF5
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem GoodF.sent_iff {s₁ : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g₁ : GoodF s₁ bk A B) {m : ℕ} {d : Gift G}
    {l : Lab G} (hm : s₁.gifts[m]? = some d) (hl : label s₁ d = some l) (o : Sent G) (e : Lab G × Gift G × G.W.kem.CT × Key)
    (he : e ∈ bk.made) (r : e.1 = (o.k, o.gid, o.q) ∧ s₁.gifts[o.m]? = some e.2.1 ∧ e.2.1.2.2.1 = o.i ∧ e.2.2.1 = o.ct ∧
      A (.inl (.key o.m)) = some e.2.2.2) : o.m = m ↔ e.1 = l ∧ e.2.1 = d := by
  obtain ⟨-, r2, -⟩ := r
  constructor
  · intro em
    have e2 : e.2.1 = d := by rw [em, hm] at r2; exact (Option.some.inj r2).symm
    obtain ⟨-, l2, -⟩ := g₁.made e he
    rw [e2, hl] at l2
    exact ⟨(Option.some.inj l2).symm, e2⟩
  · intro hh
    rw [hh.2] at r2
    exact nodup_getElem?_inj g₁.giftsNodup r2 hm
omit M in
theorem forall₂_mem_left {γ δ : Type} {R : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} (h : List.Forall₂ R l₁ l₂) {a : γ}
    (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨b, hb, r'⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, r'⟩
omit M in
theorem forall₂_mem_right {γ δ : Type} {R : γ → δ → Prop} {l₁ : List γ} {l₂ : List δ} (h : List.Forall₂ R l₁ l₂) {b : δ}
    (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons r _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨a, ha, r'⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, r'⟩
omit M in
scoped instance sumLawfulBEq {γ δ : Type} [BEq γ] [BEq δ] [LawfulBEq γ] [LawfulBEq δ] : LawfulBEq (γ ⊕ δ) where
  eq_of_beq {a b} h := by
    rcases a with x | x <;> rcases b with y | y
    · exact congrArg Sum.inl (eq_of_beq h)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg Sum.inr (eq_of_beq h)
  rfl {a} := by rcases a with x | x <;> exact beq_self_eq_true x
theorem couple_giveF (n : ℕ) (q : Party G) (ek : G.W.kem.EK) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T))
    (B : Tab (V5 T)) (hl : s.lost = false) (g : GoodF s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    CoupleF c (.give n q ek) ((s, t), A) (((s, t), b), B) := by
  refine couple_specialF c t b A B hl ?_
  unfold act lastAct; dsimp only
  cases hsn : s.signers[n]? with
  | none => exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
  | some sg =>
    obtain ⟨n', h, gid, i⟩ := sg
    have hsg : (n', h, gid, i) ∈ s.signers := List.mem_iff_getElem?.2 ⟨n, hsn⟩
    obtain ⟨hi, hgid⟩ := g.signers _ hsg
    dsimp only
    split_ifs with hq
    · cases hg : addGift s.gifts (h, gid, i, q, ek) <;>
        cases hy : s.shown.reverse.find? (fun y => (y.1, y.2.1, y.2.2.1) = (gid, q, ek)) <;> dsimp only
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
      · rename_i gl y
        have hlab : label s (h, gid, i, q, ek) = some (y.2.2.2, gid, q) := by unfold label; dsimp only; rw [hy]; rfl
        have g₁ := g.gift hg hgid hi hq (by rw [hlab]; simp)
        have hd₁ : (h, gid, i, q, ek) ∈ gl := by
          obtain ⟨e, -⟩ := addGift_some hg; rw [e]; split_ifs <;> simp_all
        have hm : gl[gl.idxOf (h, gid, i, q, ek)]? = some (h, gid, i, q, ek) := List.getElem?_idxOf hd₁
        rw [give_two_honest _ _ _ _ _ _ _ _ _ hq, lastGive_eq, if_pos hq]
        split_ifs with hv
        · cases ho : s.sent.find? (·.m = gl.idxOf (h, gid, i, q, ek)) <;>
            cases hag : b.1.again (y.2.2.2, gid, q) (h, gid, i, q, ek)
          · exact couple_give_newF c n' h gid i q ek _ _ t b A B g₁ ag hq hm hlab hag ho
          · exfalso
            rename_i y'
            obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hag
            have hp := List.find?_some he
            simp only [decide_eq_true_eq] at hp
            obtain ⟨o, hoo, r⟩ := forall₂_mem_right g₁.sent (List.mem_of_find?_eq_some he)
            have := (g₁.sent_iff hm hlab o e (List.mem_of_find?_eq_some he) r).2 hp
            rw [List.find?_eq_none] at ho
            exact ho o hoo (by simpa using this)
          · exfalso
            rename_i o
            obtain ⟨e, he, r⟩ := forall₂_mem_left g₁.sent (List.mem_of_find?_eq_some ho)
            have hp := List.find?_some ho
            simp only [decide_eq_true_eq] at hp
            have := (g₁.sent_iff hm hlab o e he r).1 hp
            unfold Lasting.Book.again at hag
            rw [Option.map_eq_none_iff, List.find?_eq_none] at hag
            exact hag e he (by simpa using this)
          · exact couple_give_oldF c n' h gid i q ek _ _ t b A B g₁ ag hm hlab ho hag
        · exact .pure ⟨rfl, rfl, ag, fun _ => g₁⟩
    · rw [give_two_corrupt _ _ _ _ _ _ _ _ _ hq, give_eq, lastGive_eq, if_neg hq]
      split_ifs with hv
      · exact couple_give_corruptF c s n' h gid i q ek 0 0 t b A B g ag hq
      · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
