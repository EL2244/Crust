import Rime.Mldsa87.Proof.HashBytes.StrayBase
import Rime.Mldsa87.Witness.GameControls.NeverBase
import Rime.Proof.Core.Wit.Base
open Common.Hop Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Whole Rime.Mldsa87.MaskedForm.Witness
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff chance_zero)
variable {ρ : Row} {W : World ρ.n}
def Shrinks (k k' : Store ρ W) (hd : Dig) : Prop := (k'.offered hd → k.offered hd) ∧
  (∀ v, k'.committed hd = some v → k.committed hd = some v) ∧ ((k'.revealed hd).isSome → (k.revealed hd).isSome)
theorem Shrinks.rfl {k : Store ρ W} {hd} : Shrinks k k hd := ⟨id, fun _ => id, id⟩
def Effect (i : Fin ρ.n) (k k' : Store ρ W) : (y : Masked.Req ρ W) → y.Rep → Prop
  | .offer, hd => k' = { k with offered := update k.offered hd true }
  | .commit u _, o => k.offered u ∧ ∃ v : Masked.Values ρ, o.1 = v.commit ∧
      k' = { k with offered := update (update k.offered u false) o.2.2 true, committed := update k.committed u v }
  | .reveal u _ cms .., _ => ∃ v c, k.committed u = some v ∧ cms i = v.commit ∧
      k' = { k with committed := update k.committed u none, revealed := update k.revealed u (some c) }
  | .sign u _, _ => (k.revealed u).isSome ∧ k' = { k with revealed := update k.revealed u none }
theorem session_effect (g a y) (k : Store ρ W) : Leaves (fun o => (o.1 = none ∧ ∀ hd, Shrinks k o.2.1 hd) ∨
    ∃ b, o.1 = some b ∧ Effect a.i k o.2.1 y b) (Model.session g a y k) := by
  cases y with
  | offer => exact leaves_after fun _ => .inr ⟨_, rfl, rfl⟩
  | commit u salt =>
    rw [Model.session]; split
    · next e =>
      refine leaves_after fun v => leaves_if (leaves_after fun _ => .inr ⟨_, rfl, e, v, rfl, rfl⟩)
        (.inl ⟨rfl, fun hd => ⟨?_, fun _ => id, id⟩⟩)
      dsimp only; rw [update_apply]; split <;> simp
    · exact .inl ⟨rfl, fun _ => .rfl⟩
  | reveal u S cms sum ctx M =>
    rw [Model.session]; split
    · next v e =>
      refine leaves_if ?_ (.inl ⟨rfl, fun _ => .rfl⟩)
      dsimp only; split
      · next c => exact leaves_after fun _ => leaves_after fun _ => .inr ⟨_, rfl, v, _, e, c, rfl⟩
      · refine .inl ⟨rfl, fun hd => ⟨id, fun w => ?_, id⟩⟩
        dsimp only; rw [update_apply]; split <;> simp
    · exact .inl ⟨rfl, fun _ => .rfl⟩
  | sign u sd =>
    rw [Model.session]; split
    · next v c e =>
      have gone (hd) : Shrinks k { k with revealed := update k.revealed u none } hd := by
        refine ⟨id, fun _ => id, ?_⟩
        dsimp only; rw [update_apply]; split <;> simp
      exact leaves_after fun _ => leaves_if (leaves_after fun _ => leaves_if (leaves_after fun _ => leaves_after fun _ =>
        .inr ⟨_, rfl, by rw [e]; rfl, rfl⟩) (.inl ⟨rfl, gone⟩)) (.inl ⟨rfl, gone⟩)
    · exact .inl ⟨rfl, fun _ => .rfl⟩
def Fits (k : Store ρ W) (l : Moves ρ W) (m : ℕ) (hd : Dig) : Prop :=
  commits l m hd + (k.offered hd).toNat ≤ handed l m hd ∧ reveals l m hd + (k.committed hd).isSome.toNat ≤ commits l m hd ∧
  signs l m hd + (k.revealed hd).isSome.toNat ≤ reveals l m hd ∧
  ∀ v, k.committed hd = some v → ∃ salt o, ⟨.request m (.commit hd salt), some o⟩ ∈ l ∧ o.1 = v.commit
theorem toNat_le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
theorem Fits.skip {k k' : Store ρ W} {l m hd c} (h : Fits k l m hd) (s : Shrinks k k' hd)
    (n : ∀ y b, c = ⟨.request m y, some b⟩ → (∀ salt, y ≠ .commit hd salt) ∧ (∀ S cms sum ctx msg, y ≠ .reveal hd S cms sum ctx msg) ∧
      ∀ sd, y ≠ .sign hd sd) : Fits k' (c :: l) m hd := by
  have e₀ : handed l m hd ≤ handed (c :: l) m hd := List.Sublist.countP_le (List.sublist_cons_self ..)
  have e₁ : commits (c :: l) m hd = commits l m hd := List.countP_cons_of_neg (by
    simp only [decide_eq_true_eq]; exact fun ⟨_, _, e⟩ => (n _ _ e).1 _ rfl)
  have e₂ : reveals (c :: l) m hd = reveals l m hd := List.countP_cons_of_neg (by
    simp only [decide_eq_true_eq]; exact fun ⟨_, _, _, _, _, _, e⟩ => (n _ _ e).2.1 _ _ _ _ _ rfl)
  have e₃ : signs (c :: l) m hd = signs l m hd := List.countP_cons_of_neg (by
    simp only [decide_eq_true_eq]; exact fun ⟨_, _, e⟩ => (n _ _ e).2.2 _ rfl)
  have a := toNat_le s.1; have b := toNat_le s.2.2
  have d : (k'.committed hd).isSome.toNat ≤ (k.committed hd).isSome.toNat := toNat_le fun t => by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 t; rw [s.2.1 v e]; rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by omega, by omega, by omega, fun v e => ?_⟩
  obtain ⟨salt, o, u, w⟩ := h₄ v (s.2.1 v e); exact ⟨salt, o, List.mem_cons_of_mem _ u, w⟩
def adds (hd : Dig) : (y : Masked.Req ρ W) → y.Rep → Prop × Prop × Prop × Prop
  | .offer, b => (hd = b, False, False, False) | .commit u _, b => (hd = b.2.2, hd = u, False, False)
  | .reveal u .., _ => (False, False, hd = u, False) | .sign u _, _ => (False, False, False, hd = u)
theorem counts_cons (l : Moves ρ W) (m hd y b) : let l' : Moves ρ W := ⟨.request m y, some b⟩ :: l; let a := adds hd y b
    handed l' m hd = handed l m hd + (if a.1 then 1 else 0) ∧ commits l' m hd = commits l m hd + (if a.2.1 then 1 else 0) ∧
    reveals l' m hd = reveals l m hd + (if a.2.2.1 then 1 else 0) ∧ signs l' m hd = signs l m hd + (if a.2.2.2 then 1 else 0) := by
  simp only [handed, commits, reveals, signs, List.countP_cons, decide_eq_true_eq]
  refine ⟨congrArg _ (if_congr ?_ rfl rfl), congrArg _ (if_congr ?_ rfl rfl), congrArg _ (if_congr ?_ rfl rfl),
    congrArg _ (if_congr ?_ rfl rfl)⟩ <;> cases y
  · exact ⟨by rintro (e | ⟨_, _, _, _, e⟩) <;> cases e; rfl, by rintro rfl; exact .inl rfl⟩
  · exact ⟨by rintro (e | ⟨_, _, _, _, e⟩) <;> cases e; rfl, fun e => by rw [show hd = _ from e]; exact .inr ⟨_, _, _, _, rfl⟩⟩
  iterate 2 exact iff_false_intro (by rintro (e | ⟨_, _, _, _, e⟩) <;> cases e)
  · exact iff_false_intro fun ⟨_, _, e⟩ => by cases e
  · exact ⟨by rintro ⟨_, _, e⟩; cases e; rfl, fun e => by rw [show hd = _ from e]; exact ⟨_, _, rfl⟩⟩
  iterate 2 exact iff_false_intro fun ⟨_, _, e⟩ => by cases e
  iterate 2 exact iff_false_intro fun ⟨_, _, _, _, _, _, e⟩ => by cases e
  · exact ⟨by rintro ⟨_, _, _, _, _, _, e⟩; cases e; rfl, fun e => by rw [show hd = _ from e]; exact ⟨_, _, _, _, _, _, rfl⟩⟩
  · exact iff_false_intro fun ⟨_, _, _, _, _, _, e⟩ => by cases e
  iterate 3 exact iff_false_intro fun ⟨_, _, e⟩ => by cases e
  exact ⟨by rintro ⟨_, _, e⟩; cases e; rfl, fun e => by rw [show hd = _ from e]; exact ⟨_, _, rfl⟩⟩
theorem Fits.pass {i} {k k' : Store ρ W} {l m hd y b} (h : Fits k l m hd) (e : Effect i k k' y b) :
    Fits k' (⟨.request m y, some b⟩ :: l) m hd := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have old (v) (e : k.committed hd = some v) : ∃ salt o, ⟨.request m (.commit hd salt), some o⟩ ∈
      ((⟨.request m y, some b⟩ :: l : Moves ρ W)) ∧ o.1 = v.commit :=
    let ⟨salt, o, u, w⟩ := h₄ v e; ⟨salt, o, List.mem_cons_of_mem _ u, w⟩
  obtain ⟨e₀, e₁, e₂, e₃⟩ := counts_cons l m hd y b
  unfold Fits; rw [e₀, e₁, e₂, e₃]; clear e₀ e₁ e₂ e₃ h₄
  generalize handed l m hd = n₀ at *; generalize commits l m hd = n₁ at *
  generalize reveals l m hd = n₂ at *; generalize signs l m hd = n₃ at *
  cases y with
  | offer =>
    obtain rfl := e
    refine ⟨?_, by simpa [adds] using h₂, by simpa [adds] using h₃, old⟩
    clear old; by_cases d : hd = b <;> simp [adds, d] at h₁ ⊢ <;> omega
  | commit u salt =>
    obtain ⟨o, v, c, rfl⟩ := e
    refine ⟨?_, ?_, by simpa [adds] using h₃, fun w e => ?_⟩
    · clear old; simp only [adds, update_apply]
      by_cases c : hd = u
      · rw [c, o] at h₁; simp only [eq_true c, if_true]; by_cases d : hd = b.2.2 <;> simp only [d, if_true, if_false] <;> simp at h₁ ⊢ <;> omega
      · simp only [eq_false c, if_false]; by_cases d : hd = b.2.2 <;> simp only [d, if_true, if_false] <;> simp <;> omega
    · clear old; simp only [adds, update_apply]; by_cases d : hd = u <;> simp only [d, if_true, if_false] <;> simp <;> omega
    dsimp only at e; rw [update_apply] at e; split at e
    · next d => cases e; subst d; exact ⟨_, _, List.mem_cons_self, c⟩
    · exact old w e
  | reveal u S cms sum ctx M =>
    obtain ⟨v, c, o, -, rfl⟩ := e
    refine ⟨by simpa [adds] using h₁, ?_, ?_, fun w e => ?_⟩
    · clear old; simp only [adds, update_apply]; by_cases d : hd = u
      · rw [d, o] at h₂; simpa [d] using h₂
      · simpa [d] using h₂
    · clear old; simp only [adds, update_apply]; by_cases d : hd = u <;> simp only [d, if_true, if_false] <;> simp <;> omega
    dsimp only at e; rw [update_apply] at e; split at e
    · cases e
    · exact old w e
  | sign u sd =>
    obtain ⟨o, rfl⟩ := e
    refine ⟨by simpa [adds] using h₁, by simpa [adds] using h₂, ?_, old⟩
    clear old; simp only [adds, update_apply]; by_cases d : hd = u
    · rw [d, o] at h₃; simpa [d] using h₃
    · simpa [d] using h₃
def Owned (s : Model.State ρ W) (l : Moves ρ W) : Prop := ∀ m hd S cms sum ctx msg sd,
  ⟨.request m (.reveal hd S cms sum ctx msg), some sd⟩ ∈ l → ∃ g a, s.processes[m]? = some (g, a) ∧
    ∃ salt o, ⟨.request m (.commit hd salt), some o⟩ ∈ l ∧ o.1 = cms a.i
def Inv (z : Model.State ρ W × Moves ρ W) : Prop := (∀ m hd, Fits (z.1.kept m) z.2 m hd) ∧ Owned z.1 z.2
theorem Owned.skip {s s' : Model.State ρ W} {l c} (h : Owned s l) (p : s.processes <+: s'.processes)
    (n : ∀ m hd S cms sum ctx msg sd, c = ⟨.request m (.reveal hd S cms sum ctx msg), some sd⟩ → ∃ g a, s.processes[m]? = some (g, a) ∧
      ∃ salt o, ⟨.request m (.commit hd salt), some o⟩ ∈ l ∧ o.1 = cms a.i) : Owned s' (c :: l) := by
  intro m hd S cms sum ctx msg sd u
  obtain ⟨g, a, e, salt, o, v, w⟩ := (List.mem_cons.1 u).elim (fun e => n _ _ _ _ _ _ _ _ e.symm) (h _ _ _ _ _ _ _ _)
  obtain ⟨t, p⟩ := p
  exact ⟨g, a, by rw [← p, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], salt, o, List.mem_cons_of_mem _ v, w⟩
theorem answer_inv (x) (y : Move ρ W) {s l} (h : Inv (s, l)) : Leaves (fun o => Inv (o.2, ⟨y, o.1⟩ :: l)) (answer .all x y s) := by
  by_cases c : ∀ m q, y ≠ .request m q
  · refine leaves_of (answer_keeps _ x y s) fun o k => ⟨fun m hd => ?_, h.2.skip k.1 fun _ _ _ _ _ _ _ _ e => ?_⟩
    · rw [show o.2.kept = s.kept from k.2 c]
      exact (h.1 m hd).skip .rfl fun _ _ e => (c _ _ (congrArg Sigma.fst e)).elim
    · exact (c _ _ (congrArg Sigma.fst e)).elim
  push Not at c
  obtain ⟨m, y, rfl⟩ := c
  simp only [answer]; split
  · next g a e =>
    rw [session_all]
    refine leaves_fmap (leaves_through (session_effect g a.toShare y (s.kept m)) _) ?_
    rintro ⟨b, k, n⟩ t
    refine ⟨fun m' hd => ?_, h.2.skip List.prefix_rfl fun m' hd S cms sum ctx msg sd u => ?_⟩
    · dsimp only; rw [update_apply]; split
      · next d =>
        subst d
        obtain ⟨rfl, t⟩ | ⟨b, rfl, t⟩ := t
        · exact (h.1 _ hd).skip (t hd) fun _ _ e => by cases e
        · exact (h.1 _ hd).pass t
      · next d => exact (h.1 m' hd).skip .rfl fun _ _ e => by cases e; exact (d rfl).elim
    · cases u
      obtain ⟨t, -⟩ | ⟨b, -, v, -, t, t', -⟩ := t
      · cases t
      · obtain ⟨salt, o, u, w⟩ := (h.1 _ _).2.2.2 v t
        exact ⟨g, a, e, salt, o, u, w.trans t'.symm⟩
  · exact ⟨fun m hd => (h.1 m hd).skip .rfl fun _ _ e => (by cases e), h.2.skip List.prefix_rfl fun _ _ _ _ _ _ _ _ e => by cases e⟩
theorem serve_inv {α : Type} (x) (Φ : Face (signer ρ W)) (p : Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α) :
    ∀ z, Inv z → Leaves (fun r => Inv r.2) (p.serve (logging .all x Φ) z) := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun z h b => ih b z h
  | ask y k ih =>
    refine fun z h => leaves_bind (P := fun r => Inv r.2) ?_ fun r t => ih r.1 r.2 t
    cases y with
    | inl o => exact leaves_map _ fun _ => h
    | inr y => exact leaves_fmap (leaves_through (answer_inv x y h) _) fun _ t => t
theorem never {α : Type} (x) (Φ : Face (signer ρ W)) (E : α → Model.State ρ W → Moves ρ W → X (signer ρ W) Prop)
    (h : ∀ a s l, Inv (s, l) → Leaves (¬ ·) (E a s l)) (A) : watched .all x Φ E A = 0 := chance_zero fun g ⟨y, r, h₁, h₂, h₃⟩ => by
  have first : Leaves (fun y => Inv y.2) ((fun y => (y.1, y.2, ([] : Moves ρ W))) <$> setup.via Φ.text) :=
    leaves_fmap (A := fun y => ∀ m, y.2.kept m = ⟨fun _ => false, fun _ => none, fun _ => none⟩)
      (leaves_through (by unfold setup; exact leaves_after fun _ => leaves_after fun _ => (fun _ => rfl :)) _) fun y e =>
      ⟨fun m hd => by dsimp only; rw [e]; exact ⟨le_rfl, le_rfl, le_rfl, nofun⟩, fun _ _ _ _ _ _ _ _ => nofun⟩
  have i := leaves_at g (serve_inv x Φ _ _ (leaves_at g first _ (path_iff.1 h₁))) _ (path_iff.1 h₂)
  exact absurd (leaves_at g (leaves_through (leaves_fmap (B := (· = false)) (h _ _ _ i) fun _ n => decide_eq_false n) _) _
    (path_iff.1 h₃)) nofun
theorem single : Single := fun _ _ x Φ => ⟨fun _ => never x Φ _ fun _ _ _ i => by
    rintro (⟨m, hd, c⟩ | ⟨m, hd, c, d, -⟩) <;> obtain ⟨a, b, e, -⟩ := i.1 m hd <;> dsimp only at a b e <;> omega,
  never x Φ _ fun _ _ _ i => leaves_after fun _ => leaves_after fun _ ⟨_, m, hd, _, c, d, _⟩ => by
    obtain ⟨a, b, e, -⟩ := i.1 m hd; dsimp only at a b e; omega⟩
theorem listed : Listed := fun _ _ x Φ _ => never x Φ _ fun _ _ _ i ⟨_, _, _, _, _, _, _, _, _, _, e, u, n, _⟩ => by
  obtain ⟨g, a, e', salt, o, v, w⟩ := i.2 _ _ _ _ _ _ _ _ u
  cases e.symm.trans e'
  exact n _ _ v w
end Rime.Mldsa87.MaskedForm.Witness.Controls
