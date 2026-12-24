import Rime.Proof.Shake.ForgeServe
open Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (Tm W₀ lab σ)) (use : Bool)
abbrev rest := (toBytes C true).comp ((Whole.toTyped C true).comp ((recs (Tm W₀ lab σ) use).comp (Shell.toEuf (Tm W₀ lab σ))))
abbrev Both (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := Option (RecoveryData (Gm W₀ lab σ)) × Now (Tm W₀ lab σ)
structure Holds (b : Fin ρ.n → Option (Mark σ)) (s s' : Both W₀ lab σ) : Prop where
  kept : Kept b s.2 s'.2
  record : ∀ r ∈ s'.1, s.1 = some r ∨ ∀ j, b j = some (r.certifications j).2
abbrev Sent' (y : Send ρ (marked W₀ lab σ)) (s : Both W₀ lab σ) (r : y.Reply) (s' : Both W₀ lab σ) : Prop :=
  Holds (bringing y.call) s s' ∧ Spec s.2 y.call r s'.2
theorem or_kept {β : Type} {c : Prop} {d : Decidable c} {k : Option β} {r r' : β}
    (e : @ite _ c d (k.or (some r)) k = some r') : k = some r' ∨ r = r' := by
  rcases k with _ | k <;> split_ifs at e <;> simp_all
theorem rest_post (y : Send ρ (marked W₀ lab σ)) (t : (rest C use).σ) :
    Ends (onLeft Marking) ((rest C use).host (.inr y) t) fun r => Sent' y t.2.2 r.1 r.2.2.2 := by
  refine Ends.map (Ends.bind (Ends.right (Ends.map (Ends.bind (Ends.right (Ends.map ?_)) fun _ h => h))) fun _ h => h)
  cases y
  case recover j r =>
    exact Ends.bind (serve_post _ _).right fun o h => ⟨⟨h.1, fun r' e => (or_kept (r := r) (r' := r') e).imp_right
      fun (u : r = r') j => congrArg (fun z : RecoveryData (Gm W₀ lab σ) => some (z.certifications j).2) u⟩, h.2⟩
  all_goals exact Ends.bind (serve_post _ _).right fun _ h => ⟨⟨h.1, fun _ e => .inl e⟩, h.2⟩
theorem inner_post (y : Send ρ (marked W₀ lab σ)) (t : (rest C use).σ) :
    Ends (onLeft Marking) ((rest C use).inner Nothing (.inl (.inr y)) t) fun r => Sent' y t.2.2 r.1 r.2.2.2 :=
  (rest_post C use y t).right
def marked? : Model.Message ρ (marked W₀ lab σ) → Option (Mark σ) | .two e => some e.2 | .certification _ _ s => some s.2 | _ => none
def brings : Model.Move ρ (marked W₀ lab σ) → Fin ρ.n → Option (Mark σ)
  | .deliver _ (.two e), j => some (e j).2 | .recover _ r, j => some (r.certifications j).2 | _, _ => none
def Moved (s : Now (Tm W₀ lab σ)) : (x : Model.Move ρ (marked W₀ lab σ)) → x.Reply → Now (Tm W₀ lab σ) → Prop
  | .start i, r, s' => partiesOf s' = if r.isSome then partiesOf s ++ [i] else partiesOf s
  | .deliver m _, r, s' => partiesOf s' = partiesOf s ∧
      ∀ y ∈ r, ∀ mr ∈ marked? y, s'.2.forged = none ∧ ∃ j ∈ (partiesOf s)[m]?, (j, mr.1.1) ∈ s'.2.signed
  | .ack j _, r, s' => partiesOf s' = partiesOf s ∧ ∀ mr ∈ r, s'.2.forged = none ∧ (j, Prod.fst (Prod.fst mr)) ∈ s'.2.signed
  | _, _, s' => partiesOf s' = partiesOf s
def Same (s s' : Both W₀ lab σ) : Prop := Holds (fun _ => none) s s' ∧ partiesOf s'.2 = partiesOf s.2
theorem Same.refl (s : Both W₀ lab σ) : Same s s := ⟨⟨kept_same (fun _ m => m) rfl, fun _ e => .inl e⟩, rfl⟩
theorem Same.trans (i : Fin ρ.n) {s s' s'' : Both W₀ lab σ} (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨⟨⟨fun _ m => h'.1.kept.grow (h.1.kept.grow m), fun n => h.1.kept.stay (h'.1.kept.stay n), fun f m => by
    rcases h'.1.kept.found f m with e | ⟨_, e, _⟩
    · exact h.1.kept.found f e
    · cases e⟩, fun r m => (h'.1.record r m).elim (h.1.record r) fun e => nomatch e i⟩, h'.2.trans h.2⟩
theorem seen_marked {y : Message (Gm W₀ lab σ)} {z} (h : seen y = some z) : marked? z = carried y := by
  cases y <;> cases h <;> rfl
theorem relay_post {O τ Z : Type} {Rep : O → Type} {V : Z → Type} {ok : (z : Z) → V z → Prop}
    {h : (c : (O ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) → τ → Prog Z V (Two (Lower ρ (marked W₀ lab σ) Rep) Nothing c × τ)}
    {now : τ → Both W₀ lab σ} (post : ∀ y t, Ends ok (h (.inl (.inr y)) t) fun r => Sent' y (now t) r.1 (now r.2)) (i : Fin ρ.n)
    (y : Model.Move ρ (marked W₀ lab σ)) (L : Links) (t : τ) : Ends ok ((Model.relay y L).serve h t) fun r =>
      Holds (brings y) (now t) (now r.2) ∧ Moved (now t).2 y r.1.1 (now r.2).2 := by
  have req (m l y t) : Ends ok (h (.inl (.inr (.request m l y))) t) fun r => Same (now t) (now r.2) := post (.request m l y) t
  cases y with
  | name p =>
    simp only [Model.relay]
    split_ifs with e
    · exact (post (.name p e) t).bind fun _ h => h
    · exact Same.refl _
  | start j =>
    refine (post (.start j) t).bind fun r h => ⟨h.1, h.2.1.trans ?_⟩
    rcases r with ⟨_ | m, _⟩
    · rfl
    · obtain ⟨e, rfl⟩ := h.2.2 m rfl; rfl
  | deliver m r =>
    refine (post (.step m r) t).bind fun o h => ⟨?_, h.2.1, fun z d mr f => ?_⟩
    · cases r <;> exact h.1
    · obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 d
      exact h.2.2 y a mr (seen_marked b ▸ f)
  | recover j r => exact (post (.recover j r) t).bind fun _ h => h
  | ack j gid => exact fun rnd => (post (.ack j gid rnd) t).bind fun _ h => h
  | request m y =>
    show Ends _ _ fun r : _ × τ => Same (now t) (now r.2)
    cases y with
    | offer => exact (req ..).bind fun _ h => h
    | commit hd salt =>
      simp only [Model.relay]; split
      · refine (req ..).bind fun r h => ?_
        rcases r with ⟨_ | y, u⟩
        · exact h
        · exact (req ..).bind fun _ h' => h.trans i h'
      · exact Same.refl _
    | reveal hd S cms sum ctx msg =>
      simp only [Model.relay]; split
      · exact (req ..).bind fun _ h => h
      · exact Same.refl _
    | sign hd sd =>
      simp only [Model.relay]; split
      · exact (req ..).bind fun _ h => h
      · exact Same.refl _
abbrev nowOf (s : (chain C use).σ) : Both W₀ lab σ := s.2.2.2
theorem move_post (i : Fin ρ.n) (y : Model.Move ρ (marked W₀ lab σ)) (s : (chain C use).σ) :
    Ends (onLeft Marking) ((chain C use).host (.inr y) s) fun r =>
      Holds (brings y) (nowOf C use s) (nowOf C use r.2) ∧ Moved (nowOf C use s).2 y r.1 (nowOf C use r.2).2 :=
  Ends.map (relay_post (now := fun t : (rest C use).σ => t.2.2) (inner_post C use) i y s.1 s.2)
theorem first_post (vk) : Ends Any ((chain C use).first vk) fun r => r.1 = (Shell.begin (T := Tm W₀ lab σ) vk).1 ∧
    nowOf C use r.2 = (none, (Shell.begin vk).2) := ⟨rfl, rfl⟩
theorem last_post (f : Model.Output ρ (marked W₀ lab σ)) (s : (chain C use).σ) :
    Ends (onLeft Marking) ((chain C use).last f s) fun o => ∀ y ∈ o, (nowOf C use s).2.2.forged = some y ∨
      (nowOf C use s).2.2.forged = none ∧ ∃ r, (r = f.recoveryData ∨ (nowOf C use s).1 = some r) ∧
        Fresh (fun j => some (r.certifications j).2) (nowOf C use s).2 y := by
  obtain ⟨L, u, u', k, t⟩ := s
  cases use
  · exact ((found_post _ t).viaAny.mono fun o h y e => (h y e).imp_right fun v => ⟨v.1, _, .inl rfl, v.2⟩).right.right.right.right
  · refine ((found_post ⟨k.getD f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ t).viaAny.mono fun o h y e => (h y e).imp_right fun v =>
      ⟨v.1, _, ?_, v.2⟩).right.right.right.right
    cases k
    · exact .inl rfl
    · exact .inr rfl
end Rime.Shake.Forge
