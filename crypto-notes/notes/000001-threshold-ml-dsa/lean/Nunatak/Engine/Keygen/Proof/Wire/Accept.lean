import Nunatak.Engine.Keygen.Proof.Wire.Ends
/-! # Which bytes a receiver takes on the link between the honest parties

It takes bytes other than those sent at their place only if it meets a tag at a new point (`accept_le`), and it takes the
bytes sent if it expects their heads (`accept_sent`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ} (C : Code G L) (nm : Str64 → Bytes → Str64) (c : Party) (k : ℕ)

theorem heads_inj : Injective C.heads := by
  have len (g : Fin 6 → Str64) : ((List.ofFn g).flatMap C.dig).length = 384 := by
    simp [List.length_flatMap, Function.comp_def, C.dig_length]
  have inj {g g' : Fin 6 → Str64} (e : (List.ofFn g).flatMap C.dig = (List.ofFn g').flatMap C.dig) : g = g' :=
    List.ofFn_injective (Engine.Wire.flatMap_inj (x := []) (x' := []) C.dig_injective C.dig_length (by simp) (by simpa using e))
  rintro ⟨_ | δ, _ | g⟩ ⟨_ | δ', _ | g'⟩ e <;> have l := congrArg List.length e <;>
    simp only [Code.heads, Option.elim_none, Option.elim_some, List.length_append, List.length_nil, len, C.dig_length] at e l <;>
    try omega
  · rfl
  · rw [inj (g := g) (g' := g') (by simpa using e)]
  · rw [show δ = δ' from C.dig_injective (by simpa using e)]
  · obtain ⟨e₁, e₂⟩ := List.append_inj e (by rw [C.dig_length, C.dig_length])
    rw [C.dig_injective e₁, inj e₂]
theorem length_addPad {x : Bytes} (h : x.length ≤ L) (P : Pad L) : (addPad x P).length = x.length := Engine.Wire.length_addPad h P
theorem addPad_addPad {x : Bytes} (h : x.length ≤ L) (P : Pad L) : addPad (addPad x P) P = x := Engine.Wire.addPad_addPad h P
theorem guess_le (l : Bytes) : mean (unif Tag) (fun t => ind (List.ofFn t = l)) ≤ (2 ^ 256)⁻¹ := by
  rw [← Engine.Wire.card_tag]
  exact (mean_unif_set {t : Tag | List.ofFn t = l} 1
    (Set.encard_le_one_iff.2 fun t t' p p' => List.ofFn_injective (p.trans p'.symm))).trans (by simp)

/-- Party `j` takes no more message of round `ρ`. -/
def Done (r : Run G κ (Yb × Link L)) (j : Party) (ρ : ℕ) : Prop := ρ + 1 < (r.party j).stage ∨ (r.party j).stopped
/-- Bytes shown wrap the message sent at their place, under the tag and the pad that the tables hold. -/
def Sent (r : Run G κ (Yb × Link L)) (S : Wires) (W : Tabs₂ L) : Prop := ∀ ρ w x, w ≠ c → S ρ w = some x →
  ρ < (r.party w).stage ∧ ∃ hd b t P, r.sent ρ w (third w c) = some (.body hd b) ∧ Due r.roles ρ w (third w c) b ∧
    W.2 ((k, (r.party w).sid, place ρ w), C.heads hd ++ C.enc b) = some t ∧
    W.1 ((k, (r.party w).sid, place ρ w), nm (r.party w).sid (List.ofFn t)) = some P ∧ x = addPad (C.enc b) P ++ List.ofFn t
/-- A tag in the table is that of the message sent at its place, unless the receiver is done with the place or `ex` names it. -/
def Fresh (ex : ℕ → Party → Prop) (r : Run G κ (Yb × Link L)) (S : Wires) (W : Tabs₂ L) : Prop :=
  ∀ s ρ w y, ρ ≤ 8 → w ≠ c → W.2 ((k, s, place ρ w), y) ≠ none → ex ρ w ∨ Done r (third w c) ρ ∨
    (s = (r.party w).sid ∧ S ρ w ≠ none ∧ ∃ hd b, r.sent ρ w (third w c) = some (.body hd b) ∧ y = C.heads hd ++ C.enc b)

variable {C nm c k} {F : Str32 → Name → (Yb × Link L) × KRec G} {T : (x : Call G κ) → x.Reply}
  {U : PrfCall (ℕ × Str64) → Rec G Yb L} {r : Run G κ (Yb × Link L)} {S : Wires} {W : Tabs₂ L} {i : Party}
theorem accept_le (hn : Placed r) (hS : Sent C nm c k r S W) (hF : Fresh C c k (fun _ _ => False) r S W) (hi : i ≠ c)
    (live : ¬ (r.party i).done) (h3 : 3 ≤ (r.party i).stage) (x : Bytes) :
    mean (lawWith (zHost L) ((unwrap (κ := κ) C nm (r.party i).roles (r.party i).sid ((r.party i).stage - 1) (third i c) i x).via
      (pairAns F c T U k (r.party i) ((r.party i).stage - 1) (third i c) (third i c))) W)
      (fun y => ind (∃ m, y.1 = some m ∧ ¬ ((r.party i).sid = (r.party (third i c)).sid ∧
        S ((r.party i).stage - 1) (third i c) = some x ∧ r.sent ((r.party i).stage - 1) (third i c) i = some m))) ≤
      (2 ^ 256)⁻¹ := by
  obtain ⟨n₁, -, n₃⟩ := third_facts i c hi
  have zero {W : Tabs₂ L} {E : Msg G κ → Prop} : mean (lawWith (zHost L) (pure none) W)
      (fun y => ind (∃ m, y.1 = some m ∧ E m)) ≤ (2 ^ 256)⁻¹ := by
    rw [mean_lawWith_pure, ind_neg (by simp)]; exact zero_le
  unfold PState.done at live
  generalize hρ : (r.party i).stage - 1 = ρ
  unfold unwrap
  dsimp only
  split
  swap
  · exact zero
  rename_i hx
  simp only [via_bind, via_call, pairAns, mean_lawWith_call_seq]
  refine mean_le _ fun P hP => ?_
  obtain ⟨e₂, p₂⟩ := mem_pad hP
  split
  · exact zero
  rename_i b hb
  simp only [via_bind, via_call, pairAns, pure_bind]
  split
  · exact zero
  rename_i hd _
  simp only [via_bind, via_call, via_pure, pairAns, mean_lawWith_call_seq, mean_lawWith_pure, both, tabled, mean_map, e₂]
  have rl : (r.party i).roles = r.roles := (hn i).2
  rw [rl] at hx hb p₂ ⊢
  generalize hn' : C.len r.roles ρ (third i c) i = n at hx hb p₂ ⊢
  have nL : (x.take n).length ≤ L := by rw [List.length_take]; exact (min_le_left ..).trans (hn' ▸ C.len_le ..)
  cases e : W.2 ((k, (r.party i).sid, place ρ (third i c)), C.heads hd ++ addPad (x.take n) P.1) with
  | none =>
    rw [peek_none e, mean_map]
    refine le_trans (mean_ind_mono _ fun t _ ⟨m, h, _⟩ => ?_) (guess_le (x.drop n))
    by_contra n
    rw [if_neg n] at h; cases h
  | some t =>
    rw [peek_some e, mean_pure, ind_neg]
    · exact zero_le
    rintro ⟨m, h, no⟩
    split at h
    swap
    · cases h
    rename_i ht
    cases h
    rcases hF _ ρ _ _ (by omega) n₁ (by rw [e]; nofun) with h | h | ⟨sid, h, hd', b', s₁, y⟩
    · exact h
    · rw [n₃] at h
      exact live (h.symm.imp id fun h => by omega)
    obtain ⟨x₀, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨-, hd₀, b₀, t₀, P₀, s₀, due, tg, pd, rfl⟩ := hS ρ _ x₀ n₁ h
    cases s₀.symm.trans s₁
    rw [n₃] at s₁ due
    rw [← sid, ← y, e] at tg
    cases tg
    obtain ⟨l, dec⟩ := C.reads _ _ _ _ _ due
    obtain ⟨y₁, y₂⟩ := List.append_inj' y (by rw [length_addPad nL, l, hn', List.length_take]; omega)
    cases heads_inj C y₁
    rw [y₂, dec] at hb
    cases hb
    rw [← sid, ht] at pd
    cases p₂.2.2 _ pd
    exact no ⟨sid, by rw [h, ← y₂, addPad_addPad nL, ht, List.take_append_drop], s₁⟩
theorem accept_sent (hn : Placed r) (hS : Sent C nm c k r S W) (hi : i ≠ c) {ρ : ℕ} {x : Bytes} {hd : Heads} {b : Body G}
    (sid : (r.party i).sid = (r.party (third i c)).sid) (hx : S ρ (third i c) = some x)
    (hm : r.sent ρ (third i c) i = some (.body hd b)) (hh : headsAt F c T U k (r.party i) ρ (third i c) b = some hd) :
    lawWith (zHost L) ((unwrap (κ := κ) C nm (r.party i).roles (r.party i).sid ρ (third i c) i x).via
      (pairAns F c T U k (r.party i) ρ (third i c) (third i c))) W = .pure (some (.body hd b), W) := by
  obtain ⟨n₁, -, n₃⟩ := third_facts i c hi
  obtain ⟨-, hd₀, b₀, t, P, s₀, due, tg, pd, rfl⟩ := hS ρ _ x n₁ hx
  rw [n₃] at s₀ due
  cases s₀.symm.trans hm
  obtain ⟨l, dec⟩ := C.reads _ _ _ _ _ due
  have nL : (C.enc b).length ≤ L := l ▸ C.len_le ..
  have l' : (addPad (C.enc b) P).length = C.len r.roles ρ (third i c) i := (length_addPad nL P).trans l
  unfold unwrap
  dsimp only
  rw [(hn i).2, if_pos (by simp [l']), List.take_left' l', List.drop_left' l']
  rw [← sid] at tg pd
  simp only [via_bind, via_call, pairAns, lawWith_call_seq, both, tabled, peek_some pd, PMF.pure_map, PMF.pure_bind,
    addPad_addPad nL, dec, pure_bind, hh, via_pure, peek_some tg, lawWith_pure, if_true]

end Nunatak.Engine.Keygen.Wire
