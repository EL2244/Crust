import Refine.Nilas.Witness.HostSteps
/-! # The honest run in the model's game -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting} {g : Y.Table} {a : Rho × Mat}

theorem model_run_on (hT : Y.T = 2) (hset : Y.set = 87) (cap : 0 < Y.P.cap) (hB : 2402 ≤ Y.P.B) (hb : Y.row.b ≤ 16)
    {z z' : Bytes} (hz : z.length = 2592) (hz' : z'.length = 2592) (ne : z ≠ z') (k₀ k₁ : Kept) (signs : ∀ p < 2, ∀ msg, ∀ σ ∈ (Common.fixed g
      ((Nilas.signBy Y.P Y.I p msg).via (Nilas.signing Y.P Y.I [(z, k₀), (z', k₁)]))).support, σ.isSome) :
    Sure g a [(z, k₀), (z', k₁)] (honest Y (a, [z, z'])) ⟨[], fun _ => none, 0, []⟩ ⟨[(z, k₀), (z', k₁)], [], fun _ => none, 0, []⟩
      fun r m => ((∀ x ∈ r.1, ∃ v, x = some (.Ok v)) ∧ m.log.length = 2 ∧ ∃ kept coins share nonces,
        r.2 = some (kept, [coins], [(share, nonces)]) ∧ (nonces 0).isSome ∧ nonces 1 = none) ∧
        (m.runs 0).map (·.p) = some 0 ∧ m.next = 2 := by
  obtain ⟨wf, eL⟩ := list_facts hz hz' ne
  have ok : (⟨2, 2, 0, [z, z']⟩ : Nilas.Committee Bytes).Ok := by simp [Nilas.Committee.Ok]
  unfold honest
  rw [hset, Witness.terms_plain]
  dsimp only
  refine sure_offer 1 rfl ⟨wf, by rw [eL, hset]⟩ (congrArg Prod.fst eL) rfl ⟨nofun, ok, hT.symm, rfl⟩ fun l₁ s₁ op₁ b₁ => ?_
  refine sure_offer 2 rfl ⟨wf, by rw [eL, hset]⟩ (congrArg Prod.fst eL) rfl ⟨nofun, ok, hT.symm, rfl⟩ fun l₂ s₂ op₂ b₂ => ?_
  refine sure_point _ fun h => sure_point _ fun kid => sure_point _ fun r => ?_
  dsimp only [got_ok]
  generalize hL : (⟨2, 2, 0, [z, z']⟩ : Nilas.Committee Bytes) = L
  have hn : L.n = 2 := hL ▸ rfl
  have no : ∀ {p : ℕ}, p ∉ ([] : List ℕ) := List.not_mem_nil
  generalize ho : [offerOf _, offerOf _] = offers
  have hds : offers.map (·.1) = [(g (.share (g (.list L)) 1 op₁)).1, (g (.share (g (.list L)) 2 op₂)).1] := by
    rw [← ho, Witness.offerOf_bytes, Witness.offerOf_bytes]; rfl
  clear ho
  generalize Nilas.turned r (offers.map (·.2)) = sum
  obtain ⟨sh, t1, t2⟩ := opening_facts (offers.map (·.1)) (by rw [hds]; rfl) sum
  replace t2 := t2.trans (by rw [hds])
  refine sure_open rfl rfl no no ⟨sh, rfl⟩ t1 ((congrArg (openOf · _) hT).trans t2)
    (by rw [Witness.terms_plain]; exact open_passes hT (.inl ⟨rfl, rfl⟩) hn) ?_
  refine sure_open rfl rfl no no ⟨sh, rfl⟩ t1 ((congrArg (openOf · _) hT).trans t2)
    (by rw [Witness.terms_plain]; exact open_passes hT (.inr ⟨rfl, rfl⟩) hn) ?_
  generalize ho : (⟨[1, 2], _, _, _, _, _, _⟩ : Nilas.Opened) = o
  have hS : o.S = [1, 2] := ho ▸ rfl
  have hd : o.ds = [(g (.share (g (.list L)) 1 op₁)).1, (g (.share (g (.list L)) 2 op₂)).1] := ho ▸ rfl
  clear ho t1 t2 sh hds
  dsimp only [got_ok]
  obtain ⟨m₁, key₁, f₁⟩ := finish_passes (a := a) (p := 0) (i := 1) (u := op₁) (s := s₁) hT hS hd
  obtain ⟨m₂, key₂, f₂⟩ := finish_passes (a := a) (p := 1) (i := 2) (u := op₂) (s := s₂) hT hS hd
  refine sure_finish rfl rfl no no rfl ((congrArg (openingsOf · _) hT).trans (two_openings _ _)) f₁ (signs 0 (by omega) _) fun σ₁ c₁ => ?_
  refine sure_finish rfl rfl no no rfl ((congrArg (openingsOf · _) hT).trans (two_openings _ _)) f₂ (signs 1 (by omega) _) fun σ₂ c₂ => ?_
  refine sure_commit rfl rfl no no (.inr rfl) rfl cap fun l₃ n₁ v₁ d₁ => ?_
  refine sure_commit rfl rfl no no (.inr rfl) rfl cap fun l₄ n₂ v₂ d₂ => ?_
  refine sure_point _ fun _ => sure_point _ fun _ => sure_point (.h _) fun _ => sure_point (.h _) fun _ =>
    sure_point _ fun spins => ?_
  dsimp only [got_ok]
  generalize hc : [commitmentOf Y.row.b _, commitmentOf Y.row.b _] = nonces
  have hds : nonces.map (·.1) = [(g (.nonce o.kid 1 v₁)).1, (g (.nonce o.kid 2 v₂)).1] := by
    rw [← hc, Witness.commitmentOf_bytes, Witness.commitmentOf_bytes]; rfl
  clear hc
  generalize Nilas.turned spins (nonces.map (·.2)) = sum'
  have t3 := (message_facts hb (nonces.map (·.1)) (by rw [hds]; rfl) sum').trans (by rw [hds])
  obtain ⟨mu₁, r₁, e₁⟩ := reveal_passes (g := g) (a := a) (p := 0) (L := L) (s := s₁) (u₂ := v₂) (key := key₁) (v := op₁)
    (n := n₁) (salt := 0) (sum := sum') hT (.inl ⟨rfl, (rfl : v₁ = v₁)⟩) hS cap
  obtain ⟨mu₂, r₂, e₂⟩ := reveal_passes (g := g) (a := a) (p := 1) (L := L) (s := s₂) (u₁ := v₁) (key := key₂) (v := op₂)
    (n := n₂) (salt := 0) (sum := sum') hT (.inr ⟨rfl, (rfl : v₂ = v₂)⟩) hS cap
  refine sure_reveal rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (revealOf · _ _) hT).trans t3) (by rw [slice_nil]; exact e₁) rfl ?_
  refine sure_reveal rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (revealOf · _ _) hT).trans t3) (by rw [slice_nil]; exact e₂) rfl ?_
  dsimp only [got_ok]
  obtain ⟨z₁, w₁, x₁, a₁, p₁, q₁⟩ := answer_passes (g := g) (a := a) (p := 0) (i := 1) (u := v₁) (u₁ := v₁) (u₂ := v₂) (L := L)
    (s := s₁) (key := key₁) (v := op₁) (n := n₁) (salt := 0) hT hS hB
    (update (fun _ => none) 0 (some ⟨n₁, v₁, (g (.nonce o.kid 1 v₁)).1, none⟩)) (g (.nonce o.kid 1 v₁)).1 mu₁ sum' r₁
  obtain ⟨z₂, w₂, x₂, a₂, p₂, -⟩ := answer_passes (g := g) (a := a) (p := 1) (i := 2) (u := v₂) (u₁ := v₁) (u₂ := v₂) (L := L)
    (s := s₂) (key := key₂) (v := op₂) (n := n₂) (salt := 0) hT hS hB
    (update (fun _ => none) 0 (some ⟨n₂, v₂, (g (.nonce o.kid 2 v₂)).1, none⟩)) (g (.nonce o.kid 2 v₂)).1 mu₂ sum' r₂
  refine sure_answer rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (openingsOf · _) hT).trans (two_openings _ _)) a₁ ?_
  refine sure_answer rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (openingsOf · _) hT).trans (two_openings _ _)) a₂ ?_
  refine sure_corrupt rfl ?_
  refine sure_pure ⟨⟨by simp, rfl, ?_⟩, by simp [p₁], rfl⟩
  simp [List.range_succ, Option.filter, p₁, p₂, NoteE.drawn, q₁, coinsOf]
theorem model_run (hT : Y.T = 2) (hset : Y.set = 87) (cap : 0 < Y.P.cap) (hB : 2402 ≤ Y.P.B) (hb : Y.row.b ≤ 16)
    {z z' : Bytes} (hz : z.length = 2592) (hz' : z'.length = 2592) (ne : z ≠ z') (k₀ k₁ : Kept) (signs : ∀ p < 2, ∀ msg, ∀ σ ∈ (Common.fixed g
      ((Nilas.signBy Y.P Y.I p msg).via (Nilas.signing Y.P Y.I [(z, k₀), (z', k₁)]))).support, σ.isSome) :
    Sure g a [(z, k₀), (z', k₁)] (honest Y (a, [z, z'])) ⟨[], fun _ => none, 0, []⟩ ⟨[(z, k₀), (z', k₁)], [], fun _ => none, 0, []⟩
      fun r m => (∀ x ∈ r.1, ∃ v, x = some (.Ok v)) ∧ m.log.length = 2 ∧ ∃ kept coins share nonces,
        r.2 = some (kept, [coins], [(share, nonces)]) ∧ (nonces 0).isSome ∧ nonces 1 = none :=
  fun v hv => (model_run_on hT hset cap hB hb hz hz' ne k₀ k₁ signs v hv).1
end Refine.Nilas.Code
