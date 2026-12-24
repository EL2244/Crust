import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StartsStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Main
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Main
/-! # Starts on chosen keys: proofs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Starting
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Shared.Games Moulin.Proof
open MoulinMajority.Byte
set_option exponentiation.threshold 2100
theorem opens_make (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) ρ (y new : Bytes) i l p period seed (hG : G.Ok)
    (hi : i ∈ G.members ρ) (ok : (Task.keygen ρ : Task G).Ok) (tk : Takes pk K i (.keygen ρ) (y, y))
    (br : Brief (written (G := G) (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) [] [] (.keygen ρ)))
    (br' : Brief [encode (written (G := G) (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) [] [] (.keygen ρ))]) :
    let parts := written (G := G) (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) [] [] (.keygen ρ)
    eval o (order pk K i l (.open p (encode parts) period seed none y new)) = .start p (.keygen ρ) (period + 2 ^ 64 * 1, seed) parts (y, y) := by
  intro parts
  have sh : shape parts ρ ρ = some (Task.keygen (G := G) ρ, []) :=
    reads G (.keygen ρ) (fun _ => List.ofFn (o (.inr (.inl (hashIn "cohort" [y]))) : Dig)) (List.replicate 64 0) [] hG ok List.length_replicate
  have back : decodeParts (encode parts) = some parts := decode_encode _ (encode_short br.1.le br.2)
  have e : G.committee i = ρ := (mem_filter.1 hi).2
  have go (s) : eval o (startOn pk K i p parts s (Option.map (·.1) (l.lookup [])) false ρ ρ (y, y)) = .start p (.keygen ρ) s parts (y, y) := by
    unfold startOn
    rw [eval_bind, eval_bind]
    dsimp only
    rw [if_pos ⟨rfl, nofun, br, br'⟩, sh]
    exact if_pos ⟨trivial, tk⟩
  simp only [order, back, Option.getD_some, Option.none_or]
  subst e
  exact go _
theorem met_make (i : Party trine) : Takes (RealKem.publicKeys oddKem fun j : Party trine => seedAt j.val) oddKem i (.keygen 0) (bytesAt 0, bytesAt 0) := by
  refine ⟨lists_at (by show 0 < 3; omega), lists_at (by show 0 < 3; omega), fun a u b v e => Fin.ext ?_, fun _ _ => trivial⟩
  have u' : a ∈ trine.members 0 := by simpa [Task.committee, target] using u
  have v' : b ∈ trine.members 0 := by simpa [Task.committee, target] using v
  simp only [ite_self] at e
  rw [key_member u', key_member v'] at e
  have := trine_mem.1 u'; have := trine_mem.1 v'
  have := seed_inj (by unfold leads; split_ifs <;> omega) (by unfold leads; split_ifs <;> omega) e
  unfold leads at this; split_ifs at this <;> omega
theorem old_listed (G : Setup) (K : MoulinMajority.Kem) S key ρ (old new : Bytes) (j : Party G) (c : Ct) (h : j ∉ G.members ρ) (b : j ∈ G.corrupt) :
    (wire K G).sealed (listing (.reshare S key ρ) (old, new) j) j c = RealKem.encaps K (keyAt old j) (head c) := by
  rw [listing, if_neg (show j ∉ (Task.reshare S key ρ).receivers from h)]; exact if_pos b
theorem collide_floor (n d m c : ℕ) : (1 : ℝ) / 2 ^ 103 ≤ ((Gains.quantum n d (2 ^ 128)).under (· + 3) m).collide 1 c (1 / 2 ^ 496) := by
  show _ ≤ (2 * √(2 * (max (2 * ((1 + 3 : ℕ) : ℝ) - 1) 0 * d + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) * (max (2 * ((1 + 3 : ℕ) : ℝ) - 1) 0 * n + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ))) + ((c + 1 * m : ℕ) : ℝ)) ^ 2 *
    (((max (2 * ((1 + 3 : ℕ) : ℝ) - 1) 0 * n + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) + ((c + 1 * m : ℕ) : ℝ)) * (1 / 2 ^ 496))
  have e : max (2 * ((1 + 3 : ℕ) : ℝ) - 1) 0 = 7 := by norm_num
  rw [e]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hc : (0 : ℝ) ≤ ((c + 1 * m : ℕ) : ℝ) := Nat.cast_nonneg _
  set X := 2 * (7 * (d : ℝ) + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) * (7 * n + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) with hX
  have x : (2 : ℝ) ^ 261 ≤ X := by
    rw [hX]; push_cast
    calc (2 : ℝ) ^ 261 = 2 * (4 * 2 ^ 128) * (4 * 2 ^ 128) := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have s : 4 * X ≤ (2 * √X + ((c + 1 * m : ℕ) : ℝ)) ^ 2 := by
    have := Real.sq_sqrt (le_trans (by positivity) x); have := Real.sqrt_nonneg X; nlinarith
  have t : (2 : ℝ) ^ 130 * (1 / 2 ^ 496) ≤ ((7 * n + ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ)) + ((c + 1 * m : ℕ) : ℝ)) * (1 / 2 ^ 496) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (2 : ℝ) ^ 130 = ((1 + 3 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) := by push_cast; norm_num
    linarith
  calc (1 : ℝ) / 2 ^ 103 = (4 * 2 ^ 261) * (2 ^ 130 * (1 / 2 ^ 496)) := by norm_num
    _ ≤ _ := mul_le_mul (le_trans (by linarith) s) t (by positivity) (by positivity)
theorem copy_idle (G : Setup) (K : MoulinMajority.Kem) (pk : Party G → Bytes) (o : (z : Octet G) → Octet.Ans G z) (hG : G.Ok) (inj : Set.InjOn pk {j | j ∉ G.corrupt})
    (c : Party G) ρ (y new : Bytes) (h : Lists pk y ρ) (ne : G.committee c ≠ ρ) l p task period seed (k : ((((decodeParts task).getD []).getD 1 []).headD 0).val = 1) :
    eval o (order pk K c l (.open p task period seed none y new)) = .copy p p := by
  simp only [order, k, if_true, true_or, ne_eq, OfNat.one_ne_ofNat, not_false_eq_true, if_false]
  unfold startOn
  rw [eval_bind, eval_bind]
  dsimp only
  split_ifs
  swap; · rfl
  generalize e : shape (G := G) ((decodeParts task).getD []) (G.committee c) (G.committee c) = x
  generalize (decodeParts task).getD [] = parts at *
  unfold shape at e
  split at e
  · rename_i version kind K' _ listed name more _
    have k' : kind.val = 1 := k
    dsimp only at e
    split_ifs at e
    all_goals first | (subst e; rfl) | skip
    all_goals
      split at e
      all_goals first | omega | (split_ifs at e <;> subst e <;> first | rfl | exact if_neg fun u => ne (one_committee G pk y _ _ hG inj u.2.1 h)) | (subst e; rfl)
  · subst e; rfl
theorem old_side (G : Setup) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i j : Party G) (old new : Bytes)
    (hi : i ∈ G.members ρ) (hj : j ∈ S) (hj' : j ∉ G.members ρ) :
    j ∈ mates i (.reshare S key ρ : Task G) ∧ listing (.reshare S key ρ : Task G) (old, new) j = old := by
  have ne : j ≠ i := fun e => hj' (e ▸ hi)
  refine ⟨?_, if_neg hj'⟩
  show j ∈ (if i ∈ G.members ρ then (everyone (.reshare S key ρ : Task G)).erase i else G.members ρ)
  rw [if_pos hi]
  exact mem_erase.2 ⟨ne, mem_union_left _ hj⟩
theorem new_refuses (G : Setup) (K : MoulinMajority.Kem) (pk) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i j : Party G) (old new : Bytes)
    (hi : i ∈ G.members ρ) (hj : j ∈ S) (hj' : j ∉ G.members ρ) (bad : ¬ K.key (keyAt old j)) :
    ¬ Takes pk K i (.reshare S key ρ) (old, new) := fun h => by
  have b := old_side G S key ρ i j old new hi hj hj'
  have := h.2.2.2 j b.1
  rw [b.2] at this
  exact bad this
theorem copy_bars (G : Setup) (K : MoulinMajority.Kem) (pk) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i a c : Party G) (old new : Bytes)
    (ne : key.committee ≠ ρ) (ha : a ∈ G.members key.committee) (hc : c ∈ G.members ρ \ G.corrupt) (copy : keyAt old a = pk c) :
    ¬ Takes pk K i (.reshare S key ρ) (old, new) := fun h => by
  have hc' := (mem_sdiff.1 hc).1
  have ca : G.committee a = key.committee := (mem_filter.1 ha).2
  have cc : G.committee c = ρ := (mem_filter.1 hc').2
  have e : a = c := h.2.2.1 (by exact mem_coe.2 (mem_union_left _ ha)) (by exact mem_coe.2 (mem_union_right _ hc')) (by
    show keyAt (if G.committee a = key.committee then old else new) a = keyAt (if G.committee c = key.committee then old else new) c
    rw [if_pos ca, if_neg (by rw [cc]; exact ne.symm), copy]; exact (h.2.1.2.2.2.2 c hc).symm)
  exact ne (by rw [← ca, e, cc])
theorem met_making : MetMake := by
  refine ⟨trine, oddKem, fun j => seedAt j.val, bytesAt 0, trine_ok, (trine_card 0 (by omega)).1, (trine_card 0 (by omega)).2, fun _ => trivial, fun j m u e => ?_, met_make⟩
  obtain ⟨m, b⟩ := mem_inter.1 m
  have c := trine_mem.1 m
  have odd : (keyAt (bytesAt 0) j).getD 1567 0 = 1 := by
    rw [key_member m, listedAt, if_pos ⟨trine_bad.1 b, by omega⟩, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
  exact absurd (e ▸ odd) (by rw [even]; decide)
theorem tests_keys : TestsKeys := fun G K pk i j ρ old new => ⟨fun m bad h => bad (by
    have := h.2.2.2 j m
    rwa [listing, if_neg (show j ∉ (Task.keygen ρ : Task G).receivers from notMem_empty j)] at this),
  fun S key n => ⟨fun a b c => new_refuses G K pk S key ρ i j old new a b n c, fun b c => old_listed G K S key ρ old new j c n b⟩⟩
theorem start_needs (G : Setup) (K : MoulinMajority.Kem) (pk) (o : (z : Octet G) → Octet.Ans G z) (i p parts s key joins ρ ρ' about q t s' parts' about')
    (h : eval o (startOn pk K i p parts s key joins ρ ρ' about) = .start q t s' parts' about') : Takes pk K i t about' := by
  unfold startOn at h
  rw [eval_bind, eval_bind] at h
  dsimp only at h
  split_ifs at h
  swap; · cases h
  split at h
  · rw [eval_pure] at h; split_ifs at h with c; cases h; exact c.2
  · rw [eval_map] at h; split_ifs at h with c; cases h; exact c.2
  · rw [eval_map] at h; split_ifs at h with c; cases h; exact c.2
  · cases h
theorem new_new (G : Setup) (K : MoulinMajority.Kem) (pk) (S key ρ) (i j : Party G) (old new : Bytes) (hi : i ∈ G.members ρ) (hj : j ∈ (G.members ρ).erase i) (bad : ¬ K.key (keyAt new j)) :
    ¬ Takes pk K i (.reshare S key ρ) (old, new) := fun h => bad (by
  have m : j ∈ mates i (.reshare S key ρ : Task G) := by
    show j ∈ (if i ∈ G.members ρ then (everyone (.reshare S key ρ : Task G)).erase i else G.members ρ)
    rw [if_pos hi]; exact mem_erase.2 ⟨ne_of_mem_erase hj, mem_union_right _ (mem_of_mem_erase hj)⟩
  have := h.2.2.2 j m
  rwa [listing, if_pos (show j ∈ (Task.reshare S key ρ : Task G).receivers from mem_of_mem_erase hj)] at this)
theorem start_takes : StartTakes := fun G K pk => ⟨start_needs G K pk, new_new G K pk⟩
theorem copies : Copies := fun G K pk => ⟨fun o c ρ y new l p task period seed hG inj h ne k => copy_idle G K pk o hG inj c ρ y new h ne l p task period seed k,
  fun S key ρ i a c old new => copy_bars G K pk S key ρ i a c old new⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Starting
