import Rime.Proof.HashBytes.Plan
import Rime.Proof.Shake.SwingChain
import Rime.Proof.Shake.SwingKeys
open Rime.Encoding Rime.Model
noncomputable section
namespace Rime.Shake.Swing
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
section
variable {G : Setting} {T : Signer G} (τ : Equiv.Perm G.W.identity.VK)
def moveOra : Ora T → Ora T | .h (.description p) => .h (.description (turn τ p)) | z => z
def isParams : Ora T → Bool | .h (.description _) => true | _ => false
theorem moveOra_off {z : Ora T} (h : ¬ isParams z) : moveOra τ z = z := by
  rcases z with x | _ | _ | _ <;> first | rfl | (cases x <;> first | rfl | exact (h rfl).elim)
theorem params_of {z : Ora T} (h : isParams z) : ∃ p, z = .h (.description p) := by
  rcases z with x | _ | _ | _
  · cases x <;> first | exact ⟨_, rfl⟩ | cases h
  all_goals cases h
theorem isParams_move (z : Ora T) : isParams (moveOra τ z) = isParams z := by
  by_cases h : isParams z
  · obtain ⟨p, rfl⟩ := params_of h; rfl
  · rw [moveOra_off τ h]
theorem moveOra_inj : Injective (moveOra (T := T) τ) := fun a b e => by
  have i := isParams_move τ a
  rw [e, isParams_move] at i
  by_cases h : isParams a
  · obtain ⟨p, rfl⟩ := params_of h; obtain ⟨q, rfl⟩ := params_of (i.trans h)
    injection e with e; injection e with e; rw [turn_inj e]
  · rwa [moveOra_off τ h, moveOra_off τ (i ▸ h)] at e
end
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (τ : Equiv.Perm VK)
def movePoint : Ground (W₀ := W₀) (lab := lab) (σ := σ) → Ground (W₀ := W₀) (lab := lab) (σ := σ)
  | .inl (.inl y) => .inl (.inl y) | .inl (.inr y) => .inl (.inr (moveString C τ y))
  | .inr (.inl z) => .inr (.inl (moveOra (G := setting ρ (marked W₀ lab σ)) τ z)) | .inr (.inr c) => .inr (.inr c)
def moving : Ground (W₀ := W₀) (lab := lab) (σ := σ) → Bool
  | .inl (.inr y) => Described C y | .inr (.inl z) => isParams z | _ => false
theorem ans_move (z) : GroundAns C (movePoint C τ z) = GroundAns C z := by
  rcases z with (_ | _) | z | _ <;> try rfl
  by_cases h : isParams z
  · obtain ⟨p, rfl⟩ := params_of h; rfl
  · exact congrArg Ora.Ans (moveOra_off (G := setting ρ (marked W₀ lab σ)) τ h)
def ren (z) : Prog Ground (GroundAns C) (GroundAns C z) := cast (ans_move C τ z) <$> call (movePoint C τ z)
theorem move_off {z} (h : ¬ moving C z) : movePoint C τ z = z := by
  rcases z with (_ | y) | z | _ <;> try rfl
  · exact congrArg (fun y => Sum.inl (Sum.inr y)) (moveString_off fun c => h (decide_eq_true c))
  · exact congrArg (fun y => Sum.inr (Sum.inl y)) (moveOra_off (G := setting ρ (marked W₀ lab σ)) τ h)
theorem ren_off {z} (h : ¬ moving C z) : ren C τ z = call z := by
  have : ∀ y (e : y = z) (t : GroundAns C y = GroundAns C z), (cast t <$> call y : Prog Ground (GroundAns C) _) = call z := by
    rintro _ rfl _; rfl
  exact this _ (move_off C τ h) _
theorem move_inj (f : C.w.Fits) : Injective (movePoint C τ) := fun a b e => by
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp only [movePoint, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · rw [e]
  · rw [moveString_inj f e]
  · rw [moveOra_inj (G := setting ρ (marked W₀ lab σ)) τ e]
  · rw [e]
theorem moving_move (f : C.w.Fits) (z) : moving C (movePoint C τ z) = moving C z := by
  rcases z with (_ | y) | z | _ <;> try rfl
  · exact decide_eq_decide.2 (described_move f)
  · exact isParams_move (G := setting ρ (marked W₀ lab σ)) τ z
theorem law_move (z) : (groundLaw C (movePoint C τ z)).map (cast (ans_move C τ z)) = groundLaw C z := by
  by_cases h : moving C z
  · rcases z with (_ | y) | z | _
    · exact nomatch h
    · exact PMF.map_id _
    · obtain ⟨p, rfl⟩ := params_of h; exact PMF.map_id _
    · exact nomatch h
  · have : ∀ y (e : y = z) (t : GroundAns C y = GroundAns C z), (groundLaw C y).map (cast t) = groundLaw C z := by
      rintro _ rfl _; exact PMF.map_id _
    exact this _ (move_off C τ h) _
theorem hashes_ren (p : Code C.L α) : (hashes C p).via (ren C τ) = hashes C (p.via (swap C τ)) := by
  rw [hashes, hashes, via_via, via_via]; congr 1; funext z; rcases z with _ | _ <;> rfl
theorem asked_ground (p : Code C.L α) : (asked C p).via (ground C) = hashes C p := by
  rw [asked, via_via]; rfl
variable {C} (so : C.Sound) (f : C.w.Fits)
include so f
theorem sort_params (p : Description (setting ρ (marked W₀ lab σ))) (n : ρ.n ≤ 5) :
    C.sort (C.code (.h (.description p))) = .h (.description p) ↔ p.name.length < 256 := by
  constructor
  · intro e
    unfold Whole.Coding.sort at e
    split_ifs at e with a b
    · exact (e ▸ a.choose_spec.1 : C.Own (.h (.description p))).1
    · cases e
  · intro l
    have o : C.Own (.h (.description p)) := ⟨l, by
      have : ((parties (setting ρ (marked W₀ lab σ))).flatMap fun j => C.w.vk (p.keys j)).length = 2592 * ρ.n := by
        simp [List.length_flatMap, f.vkLen, parties, Nat.mul_comm]
      have al := C.w.attempts_le
      show (C.code (.h (.description p))).length < _
      rw [code_params]; simp only [paramsBytes, List.length_append, List.length_cons, this, padded_params, le64_length, le16,
        List.length_nil]
      omega⟩
    have a : ∃ z, C.Own z ∧ C.code z = C.code (.h (.description p)) := ⟨_, o, rfl⟩
    rw [Whole.Coding.sort, dif_pos a]
    exact so.one a.choose_spec.1 o a.choose_spec.2
omit so f in
theorem pull_ren (z : Ora (signer ρ (marked W₀ lab σ))) (a : ¬ isParams z)
    (b : (∀ rho, z ≠ .a rho) → C.sort (C.code z) = z → ¬ Described C (C.code z)) :
    ((pull C z).via (ground C)).via (ren C τ) = (pull C z).via (ground C) := by
  unfold pull
  split_ifs with c
  · rw [asked_ground, hashes_ren]
    congr 1
    by_cases d : ∃ rho, z = .a rho
    · obtain ⟨rho, rfl⟩ := d
      simp only [text, Whole.Coding.text, via_call, reads, Wide.expandA, via_each, via_map]
      rfl
    · have n := b (fun rho e => d ⟨rho, e⟩) (c.resolve_left d)
      have e : C.text z = (fun o => C.reading (Whole.stream o) z) <$> call (Whole.Hash.o (C.code z)) := by
        cases z <;> first | rfl | exact (d ⟨_, rfl⟩).elim
      rw [text, e, via_map, via_map, via_call]
      congr 1
      show Prog.ask (Sum.inr (moveString C τ (C.code z))) _ = Prog.ask (Sum.inr (C.code z)) _
      rw [moveString_off n]; rfl
  · exact (bind_pure _).trans (ren_off C τ (z := .inr (.inl z)) a)
theorem pull_params (n : ρ.n ≤ 5) (p : Description (setting ρ (marked W₀ lab σ))) : ((pull C (.h (.description p))).via (ground C)).via (ren C τ) =
    (pull C (.h (.description (turn (G := setting ρ (marked W₀ lab σ)) τ p)))).via (ground C) := by
  unfold pull
  simp only [sort_params so f _ n, reduceCtorEq, exists_false, false_or]
  by_cases l : p.name.length < 256
  · rw [if_pos l, if_pos (show (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l), asked_ground, asked_ground, hashes_ren]
    congr 1
    show Prog.ask (Sum.inr (moveString C τ (C.code (.h (.description p))))) _ = Prog.ask (Sum.inr (C.code _)) _
    rw [moveString_code f l]; rfl
  · rw [if_neg l, if_neg (show ¬ (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l)]; rfl
omit so f in
theorem pair {w : Wire (setting ρ (marked W₀ lab σ))} (so : (code w).Sound) (wi : Wired w) (n : ρ.n ≤ 5) :
    Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (reading (code w) c).via (ren (code w) τ)) (reading (code w)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ⟨fun x e => ?_, fun x => ?_, fun x => ?_, fun y => ?_⟩, fun p => ?_, fun _ _ => rfl⟩ <;>
    simp only [plain, reading]
  · exact pull_ren τ _ (by cases x <;> first | exact e.elim | exact Bool.false_ne_true) fun _ _ =>
      not_described_h wi.2.2 x (by rintro _ rfl; exact e) (by rintro _ rfl; exact e)
  · exact pull_ren τ _ Bool.false_ne_true fun a => (a _ rfl).elim
  · exact pull_ren τ _ Bool.false_ne_true fun _ _ => not_described_s wi.2.2 x
  · refine pull_ren τ _ Bool.false_ne_true fun _ e d => ?_
    unfold Whole.Coding.sort at e
    split_ifs at e with a b
    · exact (e ▸ a.choose_spec.1 : (code w).Own (.f y))
    · exact b ⟨.inl (described_take d), a⟩
  · exact pull_params τ so wi.1 n p
end Rime.Shake.Swing
