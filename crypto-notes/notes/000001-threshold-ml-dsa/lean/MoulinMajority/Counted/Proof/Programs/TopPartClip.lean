import MoulinMajority.Counted.Proof.Programs.LawFlat
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Part
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library}

def clipRound : Code := .pair (.num 1) (.pair (.comp .snd .fst) (.pair
  (.ite (ap .shr (.comp .fst .fst) (.num 32769)) (.num 1) (.comp .fst .snd)) (.pair (.num 1) (.comp .snd .snd))))
def clipCode : Code := .comp (.ite (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp .snd .snd)) .fst)
  (.pair .id (.comp (.loop clipRound) (.pair .id (.pair .id (.pair (.num 0) (.num 0))))))
theorem rounds_code : ∀ l : List Bytes, (code l).rounds = l.length
  | [] => rfl | _ :: l => congrArg (· + 1) (rounds_code l)
theorem short_iff (z : Bytes) : _root_.Cost.pack z / 2 ^ 32769 = 0 ↔ z.length ≤ 4096 := by
  rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), ← Nat.size_le, size_pack]; omega
theorem clip_rounds : ∀ (l : List Bytes) (bad : Val) (j : ℕ), l.length < 2 ^ 256 → ∃ m,
    _root_.Cost.again (run E clipRound) l.length (pair (code l) (pair bad (code (List.replicate j ([] : Bytes))))) =
      pure (pair (num 0) (pair (if ∀ z ∈ l, z.length ≤ 4096 then bad else num 1) (code (List.replicate (l.length + j) ([] : Bytes)))), m) ∧
    m ≤ (code l).size + 400 * l.length + 1
  | [], bad, j, _ => ⟨1, by simp [_root_.Cost.again, code], by omega⟩
  | z :: l, bad, j, h => by
    rw [List.length_cons] at h
    obtain ⟨m, h1, h2⟩ := clip_rounds l (if z.length ≤ 4096 then bad else num 1) (j + 1) (by omega)
    have a : (l.length + 1).size ≤ 256 := Nat.size_le.2 h
    have b : Nat.size 32769 = 16 := by decide +kernel
    have e : ∃ i ≤ (_root_.Cost.pack z).size + 80, run E clipRound (pair (code (z :: l)) (pair bad (code (List.replicate j ([] : Bytes))))) =
        pure (pair (num 1) (pair (code l) (pair (if z.length ≤ 4096 then bad else num 1)
          (code (List.replicate (j + 1) ([] : Bytes))))), i) := by
      simp only [clipRound, run]
      change ∃ i ≤ _, Prog.bind (Prog.bind (Prog.bind (Prog.bind (if num (_root_.Cost.pack z / 2 ^ 32769) = num 0 then _ else _) _) _) _) _ = _
      by_cases u : z.length ≤ 4096
      · rw [if_pos (congrArg num ((short_iff z).2 u)), if_pos u]
        exact ⟨_, by simp only [Op.run, Val.nat, Val.fst, Val.snd, code, List.foldr, b, Nat.size_one, _root_.Cost.pack]; omega, rfl⟩
      · rw [if_neg fun g => u ((short_iff z).1 (Val.num.inj g)), if_neg u]
        exact ⟨_, by simp only [Op.run, Val.nat, Val.fst, Val.snd, code, List.foldr, b, Nat.size_one, _root_.Cost.pack]; omega, rfl⟩
    obtain ⟨i, hi, e⟩ := e
    refine ⟨i + m + (l.length + 1).size, ?_, ?_⟩
    · rw [List.length_cons, _root_.Cost.again, e]
      change (if num 1 = num 0 then _ else _root_.Cost.again _ l.length (pair (code l) _)).bind _ = _
      rw [if_neg (by simp), h1, show l.length + (j + 1) = l.length + 1 + j by omega]
      refine congrArg (fun t => (Prog.ret (pair (num 0) (pair t _), _) : _root_.Cost.Run _)) ?_
      simp only [List.forall_mem_cons]
      by_cases u : z.length ≤ 4096 <;> simp [u]
    · change _ ≤ (_root_.Cost.pack z).size + 1 + (code l).size + 1 + 400 * (l.length + 1) + 1
      omega
theorem clip_ev (k : Kit G) (y : ManyKeys.Hosts k → Bytes) (hy : (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n) (hn : G.n < 2 ^ 256) :
    Ev E (code y) (clip k y) (fun y w => w = code y ∧ ∀ h, (y h).length ≤ 4096) clipCode (2 ^ 26 * (G.n + 1)) := by
  let l : List Bytes := List.ofFn fun h => if e : k.host h = h then y ⟨h, e⟩ else []
  have len : l.length = G.n := List.length_ofFn
  have same : code y = code l := rfl
  obtain ⟨m, h1, h2⟩ := clip_rounds (E := E) l (num 0) 0 (by omega)
  have iff : (∀ z ∈ l, z.length ≤ 4096) ↔ ∀ h, (y h).length ≤ 4096 := by
    simp only [l, List.forall_mem_ofFn_iff]
    refine ⟨fun u h => by simpa [h.2] using u h.1, fun u h => ?_⟩
    split_ifs; exacts [u _, Nat.zero_le _]
  have go : run E (.comp (.loop clipRound) (.pair .id (.pair .id (.pair (.num 0) (.num 0))))) (code l) =
      pure (pair (num 0) (pair (if ∀ z ∈ l, z.length ≤ 4096 then num 0 else num 1)
        (code (List.replicate (l.length + 0) ([] : Bytes)))), 7 + m + 1) := by
    simp only [run]
    change Prog.bind (_root_.Cost.again _ (code l).rounds (pair (code l) (pair (num 0) (code (List.replicate 0 ([] : Bytes)))))) _ = _
    rw [rounds_code, h1]; rfl
  rw [same] at hy ⊢
  unfold clip
  by_cases u : ∀ h, (y h).length ≤ 4096
  · rw [if_pos (iff.2 u)] at go
    refine ⟨code l, 1 + (7 + m + 1) + 1 + (5 + 1 + 1) + 1, ?_, by rw [if_pos u]; exact ⟨rfl, u⟩, by omega⟩
    rw [clipCode, run, run, go]; simp only [run]
    change Prog.bind (Prog.bind (if num 0 = num 0 then _ else _) _) _ = _
    rw [if_pos rfl]; rfl
  · rw [if_neg fun g => u (iff.1 g)] at go
    refine ⟨code (List.replicate (l.length + 0) ([] : Bytes)), 1 + (7 + m + 1) + 1 + (5 + 5 + 1) + 1, ?_, ?_, by omega⟩
    · rw [clipCode, run, run, go]; simp only [run]
      change Prog.bind (Prog.bind (if num 1 = num 0 then _ else _) _) _ = _
      rw [if_neg (by simp)]; rfl
    · rw [if_neg u]
      refine ⟨?_, fun _ => Nat.zero_le _⟩
      change _ = code (List.ofFn fun h : Party G => if e : k.host h = h then ([] : Bytes) else [])
      simp [len]
theorem size_clip : clipCode.size ≤ 2 ^ 12 := by decide +kernel
end MoulinMajority.Counted.Programs.Part
