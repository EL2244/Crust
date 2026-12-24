import NistP.Small.Init.Sound
import NistP.Kernel.All
import NistP.Small.Prep.Joined
/-! # Curve::new and fastp_init over the functions that the calls of the assembly perform -/
namespace NistP.Small.Init
variable [Routines]
open Isa Isa.Core Isa.X86 NistP.Small.Prep
set_option maxRecDepth 100000

/-- As Prep.Joined, for the programs of the two writers in a row. -/
def Joined (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (wide : Bool) (all now : List ℕ) : Prop :=
  (∀ v ∈ all, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → List W → List W, (∀ v ∈ now, ∀ k (hk : k < ((both D).pieces 0).length), let c := call (run (D.paced v) ((both D).pieces 0)[k].1)
      (c.prog, c.memIn, c.memOut, c.nArg) = (((both D).pieces 0)[k].1, st, st, st.length + 1 + memoryWords) ∧ Performs env p A c 0 (g k)) ∧
    ∀ (J : ℕ → List W → List W) control P head known, Makes C X D P head known →
      MakesWith (Prep.outside ((both D).pieces 0).length (fun k => merged st (g k) (J k)) control) C X D P head known

def fit (D : Dump) : Bool := ((both D).pieces 0).map (·.1) == (D.pieces 0).map (·.1) ++ (D.pieces 1).map (·.1) && 0 < (D.pieces 0).length
theorem fit_set (D : Dump) (k) : fit { D with constants := k } = fit D := rfl

theorem Builds.congr {C X D i h h'} (b : Builds C X D i h) (pos : 0 < (D.pieces i).length) (e : ∀ k < (D.pieces i).length, h' k = h k) : Builds C X D i h' := fun x y z h1 h2 h3 h4 h5 => by
  obtain ⟨p, q⟩ := b x y z h1 h2 h3 h4 h5
  refine ⟨e 0 pos ▸ p, fun l P hP hF => ?_⟩
  obtain ⟨r, w, s⟩ := q (fun k hk c hc => e k (by omega) ▸ l k hk c hc) P hP hF
  refine ⟨r, w, fun j a ha => ?_⟩
  obtain ⟨u, hu, v⟩ := List.mem_flatMap.1 (List.mem_of_getElem? ha)
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 v
  rw [e _ (by simpa using (List.mem_zipIdx' hu).1)]; exact s j _ ha

theorem Joined.of {env p A call run st C X D wide all now} (j : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (c : fit D) : Joined env p A call run st C X D wide all now := by
  simp only [fit, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨c, pos⟩ := c
  obtain ⟨w, g0, a0, b0, -⟩ := j 0 (by decide)
  obtain ⟨-, g1, a1, b1, -⟩ := j 1 (by decide)
  have len := congrArg List.length c
  simp only [List.length_map, List.length_append] at len
  refine ⟨w, fun k => if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length), fun v hv k hk => ?_, fun J control P head known m =>
    m _ _ control (Prep.outside_serves (Prep.named_all _) fun _ _ => by simp [merged, Nat.add_comm 1]) (Builds.congr (b0 J) pos fun k hk => by simp only [hk, if_true]) (by
      simp only [Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]; exact b1 _)⟩
  have e : ((both D).pieces 0)[k].1 = ((D.pieces 0).map (·.1) ++ (D.pieces 1).map (·.1))[k]'(by simp; omega) := by simp only [← c, List.getElem_map]
  rw [e]
  by_cases q : k < (D.pieces 0).length
  · rw [List.getElem_append_left (by simpa using q), List.getElem_map]; simpa only [q, if_true] using a0 v hv k q
  · rw [List.getElem_append_right (by simpa using q), List.getElem_map]; simpa only [List.length_map, q, if_false] using a1 v hv (k - (D.pieces 0).length) (by omega)

end NistP.Small.Init
