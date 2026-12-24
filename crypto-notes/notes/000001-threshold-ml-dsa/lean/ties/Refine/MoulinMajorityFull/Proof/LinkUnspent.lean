import Refine.MoulinMajorityFull.Proof.LocalNamed
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem filter_map_range_lt {α : Type} (f : ℕ → α × ℕ) (hf : ∀ i, (f i).2 = i) (p : α × ℕ → Bool) (k d : ℕ) :
    (((List.range (k + d)).map f).filter p).filter (fun x => decide (x.2 < k)) = ((List.range k).map f).filter p := by
  rw [List.range_add, List.map_append, List.filter_append, List.filter_append]
  have h1 : (((List.range k).map f).filter p).filter (fun x => decide (x.2 < k)) = ((List.range k).map f).filter p := by
    apply List.filter_eq_self.2
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    simp [hf, List.mem_range.1 hi]
  have h2 : ((((List.range d).map (k + ·)).map f).filter p).filter (fun x => decide (x.2 < k)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    simp [hf]
  rw [h1, h2, List.append_nil]

omit X in
theorem kept_filter_lt (s : MoulinMajority.Stream) (m k : ℕ) (hk : k ≤ 2 ^ 22 + 1024) :
    (s.kept m 0).filter (fun x => x.2 < k) = s.keptIn' m 0 k := by
  rw [Stream.kept_eq_in']
  unfold Stream.keptIn'
  dsimp only
  obtain ⟨d, hd⟩ : ∃ d, k + d = 2 ^ 22 + 1024 := ⟨2 ^ 22 + 1024 - k, by omega⟩
  rw [← hd]
  exact filter_map_range_lt _ (fun _ => rfl) _ k d

omit X in
theorem unspent_of_not_spends (s : MoulinMajority.Stream) (m : ℕ) (h : ¬ Spends s m) (c : ℕ) (hc : c < 2 ^ 21) : s.Unspent' m 0 c := by
  by_contra hu
  exact h ⟨c, hc, by rw [kept_filter_lt s m (2 * c + 1024) (by omega)]; unfold Stream.Unspent' at hu; omega⟩

omit X in
theorem spot_label_ne {x : StreamId} {y : String × List Bytes} (h : x.input = some y) : label y.1 ≠ label "tie" := by
  obtain ⟨u, b, i, j⟩ := x
  unfold StreamId.input at h
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases b <;> simp at h <;> (try subst h) <;>
    dsimp only <;> decide

def arcPoint (H : Here G) (o i j : Party G) (u : Use) (h : Bool) : Option Point :=
  if u = .online then some (.inr (.prf (H.keys o) (label "pad") (encode ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)]))))
  else if o ∈ H.l.task.partners H.l.party then (H.l.streamId i j u h).input.map fun y => .inr (.g (label y.1) (encode (H.runs o :: y.2)))
  else none

theorem arcStream_unspent (H : Here G) (o i j : Party G) (u : Use) (h : Bool) (s : MoulinMajority.Stream) (z : Point)
    (hs : arcStream H o i j u h = some s) (hz : arcPoint H o i j u h = some z) (hb : ¬ Bad X.toTables z)
    (c : ℕ) (hc : c < 2 ^ 21) : s.Unspent' (modulus h) 0 c := by
  have hm (w : MoulinMajority.Stream) (hp : ¬ (Spends w Moulin.P ∨ Spends w q)) : ¬ Spends w (modulus h) := by
    intro hs; apply hp; unfold modulus at hs
    cases h
    · exact Or.inl hs
    · exact Or.inr hs
  by_cases hu : u = .online
  · simp only [arcStream, arcPoint, hu, if_true, Option.some.injEq] at hs hz
    subst hs; subst hz
    simp only [Bad, not_or] at hb
    have e : X.prfOf (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)]) =
        X.fn (.prf (H.keys o) (label "pad") (encode ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)]))) := by
      simp only [Tables.prfOf, Tables.call]
    rw [e]
    exact unspent_of_not_spends _ _ (hm _ fun hh => hh.elim hb.1 hb.2) c hc
  · by_cases ho : o ∈ H.l.task.partners H.l.party
    · rcases hy : (H.l.streamId i j u h).input with _ | y
      · simp [arcStream, hu, ho, hy] at hs
      · simp only [arcStream, arcPoint, hu, ho, hy, if_false, if_true, Option.map_some, Option.some.injEq] at hs hz
        subst hs; subst hz
        simp only [Bad, spot_label_ne hy, ne_eq, not_false_eq_true, true_and, not_or] at hb
        have e : X.gOf y.1 (H.runs o :: y.2) = X.fn (.g (label y.1) (encode (H.runs o :: y.2))) := by
          simp [Tables.gOf, Tables.call, spot_label_ne hy]
        rw [e]
        exact unspent_of_not_spends _ _ (hm _ fun hh => hh.elim hb.1 hb.2.1) c hc
    · simp [arcStream, hu, ho] at hs
end Refine.MoulinMajorityFull
