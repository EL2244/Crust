import NistP.GoSmall.Seam.Numbers
/-! # Limbs of keys, isZero, modulus.mul -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_veil {a f} : Crosses h lanes (target arm b) ⟨"limbs.setWords", [.dat a], f, 1⟩ ⟨.veil, [.words (.dat a)], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "limbs.setWords") none (p := ⟨[0], false, none, ""⟩) (fun _ => [resultAt f, numberOf (.dat a)]) none ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data,
      via_result (xs := [.dat a]) (lies := false) (fun _ _ => .rfl) (fun _ => rfl) (.inl rfl) fun X _ => .on (texts_act (arm := arm) h .veil _ (.head _)) X⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases arm <;> kernel_rfl

theorem cross_unveil {a f} : Crosses h lanes (target arm b) ⟨"words.setLimbs", [.dat a], f, 1⟩ ⟨.unveil, [.words (.dat a)], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "setLimbs") none (p := ⟨[0], false, none, "self"⟩) (fun _ => [resultAt f, numberOf (.dat a)]) none ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data,
      via_result (xs := [.dat a]) (lies := false) (fun _ _ => .rfl) (fun _ => rfl) (.inl rfl) fun X _ => .on (texts_act (arm := arm) h .unveil _ (.head _)) X⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases arm <;> kernel_rfl

theorem cross_isZero {a f} : Crosses h lanes (target arm b) ⟨"words.isZero", [.dat a], f, 1⟩ ⟨.isZero, [.words (.dat a)], [], 1, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "words.isZero") none (p := ⟨[], false, none, "dat"⟩) (fun _ => [numberOf (.dat a)]) (some f) ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data,
      via_value (fun _ _ => .rfl) (fun _ => rfl) (texts_act (arm := arm) h .isZero _ (.head _))⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases arm <;> kernel_rfl

theorem cross_product {m a y f} (hy : y matches .dat _ | .const _) :
    Crosses h lanes (target arm b) ⟨"modulus.mul", [.const m, .dat a, y], f, 1⟩ ⟨.product, [.words (.dat a), .words y], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "modulus.mul") (some ("n" ++ F.name ++ "m")) (p := ⟨[], false, none, "dat"⟩) (fun _ => [resultAt f, numberOf (.dat a), numberOf y]) none ?_
    (by laid_data) fun R Q sh known ac ι ν s e bf _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · obtain rfl : m = C.n := by
      obtain ⟨-, -, -, o, -⟩ := act_data h (.tail _ (.tail _ (show "modulus.mul" ∈ dataNames by simp))) e
      rw [meant_data _ (by simp)] at o
      have p : asks C Q sh "modulus.mul" [[m], ι a, y.ideal ι] := bf.outs "modulus.mul" 0 [.const m, .dat a, y] (o ▸ by simp)
      generalize ι a = u, y.ideal ι = v at p
      by_cases c : ∃ n k, u = [n] ∧ v = [k]
      · obtain ⟨n, k, rfl, rfl⟩ := c; exact p.1
      · rw [asks] at p <;> simp_all
    rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> cases y <;> first | cases hy; done | (cases arm <;> kernel_rfl)
  · rw [show key "modulus.mul" (some ("n" ++ F.name ++ "m")) [] = "modulus.mul@n" ++ F.name ++ "m" by rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl]
    exact via_result (xs := [.dat a, y]) (lies := false) (fun _ _ => .rfl) (fun _ => rfl) (.inr rfl) fun X _ => .on (texts_act (arm := arm) h .product _ (.head _)) X

end NistP.GoSmall.Seam
