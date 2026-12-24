import Game.Oracles
/-! The string M' of Algorithms 2 to 5: a mode, the length of the context, the context and the message. -/
namespace MlDsa.OnProgram

def format (mode : Nat) (ctx M : Bytes) : Bytes := mode :: ctx.length :: ctx ++ M
/-- M' fixes mode, context and message. It is a string of bytes if the context has at most 255 bytes. -/
theorem format_inj {mode mode' : Nat} {ctx ctx' M M' : Bytes} (h : format mode ctx M = format mode' ctx' M') :
    mode = mode' ∧ ctx = ctx' ∧ M = M' := by
  obtain ⟨a, h⟩ := List.cons.inj h
  obtain ⟨b, h⟩ := List.cons.inj h
  exact ⟨a, List.append_inj h b⟩
theorem format_bytes {mode : Nat} {ctx M : Bytes} (hm : mode < 256) (hl : ctx.length ≤ 255) (hc : ∀ x ∈ ctx, x < 256)
    (hM : ∀ x ∈ M, x < 256) : ∀ x ∈ format mode ctx M, x < 256 := fun x hx => by
  simp only [format, List.cons_append, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx
  · exact hm
  · omega
  · exact hc x hx
  · exact hM x hx
end MlDsa.OnProgram
