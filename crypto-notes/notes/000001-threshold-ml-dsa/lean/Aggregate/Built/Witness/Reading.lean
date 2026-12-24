import Aggregate.Built.Statement.OnRequest
/-! A control for the counts on demand: they can be met, and the limit on named addresses fits each admitted list. -/
noncomputable section
namespace Aggregate.Built
open Aggregate.Iop Aggregate.Iop.KeyLists Aggregate.Form

/-- Each admitted submission names at most 16,129 addresses, and the salt of its list of keys admits it. An adversary that asks for the hashed salt of a list, reads
one stream and submits the list under that salt meets the counts. -/
theorem reading (F b) : (∀ T lists o, (form F b onRequest).admitted T lists o → (named o).length ≤ 16129) ∧
    (∀ T o, Taken T o.list → ∀ l ∈ listed F b o, (form F b onRequest).admitted T [(l.1, o.salt)] o) ∧
    ∀ U (o : Sub) π, o.list.length ≤ 16128 →
      let B : Lazy.Reader (form F b onRequest) U := fun _ _ => .ask (.inl (.inl (.register (.inr (sName (keys o.list))))))
        fun σ => .ask (.inl (.inr (addr []))) fun _ => .ret ({ o with salt := σ }, π)
      Hashes B.whole 0 ∧ B.Reads named 1 16129 ∧ B.Registers 1 := by
  have len (o : Sub) (h : o.list.length ≤ 16128) : (named o).length ≤ 16129 := by
    rw [named, keys, List.length_cons, List.length_map, List.length_map]; exact Nat.succ_le_succ h
  exact ⟨fun T lists o h => len o (not_lt.1 fun a => h.2.1 (.inr a)),
    fun _ _ h _ e => by cases e; exact ⟨.inr List.mem_cons_self, h⟩, fun U o π h =>
    ⟨fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun σ _ => len { o with salt := σ } h⟩, fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
end Aggregate.Built
