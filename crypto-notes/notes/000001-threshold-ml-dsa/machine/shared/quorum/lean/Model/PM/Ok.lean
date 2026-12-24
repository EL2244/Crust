import Model.PM.Stmt
/-! The two ends ask H only, and little. -/
namespace E2E.PM
open MM Fields Classical Skel Skel.Prog PF2

theorem allV_asks (E : Env) (k : Key) (M : Bytes) : ∀ l, Asks (fun x => x.length ≠ 52) (allV E k M l)
  | [] => trivial
  | σ :: l => Bk.asks_bind (Bk.verify_asks E k M σ) fun _ => Bk.asks_bind (allV_asks E k M l) fun _ => trivial
theorem allV_bud (E : Env) (k : Key) (M : Bytes) : ∀ l, Budget (fun _ => 1) (allV E k M l) (3 * l.length)
  | [] => trivial
  | σ :: l => ((End.one_ok.bud E k M σ).bind fun _ => bud_map (allV_bud E k M l) _).mono (by
      show 3 + 3 * l.length ≤ 3 * (l.length + 1); omega)
theorem many_ok (l : Nat) : (many l).Ok := by
  refine ⟨fun E k M σ => ?_, fun E k M σ => ?_⟩ <;> simp only [many] <;> split
  · exact allV_asks ..
  · trivial
  · next h => exact (allV_bud ..).mono (Nat.mul_le_mul_left 3 h.2.2.2)
  · trivial
theorem single_ok : single.Ok := by
  refine ⟨fun E k M σ => ?_, fun E k M σ => ?_⟩ <;> simp only [single] <;> split
  · exact allV_asks ..
  · trivial
  · next h => exact (allV_bud ..).mono (Nat.mul_le_mul_left 3 h.1.2.2.2)
  · trivial
theorem stOk : StOk := ⟨many_ok, single_ok⟩

end E2E.PM
