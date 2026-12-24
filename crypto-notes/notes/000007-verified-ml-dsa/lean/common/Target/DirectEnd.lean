import Target.DirectStmt
import Target.Direct
import Target.SignerEnd
/-! The solver that reads streams has the meaning of the one that is given the table. -/
namespace MlDsa.Signer
open Skel Skel.Dist Classical Skel.Reads
open Problems (Y Rho Sb Sol unifT succSTM)
namespace Lazy
variable {α : Type} (sb : Sb)
theorem streams_fix (T : Rd XQ Y α) (τ) : (fix sb (T.via streams τ)).Alike (T.via (draw (law fun c => .pure (sb c))) τ) ∧
    ∀ n, (T.via (draw (law fun c => .pure (sb c))) τ).Budget (fun _ => 1) n → (fix sb (T.via streams τ)).Budget (fun _ => 1) n := by
  induction T generalizing τ with
  | ret a => exact ⟨fun _ _ _ => Eqv.refl _, fun _ h => h⟩
  | coin d k ih => exact ⟨.coin d fun b => (ih b τ).1, fun n h b hb => (ih b τ).2 n (h b hb)⟩
  | ask q k ih =>
    rcases q with p | j
    · simp only [Prog.via, streams, draw, fix_bind, fix_map, fix_up, Prog.map, Prog.bind, fix]
      exact ⟨fun _ st s => bind_congr (Eqv.refl _) fun r => (ih _ τ).1 _ st _, fun n h => ⟨h.1, fun a => (ih _ τ).2 _ (h.2 a)⟩⟩
    · simp only [Prog.via, streams, draw]
      cases look τ j with
      | some x => exact ih _ τ
      | none =>
        cases j with
        | inl ρ => exact ⟨.coin _ fun x => (ih _ _).1, fun n h x hx => (ih _ _).2 n (h x hx)⟩
        | inr c =>
          simp only [fix_bind, fix_map, fix_read, Prog.map, Prog.bind, fix, law]
          refine ⟨fun _ st s g => ?_, fun n h => (ih _ _).2 n (h _ ⟨1, by simp [Dist.map, Dist.bind, Dist.pure], by decide⟩)⟩
          simp only [Prog.run, E_bind, E_map, E_pure]
          exact (ih _ _).1 _ st s g
theorem unmap {Q A β : Type} {c : Q → Nat} {T : Prog Q A α} {f : α → β} {n : Nat} (h : (T.map f).Budget c n) : T.Budget c n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem streams_reads (τ q) : (streams τ q).Budget isRead (isRead q) := by
  rcases q with p | j
  · exact Orc.budget_map (up_free _ fun _ => rfl) _
  · simp only [streams]
    split
    · trivial
    · exact fun _ _ => trivial
    · exact Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
theorem hashes_reads (τ q) : (hashes τ q).Budget isRead (isRead q) := by
  rcases q with p | j
  · exact Orc.budget_map (up_free _ fun _ => rfl) _
  · exact Orc.budget_map (read_budget _ (Nat.le_refl 1)) _
variable {X : Type} (K : Kind X) (A : Prog (Cmd × X) Ans Forgery) (g : Nat)
theorem fix_reader (M t) : fix sb (reader K A g M t) = .coin (unifT Rho) fun ρ =>
    (((fix sb ((solves K M ⟨ρ, t⟩ A g).via streams [])).map (·.1)).via (Quant.spare inH) []).map (·.1) :=
  congrArg (Prog.coin _) (funext fun ρ => by
    rw [fix_map, fix_pass sb (g := Quant.spare inH) (fun _ _ => by rw [hashes, fix_map, fix_up]) fun _ _ => rfl, fix_map])
theorem reader_succ : succSTM (red K A g).solve = succSTM fun sb M t => fix sb (reader K A g M t) := by
  have y : ∀ sb M t, (fix sb (reader K A g M t)).Alike ((red K A g).solve sb M t) := fun sb M t => by
    rw [fix_reader]
    exact .coin _ fun ρ => ((((streams_fix sb _ []).1.map _).via _ _).map _)
  unfold succSTM Dist.Pr
  refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun t => Prog.Alike.out (fun _ st s G => ?_) _ _
  rw [Prog.E_run_bind, Prog.E_run_bind]
  exact (y sb M t _ st s _).symm
end Lazy

attribute [local irreducible] succSTM Problems.advMLWE succMSIS Target.succ Target.lossD
theorem Std.direct_of {X : Type} {K : Lazy.Kind X} {R run off} (h : Lazy.Drawn K R) (s : Signer.Secure run off R) :
    Std.Direct run off (Lazy.red K) (Lazy.reader K) := fun strong A q k n z a b c => by
  have f := fun g M ρ t => ((h A g M).2 q k n a b c ⟨ρ, t⟩).2.1
  have hq : ∀ g sb M t, (fix sb (Lazy.reader K A g M t)).Budget (fun _ => 1) (all q k n) := fun g sb M t => by
    rw [Lazy.fix_reader]
    refine fun ρ _ => Orc.budget_map (Prog.Budget.via (c := fun _ => 1) (fun τ p => ?_)
      (Orc.budget_map ((Lazy.streams_fix sb _ []).2 _ (Lazy.unmap ((f g M ρ t).2 _))) _) _) _
    unfold Quant.spare
    split
    · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
    · exact fun _ _ => trivial
  have hr : ∀ g M t, (Lazy.reader K A g M t).Budget isRead (all q k n) := fun g M t ρ _ => Orc.budget_map
    (Prog.Budget.via Lazy.hashes_reads (Orc.budget_map (Prog.Budget.via Lazy.streams_reads (f g M ρ t).1 _) _) _) _
  exact ⟨Rat.le_trans (Lazy.secure_of h s strong A q k n z a b c).1 (lsum_le fun g _ => Rat.add_le_add_right.2 (Rat.add_le_add_right.2
    (Std.adv_le (Lazy.reader_succ K A g ▸ Target.Dir.direct_le (hq g) (hr g)) strong))), fun g => ⟨Target.Dir.direct_budget (hq g), fun M t => ⟨hr g M t, fun sb => hq g sb M t⟩⟩⟩
end MlDsa.Signer
