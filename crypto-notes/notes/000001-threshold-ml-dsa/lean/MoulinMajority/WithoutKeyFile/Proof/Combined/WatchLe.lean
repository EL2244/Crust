import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchOr
open Common.Hop
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing Gains onSide)
open Common.Hop (Seen raise tools)
open Shared.Gauss.Tool
variable {G : Setup} (k : Kit G)

def Alike {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L M : Layer I R α I' R' α') : Prop := ∃ l, L = { M with last := l }
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem Alike.left {L M : Layer I R α I' R' α'} (h : Alike L M) (N : Layer I' R' α' I'' R'' α'') : Alike (L.comp N) (M.comp N) := by
  obtain ⟨l, rfl⟩ := h; exact ⟨_, rfl⟩
theorem Alike.right {L M : Layer I' R' α' I'' R'' α''} (h : Alike L M) (N : Layer I R α I' R' α') : Alike (N.comp L) (N.comp M) := by
  obtain ⟨l, rfl⟩ := h
  have e : Layer.inner { M with last := l } N.V = M.inner N.V := funext fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨(N.comp { M with last := l }).last, ?_⟩
  unfold Layer.comp
  rw [e]
theorem Alike.last {L M : Layer I R α I' R' α'} (h : Alike L M) (l) : Alike { L with last := l } M := by
  obtain ⟨l', rfl⟩ := h; exact ⟨_, rfl⟩
theorem Alike.flag_le {Γ Γ' : Game I R α} (h : Alike Γ Γ') (f : α → Bool) (A : I → Prog Q R α) :
    Game.chance { Γ with last := fun o s => (f o || ·) <$> Γ.last o s } A ≤
      Γ.chance A + Game.chance { Γ' with last := fun o _ => pure (f o) } A := by
  obtain ⟨l, rfl⟩ := h
  have s := tools.splits _ _ _ _ Γ' A _ (fun o s => (f o, ·) <$> l o s) (fun y => y.1 || y.2) (·.2) (·.1)
    fun y h => (Bool.or_eq_true _ _ ▸ h : _ ∨ _).symm
  have e (E : Bool × Bool → Bool) : (fun o s => E <$> (f o, ·) <$> l o s) = fun o s => (fun b => E (f o, b)) <$> l o s :=
    funext₂ fun _ _ => Law.bind_assoc ..
  simp only [e] at s
  refine s.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · exact congrArg (fun l => Game.chance { Γ' with last := l } A) (funext₂ fun o s => id_map _)
  · rw [tools.plays.2, tools.plays.2]
    refine congrArg (fun p : PMF Bool => (p true).toReal) (Rule.lazy_play _ _ _ A (fun o s T => ?_) _)
    show lazy _ (raise (_ <$> _)) T = _
    rw [raise_map, lazy_map]
    exact PMF.map_const _ _
end
theorem alike_onBytes {α : Type} (l l' : α → State G → Box.X Bool) : Alike (onBytes k l) (onBytes k l') :=
  (((show Alike (core l) (core l') from ⟨_, rfl⟩).right (vault false _ α)).right (wire k α)).left ((safe k true).comp (kemGame k))
theorem alike_game (level : ℕ) : Alike (game k level) (bare k _) := (alike_onBytes k _ _).last _
theorem flagOr_le (level : ℕ) (D : (Party G → Bytes) → Prog (Call G) Approvals.Reply (End G)) :
    (flagOr k level).chance D ≤ (game k level).chance ((approvalLayer k fun o => tested o.1).run D) + (flagged k).chance D := by
  rw [← chance_comp]
  exact ((alike_game k level).right (approvalLayer k fun o : End G => tested o.1)).flag_le (·.2.2) D
end MoulinMajority.WithoutKeyFile.OnBytes
