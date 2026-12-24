import Rime.BoundSessions.Proof.KeyGeneration.ShellOffRun
import Rime.BoundSessions.Proof.KeyGeneration.ShellOneBase
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.Off
export Rime.Keygen.Shell.Off (Grew)
end Rime.BoundSessions.Keygen.Shell.Off
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (core honest_ld)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' : Kept T} {t t' : Right T} {m : ℕ} {i : Party G} {q : Past G} {a : Option (BoundSessions.Run G)} {new : List (BoundSessions.Run G × Reply G × Message G × Dig)}
def Beyond (b : Box' T) (m : ℕ) : BoundSessions.Run G → Prop | .one .. | .two .. => False | .three _ _ V .. => b.kem m = some V | .four .. => True
theorem corr_off (f : Fit T C' ld w) (h : Corr g C' ld r S t) (e : Ext S S') (v : Shell.One.Moved S S' m i q a new) (off : ¬ OnRun t.1 m)
    (up : t'.1 = { t.1 with insts := t.1.insts.set m (i, a.map zero) }) {M B} (c : Grew m M B t.2 t'.2)
    (macs : ∀ c, M c → Later g r S' fun _ _ gid => c.2 ≠ gid)
    (pads : ∀ c, B c → Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2)
    (late : ∀ x ∈ a, Beyond t.2 m x) (old : q.steps ≠ []) : Corr g C' ld r S' t' := by
  have s := v.state
  have b := c.eq
  have rn : t'.1.run = t.1.run := by rw [up]
  have onr : OnRun t'.1 = OnRun t.1 := by funext n; unfold OnRun; rw [rn]
  have c0 : core t'.2 = core t.2 := by rw [b]; rfl
  have first (n) : nth S'.1 n 0 = nth S.1 n 0 := by
    by_cases o : n = m
    · subst o; rw [v.nth', List.getElem?_append_left (List.length_pos_iff.2 old)]; simp [nth, steps, v.old]
    · exact v.nth o 0
  refine ⟨by rw [b]; exact h.lost, by rw [b]; exact h.won, by rw [up, s]; exact h.vk, by rw [up, s]; exact h.params,
    by rw [up, s]; exact h.away, by rw [up, s]; exact h.log, v.fresh, ?_, by rw [up, s]; simpa using h.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V x => (h.roots V (c.roots V x)).imp fun z y => ⟨foreign_mono y.1 e, y.2⟩, ?_, ?_,
    fun x y => (c.macs x y).elim (fun y => later_mono (h.macs x y) e) (macs x),
    fun x y => (c.pads x y).elim (fun y => later_mono (h.pads x y) e) (pads x), ?_, by rw [up, s, b]; exact h.links,
    by rw [s]; exact h.logs, ?_, ?_, by rw [up, b]; exact h.toss⟩
  · unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact h.once
  · intro n j x k
    rw [rn, onr]; rw [s] at k
    by_cases o : n = m
    · subst o; simp only [List.getElem?_set_self v.lt] at k; cases k
      rw [up, funext (blank_zero (fun j y => off y.1) _)]; exact List.getElem?_set_self (h.length ▸ v.lt)
    · simp only [List.getElem?_set_ne (Ne.symm o)] at k
      rw [show t'.1.insts[n]? = t.1.insts[n]? by rw [up]; exact List.getElem?_set_ne (Ne.symm o)]; exact h.insts n j x k
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl, up]; exact h.firsts
  · rw [v.mine, b, up]; exact h.mine
  · rw [b, s]; refine h.pid.trans ?_; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [b, ← x, ← y]; exact h.made n q₀ k
  · intro n k; rw [v.length] at k
    have : n ≠ m := by have := (List.getElem?_eq_some_iff.1 v.old).1; omega
    have u := h.unmade n k
    exact ⟨by rw [b]; exact u.1, by rw [b]; exact u.2.1, fun y => (c.past n y).elim u.2.2 this⟩
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    rw [b]; exact y ▸ h.watched q₀ (List.mem_of_getElem? k)
  · intro n x k
    have km : t'.2.kem = t.2.kem := by rw [b]
    rw [km]
    by_cases o : n = m
    · subst o; rw [v.alive] at k; have := late x k
      cases x <;> first | exact this.elim | exact this | rfl
    · rw [v.alive' o] at k; exact h.kem n x k
  · intro n k x y
    by_cases o : n = m
    · subst o; rw [v.alive] at y; have := late x y
      cases x <;> first | exact this.elim | trivial
    · rw [v.alive' o] at y; exact h.past n ((c.past n k).resolve_right o) x y
  · rw [s]
    refine ⟨by rw [up]; exact h.signers.1, fun n x y k k' => ?_⟩
    have := h.signers.2 n x y k (by rw [up] at k'; exact k')
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [up, s]; exact this.2.1, later_mono this.2.2 e⟩
    · obtain ⟨a1, a2, a3, a4, ⟨R, x1, x2, x3⟩, a5⟩ := this
      exact ⟨by rw [b]; exact a1, a2, a3, a4, ⟨R, rn ▸ x1, x2, by rw [v.rs]; exact shared_frame x3 c0⟩, by rw [b, s]; exact a5⟩
  · intro R k; rw [rn] at k
    obtain ⟨pid, V, x, y⟩ := h.run R k
    refine ⟨pid, V, by rw [b]; exact x, star_frame y (honest_ld f) e (fun j hj => ?_) (by rw [up]) c0 R.named (by rw [b, s]; exact y.named) f.honest⟩
    have o : R.ms j ≠ m := fun o => off ⟨R, k, j, hj, o⟩
    exact ⟨v.other o, v.alive' o, by rw [b]⟩
  · intro k; rw [rn] at k
    obtain ⟨x, y⟩ := h.plain k
    refine ⟨by rw [b]; exact ⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7, x.8, x.9, x.10, x.11, x.12, x.13, x.14⟩, fun n k => ?_⟩
    obtain ⟨y, z⟩ := y n (by rw [up] at k; exact k)
    rw [first]
    refine ⟨fun u => ⟨by rw [b]; exact (y u).1, ?_⟩, by rw [up, b]; exact z⟩
    rw [v.alive' (by rintro rfl; simp [nth, steps, v.old, old] at u)]; exact (y u).2
end Rime.BoundSessions.Keygen.Shell.Off
