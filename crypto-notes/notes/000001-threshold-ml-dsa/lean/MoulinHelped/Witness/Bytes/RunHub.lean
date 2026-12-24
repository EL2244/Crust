import MoulinHelped.Witness.Bytes.CtlGateWalk
open Common.Hop Moulin.Proof.Box MoulinHelped.Approvals MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup} (k : Kit G)

theorem th_ora (z : Ora) (d : Hosts G) : Approvals.answer k (.inr (.ora z)) d = .ask (.ora z) fun y => .ret (y, d) := rfl
theorem th_fn (f : Fun) (d : Hosts G) : Approvals.answer k (.inr (.fn f)) d = .ask (.fn f) fun y => .ret (y, d) := rfl

variable {L : ℕ} (g : Gt k L)
theorem thw_ora (o : Ora) (d : Hosts G) (z : (game k L).σ) :
    Walk k L g (Approvals.answer k (.inr (.ora o)) d) z (g (.inr (.inl (.inr (.inr o)))), d) z := by
  rw [th_ora]; exact ⟨_, z, gw_ora k g o z, rfl, rfl⟩
theorem thw_hash (x : Bytes) (d : Hosts G) (z : (game k L).σ) :
    Walk k L g (Approvals.answer k (.inr (.fn (.hash x))) d) z (g (.inr (.inr (.inl (.hash x)))), d) z := by
  rw [th_fn]; exact ⟨_, z, gw_hash k g x z, rfl, rfl⟩
theorem th_smap {γ δ : Type} (f : γ → δ) (P : ByteBlame.Coordinator G γ) (m : ByteBlame.CoordRuns G) : (f <$> P) m = (fun r => (f r.1, r.2)) <$> P m := rfl
theorem th_move (x : ByteMove G) (m : ByteBlame.CoordRuns G) : ByteBlame.move x m = .ask (.inl x) fun y => .ret (y, m) := rfl
theorem thg_ora {g : (z : (whole k L).Z) → (whole k L).V z} {d : Hosts G} {z : (game k L).σ} {l : Seen (flagOr k L).V}
    {γ : Type} {o : Ora} {f : (ByteMove.ora (G := G) o).Reply → Prog (Approvals.Call G) Reply γ} {a : γ}
    {l₀ : Seen (flagOr k L).V} (t₀ : Tabled g l₀ l)
    (h : ∀ l', Tabled g l₀ l' → ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l') (f (g (.inr (.inl (.inr (.inr o)))))) a ((d, z), l'')) :
    ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l) (.ask (.inr (.ora o)) f) a ((d, z), l'') := by
  obtain ⟨l', st, t⟩ := wk_walk k (thw_ora k g o d z) l
  obtain ⟨l'', t', u⟩ := h l' (tabled_trans t₀ t)
  exact ⟨l'', t', goes_ask st u⟩
theorem thg_hash {g : (z : (whole k L).Z) → (whole k L).V z} {d : Hosts G} {z : (game k L).σ} {l : Seen (flagOr k L).V}
    {γ : Type} {x : Bytes} {f : (ByteMove.fn (G := G) (.hash x)).Reply → Prog (Approvals.Call G) Reply γ} {a : γ}
    {l₀ : Seen (flagOr k L).V} (t₀ : Tabled g l₀ l)
    (h : ∀ l', Tabled g l₀ l' → ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l') (f (g (.inr (.inr (.inl (.hash x)))))) a ((d, z), l'')) :
    ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l) (.ask (.inr (.fn (.hash x))) f) a ((d, z), l'') := by
  obtain ⟨l', st, t⟩ := wk_walk k (thw_hash k g x d z) l
  obtain ⟨l'', t', u⟩ := h l' (tabled_trans t₀ t)
  exact ⟨l'', t', goes_ask st u⟩
theorem thg_ret {g : (z : (whole k L).Z) → (whole k L).V z} {d : Hosts G} {z : (game k L).σ} {l : Seen (flagOr k L).V}
    {l₀ : Seen (flagOr k L).V} {γ : Type} {a : γ} (t : Tabled g l₀ l) :
    ∃ l'', Tabled g l₀ l'' ∧ Goes (whole k L) g ((d, z), l) (.ret a) a ((d, z), l'') := ⟨l, t, goes_ret _ a⟩
end MoulinHelped.OnBytes.Witness
