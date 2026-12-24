import TowerProofs.TwoLeafLayouts
/-! knowLayouts with a further family of formats whose tops hang at the first family's places mod ns π and whose cids are other: same bound. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows TowerProofs.BlakeCipher
attribute [-instance] instDecidableEqD
variable {π : Par} (hJ : π.J + 1 ≤ 2 ^ 16) {C C' : Finset Rows.D} {h h' : ℕ}
theorem sig_mod (e : h' % ns π = π.hd % ns π) : sig (π.alt C' h') = sig π := by
  have : off (π.alt C' h') = off π := funext₂ fun z c => if_congr Iff.rfl rfl (if_congr Iff.rfl (congrArg (fun x => some (1 + x)) (show (_ + h') % ns π = _ by rw [Nat.add_mod, e, ← Nat.add_mod])) rfl)
  exact congrArg (fun o : St → ℕ × ℕ × ℕ → Option ℕ => (⟨_, _, (sig π).cls, (sig π).dg, fun z c => c.elim (fun c => ((o z c).map fun o => d4 z (4 * o)).toFinset) fun _ => ∅⟩ : Sig St (Cell π))) this
theorem Tx.alt {B fd L z} (t : Tx (π.alt C' h') B fd L z) : Tx π B fd L z := by
  induction t with
  | start a b c => exact .start a b c
  | more a b m c _ ih => exact .more a b m c ih
variable {N : KFm π} {N' : KFm (π.alt C h)} {M : KFm (π.alt C' h')} {α α' γ : Type} {p : N.X → IOP St (Cell0 π) (List K) α} {Φ} {p' : N'.X → IOP St (Cell0 π) (List K) α'} {Φ'} {q : M.X → IOP St (Cell0 π) (List K) γ} {Ψ} {ε : ℝ}
theorem knowRows (k : π.kf = false) (hm : h' % ns π = π.hd % ns π) (ne : ∀ f g, N.cid f ≠ M.cid g) (s : ∀ f, (p f).Safe ε (Φ f) []) (s' : ∀ f, (p' f).Safe ε (Φ' f) []) (t : ∀ f, (q f).Safe ε (Ψ f) []) (he : 1 / 2 ^ 256 ≤ ε)
    {D0 ω0} (g : ω0 ∈ (ideal π hJ).con D0) (o : ∀ e ∈ D0, ¬ Wf π e.1) {Q : ℕ} (q0 : #D0 + Q ≤ 2 ^ 130) {β} (A : OP (St ⊕ St) (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC D0 (fun ω => ¬ (N.Know p Φ ((ideal π hJ).log ω A D0) ∧ N'.Know p' Φ' ((ideal π hJ).log ω A D0) ∧ M.Know q Ψ ((ideal π hJ).log ω A D0))) ≤ ρ ^ 2 * (Q * (ε + ε) + 5 / 6 * (#D0 + Q) ^ 2 / 2 ^ 256) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have nc : ¬ (sig π).Col (· ∈ D0) := fun ⟨e, e', m, m', n, c, _⟩ => have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
  have w : ∀ B e, N.fmt.Bad ε (fun f => up (p f)) Φ B e ∨ M.fmt.Bad ε (fun f => up (π := π.alt C' h') (q f)) Ψ B e → Wf π e.1 := fun _ _ b => b.elim (fun ⟨_, _, _, c, _⟩ => (N.chain_w c).1) fun ⟨_, _, _, c, _⟩ => (M.chain_w c).1
  refine (Ideal.PrC_mono _ fun ω m c => by_contra fun n => c ?_).trans (fineCell π hJ C h k (Bad' := N'.fmt.Bad ε (fun f => up (π := π.alt C h) (p' f)) Φ') he (fun B x => ?_)
    (fun B x => by convert N'.fmt.bad_density _ Φ' e0 B x) w (fun _ _ ⟨_, _, _, c, _⟩ => (N'.chain_w c).1)
    (fun r => r.elim (·.elim nc fun ⟨e, m, b⟩ => o e m (w _ _ b)) (·.elim nc fun ⟨e, m, _, _, _, c, _⟩ => o e m (N'.chain_w c).1)) q0 A hQ)
  swap
  · have l := law π hJ (Ideal.log_gr _ ω A _ ((Ideal.mem_con _).1 m))
    exact ⟨fun f a e => (e.acc hJ l).imp fun _ k => ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => .inl) (fun x => n (.inl x)) (up_safe (s f)) k⟩,
      fun f a e => (e.acc (π := π.alt C h) hJ l).imp fun _ k => ⟨k, N'.fmt.readout (ver := fun f => up (π := π.alt C h) (p' f)) (fun _ _ => id) (fun x => n (.inr x)) (up_safe (π := π.alt C h) (s' f)) k⟩,
      fun f a e => (e.acc (π := π.alt C' h') hJ l).imp fun _ k => ⟨k, M.fmt.readout (ver := fun f => up (π := π.alt C' h') (q f)) (fun _ _ => .inr) (fun x => n (.inl ((congrArg (Sig.Rb · _ _) (sig_mod hm)).mp x))) (up_safe (π := π.alt C' h') (t f)) k⟩⟩
  · by_cases u : ∃ y, N.fmt.Bad ε (fun f => up (p f)) Φ B (x, y)
    · obtain ⟨_, c, f, _, ⟨_, u, -⟩, -⟩ := u
      exact le_trans (Fmt.card_mono fun y b => Or.resolve_right b fun ⟨_, _, _, ⟨_, v, _⟩, _⟩ => ne _ _ (u.uniq c v.alt).1) (by convert N.fmt.bad_density (fun f => up (p f)) Φ e0 B x)
    · exact le_trans (Fmt.card_mono fun y b => Or.resolve_left b fun v => u ⟨y, v⟩) (by convert M.fmt.bad_density (fun f => up (π := π.alt C' h') (q f)) Ψ e0 B x)
#print axioms knowRows
end TowerProofs.FamilyFormats
