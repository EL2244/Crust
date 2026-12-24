import Rime.Proof.OpenSessions.RenewMain
import Rime.Proof.OpenSessions.RenewReveal
noncomputable section
namespace Rime
namespace Sess
namespace Renew
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z : Type} {V : Z → Type}

theorem late_live (few : ℓ.K + 4 ≤ 160) (pick : Key) (fl : Fin ℓ.K → B 8) (G : Pair → (Fin ℓ.K → B 8 × B 8) → ℝ≥0∞) :
    (mean (lateLaw ℓ) fun z => G z.2.2 fun j => (xor (z.1 (live ℓ.K pick j)) (fl j), z.2.1 (.ofNat _ (live ℓ.K pick j)))) =
    mean dvLaw fun d => mean (unif (Fin ℓ.K → B 8 × B 8)) (G d) := by
  have i : Injective fun j : Fin ℓ.K => Fin.ofNat 160 (live ℓ.K pick j) := fun j j' h => live_injective _ pick (Fin.ext (by
    have := (live ℓ.K pick j).2; have := (live ℓ.K pick j').2; have := congrArg Fin.val h
    simp only [Fin.val_ofNat] at this; omega))
  simp only [lateLaw, mean_bind, mean_map, mean_comm (unif (Fin 160 → B 8)) dvLaw, mean_comm (unif (Index ℓ → B 8)) dvLaw]
  refine congrArg _ (funext fun d => ?_)
  let J (x : Fin ℓ.K → B 8) := mean (unif (Fin ℓ.K → B 8)) fun r => G d fun j => (x j, r j)
  refine .trans (congrArg _ (funext fun u => ?_)) ((mean_unif_comp (live_injective _ pick) fun x => J fun j => xor (x j) (fl j)).trans
    ((mean_unif_invol (fun j x => xor x (fl j)) (fun j => xor_invol _) J).trans (mean_unif_pi _).symm))
  exact mean_unif_comp i fun r => G d fun j => (xor (u (live ℓ.K pick j)) (fl j), r j)
variable (C' : PieceSet (setting ℓ W)) (g : (z : Z) → V z) (m : Sim ℓ W V) (grp : Group (setting ℓ W)) (a : Share (setting ℓ W))
  (room : Room) (K : Kept ℓ W) {u : Dig} {sd : Parties ℓ → Seed} {sig : Parties ℓ → W.identity.Sig}
def closing (Ψ : Gave (.sign u sd sig : Req ℓ W) → Other ℓ W → ℝ≥0∞) (k : Tok ℓ W) (c : Cont ℓ) (fl : Fin ℓ.K → B 8) (r : Results ℓ) : ℝ≥0∞ :=
  if (∃ j, (r j).isSome) ∧ sumTest (placeOf ℓ a.i k.S.1) (answers grp a k c r) then
    ev g (outcomes m grp a k c fl r) K fun w => Ψ (some w.1, [.answer c.ct (points c.pick fun j => (r j).map (·.1))], false, w.2) none
  else Ψ (none, [.answer c.ct (points c.pick fun j => (r j).map (·.1))], false, K) none
def signing (Ψ : Gave (.sign u sd sig : Req ℓ W) → Other ℓ W → ℝ≥0∞) (k : Tok ℓ W) (c : Cont ℓ) : ℝ≥0∞ :=
  ev g (each (M := M ℓ W V) ℓ.n fun j => if j ∈ k.S.1 then look m (.cm grp.gid j k.S (sd j)) else pure (c.cms j, 0)) K fun o =>
    if (∀ j, (o.1 j).1 = c.cms j) ∧ ∀ j ∈ k.S.1.erase a.i, ∃ v ∈ grp.vs j,
        W.identity.verify v (ascii "rime/open-65/session") (signed grp.gid (_root_.Rime.number j) c.ct) (sig j) then
      ev g (each (M := M ℓ W V) ℓ.K fun j => ask m (.floor c.ct a.i (live ℓ.K c.pick j)))
        { o.2 with passed := (k.S, c.ct, sig) :: o.2.passed } fun y =>
        mean (fixed g (if Hidden C' a.i k.S then
            m.results grp a k c (∑ j, (o.1 j).2) fun j => xor (k.o.cell (live ℓ.K c.pick j)).2.2 (y.1 j)
          else eager m.f grp a k c (∑ j, (o.1 j).2) fun j => xor (k.o.cell (live ℓ.K c.pick j)).2.2 (y.1 j)))
          (closing g m grp a y.2 Ψ k c y.1)
    else Ψ (none, [], false, o.2) none
variable {C'}
theorem sign_on (Φ o) {k : Tok ℓ W} {c : Cont ℓ} (h : k.o.u = u) : after C' g m grp a room (.sign u sd sig) K Φ ⟨o, some (k, some c)⟩ =
    signing C' g m grp a K (fun y t => Φ y ⟨o, t⟩) k c := by
  refine (ev_ite ..).trans ((if_pos h).trans ((ev_bind ..).trans (congrArg _ (funext fun r => ?_))))
  refine (ev_ite ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ev_pure ..)
  refine (ev_bind ..).trans ((mean_pure ..).trans ((ev_bind ..).trans (congrArg _ (funext fun y => ?_))))
  refine (ev_bind ..).trans ((ev_up ..).trans (congrArg _ (funext fun w => ?_)))
  exact (ev_ite ..).trans (ite_congr rfl (fun _ => (ev_bind ..).trans (congrArg _ (funext fun _ => ev_pure ..))) fun _ => ev_pure ..)
theorem sign_off (Φ o) {t : Other ℓ W} (h : ¬ ∃ c, shape t = some (u, some c)) :
    after C' g m grp a room (.sign u sd sig) K Φ ⟨o, t⟩ = Φ (none, [], false, K) ⟨o, t⟩ := by
  rcases t with _ | ⟨k, _ | c⟩
  · exact ev_pure ..
  · exact ev_pure ..
  · exact (ev_ite ..).trans ((if_neg fun e => h ⟨c, by rw [← e]; rfl⟩).trans (ev_pure ..))
theorem closing_le {m' : Sim ℓ W V} {Ψ Ψ' : Gave (.sign u sd sig : Req ℓ W) → Other ℓ W → ℝ≥0∞} (H : OrderT C' grp.A a.i Ψ Ψ')
    {k c fl} (e : ∀ r, outcomes m grp a k c fl r = outcomes m' grp a k c fl r) (r) :
    closing g m grp a K Ψ k c fl r ≤ closing g m' grp a K Ψ' k c fl r := by
  unfold closing; rw [e]; exact ite_le_ite' (ev_mono fun _ => gone H _) (gone H _)
theorem keeps_sign (few : ℓ.K + 4 ≤ 160) : Keeps C' (.sign u sd sig : Req ℓ W) := by
  refine keeps_of (fun Z V g m grp a room K Φ o t => ?_) fun Z V g b f grp a room K t t' Ψ Ψ' h H => ?_
  · by_cases c : ∃ c, shape t = some (u, some c)
    · obtain ⟨c, e⟩ := c
      rcases t with _ | ⟨k, _ | _⟩ <;> cases e
      rw [afterT, sign_on _ _ _ _ _ _ _ _ rfl, sign_on _ _ _ _ _ _ _ _ rfl]
    · rw [afterT, sign_off _ _ _ _ _ _ _ _ c, sign_off _ _ _ _ _ _ _ _ c]
  by_cases c : ∃ c, shape t' = some (u, some c)
  swap
  · rw [afterT, sign_off _ _ _ _ _ _ _ _ c]
    refine (mean_congr _ fun w hw => ?_).trans_le (H _ t t' h)
    exact sign_off _ _ _ _ _ _ _ _ (by rwa [shape_law t w hw, shape_like h])
  obtain ⟨c, e⟩ := c
  rcases t' with _ | ⟨k, _ | c⟩ <;> cases e
  rw [afterT, sign_on _ _ _ _ _ _ _ _ rfl]
  by_cases hk : Hidden C' a.i k.S
  · obtain ⟨p, z₀, rfl⟩ : ∃ p z, t = some ({ k with pair := p, o := fill k.o z }, some c) := by
      rcases h.2 with e | ⟨_, _, p, z, -, e, e'⟩
      · exact ⟨k.pair, fun j => ((k.o.cell j).1.2, (k.o.cell j).2.2), e⟩
      · cases e; exact ⟨p, z, e'⟩
    have e : mean (tokLaw C' grp.A a.i (some ({ k with pair := p, o := fill k.o z₀ }, some c))) (afterT C' g (written b f) grp a room _ K Ψ) =
        mean (lateLaw ℓ) fun z => signing C' g (written b f) grp a K Ψ (late { k with pair := p, o := fill k.o z₀ } z) c := by
      simp only [tokLaw, hk, if_true, mean_map]
      exact congrArg _ (funext fun z => sign_on _ _ _ _ _ _ _ _ rfl)
    rw [e]
    refine le_of_eq_of_le (by rfl) (mix_ev fun o => mix_ite (mix_ev fun y => ?_) (gone' H _ _))
    simp only [show ∀ z, Hidden C' a.i (late { k with pair := p, o := fill k.o z₀ } z).S from fun _ => hk, hk, if_true]
    refine (late_live few c.pick y.1 fun d v => mean (fixed g (resultsOf f grp a k c (∑ j, (o.1 j).2) d v))
      (closing g (written b f) grp a y.2 Ψ k c y.1)).trans_le ?_
    refine le_of_le_of_eq (mean_mono _ fun d _ => mean_mono _ fun v _ => mean_mono _ fun r _ =>
      closing_le g _ grp a y.2 (m' := renewed b f) H (fun _ => rfl) r) ?_
    show _ = mean (fixed g (sample dvLaw >>= fun d => sample (unif _) >>= fun v => resultsOf f grp a k c (∑ j, (o.1 j).2) d v)) _
    simp only [Hop.fixed_bind, fixed_sample, mean_bind]
  · obtain rfl : t = some (k, some c) := h.2.resolve_right fun ⟨_, _, _, _, n, e, _⟩ => by cases e; exact hk n
    simp only [tokLaw, hk, if_false, mean_pure]
    rw [afterT, sign_on _ _ _ _ _ _ _ _ rfl]
    refine ev_mono fun o => ite_le_ite' (ev_mono fun y => ?_) (gone H _)
    simp only [hk, if_false]
    exact mean_mono _ fun r _ => closing_le g _ grp a y.2 (m' := renewed b f) H (fun _ => rfl) r
end Renew
theorem renews : Renews := fun _ _ C' c B h _ => Renew.renews_of C' (fun
  | .offer => Renew.keeps_offer | .commit .. => Renew.keeps_commit _ _ _ | .reveal .. => Renew.keeps_reveal
  | .sign .. => Renew.keeps_sign h.few) c B
end Sess
end Rime
