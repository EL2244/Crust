import SeedEngine.Proof.Game.ClashMoves
import SeedEngine.Proof.Game.ClashMass
/-! The chance that the expansion of a revealed coin is lucky, by a potential over the names with a record. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- A bound on the chance that the coin of this name turns out lucky. -/
def chance (V : Vault G) (T : Tb G) (rid : G.Dg) (b : Bool) : ℝ≥0∞ :=
  (V.log rid (.coin b)).elim (luckOf G b) fun l => (T (.coin rid b l.2.2)).elim (luckOf G b) fun o =>
    ind (∃ B, V.F.records rid = some B ∧ Lucky B.req.prog (V.world rid B) l.1 (B.req.prog.expand b o) b)

/-- The names with a record. -/
def Vault.names (V : Vault G) : Finset G.Dg := {rid | (V.F.records rid).isSome}

/-- The potential, for at most `N` names. -/
def coinPot (N : ℕ) (V : Vault G) (T : Tb G) : ℝ≥0∞ :=
  if V.foul ∨ V.early ∨ N < #V.names then 0
  else (N - #V.names : ℕ) * (luckOf G false + luckOf G true) + ∑ rid ∈ V.names, (chance V T rid false + chance V T rid true)

theorem chance_tape (ok : G.Ok) (hX : X.Ok M) {V : Vault G} (hV : V.Fit X) (rid : G.Dg) (b : Bool) (c : Low G) (T : Tape G) :
    mean (tape X c T) (fun r => chance V r.2.tab rid b) ≤ chance V T.tab rid b := by
  cases c with
  | salt => exact mean_le _ fun r hr => by rw [mem_tape_salt hr]
  | mark t => exact mean_le _ fun r hr => by rw [mem_tape_mark hr]; split_ifs <;> rfl
  | seen z => exact mean_le _ fun r hr => by rw [mem_tape_seen hr]
  | hash z =>
    rw [tape, mean_map]
    rcases hz : T.tab z with _ | a
    swap
    · rw [ro_some _ hz, mean_pure]
    rw [ro_none _ hz, mean_map]
    show mean (Hash.law G z) (fun a => chance V (update T.tab z (some a)) rid b) ≤ _
    unfold chance
    rcases V.log rid (.coin b) with _ | l
    · exact (mean_const _ _).le
    · simp only [Option.elim_some]
      by_cases e : Hash.coin rid b l.2.2 = z
      · subst e
        simp only [update_self, hz, Option.elim_some, Option.elim_none]
        rcases hB : V.F.records rid with _ | B
        · simp
        · have sh := (hX.good _ _ (hV.records rid B hB).1).1.shape
          have := lucky_mass ok sh (V.world rid B) l.1 b
          rw [← sh.fair.2 b, mean_map] at this
          simpa [Hash.law] using this
      · simp only [update_of_ne e]
        exact (mean_const _ _).le

theorem coinPot_tape (ok : G.Ok) (hX : X.Ok M) {V : Vault G} (hV : V.Fit X) (N : ℕ) (c : Low G) (T : Tape G) :
    mean (tape X c T) (fun r => coinPot N V r.2.tab) ≤ coinPot N V T.tab := by
  unfold coinPot
  split_ifs
  · exact (mean_const _ _).le
  · rw [mean_add, mean_const, mean_sum]
    gcongr with rid
    rw [mean_add]
    exact add_le_add (chance_tape ok hX hV rid false c T) (chance_tape ok hX hV rid true c T)

section Step
variable {c : Ext G} {V V' : Vault G} {T T' : Tape G} (h : Steps X M c V T V' T') (hV : V.Fit X)
include h hV

theorem Steps.world {rid : G.Dg} {B B' : G.Record} (hB : V.F.records rid = some B) (l : Record.Like B B') (k : V.kside.isSome) :
    V'.world rid B' = V.world rid B := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hV.records rid B hB).2
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 k
  simp only [Vault.world, Vault.streams, Func.streams, Record.hand, h.F.hid, h.F.known t ht, ht, h.side, h.kside u hu, hu,
    l.2.1, l.2.2.1, l.2.2.2, Option.getD_some]

theorem Steps.chance_le (f : ¬ V'.foul) (e : ¬ V'.early) (rid : G.Dg) (b : Bool) :
    chance V' T'.tab rid b ≤ chance V T'.tab rid b := by
  have f₀ : ¬ V.foul := fun i => f (h.foul ▸ .inl i)
  have same (i : V'.log rid (.coin b) = V.log rid (.coin b)) : chance V' T'.tab rid b ≤ chance V T'.tab rid b := by
    unfold chance
    rw [i]
    rcases o : V.log rid (.coin b) with _ | l
    · rfl
    · obtain ⟨hB, k⟩ := hV.log f₀ rid (.coin b) (by simp [o])
      obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨B', hB', s⟩ := h.F.old rid B hB
      simp only [Option.elim_some, hB, hB', Option.some.injEq, exists_eq_left', h.world hV hB s k, s.2.1, le_refl]
  rcases h.log with ⟨l, -⟩ | ⟨n, S, v, z, ask, m, -, rfl, -, l, l'⟩
  · exact same (by rw [l])
  · by_cases i : rid = n ∧ .coin b ∈ S ∧ V.log rid (.coin b) = none
    · obtain ⟨rfl, i, o⟩ := i
      have : T'.tab (.coin rid b (m (.coin b))) = none := by_contra fun j => e (l' ▸ .inr ⟨b, i, o, j⟩)
      simp [chance, l, i, o, this]
    · refine same ?_
      rw [l]
      by_cases hn : rid = n
      · subst hn
        rw [update_self]
        split_ifs with j
        · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 fun o => i ⟨rfl, j, o⟩
          simp [ha]
        · rfl
      · rw [update_of_ne hn]

theorem Steps.coinPot_le (N : ℕ) : coinPot N V' T'.tab ≤ coinPot N V T'.tab := by
  rw [coinPot]
  split_ifs with i
  · exact zero_le
  obtain ⟨f, e, n⟩ := not_or.1 i |>.imp_right not_or.1
  have f₀ : ¬ V.foul := fun i => f (h.foul ▸ .inl i)
  have e₀ : ¬ V.early := fun i => e (by
    rcases h.log with ⟨-, l⟩ | ⟨_, _, _, _, _, _, -, -, -, -, l⟩ <;> rw [l]
    exacts [i, .inl i])
  have sub : V.names ⊆ V'.names := fun rid i => by
    simp only [Vault.names, mem_filter, mem_univ, true_and] at i ⊢
    exact h.F.records i
  have card := card_le_card sub
  rw [coinPot, if_neg (by rintro (i | i | i); exacts [f₀ i, e₀ i, by omega])]
  have new : ∀ rid ∈ V'.names \ V.names, chance V T'.tab rid false + chance V T'.tab rid true =
      luckOf G false + luckOf G true := fun rid i => by
    have o (b : Bool) : V.log rid (.coin b) = none := by_contra fun j =>
      (mem_sdiff.1 i).2 (by simpa [Vault.names] using (hV.log f₀ rid _ j).1)
    simp [chance, o]
  calc _ ≤ (N - #V'.names : ℕ) * (luckOf G false + luckOf G true) +
        ∑ rid ∈ V'.names, (chance V T'.tab rid false + chance V T'.tab rid true) := by
        gcongr <;> exact h.chance_le hV f e _ _
    _ = _ := by
        rw [← sum_sdiff sub, sum_congr rfl new, sum_const, nsmul_eq_mul, ← add_assoc, ← add_mul, ← Nat.cast_add, card_sdiff_of_subset sub]
        congr 3
        omega
end Step

theorem coinPot_inner (ok : G.Ok) (hX : X.Ok M) (N : ℕ) (c : Ext G) (s : Vault G × Tape G) (hs : s.1.Fit X) :
    mean (inner X M true c s) (fun r => coinPot N r.2.1 r.2.2.tab) ≤ coinPot N s.1 s.2.tab := by
  rw [inner, under, mean_map]
  exact (mean_mono _ fun r hr => (vault_steps c s.1 s.2 r hr).coinPot_le hs N).trans
    (mean_lawWith_le_potential (Ψ := fun T : Tape G => coinPot N s.1 T.tab) (coinPot_tape ok hX hs N) _ _)

theorem coinPot_run (ok : G.Ok) (hX : X.Ok M) (N : ℕ) {α : Type} (p : Plays G α) (s : Vault G × Tape G) (hs : s.1.Fit X) :
    mean (lawWith (inner X M true) p s) (fun r => coinPot N r.2.1 r.2.2.tab) ≤ coinPot N s.1 s.2.tab := by
  have := mean_lawWith_le_potential (h := inner X M true) (Ψ := fun u => if u.1.Fit X then coinPot N u.1 u.2.tab else ⊤)
    (fun c u => by
      split_ifs with i
      · exact (mean_mono _ fun r hr => (if_pos ((inner_steps c u r hr).1.fit i)).le).trans (coinPot_inner ok hX N c u i)
      · exact le_top) p s
  rw [if_pos hs] at this
  exact (mean_mono _ fun r hr => (if_pos (run_vault_fit p hs r hr)).ge).trans this

theorem coinLuck' (ok : G.Ok) (hX : X.Ok M) {α : Type} (p : Plays G α) (B : ℕ) :
    mean (runInner X M true p) (fun r => ind (¬ r.2.1.foul ∧ ¬ r.2.1.early ∧ (CoinLucky r.2 false ∨ CoinLucky r.2 true) ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B)) ≤ B * .ofReal G.perLink := by
  rw [runInner, mean_bind]
  refine mean_le _ fun ω _ => le_trans (mean_mono _ fun r _ => ?_) ((coinPot_run ok hX B p _ (Vault.fit_first ω)).trans ?_)
  · by_cases i : ¬ r.2.1.foul ∧ ¬ r.2.1.early ∧ (CoinLucky r.2 false ∨ CoinLucky r.2 true) ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B
    swap
    · rw [ind_neg i]; exact zero_le
    obtain ⟨f, e, l, n⟩ := i
    have won (b : Bool) (l : CoinLucky r.2 b) : ∃ rid ∈ r.2.1.names, chance r.2.1 r.2.2.tab rid b = 1 := by
      obtain ⟨rid, C, l, o, hC, hl, -, -, ho, k⟩ := l
      exact ⟨rid, by simp [Vault.names, hC], by simp only [chance, hl, ho, Option.elim_some]; exact ind_pos ⟨C, hC, k⟩⟩
    rw [coinPot, if_neg (by rintro (i | i | i); exacts [f i, e i, absurd n (not_le.2 i)])]
    refine (ind_le_one _).trans (le_trans ?_ le_add_self)
    rcases l with l | l <;> obtain ⟨rid, i, k⟩ := won _ l <;>
      refine le_trans ?_ (single_le_sum (f := fun rid => chance r.2.1 r.2.2.tab rid false + chance r.2.1 r.2.2.tab rid true)
        (fun _ _ => zero_le) i) <;> simp only [k]
    exacts [le_self_add, le_add_self]
  · simp [coinPot, Vault.names, Vault.first, luck_sum]

theorem linked_of_coin' {α : Type} (p : Plays G α) : ∀ r ∈ (runInner X M true p).support, ¬ r.2.1.foul →
    r.2.1.early ∨ CoinLucky r.2 false ∨ CoinLucky r.2 true → ∃ x y, X.parse x = some y ∧ y.prog.Linked := by
  intro r hr f h
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have k := run_vault_fit p (s := (Vault.first ω, Tape.first)) (Vault.fit_first ω) r hr
  rcases h with h | ⟨rid, B, -, -, hB, -, l, -⟩ | ⟨rid, B, -, -, hB, -, l, -⟩
  exacts [k.early f h, ⟨_, _, (k.records rid B hB).1, l⟩, ⟨_, _, (k.records rid B hB).1, l⟩]

end SeedEngine.Proof.Game
