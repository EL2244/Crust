import Freshet.Dealing.Witness.Unnumbered
import Freshet.Dealing.Witness.Coordinator.Twice
/-! # Freshet, tables that name no session: a run of two sessions

The coordinator of `Dealing.Witness.TwoSessions` also runs in the game of `Dealing.Statement.Unnumbered`, once its own calls of a
table's digest drop the numbers of keys (`plain`). Both sessions take the same entries, so only the digest `pd` parts their tables. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function Coordinator

variable {G : Setting} {α : Type}
/-! ## The claim -/
/-- The entries of a table, with keys counted from the first key of the table's session. -/
def unshift (e : Ents G) : Ents G := fun k => e (G.owner e * G.K + k)
/-- A move of the preparation's game, with this change in a call of a table's digest. -/
def plainMove : (x : Move G) → Prog (Showing.Move G) Showing.Move.Reply x.Reply
  | .call (.g (.table y e)) => call (Showing.Move.base (.call (.g (.table y (unshift e)))))
  | x => call (Showing.Move.base x)
def plain (𝒜 : Adversary G) : Showing.Adversary G := fun i => (𝒜 i).via plainMove
/-- Each honest party sent a finalize vote on `M` in session `κ` and one on `M'` in session `κ'`, and the output is on `M`. -/
def Both (κ κ' : Fin G.U) (v v' : Fin G.V) (M M' : Bytes) (e : Ending G) : Prop :=
  e.F.M = M ∧ ∀ l ∉ G.C, (e.s.proc κ l).v3 v = some M ∧ (e.s.proc κ' l).v3 v' = some M'

/-- **Two sessions run on equal entries.** In each valid setting, all honest parties send a finalize vote in both sessions for sure,
and the output is no forgery. In `zeroTwo`, whose lots are 0, the output also passes with an honest vouch, for any two blocks of one
view. The reduction `toNumbered` carries this run to the game with leaves but for `2^-480`. -/
def UnnumberedTwice : Prop :=
  (∀ (G : Setting), G.Valid → ∀ (κ κ' : Fin G.U) (π : Plan G) (entries : Entries G) (v v' : Fin G.V) (M M' : Bytes)
    (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), κ ≠ κ' → Outline π → π.Entries entries → (entries v).isSome →
    (entries v').isSome → G.view M = G.global κ v → G.view M' = G.global κ' v' →
    let 𝒜 := plain (Coordinator.twice κ' v' M' κ π entries v M who bad)
    (∀ i, (𝒜 i).Calls Showing.Move.isHash (2 * G.K * G.D + G.N + 10)) ∧
    (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) (2 * G.N * (G.N + G.K + 8))) ∧
    Unnumbered.chance 𝒜 (fun e => Both κ κ' v v' M M' e ∧ ¬ e.Forged) = 1) ∧
  ∃ π entries v who bad, (∃ M M', M ≠ M' ∧ ∀ κ, zeroTwo.view M = zeroTwo.global κ v ∧ zeroTwo.view M' = zeroTwo.global κ v) ∧
    ∀ κ κ' M M', κ ≠ κ' → zeroTwo.view M = zeroTwo.global κ v → zeroTwo.view M' = zeroTwo.global κ' v →
    let 𝒜 : Showing.Adversary zeroTwo := plain (Coordinator.twice κ' v M' κ π entries v M who bad)
    Unnumbered.chance 𝒜 (fun e => e.Passed ∧ Both κ κ' v v M M' e) = 1 ∧
    1 - 1 / 2 ^ 480 ≤ Showing.chance (Unnumbered.toNumbered 𝒜) fun e => e.Passed ∧ Both κ κ' v v M M' e

/-! ## Proofs -/
theorem unshift_ents (κ : Fin G.U) (entries : Entries G) : unshift (G.ents κ entries) = Unnumbered.ents entries := by
  rw [← Unnumbered.shift_ents]
  generalize he : Unnumbered.ents entries = e
  have big : ∀ k n, e k n ≠ none → k < G.K := fun k n h => by
    rw [← he, Unnumbered.ents] at h
    split_ifs at h with c
    · by_contra q
      have : G.K * G.L ≤ k * G.L := Nat.mul_le_mul_right _ (not_lt.1 q)
      simp only [Setting.V] at c; omega
    · exact absurd rfl h
  have back : ∀ k, Unnumbered.shift κ e (κ * G.K + k) = e k := fun k => by
    simp only [Unnumbered.shift, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  funext k
  unfold unshift Setting.owner
  split_ifs with h
  · obtain ⟨n, hn⟩ := Nat.find_spec h
    generalize Nat.find h = j at hn
    have : j / G.K = κ := by
      unfold Unnumbered.shift at hn
      split_ifs at hn with c
      · have := big _ _ hn
        exact Nat.div_eq_of_lt_le c (by rw [Nat.add_mul]; omega)
      · exact absurd rfl hn
    rw [this, back]
  · funext n
    push_neg at h
    rw [h, ← back, h]
/-- The same change at the oracles. -/
def strip : (z : Point G) → O G z.Ans
  | .g (.table y e) => read (.g (.table y (unshift e)))
  | z => read z
def stripped (g : Oracles G) : Oracles G
  | .g (.table y e) => g (.g (.table y (unshift e)))
  | z => g z
theorem strip_quiet {z : Point G} (h : Unnumbered.markedB z = false) : strip z = read z := by
  rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
  cases z <;> first | rfl | cases h
theorem fixed_strip (g : Oracles G) (z : Point G) : fixed g (strip z) = .pure (stripped g z) := by
  rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
  cases z <;> rfl
theorem via_strip {p : O G α} (h : p.Calls Unnumbered.markedB 0) : p.via strip = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih =>
    have hz : Unnumbered.markedB z = false := by
      have := h.1
      cases e : Unnumbered.markedB z <;> simp_all
    have hk : ∀ r, (k r).via strip = k r := fun r => ih r (by simpa using h.2 r)
    show (strip z).bind (fun r => (k r).via strip) = _
    rw [strip_quiet hz, funext hk]; rfl

theorem host_plain (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (s : State G) :
    (plainMove x).serve (Unnumbered.host a sk) s = Showing.up (((host a x s).via (below sk)).via strip) := by
  have quiet : ∀ x : Move G, Unnumbered.host a sk (.base x) s = Showing.host a sk (.base x) s →
      ((host a x s).via (below sk)).Calls Unnumbered.markedB 0 →
      (call (Showing.Move.base x) : Prog _ Showing.Move.Reply _).serve (Unnumbered.host a sk) s =
        Showing.up (((host a x s).via (below sk)).via strip) := fun x e h => by
    rw [serve_call, via_strip h, e]; rfl
  rcases x with z | ⟨κ, i, sub⟩ | ⟨κ, l, y⟩ | ⟨i, m⟩
  · rcases z with _ | z | _ | _ | _ | ⟨κ, i, l⟩ | _ | _ | _ | _ | _ <;> try rfl
    · cases z <;> rfl
    · refine quiet _ rfl ?_
      simp only [host, via_ite, via_map, via_pure, via_call, below]
      exact Count.calls0_ite (Count.calls0_map (Unnumbered.read_quiet rfl)) (Prog.Calls.pure _ _)
  · rfl
  · have e : (host a (.ask κ l y) s).via (below sk) = if l ∈ G.C then pure (none, s) else act s κ l a y := by
      rw [host, via_ite, via_via]
      exact congrArg _ (via_self _)
    by_cases hy : Unnumbered.Ask.isTable y
    · cases y <;> try exact hy.elim
      rename_i entries extra
      rw [e]
      refine (serve_call _ _ _).trans ?_
      by_cases hl : l ∈ G.C
      · rw [if_pos hl]; exact if_pos hl
      · rw [if_neg hl]; refine (if_neg hl).trans (congrArg _ ?_)
        simp only [Unnumbered.table, act]
        rw [← unshift_ents κ entries]
        rcases (s.proc κ l).plan with _ | π
        · rfl
        · dsimp only
          rw [via_ite]; rfl
    · refine quiet _ (by cases y <;> first | rfl | exact absurd trivial hy) ?_
      rw [e]
      exact Count.calls0_ite (Prog.Calls.pure _ _) (Unnumbered.act_quiet s κ l a y hy)
  · refine quiet _ rfl ?_
    simp only [host, via_ite, via_map, via_pure, via_call, below]
    exact Count.calls0_ite (Count.calls0_map (Unnumbered.onH_quiet _)) (Prog.Calls.pure _ _)

theorem game_plain (𝒜 : Adversary G) : Unnumbered.game (plain 𝒜) = Showing.up ((game 𝒜).via strip) := by
  have k : (each G.N fun _ => G.Γ.keygen.via fun x => (read (.h x) : O G Out)).via strip =
      each G.N fun _ => G.Γ.keygen.via fun x => (read (.h x) : O G Out) :=
    via_strip (Count.calls0_each fun _ => Unnumbered.onH_quiet _)
  have p : ∀ a pub F, (passes (G := G) a pub F).via strip = passes a pub F := fun a pub F =>
    via_strip (Unnumbered.passes_quiet a pub F)
  simp only [Unnumbered.game, game, play, plain, serve_via, host_plain, Showing.up, via_bind, via_sample, via_pure,
    via_serve, k, p]

theorem sure_plain {𝒜 : Adversary G} {E : Ending G → Prop} (h : ∀ g : Oracles G, ∀ e ∈ (fixed g (game 𝒜)).support, E e) :
    Unnumbered.chance (plain 𝒜) E = 1 := by
  have e : (fun _ => none : Showing.RTab G) = Showing.tab (fun _ => none) (fun _ => none) fun _ => none :=
    funext fun z => by cases z <;> rfl
  have : Unnumbered.chance (plain 𝒜) E = (lazy Point.law (E <$> (game 𝒜).via strip) (fun _ => none) True).toReal := by
    rw [Unnumbered.chance, game_plain, Showing.lazy_true, Showing.lazy_true, e, Showing.val, Showing.val, mean_lawWith_map,
      mean_lawWith_map, Showing.law_up, mean_map]
  rw [this]
  refine ShortLived.Witness.sure _ fun g => ?_
  rw [ShortLived.Witness.fixed_map, fixed_via' g (fixed_strip g)]
  ext x
  rw [← PMF.bind_const (fixed (stripped g) (game 𝒜)) (.pure True), PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun e => ?_
  by_cases c : e ∈ (fixed (stripped g) (game 𝒜)).support
  · rw [eq_true (h _ e c)]
  · rw [(PMF.apply_eq_zero_iff _ _).2 c, zero_mul, zero_mul]
theorem plain_calls {𝒜 : Adversary G} {a b : ℕ} (h₁ : ∀ i, (𝒜 i).Calls Move.isHash a)
    (h₂ : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) b) : (∀ i, (plain 𝒜 i).Calls Showing.Move.isHash a) ∧
    ∀ i, (plain 𝒜 i).Calls (fun x => !Showing.Move.isHash x) b := by
  have one : ∀ (o : Showing.Move G → Bool) (o' : Move G → Bool), (∀ x, o (.base x) = o' x) →
      (∀ y e e', o' (.call (.g (.table y e))) = o' (.call (.g (.table y e')))) →
      ∀ x, (plainMove x).Calls o (1 * (o' x).toNat) := fun o o' e e' x => by
    rw [Nat.one_mul]
    rcases x with z | _ | _ | _
    · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact e _ ▸ Prog.Calls.call _
      cases z <;> first | exact e _ ▸ Prog.Calls.call _ | (rw [e', ← e]; exact Prog.Calls.call _)
    all_goals exact e _ ▸ Prog.Calls.call _
  exact ⟨fun i => by simpa [plain] using Prog.Calls.via (k := 1) (one _ _ (fun _ => rfl) fun _ _ _ => rfl) (h₁ i),
    fun i => by simpa [plain] using Prog.Calls.via (k := 1) (one _ _ (fun _ => rfl) fun _ _ _ => rfl) (h₂ i)⟩

theorem unnumbered_twice : UnnumberedTwice := by
  refine ⟨fun G hG κ κ' π entries v v' M M' who bad hκ ho he hv hv' hM hM' => ?_, ?_⟩
  · obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨⟨n', w1'⟩, hv'⟩ := Option.isSome_iff_exists.1 hv'
    refine ⟨(plain_calls twice_hash twice_other).1, (plain_calls twice_hash twice_other).2, sure_plain fun g e h => ?_⟩
    obtain ⟨b, hb, h⟩ := twice_ends hG hκ ho he hv hv' hM hM' g h
    exact ⟨⟨h.block, fun l hl => ⟨h.voted hl, h.before hκ hb hl⟩⟩, h.no_forgery hG hM⟩
  obtain ⟨π, ent, v, who, -, -, -, blocks, ends⟩ := zeroTwo_run
  refine ⟨π, ent, v, who, none, blocks, fun κ κ' M M' hκ hM hM' => ?_⟩
  have h1 : Unnumbered.chance (plain (Coordinator.twice κ' v M' κ π ent v M who none))
      (fun e => e.Passed ∧ Both κ κ' v v M M' e) = 1 := sure_plain (ends κ κ' M M' hκ hM hM')
  have c := plain_calls (twice_hash (κ := κ) (κ' := κ') (π := π) (entries := ent) (v := v) (v' := v) (M := M) (M' := M')
    (who := who) (bad := none)) twice_other
  have h2 := (Unnumbered.reduces zeroTwo _ _ _ c.1 c.2).1 fun e => e.Passed ∧ Both κ κ' v v M M' e
  have hD : zeroTwo.D = 9 := design_D (U := 2) (K := 1) (pre := []) (first := fun _ => 0)
  have hK : zeroTwo.K = 1 := rfl
  have hN : zeroTwo.N = 25 := rfl
  have small : ((2 * zeroTwo.K * zeroTwo.D + zeroTwo.N + 10 + 2 * zeroTwo.N * (zeroTwo.N + zeroTwo.K + 8) : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤
      1 / 2 ^ 480 := by rw [hD, hK, hN]; norm_num
  rw [h1] at h2
  exact ⟨h1, by linarith⟩
end Freshet.Dealing.Witness
