import SeedEngine.Specified.Witness.JoinControls
import SeedEngine.Specified.Main
/-! # The call for time above a set-up -/
noncomputable section
namespace SeedEngine.Specified.Witness.Joining
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (asks)
open Setup.Setting (Serves Gate idealWith)
open Setup.Proof Setup.Proof.Stored
open Setup.Proof.Feed (Reader mem_leaves)
open Proof.Join
open Keyed.Proof (Ends.bind Ends.seq Ends.via Ends.map)
open scoped ENNReal

section General
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X : E.Profile) (I : Intake E)
  {B Q : Type} {RB : B → Type} {R : Q → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)

/-- **The call is handed on.** The code between the levels passes a call for time to the honest parties. For a label that is due they answer with what
time shows of the stream that the party reads from its admitted run. -/
theorem clock_live (i n u) (t : Gate E P) (hash stored) (s : E.Real) (a : Stage E) (h : realStage s i n = some a) (d : a.Due i u) :
    gate (RB := RB) T (.inr (.clock i n u)) t = .ask (.inr (.clock i n u t.runs)) (fun v => .ret (v, t)) ∧
    parties (S := S) (P := P) (Q := Q) (R := R) X I hash stored (.clock i n u t.runs) s =
      (fun w : S.long.Raw u => (some (S.shown a.prog u w), s)) <$>
        stream S hash (fun j l => (t.runs j).elim (pure (Classical.arbitrary _)) (stored j · l)) i (.inl u) := by
  refine ⟨rfl, ?_⟩
  simp only [parties, clocked, h, if_pos d, Functor.map_map]

variable {X} {i v : E.H} {priv : E.Priv}
/-- A start that fits leaves the run at its first stage. -/
theorem start_stage {x y} {s : E.Real} (hy : X.parse x = some y)
    (fit : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i)) :
    Common.Leaves (fun r => ∃ a, r.1 = some a ∧ realStage r.2 i (s.count i) = some ⟨y.prog, a.1, a.1⟩) (asks X (.start i x priv) s) := by
  simp only [asks]
  refine Ends.bind (P := fun o => ∃ a, o.1 = some a ∧ realStage o.2 i (s.count i) = some ⟨y.prog, a.1, a.1⟩) (Ends.via ?_ _) ?_
  · simp only [Setting.engine, hy, if_pos fit]
    exact Ends.seq _ fun rid => ⟨_, rfl, by simp [realStage, Setting.put, Setting.View.now]⟩
  rintro ⟨_, s'⟩ ⟨⟨rid, m⟩, rfl, st⟩
  simp only [hy]
  exact Ends.seq _ fun _ => ⟨_, rfl, st⟩

/-- Party `i` draws a salt and starts on the input `name` of this salt. The environment asks for time before the start, under any label `u₀`, and after it, for the
MAC toward `v`. The event is that the first call gives nothing and the second gives a value. -/
def timing (i v : E.H) (z : Y.Beside) (name : Option E.Dg → E.Name) (priv : E.Priv) (u₀ : E.Use) : Joint S P B RB Prop :=
  .ask (.inr (.draw i fun _ => z)) fun a : Option E.Dg => .ask (.inr (.clock i 1 u₀)) fun c₀ : Option S.Shown =>
    .ask (.inr (.run (.start i (name a) priv))) fun r : Option (E.Dg × (E.H → E.Mac)) =>
      .ask (.inr (.clock i 1 (.join ((r.map Prod.fst).getD (Classical.arbitrary _)) i v))) fun c : Option S.Shown => .ret (c₀ = none ∧ c.isSome)

variable {z : Y.Beside} {name : Option E.Dg → E.Name} {u₀ : E.Use} {t : Gate E P} {m : P.Id}
theorem timing_left (e : t.runs i = some m) (hi : i ∉ E.corrupt) (hv : v ≠ i)
    (fit : ∀ d, ∃ y, X.parse (name (some d)) = some y ∧ ∀ f s, y.Fits i (some d) priv f s)
    (rd : Reader E S.short P) (u : Stored.Draws P) (y : Below Y Z) (known : y.1.known.isSome) (zero : y.1.count i = 0) (idle : y.1.runs i 1 = .unused) :
    mean (lawWith (under (midL X I opens Z rd u) (gate T)) (timing i v z name priv u₀) (t, y)) (fun r => ind r.1) = 1 := by
  have a : gate (RB := RB) T (.inr (.draw i fun _ => z)) t = .ask (.inr (.draw i z)) fun r => .ret (r, t) := if_pos (by simp [e])
  have b (w) : gate (RB := RB) T (.inr (.clock i 1 w)) t = .ask (.inr (.clock i 1 w t.runs)) fun r => .ret (r, t) := rfl
  have c (x) : gate (RB := RB) T (.inr (.run (.start i x priv))) t = .ask (.inr (.run (.start i x priv) t.runs)) fun r => .ret (r, t) := rfl
  simp only [timing, lawWith, under, a, b, c, mean_bind, mean_map, mean_pure, midL_down]
  refine (mean_congr _ fun r₁ h₁ => ?_).trans (mean_const _ 1)
  obtain ⟨d, e₁, e₂, e₃, e₄⟩ : ∃ d, r₁.1.1 = some d ∧ r₁.1.2.salt i = some d ∧ r₁.1.2.count i = 1 ∧ r₁.1.2.runs i 1 = .unused := by
    refine mem_leaves (P := fun r : Option E.Dg × E.Real => ∃ d, r.1 = some d ∧ r.2.salt i = some d ∧ r.2.count i = 1 ∧ r.2.runs i 1 = .unused)
      ?_ r₁ h₁
    rw [code, salted, if_pos ⟨hi, known⟩]
    exact fun _ d => ⟨d, rfl, update_self .., (update_self ..).trans (by rw [zero]), idle⟩
  refine (mean_congr _ fun r₂ h₂ => ?_).trans (mean_const _ 1)
  obtain ⟨f₁, f₂⟩ : r₂.1.1 = none ∧ r₂.1.2 = r₁.1.2 := by
    refine mem_leaves (P := fun r : Option S.Shown × E.Real => r.1 = none ∧ r.2 = r₁.1.2) ?_ r₂ h₂
    simp only [code, realStage, e₄, clocked]
    exact ⟨rfl, rfl⟩
  refine (mean_congr _ fun r₃ h₃ => ?_).trans (mean_const _ 1)
  obtain ⟨q, hq, f⟩ := fit d
  obtain ⟨o, g₁, g₂⟩ : ∃ o, r₃.1.1 = some o ∧ realStage r₃.1.2 i 1 = some ⟨q.prog, o.1, o.1⟩ := by
    refine mem_leaves (P := fun r : Option (E.Dg × (E.H → E.Mac)) × E.Real => ∃ o, r.1 = some o ∧ realStage r.2 i 1 = some ⟨q.prog, o.1, o.1⟩)
      ?_ r₃ h₃
    rw [code_run X I (by rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)), f₂, ← e₃]
    exact Ends.via (start_stage (by rw [e₁]; exact hq) (by rw [e₂]; exact f ..)) _
  refine (mean_congr _ fun r₄ h₄ => ind_pos ⟨f₁, ?_⟩).trans (mean_const _ 1)
  refine mem_leaves (P := fun r : Option S.Shown × E.Real => r.1.isSome) ?_ r₄ h₄
  have due : Stage.Due ⟨q.prog, o.1, o.1⟩ i (.join o.1 i v) := ⟨Keyed.Proof.has_pair hv, rfl⟩
  simp only [code, g₁, g₂, Option.map_some, Option.getD_some, clocked, if_pos due, Functor.map_map]
  exact Ends.map _ fun _ => rfl
end General

/-- Holder 1 admits its run, starts a batch and is asked for time before and after the start. -/
def timed (u₀ : G.Use) : Player Prop := afterAdmission (timing (1 : Fin 4) (2 : Fin 4) () (fun a _ => a.getD 0) () u₀)

theorem timed_left (u₀) (rd : Reader G S.short P) (u : Stored.Draws P) :
    mean (lawWith (midL X I Sum.getLeft? hands rd u) (gatedWith (gate T) (timed u₀)) (start Y hands ()).2) (fun r => ind r.1) = 1 :=
  (admitting_left X I ind (fun _ _ => rfl) (fun _ _ _ => rfl) rd u kept_told trivial _).trans
    (timing_left T I _ _ once_self (by decide) (by decide)
      (fun _ => ⟨_, rfl, fun _ _ => ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩⟩) rd u _ rfl rfl rfl)

theorem timed_price : price Y X z ⟨0, 1, 1, 0, 1⟩ 0 3 < 1 / 2 ^ 120 + 1 / 2 ^ 128 := by
  refine priceAtSize G Y X 256 (.inl close.2.1) close.2.2.1 z _ 0 3 rfl le_rfl le_rfl (Nat.zero_le _) (by norm_num [z]) (by norm_num [z])
    ⟨?_, by norm_num, by norm_num, by norm_num, (by norm_num : 4 ≤ 2 ^ 32)⟩ (by norm_num) close.2.1.digest one_le_two ?_
  · show 0 + 0 + 1 + (2 + (Fintype.card (Fin 4) + 1) * parts 10) * 1 ≤ _
    rw [Fintype.card_fin, show parts 10 = 55 from rfl]; norm_num
  · exact (Fintype.card_subtype_le _).trans (by simp)

/-- **The call for time can be played above a set-up.** On four holders, with the ideal step as the set-up, the premises of the claim on this step hold. Time shows a constant here. The call
gives nothing before the start and a value after it, surely in the real world and but for `2⁻¹¹⁹` in the ideal world. -/
theorem clock_above (F : P.Dg → S.short.Fn) (u₀ : G.Use) :
    Premises S X M {G.plus} z ∧ Within G {G.plus} ∧ Counted (timed u₀) ⟨0, 1, 1, 0, 1⟩ 0 3 ∧
      (idealWith Sum.getLeft? hands).Pr (above T X I F (timed u₀)) = 1 ∧
      1 - 1 / 2 ^ 119 < goal T X I F Sum.getLeft? hands {G.plus} M (timed u₀) := by
  have within : Within G {G.plus} := fun U hU => mem_singleton.1 hU ▸ Subset.rfl
  have counted : Counted (timed u₀) ⟨0, 1, 1, 0, 1⟩ 0 3 := by
    refine counted_admitting ⟨⟨?_, ?_, ?_, ?_, fun _ _ r _ => ?_⟩, ?_, ?_⟩
    on_goal 5 =>
      cases r
      exacts [Nat.zero_le _, le_rfl]
    all_goals
      refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩ <;>
        simp [Top.mark, Act.mark, Act.hashes, Act.reads, Setting.Call.reads]
  have real : (idealWith Sum.getLeft? hands).Pr (above T X I F (timed u₀)) = 1 := by
    rw [Env.Pr, ← mean_ind_true]
    refine (congrArg ENNReal.toReal ((mean_aboveOf T X I F _ _ ind (gatedWith (gate T) _)).trans ?_)).trans ENNReal.toReal_one
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => timed_left u₀ _ u).trans (mean_const _ 1))
  have terms : |setTerms T X I F Sum.getLeft? hands {G.plus} (timed u₀)| ≤ 0 := by
    refine (terms_le T X I F _ _ _ (gatedWith (gate T) (timed u₀)) (lo := 1) (hi := 1) (by simp) fun D _ => ?_).trans_eq (sub_self _)
    rw [Set.Icc_self, Set.mem_singleton_iff]
    refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
    rw [mean_revealedOf]
    exact (mean_pure ..).trans ((mean_congr _ fun u _ => timed_left u₀ _ u).trans (mean_const _ 1))
  have cost := timed_price
  have a := (abs_le.1 (onStep G Y S P T X M _ z (premises (mem_singleton_self _)) within I F _ _ Sum.getLeft? hands _ _ 0 3 counted)).2
  have b : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 128 < 1 / 2 ^ 119 := by norm_num
  exact ⟨premises (mem_singleton_self _), within, counted, real, by linarith⟩

/-- **The event is not lost behind the layer.** It holds in the plain ideal world but for `2⁻¹¹⁸`. -/
theorem clock_carried [Nonempty S.short.Fn] (F : P.Dg → S.short.Fn) (u₀ : G.Use) :
    1 - 1 / 2 ^ 118 < (behind (S := S) X I {G.plus} (Classical.arbitrary _) (Setting.ideal X M)
      (beneath T F Sum.getLeft? hands (timed u₀)) True).toReal := by
  obtain ⟨pre, -, cnt, -, g⟩ := clock_above F u₀
  have a := (abs_le.1 (goalPlain G Y S P T X (fun x y e => (pre.profile.good x y e).1.shape) M {G.plus} z pre.suffices' pre.most I F _ _
    Sum.getLeft? hands (timed u₀) _ 0 3 cnt)).2
  have b := layerPrice G Y X z pre.reads.pos ⟨0, 1, 1, 0, 1⟩ 0 3
  have c := timed_price
  have d : (1 : ℝ) / 2 ^ 119 + (1 / 2 ^ 120 + 1 / 2 ^ 128) / 2 < 1 / 2 ^ 118 := by norm_num
  linarith

end SeedEngine.Specified.Witness.Joining
