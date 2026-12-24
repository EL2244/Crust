import KeyMoves.Proof.EngineMailBare
import KeyMoves.Proof.EngineMailCells
import MoulinTables.Proof.Engine.Normal
import SeedEngine.Keyed.Proof.Base

/-! # One working key: streams as cells of one table, or drawn at the start -/
noncomputable section
namespace KeyMoves.OnEngine
namespace Mail
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinTables MoulinTables.Wire MoulinTables.Run
open MoulinTables.Run.Frame hiding under
open MoulinTables.Run.Normal (keeps_inl keeps_inr mean_aside)
open MoulinCores (coupled_maps coupled_binds coupled_seq coupled_unif)
open SeedEngine.Keyed.Proof (tableEquiv)
open scoped ENNReal

theorem coupled_support {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} {P : α → Prop} (c : Coupled Rel 1 0 p p') (h : ∀ a ∈ p.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 p p' := fun F F' h1 hF =>
  (mean_congr p fun a ha => (if_pos (h a ha)).symm).trans_le (c (fun a => if P a then F a else 0) F'
    (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by split_ifs with e; exacts [hF a b ⟨r, e⟩, zero_le])
theorem engine_hid {G : SeedEngine.Setting} [G.Chosen] (X : G.Profile) (c : G.Call) (s : G.Real) : Leaves (fun r => r.2.hid = s.hid) (engine X c s) := by
  cases c <;> simp only [engine] <;>
    repeat' first | exact rfl | exact Keyed.Proof.Ends.map _ fun _ => rfl | split | refine Keyed.Proof.Ends.seq _ fun _ => ?_

variable (tm : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) {α : Type}
abbrev LowCall := (tm.G.Call ⊕ Bytes) ⊕ Wire.Table tm.F.R
abbrev LowAns : LowCall tm → Type := Two (Two (Call.Ans tm.G) fun _ => Out) Wire.Table.Val
def lowL : (c : LowCall tm) → tm.G.Real → tm.OwnCode (LowAns tm c × tm.G.Real)
  | .inl (.inl c), e => (engine tm.X.profile c e).via fun z => tm.own (.inl (.inl z))
  | .inl (.inr z), e => pure (g z, e)
  | .inr (.pads l), e => (·, e) <$> gather 0 (fun a => tm.own (.inr (.pad l a))) univ.toList
  | .inr z, e => (·, e) <$> tm.own (.inl (.inr z))
def hidden : tm.OwnCode tm.G.Answers := gather (Classical.arbitrary _) (fun u => tm.own (.inr (.engine u))) univ.toList
def rounds : tm.OwnCode (tm.F.Dg × tm.G.Sets → tm.F.Index → Fp) := gather 0 (fun y => tm.own (.inr (.round y.1 y.2))) univ.toList
theorem stepMail_eq (x s) : tm.stepMail Q key g x s = hidden tm >>= fun hid => rounds tm >>= fun υ => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (tm.host Q key (tm.F.mailPorts tm.C tm.C') true (fun rid U => (tm.turned (hid, υ)).2 (rid, U)) x s.1).serve (lowL tm g)
      { s.2 with hid := (tm.turned (hid, υ)).1.table } := rfl
theorem turned_turned : Involutive tm.turned := by
  rintro ⟨a, b⟩
  refine Prod.ext (funext fun u => ?_) (funext fun ⟨rid, U⟩ => ?_)
  · cases u <;> try rfl
    simp only [Team.turned]; split_ifs <;> rfl
  · simp only [Team.turned]; split_ifs <;> rfl
def lowR := under (fun c s => lawWith (under (ro (Hash.law tm.G)) (engine tm.X.profile)) (fixH g c) s) (keeps (Wire.Table.law (R := tm.F.R)))
/-- The cells of labels hold the drawn values, and all other cells agree. -/
structure Tabs (hid : tm.G.Answers) (υ : tm.F.Dg × tm.G.Sets → tm.F.Index → Fp) (T : Common.Tab (Team.Own.Val tm))
    (W : Common.Tab (Wire.Table.Val (R := tm.F.R))) (H : Common.Tab (Hash.Ans tm.G)) : Prop where
  hid : ∀ u, T (.inr (.engine u)) = some (hid u)
  rounds : ∀ y : tm.F.Dg × tm.G.Sets, T (.inr (.round y.1 y.2)) = some (υ y)
  hash : ∀ z, T (.inl (.inl z)) = H z
  wire : ∀ z, (∀ l, z ≠ .pads l) → T (.inl (.inr z)) = W z
  pads : ∀ l, (W (.pads l) = none ∧ ∀ a, T (.inr (.pad l a)) = none) ∨ ∃ v, W (.pads l) = some v ∧ ∀ a, T (.inr (.pad l a)) = some (v a)
variable {tm}
theorem Tabs.other {hid υ T W H T' W'} (t : Tabs tm hid υ T W H) {z : Wire.Table tm.F.R} (hz : ∀ l, z ≠ .pads l)
    (a : ∀ y, y ≠ .inl (.inr z) → T' y = T y) (b : ∀ y, y ≠ z → W' y = W y) (c : T' (.inl (.inr z)) = W' z) : Tabs tm hid υ T' W' H :=
  ⟨fun u => (a _ (by nofun)).trans (t.hid u), fun y => (a _ (by nofun)).trans (t.rounds y), fun y => (a _ (by nofun)).trans (t.hash y), fun y hy => by
    by_cases e : y = z
    exacts [e ▸ c, (a _ (by simpa using e)).trans ((t.wire y hy).trans (b y e).symm)],
    fun l => by
      have o (c) : T' (.inr (.pad l c)) = T (.inr (.pad l c)) := a _ nofun
      simpa only [o, b _ (hz l).symm] using t.pads l⟩
variable (tm)
theorem low_sim (hid υ) (tb : tm.G.Table) : MoulinCores.Sim (fun (a : tm.G.Real × _) (b : _ × tm.G.Real × _) => a.1 = b.2.1 ∧ a.1.hid = tb ∧ Tabs tm hid υ a.2 b.1 b.2.2)
    (under (ro (Team.Own.law tm)) (lowL tm g)) (lowR tm g) := by
  rintro c ⟨e, T⟩ ⟨W, e', H⟩ ⟨he', he, t⟩
  dsimp only at he' he t
  subst he'
  have other (z : Wire.Table tm.F.R) (hz : ∀ l, z ≠ .pads l) : Coupled (fun r r' => r.1 = r'.1 ∧ Tabs tm hid υ r.2 r'.2 H) 1 0
      (ro (Team.Own.law tm) (.inl (.inr z)) T) (ro Wire.Table.law z W) := by
    rcases c : W z with _ | v
    · rw [ro_none _ ((t.wire z hz).trans c), ro_none _ c]
      exact coupled_maps _ fun v _ => ⟨rfl, t.other hz (fun _ d => Cells.tab_ne T d _) (fun _ d => Cells.tab_ne W d _) (by simp only [update_self])⟩
    · rw [ro_some _ ((t.wire z hz).trans c), ro_some _ c]
      exact Coupled.pure ⟨rfl, t⟩
  rcases c with (c | z) | z
  · rw [lowR, keeps_inl]
    simp only [fixH, lawWith_call, under, PMF.map_comp]
    refine Coupled.map ((coupled_support (Cells.embed (Team.Own.law tm) (fun z => .inl (.inl z)) (fun _ _ e => by simpa using e) (engine tm.X.profile c e) t.hash)
      (lawWith_leaves (Keyed.Proof.Ends.via (engine_hid _ c e) _) T)).mono (fun r r' d => ?_) le_rfl le_rfl)
    obtain ⟨⟨d₁, d₂, d₃⟩, d₄⟩ := d
    exact ⟨congrArg Prod.fst d₁, congrArg Prod.snd d₁, d₄.trans he, fun u => (d₃ _ (by nofun)).trans (t.hid u), fun y => (d₃ _ (by nofun)).trans (t.rounds y), d₂,
      fun z hz => (d₃ _ (by nofun)).trans (t.wire z hz), fun l => by
        have o (c) : r.2 (.inr (.pad l c)) = T (.inr (.pad l c)) := d₃ _ nofun
        simpa only [comp_apply, o] using t.pads l⟩
  · rw [lowR, keeps_inl]
    simp only [fixH, under, lowL, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, he, t⟩
  · rw [lowR, keeps_inr]
    cases z
    case pads l =>
      simp only [under, lowL, lawWith_map, PMF.map_comp]
      refine Coupled.map ?_
      rcases t.pads l with ⟨a, b⟩ | ⟨v, a, b⟩
      · have fresh : Coupled (fun r v => r.1 = v ∧ (∀ i, r.2 (.inr (.pad l i)) = some (v i)) ∧ ∀ y, (∀ i, y ≠ .inr (.pad l i)) → r.2 y = T y) 1 0
            (lawWith (ro (Team.Own.law tm)) (gather 0 (fun a => tm.own (.inr (.pad l a))) univ.toList) T) (Wire.Table.law (.pads l)) := by
          cases l <;> exact @Cells.gather_new _ _ _ (Team.Own.law tm) (fun a => .inr (.pad _ a)) 0 (_) (fun _ => ⟨0⟩) (_) _ (fun _ _ e => by cases e; rfl) (fun _ => rfl) T b
        rw [ro_none _ a, ← PMF.map_id (lawWith ..)]
        refine Coupled.map (fresh.mono (fun r v d => ?_) le_rfl le_rfl)
        obtain ⟨d₁, d₂, d₃⟩ := d
        refine ⟨d₁, rfl, he, fun u => (d₃ _ (by nofun)).trans (t.hid u), fun y => (d₃ _ (by nofun)).trans (t.rounds y), fun z => (d₃ _ (by nofun)).trans (t.hash z),
          fun z hz => (d₃ _ (by nofun)).trans ((t.wire z hz).trans (update_of_ne (hz l) _ _).symm), fun l' => ?_⟩
        by_cases c : l' = l
        · subst c; exact .inr ⟨v, by simp only [update_self], d₂⟩
        · have o (a) : r.2 (.inr (.pad l' a)) = T (.inr (.pad l' a)) := d₃ _ fun _ e => c (by cases e; rfl)
          simpa only [id, comp_apply, o, update_of_ne (fun e => c (Wire.Table.pads.inj e))] using t.pads l'
      · rw [ro_some _ a]
        erw [Cells.gather_all (Team.Own.law tm) (fun a => .inr (.pad l a)) 0 b]
        exact Coupled.pure ⟨rfl, rfl, he, t⟩
    all_goals
      simp only [under, lowL, lawWith_map, PMF.map_comp, Team.own, lawWith_call]
      rename_i z
    exacts [Coupled.map ((other (.hash z) nofun).mono (fun _ _ d => ⟨d.1, rfl, he, d.2⟩) le_rfl le_rfl),
      Coupled.map ((other (.coinKeys z) nofun).mono (fun _ _ d => ⟨d.1, rfl, he, d.2⟩) le_rfl le_rfl),
      Coupled.map ((other (.kitKeys z) nofun).mono (fun _ _ d => ⟨d.1, rfl, he, d.2⟩) le_rfl le_rfl)]
theorem top_sim (hid υ) : MoulinCores.Sim (fun (a : (tm.F.Home × tm.G.Real) × _) (b : tm.F.Home × _ × tm.G.Real × _) =>
      a.1.1 = b.1 ∧ b.2.2.1 = { a.1.2 with hid := (tm.turned (hid, υ)).1.table } ∧ Tabs tm hid υ a.2 b.2.1 b.2.2.2)
    (under (ro (Team.Own.law tm)) (tm.stepMail Q key g))
    (under (lowR tm g) (tm.host Q key (tm.F.mailPorts tm.C tm.C') true fun rid U => (tm.turned (hid, υ)).2 (rid, U))) := by
  rintro x ⟨⟨h, e⟩, T⟩ ⟨h', W, e', H⟩ ⟨a, b, t⟩
  dsimp only at a b t
  subst a b
  have a : lawWith (ro (Team.Own.law tm)) (hidden tm) T = .pure (hid, T) := Cells.gather_all (Team.Own.law tm) (fun u => .inr (.engine u)) _ t.hid
  have b : lawWith (ro (Team.Own.law tm)) (rounds tm) T = .pure (υ, T) :=
    Cells.gather_all (Team.Own.law tm) (fun y : tm.F.Dg × tm.G.Sets => .inr (.round y.1 y.2)) _ t.rounds
  simp only [under, stepMail_eq, lawWith_seq, a, b, PMF.pure_bind, lawWith_map, lawWith_serve, PMF.map_comp]
  refine Coupled.map (((low_sim tm g hid υ (tm.turned (hid, υ)).1.table).run _ (s := ({ e with hid := (tm.turned (hid, υ)).1.table }, T))
    (t := (W, { e with hid := (tm.turned (hid, υ)).1.table }, H)) ⟨rfl, rfl, t⟩).mono
    (fun r r' d => ?_) le_rfl le_rfl)
  obtain ⟨d₁, d₂, d₃, d₄⟩ := d
  exact ⟨congrArg Prod.fst d₁, congrArg Prod.snd d₁, by simp only [comp_apply, ← d₂, ← d₃], d₄⟩
end Mail
open Common Finset Function Classical SeedEngine SeedEngine.Setting Mail
open MoulinTables.Run.Normal (mean_aside)
open MoulinCores (coupled_seq coupled_unif)

theorem mailNormal : MailNormal := fun tm Q key g α P φ => by
  let ν := Team.Own.law tm
  have l : one (tm.envMail Q key g) (·.1.1.desk.book.signed) P φ = mean (lawWith (ro ν) (hidden tm) fun _ => none) fun a =>
      mean (lawWith (ro ν) (rounds tm) a.2) fun b => mean (lawWith (under (ro ν) (tm.stepMail Q key g)) P (tm.firstMail, b.2)) fun r =>
        ind (φ r.1 r.2.1.1.desk.book.signed) := by
    have e := congrArg (mean · fun r => ind (φ r.1 r.2.1.desk.book.signed)) ((MoulinCores.Blur.ignored (ν := ν) (hidden tm >>= fun _ => rounds tm)
      (P.serve (tm.stepMail Q key g) tm.firstMail) fun _ => none).symm)
    simp only [MoulinCores.Blur.lazy_ro, mean_map, bind_assoc, mean_lawWith_seq, mean_lawWith_serve] at e
    rw [one, PMF.pure_bind]; exact e
  have r : tm.onMail Q key g P φ = mean (unif tm.G.Table) fun h => mean (unif (tm.F.Dg → tm.F.Rounds)) fun υ =>
      mean (lawWith (under (lowR tm g) (tm.host Q key (tm.F.mailPorts tm.C tm.C') true υ)) P ({}, fun _ => none, Real.first h, fun _ => none)) fun r =>
        ind (φ r.1 r.2.1.desk.book.signed) := by
    rw [Team.onMail, Env.law_true]
    refine (mean_bind _ _ _).trans (congrArg _ (funext fun h => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_)))
    show mean (lawWith (under (ro (Hash.law tm.G)) (engine tm.X.profile)) _ (Real.first h, fun _ => none)) (fun r => ind r.1) = _
    rw [play_eq', lawWith_via, mean_aside, mean_lawWith_sample_seq]
    refine congrArg _ (funext fun υ => ?_)
    rw [mean_lawWith_seq, ← host_eq, mean_lawWith_serve]
    simp only [mean_lawWith_pure]; rfl
  have turn (Φ : tm.G.Table → (tm.F.Dg → tm.F.Rounds) → ENNReal) : (mean (unif tm.G.Table) fun h => mean (unif (tm.F.Dg → tm.F.Rounds)) (Φ h)) =
      mean (unif tm.G.Answers) fun a => mean (unif (tm.F.Dg × tm.G.Sets → tm.F.Index → MoulinTables.Fp)) fun b =>
        Φ (tm.turned (a, b)).1.table fun rid U => (tm.turned (a, b)).2 (rid, U) := by
    have e := mean_unif_equiv (turned_turned tm).toPerm fun x => Φ x.1.table fun rid U => x.2 (rid, U)
    rw [mean_unif_prod, mean_unif_prod] at e
    refine Eq.trans ?_ e.symm
    have eq {a b : Type} [Fintype a] [Nonempty a] [Fintype b] [Nonempty b] (e : a ≃ b) (φ : b → ENNReal) : mean (unif b) φ = mean (unif a) fun x => φ (e x) := by
      rw [← unif_map_equiv e, mean_map]
    exact (eq (Keyed.Proof.tableEquiv (G := tm.G)) _).trans (congrArg _ (funext fun a => eq (Equiv.curry ..) _))
  rw [l, r, turn]
  have c₁ := (Cells.gather_new ν (fun u => .inr (.engine u)) (Classical.arbitrary tm.G.Answers) (fun _ _ e => by simpa using e) (fun _ => rfl)
    (T := fun _ => none) fun _ => rfl)
  refine Cells.mean_le c₁ rfl rfl (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rintro ⟨hid, T⟩ _ ⟨rfl, a₁, a₂⟩
  have c₂ := (Cells.gather_new ν (fun y : tm.F.Dg × tm.G.Sets => .inr (.round y.1 y.2)) 0 (fun _ _ e => Prod.ext_iff.2 (by simpa using e)) (fun _ => rfl)
    (T := T) fun _ => a₂ _ (by nofun))
  refine Cells.mean_le c₂ rfl rfl (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rintro ⟨υ, T'⟩ _ ⟨rfl, b₁, b₂⟩
  have o (y) (h : ∀ u, y ≠ .inr (.engine u)) (h' : ∀ rid U, y ≠ .inr (.round rid U)) : T' y = none := (b₂ y fun _ => h' _ _).trans (a₂ y h)
  refine Cells.mean_le ((top_sim tm Q key g hid υ).run P (s := (tm.firstMail, T')) (t := ({}, fun _ => none, Real.first (tm.turned (hid, υ)).1.table, fun _ => none))
    ⟨rfl, rfl, fun u => (b₂ _ (by nofun)).trans (a₁ u), b₁, fun _ => o _ (by nofun) (by nofun), fun _ _ => o _ (by nofun) (by nofun), fun _ => .inl ⟨rfl, fun _ => o _ (by nofun) (by nofun)⟩⟩)
    rfl rfl (fun _ => ind_le_one _) fun a b e => ?_
  rw [e.1, e.2.1]

end KeyMoves.OnEngine
