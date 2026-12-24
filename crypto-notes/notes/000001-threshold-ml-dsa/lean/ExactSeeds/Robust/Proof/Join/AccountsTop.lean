import ExactSeeds.Robust.Proof.Join.AccountsLog
import RobustTools.Proof.Accounts
/-! The hop on accounts, from the invariants on books and trails. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting Veiling veil)
open SlotRuns.Proof (beside)
open SlotRuns.Proof.Hop (mean_aside quiet_bind bind_quiet)
open Robust.Proof.Acc (quiet_talk)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {α : Type} (B : J.Caller α)

theorem play_eq (F : α × J.State → ℝ≥0∞) : mean (play H a s B) F = mean (unif G.Streams) fun hid => mean (unif (J.E.Table × J.extra.Marks)) fun t =>
    mean (lawWith (under (low J) (Setup.host H a s hid (reads hid))) B (Setup.State.start J, lowStart J t)) fun r => F (r.1, r.2.1) := by
  simp only [play, Setup.batches, mean_bind, Env.mean_law, mean_lawWith_map, mean_lawWith_serve]
  refine mean_congr _ fun hid _ => mean_congr _ fun t _ => ?_
  refine ((mean_map ..).trans (mean_pure ..)).trans ((mean_aside ..).trans ?_)
  rw [mean_lawWith_serve]
  congr 3
  funext x w
  rcases x with (c | _) | z
  · rfl
  · simp only [beside, under, lawWith_pure, PMF.pure_map, low]
  · rfl
theorem plays_eq (μ : G.Streams) (F : α × J.State → ℝ≥0∞) : mean (J.extra.real J.X (plays H a s (reads μ) B)) F =
    mean (unif (J.E.Table × J.extra.Marks)) fun t =>
      mean (lawWith (under (lowB J) (quiet H a s (reads μ))) B (Quiet.start J, lowStart J t)) fun r => F (r.1, r.2.1.st) := by
  simp only [Extra.real, plays, mean_bind, Env.mean_law, mean_lawWith_map, mean_lawWith_serve]
  refine mean_congr _ fun t _ => ?_
  refine ((mean_map ..).trans (mean_pure ..)).trans ((mean_aside ..).trans ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]
  rfl

theorem talk_quiet {o : J.Inner → Bool} (h : ∀ r g e, o (.inr (.inr (.fold r g e))) = false) (S : J.accounts.Statement) {next}
    (hn : ∀ t, Prog.Calls o (next t) 0) (n g t) : (Checks.talk S folds next n g t).Calls o 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact quiet_bind (hn _) fun _ => quiet_bind (.call_zero (h ..) _) fun _ => .ite trivial (ih ..)
/-- The asks that may lead to a call on a summary. -/
def counted : J.Calls → Bool
  | .inl (.inr (.inr (.summary _))) | .inr (.account ..) | .inr (.answer ..) => true
  | _ => false
theorem caller_calls (μ : G.Streams) {n : ℕ} (h : B.Calls counted n) :
    ((B.serve (acting H a s μ) (Setup.State.start J)).serve (Accounting.ideal (G := J.accounts) folds) .start).Calls summing n := by
  have k : (B.serve (acting H a s μ) (Setup.State.start J)).Calls (Sum.elim summing fun _ => false) (1 * n) := by
    refine Prog.Calls.serve (fun x st => ?_) h _
    have zero (x : J.Inner) (e : summing x = false) : (inner x).Calls (Sum.elim summing fun _ => false) 0 :=
      Prog.Calls.call_zero (o := Sum.elim summing fun _ => false) (x := .inl x) e _
    have one (x : J.Inner) : (inner x).Calls (Sum.elim summing fun _ => false) 1 := .call_one _
    by_cases q : Special x
    · rcases special q with ⟨j, l, rfl⟩ | ⟨l, y, rfl⟩
      · refine .map ?_
        unfold account
        refine .ite (quiet_bind (zero _ rfl) fun g => ?_) trivial
        split
        · trivial
        · refine quiet_bind (quiet_bind (zero _ rfl) fun _ => .call_zero rfl _) fun t => ?_
          cases t
          exacts [trivial, bind_quiet (one _) fun _ => trivial]
      · exact .ite (bind_quiet (one _) fun _ => .ite (quiet_bind (zero _ rfl) fun _ => .map (.call_zero rfl _)) trivial) trivial
    rw [acting_plain q]
    by_cases c : counted x = true
    · obtain ⟨y, rfl⟩ : ∃ y, x = .inl (.inr (.inr (.summary y))) := by
        rcases x with (_ | _ | z) | x
        · cases c
        · cases c
        · cases z <;> first | exact ⟨_, rfl⟩ | cases c
        · cases x <;> first | exact (q trivial).elim | cases c
      exact ⟨le_rfl, fun _ => trivial⟩
    · refine (Prog.Calls.via (o := summing) (k := 1) (m := 0) (g := inner) (o' := Sum.elim summing fun _ => false)
        (fun z => (Prog.Calls.call _).mono (by simp)) (host_quiet (fun _ => rfl) (fun _ => rfl) q ?_)).mono (Nat.zero_le _)
      rintro z rfl
      cases z <;> first | rfl | exact absurd rfl c
  refine (Prog.Calls.serve (k := 1) (fun x L => ?_) k _).mono (by omega)
  rcases x with z | _ | _
  · exact .map ((Prog.Calls.call _).mono (by simp))
  · exact quiet_bind (talk_quiet (fun _ _ _ => rfl) _ (fun _ => .sample _ _) ..) fun _ => trivial
  · exact .sample_bind fun _ => trivial

theorem hop_one (fit : J.Fits a.2) (fits : G.Fits) (μ : G.Streams) (hb : Books J H a s μ) (ht : Trails J H a s μ fits) (t) {n : ℕ}
    (calls : B.Calls counted n) (F : α × J.State → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    (mean (unif (G.accounts.Masks × G.accounts.veils.Table)) fun v => mean (lawWith (under (low J)
      (Setup.host H a s (tab μ v.1 v.2) (reads (tab μ v.1 v.2)))) B (Setup.State.start J, lowStart J t)) fun r => F (r.1, r.2.1)) ≤
    mean (lawWith (under (lowB J) (quiet H a s (reads μ))) B (Quiet.start J, lowStart J t))
      (fun r => if Twice r.2.1.st then 1 else F (r.1, r.2.1.st)) + (n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  obtain ⟨I, i₀, iS, iN, iF⟩ := hb
  obtain ⟨K, k₀, kS, kN, kF⟩ := ht
  let F' (r : α × J.State) : ℝ≥0∞ := if Twice r.2 then 1 else F r
  have hF' (r) : F' r ≤ 1 := by unfold F'; split_ifs; exacts [le_rfl, hF r]
  have plain {x st w} (q : ¬ Special x) (i : I st w) (k : K st) : ∀ r ∈ (lawWith (low J) (Setup.host H a s μ (reads μ) x st) w).support,
      (I r.1.2 r.2 ∧ K r.1.2) ∧ (Twice st → Twice r.1.2) := fun r hr =>
    let l := lawWith_leaves (kS μ x st q k (iF st w i).1) _ r hr; ⟨⟨(iS μ x st w i r hr).1, l.1⟩, l.2.1⟩
  have notes {st st' : J.State} {w w' : Low J} (i : I st w) (k : K st) (e : w'.1 = w.1) (e' : ∃ j p d, st' = noted st j p d) :
      (I st' w' ∧ K st') ∧ (Twice st' ↔ Twice st) := by
    obtain ⟨j, p, d, rfl⟩ := e'
    exact ⟨⟨show I _ (w'.1, w'.2) from e ▸ iN st w j p d _ i, (kN st j p d).1 k⟩, (kN st j p d).2⟩
  have ready {st w j} (i : I st w) (k : K st) (b : ¬ Twice st) (ne : (st.party j).notes.trail ≠ []) : Ready fits H a s μ st w.tables j := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨c, kn, -⟩ := kF st k b j y hy
    exact ⟨c, kn, ((iF st w i).2.2 j c kn).trans (unfold_tab (w := μ.acct) (ω := μ.veil) _ 0 0), fun y hy => (kF st k b j y hy).2.2⟩
  let E : Env J.Inner J.Told := ⟨Low J, .pure (lowStart J t), low J⟩
  let A := B.serve (acting H a s μ) (Setup.State.start J)
  have real : (mean (unif (G.accounts.Masks × G.accounts.veils.Table)) fun v => mean (lawWith (under (low J)
      (Setup.host H a s (tab μ v.1 v.2) (reads (tab μ v.1 v.2)))) B (Setup.State.start J, lowStart J t)) fun r => F (r.1, r.2.1)) ≤
      mean ((unif (J.accounts.Masks × J.accounts.veils.Table)).bind fun v => E.law (A.via (Accounting.real folds v.1 v.2))) F' := by
    rw [mean_bind]
    refine mean_mono _ fun v _ => ?_
    rw [Env.mean_law]
    refine le_trans ?_ (Eq.ge (mean_pure _ _))
    rw [lawWith_via, mean_lawWith_serve]
    refine upto (Inv := fun u : J.State × Low J => I u.1 u.2 ∧ K u.1) (Bad := fun u => Twice u.1) (fun x u i b => ?_) (fun x u i r hr => ?_) _ (fun _ => hF _) B ⟨i₀ t, k₀⟩
    · rw [under, under, host_tab, real_same v.1 v.2 x fun j ne => ⟨(ready i.1 i.2 b ne).known,
        (iF _ _ i.1).2.2 j (ready i.1 i.2 b ne).honest (ready i.1 i.2 b ne).known⟩, lawWith_via]
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    by_cases q : Special x
    · refine (fun k => (notes i.1 i.2 k.1 k.2).imp_right (·.2)) (special_still (P := fun w => w.1 = u.2.1) (fun x w c e r hr => ?_) q rfl y hy)
      rcases x with ((_ | _) | z) | _ | _
      · cases c
      · cases (PMF.mem_support_pure_iff _ _).1 (low_tables w ▸ hr); exact e
      all_goals refine (low_still ?_ w r hr).trans e
      exacts [.call_zero rfl _, .ite (talk_quiet (fun _ _ _ => rfl) _ (fun _ => .pure _ _) ..) trivial, trivial]
    · rw [acting_plain q, ← lawWith_via, via_via] at hy
      simp only [inner_real, via_self] at hy
      exact plain q i.1 i.2 y hy
  refine real.trans ((RobustTools.Proof.accounts _ _ J.accounts (fine J fits) _ _ E folds _ A _ hF').trans ?_)
  let u₀ : Game J := (Setup.State.start J, .start, lowStart J t)
  have ideal (φ) : mean (lawWith (low J) (A.serve (Accounting.ideal (G := J.accounts) folds) .start) (lowStart J t)) φ =
      mean (lawWith (game H a s μ) B u₀) fun r => φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
    rw [mean_lawWith_serve, mean_lawWith_serve]; rfl
  have step (x) (u : Game J) (i : (I u.1 u.2.2 ∧ K u.1) ∧ (Twice u.1 ∨ Logged a s μ u.1 u.2.1 u.2.2.2 u.2.2.tables)) :
      ∀ r ∈ (game H a s μ x u).support, (I r.2.1 r.2.2.2 ∧ K r.2.1) ∧ (Twice r.2.1 ∨ Logged a s μ r.2.1 r.2.2.1 r.2.2.2.2 r.2.2.2.tables) := by
    obtain ⟨st, L, w⟩ := u
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    by_cases q : Special x
    · have k : y.2.2.1 = w.1 ∧ ∃ j p d, y.1.2 = noted st j p d := by
        refine special_still (P := fun u : J.accounts.Log × Low J => u.2.1 = w.1) (fun x u c e r hr => ?_) q rfl y hy
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        rcases x with ((_ | _) | x) | _ | _
        · cases c
        · obtain ⟨z', hz', rfl⟩ := mem_lawWith_map.1 hz
          cases (PMF.mem_support_pure_iff _ _).1 (low_tables u.2 ▸ hz'); exact e
        all_goals refine (low_still ?_ u.2 z hz).trans e
        exacts [.map (.call_zero rfl _), quiet_bind (talk_quiet (fun _ _ _ => rfl) _ (fun _ => .sample _ _) ..) fun _ => trivial,
          .sample_bind fun _ => trivial]
      obtain ⟨b, b'⟩ := notes i.1.1 i.1.2 k.1 k.2
      refine ⟨b, (Classical.em (Twice st)).imp b'.2 fun n => ?_⟩
      have tb : y.2.2.tables = w.tables := by simp only [Low.tables, k.1]
      show Logged a s μ y.1.2 y.2.1 y.2.2.2 y.2.2.tables
      rw [tb]
      rcases special q with ⟨j, l, rfl⟩ | ⟨l, z, rfl⟩
      exacts [log_account (ready i.1.1 i.1.2 n) (i.2.resolve_left n) y hy, log_answer fit fits (iF _ _ i.1.1).2.1 (i.2.resolve_left n) y hy]
    · rw [acting_plain q, sim_via] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      obtain ⟨b, b'⟩ := plain q i.1.1 i.1.2 z hz
      exact ⟨b, i.2.imp b' fun k => k.mono (fun n => ((iS μ x st w i.1.1 z hz).2.1 n).imp_right (·.1))
        (lawWith_leaves (kS μ x st q i.1.2 (iF st w i.1.1).1) _ z hz).2.2 (law_grows _ _ z hz)⟩
  have first : (I u₀.1 u₀.2.2 ∧ K u₀.1) ∧ (Twice u₀.1 ∨ Logged a s μ u₀.1 u₀.2.1 u₀.2.2.2 u₀.2.2.tables) :=
    ⟨⟨i₀ t, k₀⟩, .inr ⟨fun _ _ _ e => (nomatch e), fun _ _ e => False.elim e, fun _ _ _ => rfl, fun e => False.elim e⟩⟩
  have rare := (ideal _).ge.trans (clash_rare _ (caller_calls (H := H) (a := a) (s := s) B μ calls) t)
  have last := abs_inv quieted (fun x u i => quiet_same fit fits x (iF _ _ i.1.1).2.1 fun f r hr => (iS μ x _ _ i.1.1 r hr).2.2 f) step B first
    fun r => F' (r.1, r.2.1.st)
  rw [add_zero, Env.mean_law]
  refine (mean_pure _ _).le.trans ((ideal _).le.trans (le_trans ?_ (add_le_add last.le rare)))
  rw [← mean_add]
  refine mean_mono _ fun r hr => ?_
  dsimp only
  split_ifs with f
  · rcases (lawWith_inv step B first r hr).2 with b | b
    · exact (if_pos b).ge.trans le_self_add
    · rw [ind_pos (b.foul f)]; exact le_add_self
  · exact le_self_add

theorem hopAccounts_of (hb : ∀ {Γ G} (J : Setup Γ G) H a s μ, J.Fits a.2 → G.Fits → Books J H a s μ)
    (ht : ∀ {Γ G} (J : Setup Γ G) H a s μ fits, Trails J H a s μ fits) : HopAccounts := fun H Γ G J a s α B n F fit fits hn hF _ => by
  have calls : B.Calls counted (n.summaries + n.accounts + n.answers) := ((hn.summaries.or hn.accounts).or hn.answers).of_le fun x => by
    rcases x with (x | x | x) | x
    · exact nofun
    · exact nofun
    all_goals cases x <;> first | exact fun _ => rfl | exact nofun
  rw [play_eq, Robust.Proof.Acc.mean_tab (X := runs H a s fits), ← mean_add_const]
  refine mean_mono _ fun μ _ => ?_
  rw [mean_comm, plays_eq, ← mean_add_const, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact mean_mono _ fun t _ => hop_one B fit fits μ (hb J H a s μ fit fits) (ht J H a s μ fits) t calls F hF
end ExactSeeds.Robust.Join.Proof.Acc
