import MoulinHelped.Proof.Findings.FamilyBump
open Common.Hop Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem avg_congr_supp {β : Type} (p : PMF β) {φ ψ : β → ℝ≥0∞} (h : ∀ r ∈ p.support, φ r = ψ r) :
    avg p φ = avg p ψ := by
  unfold avg
  refine tsum_congr fun r => ?_
  by_cases hr : r ∈ p.support
  · rw [h r hr]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr, zero_mul, zero_mul]

def AllSafe (g : Oracles) (I : SessionId G) {α : Type} : Prog (Move G) Move.Reply α → St (later G g) → Prop
  | .ret _, _ => True
  | .draw p k, z => ∀ b ∈ p.support, AllSafe g I (k b) z
  | .ask x k, z => SafeMove I z.1 x ∧ ∀ r ∈ (step Task.plan (realMode G g) x z).support, AllSafe g I (k r.1) r.2

theorem val_bump (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G}
    (hB : I.1.Batch) {D : Table G} (hD : Blind I.1 D) {α : Type}
    (fin : α → St (later G g) → ℝ≥0∞) :
    ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)), z.1.Sane Task.plan → (z.1.tables.lookup I).isSome →
      AllSafe g I P z → Hop.val (step Task.plan (realMode G g)) fin P (z.1.bump I D, z.2) =
        Hop.val (step Task.plan (realMode G g)) (fun a z' => fin a (z'.1.bump I D, z'.2)) P z := by
  intro P
  induction P with
  | ret a => intro z _ _ _; simp
  | draw p k ih =>
    intro z hz hl hs
    simp only [Tool.Hyb.val_draw]
    exact avg_congr_supp _ fun b hb => ih b z hz hl (hs b hb)
  | ask x k ih =>
    intro z hz hl hs
    simp only [Tool.Hyb.val_ask]
    rw [moveBump_batch G g I z.1 z.2 x hB hD hz hl hs.1, Tool.Hyb.avg_map]
    have hK := keeps G Task.plan hG hρ
    refine avg_congr_supp _ fun r hr => ?_
    have hz' : r.2.1.Sane Task.plan := hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 _ _ x z r hr)
    have hl' : (r.2.1.tables.lookup I).isSome := by
      obtain ⟨m, hm⟩ := (grows_move hG hρ hz (hK.2.2 _ _ x z r hr)).tables
      rw [← hm]
      exact Stop.lookup_isSome_append hl
    exact ih r.1 r.2 hz' hl' (hs.2 r hr)

theorem law_supp_sane (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G} {α : Type} :
    ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)), z.1.Sane Task.plan → (z.1.tables.lookup I).isSome →
      ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, r.2.1.Sane Task.plan ∧ (r.2.1.tables.lookup I).isSome := by
  have hK := keeps G Task.plan hG hρ
  intro P
  induction P with
  | ret a => intro z hz hl r hr; rw [lawWith, PMF.support_pure] at hr; subst hr; exact ⟨hz, hl⟩
  | draw p k ih =>
    intro z hz hl r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b z hz hl r hr
  | ask x k ih =>
    intro z hz hl r hr
    rw [lawWith] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hz' : y.2.1.Sane Task.plan := hK.2.1 x z.1 (y.1, y.2.1) hz (hK.2.2 _ _ x z y hy)
    have hl' : (y.2.1.tables.lookup I).isSome := by
      obtain ⟨m, hm⟩ := (grows_move hG hρ hz (hK.2.2 _ _ x z y hy)).tables
      rw [← hm]
      exact Stop.lookup_isSome_append hl
    exact ih y.1 y.2 hz' hl' r hr

theorem family_sum (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G}
    (hB : I.1.Batch) {F : Type} [Fintype F] (D : F → Table G) (hD : ∀ x, Blind I.1 (D x)) {α : Type} (fin : α → St (later G g) → ℝ≥0∞) (R : ℝ≥0∞)
    (hfin : ∀ a (z' : St (later G g)), z'.1.Sane Task.plan → (z'.1.tables.lookup I).isSome →
      ∑ x, fin a (z'.1.bump I (D x), z'.2) ≤ R)
    (P : Prog (Move G) Move.Reply α) (z : St (later G g)) (hz : z.1.Sane Task.plan) (hl : (z.1.tables.lookup I).isSome)
    (hs : AllSafe g I P z) :
    ∑ x, Hop.val (step Task.plan (realMode G g)) fin P (z.1.bump I (D x), z.2) ≤ R := by
  simp only [fun x => val_bump g hρ keeps hG hB (hD x) fin P z hz hl hs]
  unfold Hop.val
  rw [← avg_finset_sum]
  refine (avg_mono_supp _ fun r hr => hfin r.1 r.2 (law_supp_sane g hρ keeps hG P z hz hl r hr).1
    (law_supp_sane g hρ keeps hG P z hz hl r hr).2).trans (Tool.Hyb.avg_const _ _).le

theorem avg_unif_add {β : Type} [Fintype β] [Nonempty β] [AddGroup β] (φ : β → ℝ≥0∞) (c : β) :
    avg (unif β) (fun T => φ (T + c)) = avg (unif β) φ := by
  unfold avg
  simp only [tsum_fintype, unif, PMF.uniformOfFintype_apply]
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun T => rfl

theorem avg_unif_shifts {β F : Type} [Fintype β] [Nonempty β] [AddGroup β] [Fintype F] [Nonempty F] (φ : β → ℝ≥0∞)
    (D : F → β) : avg (unif β) φ =
      avg (unif β) (fun T => (∑ x, φ (T + D x)) / Fintype.card F) := by
  have hF : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hF' : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [div_eq_mul_inv]
  rw [show avg (unif β) (fun T => (∑ x, φ (T + D x)) * (Fintype.card F : ℝ≥0∞)⁻¹) =
      avg (unif β) (fun T => ∑ x, φ (T + D x)) * (Fintype.card F : ℝ≥0∞)⁻¹ by
    unfold avg; rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun T => by ring]
  rw [avg_finset_sum]
  simp only [avg_unif_add]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hF hF', one_mul]

theorem draw_bound (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G}
    (hB : I.1.Batch) {F : Type} [Fintype F] [Nonempty F] (D : F → Table G) (hD : ∀ x, Blind I.1 (D x)) {α : Type} (fin : α → St (later G g) → ℝ≥0∞) (R : ℝ≥0∞)
    (hfin : ∀ a (z' : St (later G g)), z'.1.Sane Task.plan → (z'.1.tables.lookup I).isSome →
      ∑ x, fin a (z'.1.bump I (D x), z'.2) ≤ R)
    {z : St (later G g)} (hz : z.1.Sane Task.plan) {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G}
    {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hc : z.1.runs[c]? = some a) (h0 : a.transcript.past = [])
    (hh : z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K)))
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : z.1.tables.lookup I = none)
    (k : Response G → Prog (Move G) Move.Reply α)
    (hsafe : ∀ T, AllSafe g I (k (saidDraw z.1 a r p I T))
      (afterDraw z.1 c a r p I K T, z.2)) :
    Hop.val (step Task.plan (realMode G g)) fin (.ask (.reply c r p) k) z ≤ R / Fintype.card F := by
  have hK := keeps G Task.plan hG hρ
  have hf := hz.runs c a hc
  have hI : I.1 = a.transcript.task := by
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, rfl⟩ := hrid
    rfl
  obtain ⟨hBok, S, key, K0, hBt⟩ := hB
  have hn : a.transcript.task.receivers = ∅ := by rw [← hI, hBt]; rfl
  have hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none := by
    intro j hj _
    have hjC : j ∉ G.corrupt := (Finset.mem_sdiff.1 hj).2
    have hmk : ¬ (a.transcript.task matches .keygen _) := by rw [← hI, hBt]; simp
    simp [heard, h0, hjC, hn]
    exact fun h => absurd h hmk
  have hlaw := law_draw_real (g := g) hc h0 hh hrid hl
  rw [Tool.Hyb.val_ask, hlaw, Tool.Hyb.avg_map]
  rw [avg_unif_shifts _ D]
  refine (Tool.Hyb.avg_mono _ fun T => ?_).trans (Tool.Hyb.avg_const _ _).le
  dsimp only
  have e : ∀ x, Hop.val (step Task.plan (realMode G g)) fin
      (k (saidDraw z.1 a r p I (T + D x)))
      (afterDraw z.1 c a r p I K (T + D x), z.2) =
      Hop.val (step Task.plan (realMode G g)) fin (k (saidDraw z.1 a r p I T))
      ((afterDraw z.1 c a r p I K T).bump I (D x), z.2) := fun x => by
    obtain ⟨h1, h2⟩ := shift_draw (c := c) (K := K) (by simpa [hn] using hf.task.2) hrid hl hkey (hI ▸ hD x) T
    rw [h1, h2]
  simp only [e]
  have hmem : (saidDraw z.1 a r p I T, afterDraw z.1 c a r p I K T, z.2) ∈
      (step Task.plan (realMode G g) (.reply c r p) z).support := by
    rw [hlaw, PMF.mem_support_map_iff]
    exact ⟨T, by simp [unif], rfl⟩
  have hz' := hK.2.1 _ z.1 _ hz (hK.2.2 _ _ _ z _ hmem)
  have hl' : ((afterDraw z.1 c a r p I K T).tables.lookup I).isSome := by
    simp [afterDraw, World.flown]
  have hsum := family_sum g hρ keeps hG ⟨hBok, S, key, K0, hBt⟩ D hD fin R hfin _
    (afterDraw z.1 c a r p I K T, z.2) hz' hl' (hsafe T)
  exact ENNReal.div_le_div_right hsum _

def PreSafe (g : Oracles) (I : SessionId G) {α : Type} : Prog (Move G) Move.Reply α → St (later G g) → Prop
  | .ret _, _ => True
  | .draw p k, z => ∀ b ∈ p.support, PreSafe g I (k b) z
  | .ask x k, z => (∀ r ∈ (step Task.plan (realMode G g) x z).support, r.2.1.tables.lookup I = none ∧ PreSafe g I (k r.1) r.2) ∨
      ∃ (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G))
        (e : x = .reply c r p), z.1.runs[c]? = some a ∧ a.transcript.past = [] ∧
        z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K)) ∧
        (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧
        ∀ T, AllSafe g I (k (e ▸ saidDraw z.1 a r p I T)) (afterDraw z.1 c a r p I K T, z.2)

theorem pre_draw (g : Oracles) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (hG : G.Ok) {I : SessionId G}
    (hB : I.1.Batch) {F : Type} [Fintype F] [Nonempty F] (D : F → Table G) (hD : ∀ x, Blind I.1 (D x)) {α : Type} (fin : α → St (later G g) → ℝ≥0∞) (R : ℝ≥0∞)
    (hfin : ∀ a (z' : St (later G g)), z'.1.Sane Task.plan → (z'.1.tables.lookup I).isSome →
      ∑ x, fin a (z'.1.bump I (D x), z'.2) ≤ R)
    (hnone : ∀ a (z' : St (later G g)), z'.1.tables.lookup I = none → fin a z' = 0) :
    ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)), z.1.Sane Task.plan → z.1.tables.lookup I = none →
      PreSafe g I P z → Hop.val (step Task.plan (realMode G g)) fin P z ≤ R / Fintype.card F := by
  have hK := keeps G Task.plan hG hρ
  intro P
  induction P with
  | ret a => intro z _ hl _; rw [Tool.Hyb.val_ret, hnone a z hl]; exact zero_le
  | draw p k ih =>
    intro z hz hl hP
    rw [Tool.Hyb.val_draw]
    exact (avg_mono_supp p fun b hb => ih b z hz hl (hP b hb)).trans (Tool.Hyb.avg_const _ _).le
  | ask x k ih =>
    intro z hz hl hP
    rcases hP with hstay | ⟨c, a, r, p, K, e, hc, h0, hh, hrid, hsafe⟩
    · rw [Tool.Hyb.val_ask]
      refine (avg_mono_supp _ fun y hy => ih y.1 y.2 (hK.2.1 x z.1 (y.1, y.2.1) hz (hK.2.2 _ _ x z y hy))
        (hstay y hy).1 (hstay y hy).2).trans (Tool.Hyb.avg_const _ _).le
    · subst e
      exact draw_bound g hρ keeps hG hB D hD fin R hfin hz hc h0 hh hrid hl k hsafe

def ShiftBound : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size)
  (m : CoordRuns G) (b : B.σ) (z : St (later G g)) (F : Type) [Fintype F] [Nonempty F] (D : F → Table G)
  (bad : Dealt → Prop) (R : ℕ), G.Ok → Reaches g (.empty, GameState.init.2, false) z → (batchTask S key K).Ok →
  (∀ x, Blind (batchTask S key K) (D x)) →
  (∀ C : SessionView G, C.Keyed (batchTask S key K).parties (batchTask S key K).parties → ∀ T,
    #(univ.filter fun x : F => bad (totalsOf (batchTask S key K) (C.holds (T + D x)))) ≤ R) →
  fixedMean g B S i key K m b z bad ≤ (R : ℝ≥0∞) / Fintype.card F

def placeShift (n : ℕ) : Moulin.Fp →+ Vals where
  toFun x := Pi.single n (x, 0)
  map_zero' := by funext k; simp [Pi.single_apply]
  map_add' x y := by funext k; simp only [Pi.single_apply, Pi.add_apply]; split_ifs <;> simp

end MoulinHelped.Find
