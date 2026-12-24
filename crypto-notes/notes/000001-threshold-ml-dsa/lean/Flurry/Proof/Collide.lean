import Flurry.Proof.CollideLogs
import Flurry.Proof.Base
import Flurry.Proof.PathsCollideCount
import Common.OracleGames.Statement.Relay
import Common.MLDSA
import Common.Prog
import Common.OracleGames.Statement.Probe
import Common.Oracle
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.CountLaw
import Common.Dist
import Common.Tools.Mean
import Common.OracleGames.Statement.Collide
import Common.Tools.Prog
import Common.OracleGames.Proof.Law
import Common.Basic
import Common.Laws
import Common.OracleGames.Statement.Rules
/-! # A clash in the log of the parties' game is a win in the game Collide

The relay runs the game with a log. The adversary's calls are asks and the parties' calls are looks, so each entry of the
log stands among the looks that the challenger lists. -/
noncomputable section
open Common
namespace Flurry
namespace Clash
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type}

abbrev Fr (G : Setting) := Frame (Call G) (Forgery G)
abbrev FrReply (G : Setting) : Fr G → Type := Frame.Reply Call.Reply (Rho × Mat)
abbrev St (G : Setting) := (Rho × Mat) × Mem G × Mid G
abbrev apart : Forgery G → Prop → Read → Mem G → Mid G → Prop := fun _ _ _ _ K => ¬ K.toKept.Apart
def finder : (x : Fr G) → St G → Looked G (FrReply G x × St G)
  | .start, _ => do
    let A ← sample (unif Mat); let K ← sample (Mid.empty <$> unif _); let rho ← sample (unif _)
    pure ((rho, A), (rho, A), .empty, K)
  | .call (.g x), s => (·, s) <$> some <$> call (Probe.ask (Sum.inr (Own.g x)))
  | .call (.h y), s => (·, s) <$> some <$> call (Probe.ask (Sum.inl y))
  | .call x, s => (fun r => (r.1, s.1, r.2)) <$> ((step (logged s.1.2) s.1.1 s.1.2 x).run s.2).via looks
  | .finish f, s => (fun _ => (true, s)) <$> (reading (logged s.1.2) s.1.2 apart s.1.1 f s.2.2).via looks
def first : St G := ((0, 0), .empty, .empty 0)
/-- What framed runs after its first message. -/
def rest (p : Prog (Call G) Call.Reply (Forgery G)) : Prog (Fr G) (FrReply G) Bool :=
  (p.serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret
theorem calls_looks {p : Code' G α} {k : ℕ} (h : Law.Calls (fun _ => true) p k) :
    Law.Calls (fun _ => true) (p.via looks) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask z f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem finder_step (x : Call G) (hx : x.isHash = false) (s) : finder (.call x) s =
    (fun r => (r.1, s.1, r.2)) <$> ((step (logged s.1.2) s.1.1 s.1.2 x).run s.2).via looks := by
  cases x <;> first | rfl | cases hx
theorem finder_fits (𝒜 : Attacker G) {qS qD v} (h : Sends 𝒜 qS qD v) {a : Probe (Pt G) → Bool} (ha : ∀ x, a (.ask x)) :
    (Paths.sideless first finder).Fits (marks G) a (fun _ => true) (framedBy 𝒜) 1 (mine G qS) := by
  refine fits_of_own _ (fun x s hx => ?_) ?_
  · rcases x with _ | x | _
    · cases hx
    · cases x with
      | g x => exact ⟨some <$> call (Sum.inl (Probe.ask (Sum.inr (Own.g x)))), ⟨ha _, Nat.one_pos, fun _ => trivial⟩, rfl⟩
      | h y => exact ⟨some <$> call (Sum.inl (Probe.ask (Sum.inl y))), ⟨ha _, Nat.one_pos, fun _ => trivial⟩, rfl⟩
      | _ => cases hx
    · cases hx
  have all : ∀ (p : Prog (Call G) Call.Reply (Forgery G)) q s n, p.Calls (!·.isHash) q →
      (2 * G.N + 8) * q + 7 ≤ n → Law.Own (marks G) (Sum.elim (fun _ => true) fun _ => false)
        (Paths.sideless first finder).answer (rest p) s n := by
    intro p
    induction p with
    | ret f =>
      intro q s n _ l
      exact Law.spends_of_calls (k := 7) (Paths.calls_inject (Law.calls_map.2 (calls_looks
        ((fine_reading _ _ _ f).1 _)))) (by omega) fun _ _ _ => trivial
    | draw p k ih => exact fun q s n c l b _ => ih b q s n (c b) l
    | ask x k ih =>
      intro q s n c l
      show if x.isHash then _ else _
      cases hx : x.isHash
      · obtain ⟨c1, c2⟩ := c
        simp only [hx, Bool.not_false, Bool.toNat_true] at c1 c2
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1
        rw [Nat.mul_add] at l
        refine Law.spends_of_calls (k := 2 * G.N + 8) (Paths.calls_inject ?_) (by omega) fun r m hm =>
          ih r.1 q r.2 m (c2 r.1) (by omega)
        erw [finder_step x hx]
        exact Law.calls_map.2 (calls_looks ((fine_step _ _ x hx).1 _))
      · exact fun r => ih r q s n (by simpa [hx] using c.2 r) l
  intro A _ K _ rho _
  exact all _ qS _ _ (h rho A).1 (by unfold mine; rw [Nat.mul_add]; omega)

def Met (l : Calls G) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ pmark () a.1 a.2 = pmark () b.1 b.2
theorem Listed.met {K : Kept G} {l} (h : Listed K.log l) (a : ¬ K.Apart) : Met l := by
  by_contra hn
  refine a fun x hx y hy e => ?_
  obtain ⟨u, hu, eu⟩ := h x hx
  obtain ⟨v, hv, ev⟩ := h y hy
  by_contra ne
  exact hn ⟨_, hu, _, hv, fun e' => ne (ptOf_injective e'), by rw [pmark_inl.2 eu, pmark_inl.2 ev, e]⟩
variable (g : (z : Pt G) → Plain G z)
/-- The rest of the game from the state s. -/
def tail (rho : Rho) (A : Mat) (p : Prog (Call G) Call.Reply (Forgery G)) (s : Mem G × Mid G) : Code' G Prop :=
  p.serve (fun x => (step (logged A) rho A x).run) s >>= fun r =>
    reading (logged A) A apart rho r.1 r.2.2 >>= fun e => pure (e.1 r.2.1 e.2)
theorem reading_apart (rho : Rho) (A : Mat) (f : Forgery G) (K : Mid G) :
    Leaves (fun e => e.1 = fun _ K => ¬ K.toKept.Apart) (reading (logged A) A apart rho f K) :=
  leaves_bind' (leaves_true' _) fun _ _ => leaves_bind' (leaves_true' _) fun _ _ => rfl
theorem Trail.leaves {p : Code' G α} {l} {P : α → Calls G → Prop} {P' : α → Prop} (h : Trail p l P) (h' : Leaves P' p) :
    Trail p l fun a l => P a l ∧ P' a := by
  induction p generalizing l with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem rest_found (rho : Rho) (A : Mat) (p : Prog (Call G) Call.Reply (Forgery G)) :
    ∀ s l, Listed s.2.log l → mean (Common.fixed g (tail rho A p s)) ind ≤ mean (Common.fixed g
      (((rest p).serve finder ((rho, A), s)).serve Collide.answer l)) fun r => ind (Met r.2) := by
  induction p with
  | ret f =>
    intro s l h
    show mean (Common.fixed g (reading (logged A) A apart rho f s.2 >>= fun e => pure (e.1 s.1 e.2))) _ ≤
      mean (Common.fixed _ (Prog.serve _ (finder (.finish f) ((rho, A), s) >>= fun r => pure (r.1, r.2)) l)) _
    rw [finder, bind_map_left, Common.serve_seq, fx_bind, fx_bind, mean_bind, mean_bind]
    refine Trail.le g _ _ (fun a l h => ?_) l (((fine_reading A apart rho f).2 s.2 l h).leaves (reading_apart rho A f s.2))
    refine (mean_pure _ _).trans_le (le_trans ?_ (mean_pure (_, l) fun r => ind (Met r.2)).ge)
    rw [h.2]
    exact ind_mono h.1.met
  | draw p k ih =>
    intro s l h
    exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b s l h).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    intro s l h
    cases hx : x.isHash
    · have e : tail rho A (.ask x k) s = (step (logged A) rho A x).run s >>= fun r => tail rho A (k r.1) r.2 :=
        bind_assoc ((step (logged A) rho A x).run s) _ _
      show _ ≤ mean (Common.fixed _ (Prog.serve _ (finder (.call x) ((rho, A), s) >>= fun r =>
        (rest (k r.1)).serve finder r.2) l)) _
      rw [e, finder_step x hx, bind_map_left, Common.serve_seq, fx_bind, fx_bind, mean_bind, mean_bind]
      exact Trail.le g _ _ (fun a l h => ih a.1 a.2 l h) l ((fine_step A rho x hx).2 s l h)
    · cases x with
      | g x => exact ih _ s l h
      | h y => exact ih _ s l h
      | _ => cases hx
theorem found (𝒜 : Attacker G) : mean (Common.fixed g (game logged (Mid.empty <$> unif _) apart 𝒜)) ind ≤
    mean (Common.fixed g (((framedBy 𝒜).serve finder first).serve Collide.answer [])) fun r => ind (Met r.2) := by
  have e : ((framedBy 𝒜).serve finder first).serve Collide.answer [] = .draw (unif Mat) fun A =>
      .draw (Mid.empty <$> unif _) fun K => .draw (unif Rho) fun rho =>
        ((rest (𝒜 rho A)).serve finder ((rho, A), .empty, K)).serve Collide.answer [] := rfl
  have e' : game logged (Mid.empty <$> unif _) apart 𝒜 = .draw (unif Mat) fun A =>
      .draw (Mid.empty <$> unif _) fun K => .draw (unif Rho) fun rho => tail rho A (𝒜 rho A) (.empty, K) := rfl
  rw [e, e']
  simp only [fx_draw, mean_bind]
  refine mean_mono _ fun A _ => mean_mono _ fun K hK => mean_mono _ fun rho _ => rest_found g rho A _ _ [] ?_
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hK
  exact fun _ h => by cases h
/-- The probability in Collide, as a probability on the oracles of the plain games. -/
theorem collide_eq (P : Looked G α) : Collide.chance (.pure ()) plainLaw pmark (fun _ => (fun _ => ()) <$> P) =
    (chance ((fun r => Met r.2) <$> P.serve Collide.answer [])).toReal := by
  have tr : ∀ q : PMF Bool, q true = mean q fun b => ind (b = true) := fun q => by
    simp [mean, tsum_fintype, ind]
  unfold Collide.chance chance
  rw [tr, ← mean_ind_true]
  refine congrArg ENNReal.toReal ((mean_bind ..).trans ((mean_pure ..).trans ?_))
  have gen : ∀ d : (r : Unit × Calls G) → Decidable (Met r.2), mean (lazy plainLaw
      (((fun _ => ()) <$> P).serve Collide.answer [] >>= fun r => pure (@decide _ (d r))) fun _ => none)
      (fun b => ind (b = true)) = mean (lazy plainLaw ((fun r => Met r.2) <$> P.serve Collide.answer []) fun _ => none) ind := by
    intro d
    rw [Common.serve_map, bind_map_left, bind_pure_comp, lazy_map, lazy_map, mean_map, mean_map]
    simp only [decide_eq_true_eq]
  exact gen _
theorem clash_le (𝒜 : Attacker G) : clash 𝒜 ≤
    chance ((fun r => Met r.2) <$> (Prod.fst <$> (framedBy 𝒜).serve finder first).serve Collide.answer []) := by
  refine (chance_le 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, Common.serve_map, Functor.map_map, fx_map, mean_map]
  exact found g 𝒜
end Clash
theorem collides : Collides := by
  intro G 𝒜 qS qD v e hs rule
  have h := rule Unit (Clash.Pt G) (Dig ⊕ Clash.Pt G) (Plain G) (.pure ()) plainLaw Clash.pmark
    (fun _ => Paths.sideless Clash.first Clash.finder) Clash.spread fun _ => Clash.finder_fits 𝒜 hs fun _ => rfl
  rw [Paths.sideless_run, Clash.collide_eq] at h
  exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one _)) (Clash.clash_le 𝒜)).trans h
end Flurry
