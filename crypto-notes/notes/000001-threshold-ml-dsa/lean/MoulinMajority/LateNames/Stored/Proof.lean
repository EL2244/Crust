import MoulinMajority.LateNames.Stored.Statement
import MoulinMajority.LateNames.Proof.Consistent
/-! # All stored shares fit one key -/
open Common.Hop
noncomputable section
namespace MoulinMajority.LateNames
set_option exponentiation.threshold 700
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem fixed_seeds (g : Oracles) (l : List Shared.Gauss.Key) :
    fixed g (l.mapM fun ρ => (ρ, ·) <$> call (Ora.a ρ) : X _) = PMF.pure (l.map fun ρ => (ρ, g (.a ρ))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, fixed_bind, fixed_map, show fixed g (call (Ora.a x) : X _) = PMF.pure (g (.a x)) from rfl]
    simp only [PMF.pure_map, PMF.pure_bind, fixed_bind, ih, fixed_pure]
    rfl
theorem lookup_seed {β : Type} (f : Shared.Gauss.Key → β) {l : List Shared.Gauss.Key} {ρ} (m : ρ ∈ l) : (l.map fun ρ => (ρ, f ρ)).lookup ρ = some (f ρ) := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    by_cases e : ρ = x
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih ((List.mem_cons.1 m).resolve_left e)
theorem torn_congr {l : Kept G} {A A'} (h : ∀ x ∈ l, A x.2.1.rho = A' x.2.1.rho) : l.Torn A ↔ l.Torn A' :=
  exists_congr fun x => and_congr_right fun m => by rw [h x m]
theorem fixed_torn (g : Oracles) (l : Kept G) : fixed g l.torn = PMF.pure (decide (l.Torn fun ρ => g (.a ρ))) := by
  rw [Kept.torn, fixed_bind, fixed_seeds, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 (torn_congr fun x m => 
    congrArg (Option.getD · 0) (lookup_seed (fun ρ => g (.a ρ)) (List.mem_map_of_mem (f := (·.2.1.rho)) m))))
/-- Fewer shares fit as well. -/
theorem torn_mono {l l' : Kept G} {A} (s : l ⊆ l') (h : l.Torn A) : l'.Torn A :=
  let ⟨x, m, n⟩ := h
  ⟨x, s m, fun ⟨k, u⟩ => n ⟨k, fun y my e => let ⟨r, a, b, c, p, p0, q⟩ := u y (s my) e; ⟨r, a, b, c, p, p0, fun j mj v mv => q j mj v (s mv)⟩⟩⟩

theorem share_curve (f : ℕ) (c1 c2 : ℕ → Vals) (r : Vals) (e : ℕ) (o : OutputShares) (h1 : o .key = curve f c1 e)
    (h2 : o .tieMask = curve f c2 e) : keyShare o r = curve f (fun n => cut (2944, 1280) fun k =>
      ((c1 n k).1, (c2 n k).2 + if n = 0 then (((r k).1.valMinAbs : ℤ) : Fq) + (r k).2 else 0)) e := by
  funext k
  simp only [keyShare, h1, h2, cut, curve, Finset.sum_apply, Pi.smul_apply]
  ext
  · split_ifs <;> simp [Prod.fst_sum, smul_eq_mul]
  · split_ifs with hk hk'
    · simp only [Prod.snd_sum, smul_eq_mul, Prod.snd_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true, pow_zero, Prod.snd_one, one_mul]
      ring
    · simp [Prod.snd_sum, smul_eq_mul]
    · omega
    · simp [Prod.snd_sum, smul_eq_mul]
/-- The shares that a key generation stored lie on polynomials through the value that its run fixed. -/
theorem made_agrees {g} {z : Upst G} (cl : z.Clauses g) (rf : z.RecsFacts g) {key no I d} (h : MakeAt z g key no I d) :
    z.2.1.Agrees key (cut (2944, 1280) fun k => ((z.1.tots d .key k).1, (z.1.tots d .tieMask k).2 +
      ((((d.past.headD {}).sum k).1.valMinAbs : ℤ) : Fq) + ((d.past.headD {}).sum k).2)) := by
  obtain ⟨v', hp⟩ := h.pass
  have hm : I.1 matches .keygen _ := by rw [h.task]
  obtain ⟨c1, e1, f1⟩ := cl.fit no I v' hp hm d h.rid .key (by simp)
  obtain ⟨c2, e2, f2⟩ := cl.fit no I v' hp hm d h.rid .tieMask (by simp)
  have old : I.1.parties = G.members key.committee := by rw [h.task]; rfl
  have hf : I.1.f = G.f key.committee := by rw [h.task]; rfl
  rw [old, hf] at f1 f2
  refine ⟨_, ?_, fun j hj y my => (rec_share rf h my).trans (share_curve _ _ _ _ _ _ (f1 j hj) (f2 j hj))⟩
  rw [← e1, ← e2]
  simp [add_assoc]
theorem last_torn (ok : G.Ok) {g} {z : Upst G} (cl : z.Clauses g) (torn : Kept.Torn z.2.1.stored fun ρ => g (.a ρ)) (hsplit : ¬ z.2.1.Split) : ∃ m, z.Fooled g m := by
  have rf := Key.wellRecs_of passed planned enters_holds G g z ok cl
  by_contra hf
  push Not at hf
  obtain ⟨x0, hx0, hb⟩ := torn
  apply hb
  obtain ⟨key1, no, I, d, h, hof1⟩ : ∃ key1 no I d, MakeAt z g key1 no I d ∧ key1.keyNo = x0.2.1.keyNo := by
    rcases (rf.recs _ hx0).2 with hm | ⟨-, j0, key0, y0, -, hm, e0, -⟩ <;> obtain ⟨no, I, d, h, -⟩ := makeAt_of hm
    exacts [⟨_, no, I, d, h, rfl⟩, ⟨_, no, I, d, h, e0⟩]
  obtain ⟨v', hp⟩ := h.pass
  obtain ⟨s, hs, qm, hkey, hqm, hbits⟩ := cl.tots no I v' hp key1.committee h.task d h.rid
  have whole : ∀ k : Fin 1280, (z.1.tots d .tieMask k).2 + (((d.past.headD {}).sum k).1.valMinAbs : Fq) +
      ((d.past.headD {}).sum k).2 = (((z.1.tots d .key k).1.valMinAbs : ℤ) : Fq) := by
    by_contra hw
    push Not at hw
    exact hf (z.keyNo no) ⟨no, I, v', d, hp, rfl, by rw [h.task], h.tag, hw, h.test⟩
  have agree (y) (my : y ∈ z.2.1.stored) (e : y.2.1.keyNo = key1.keyNo) : z.2.1.Agrees y.2.1 (keyAndGram (G.params key1.committee).row s) := by
    rw [← value_plain hs hkey whole]
    rcases (rf.recs _ my).2 with hm | ⟨-, j0, key0, y0, m0, hm, e0, -, -, -, hc⟩ <;> obtain ⟨_, _, _, h', -⟩ := makeAt_of hm
    · obtain ⟨e', -⟩ := makeAt_unique h' h e
      rw [e']; exact made_agrees cl rf h
    obtain ⟨rfl, -⟩ := makeAt_unique h' h (e0.trans e)
    obtain ⟨v, hv⟩ : ∃ v, ∀ x ∈ z.2.1.stored, x.2.1.keyNo = key0.keyNo → z.2.1.Agrees x.2.1 v := by
      by_contra hn; exact hsplit ⟨_, hn⟩
    rw [← holders_value ok cl rf h hc (hv _ m0 rfl)]
    exact hv y my e
  set ω : Omega := fun c => (z.1.tots d .seedCoin c).1
  obtain ⟨hrange, himage, hpass⟩ := keyTested (G.params key1.committee) (g (.a (rhoOf ω))) s qm hs
  have etz : publicVectorShares (g (.a (rhoOf ω))) (z.1.tots d) = tzOf (G.params key1.committee) (g (.a (rhoOf ω))) s qm :=
    tzPoints_congr _ hkey hqm
  have hbits' : bits (G.params key1.committee).row s = (true, true) := by
    have b0 := h.bits.1; have b1 := h.bits.2
    rw [hbits] at b0 b1
    simp [ofP, Moulin.Engine.nth] at b0 b1
    have one : ∀ b : Bool, ((b.toNat : ℕ) : Moulin.Fp) = 1 → b = true := by
      intro b hb; cases b
      · simp at hb
      · rfl
    exact Prod.ext (one _ b0) (one _ b1)
  obtain ⟨er0, -, -⟩ := rec_same rf h (j := x0.1) (y := x0.2.2) hx0 hof1.symm
  refine ⟨s, fun y my e => ?_⟩
  obtain ⟨er, eT, ec⟩ := rec_same rf h (j := y.1) (y := y.2.2) my (e.trans hof1.symm)
  obtain ⟨c, hc0, hcy⟩ := agree y my (e.trans hof1.symm)
  refine ⟨er.trans er0.symm, hrange, by rw [ec]; exact hpass hbits', ?_, c, by rw [hc0, ec], fun j hj v mv => hcy j (mem_sdiff.2 ⟨hj, (rf.recs _ mv).1⟩) v mv⟩
  rw [er0, eT, h.T, h.rho, etz]
  exact himage fun k hk => by rw [← etz]; exact h.range k hk

theorem family_torn (g) (A : Adversary G Unit) (ok : G.Ok) (good : G.maxKeys = 0 ∨ Up.Good g) :
    worthLate Task.plan (leftMode g) (payOn g fun s => (Kept.Torn s.stored fun ρ => g (.a ρ)) ∧ ¬ s.Split) (A ()) (GameState.init.2, false) ≤ G.maxKeys * (3 / 2 ^ 148) := by
  have lost : UpLost G g := upLost g
  have inv (x : Move G) (z : Upst G) (a : ℕ → Omega) (hz : Upst.Inv g z) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
      ∀ r ∈ (upStep0 g x (z.plant a)).support, Upst.Inv g r.2 :=
    Key.inv_kept keeps planned passed parts fronts_holds firsts_holds kept_holds ok x z a hz ha
  have hk : Key.KP.HkReply G g := fun z hz c r p a k hc hh => Key.SW.hk_reply hz.1 a k hc hh
  have rest : MovesRest G g := ⟨fun x z a n m hz hl h hn => Key.KP.reveal_commutes g Key.wellLate ok x z a n m hz hl h hn, inv,
    fun x z a m hz hl h => Key.reveal_listed ok a hz hl h, fun x z a m hz hl h => Key.reveal_settled ok a hz hl h⟩
  have one (x : Move G) (z : Upst G) (F : x.Reply × Upst G → ℝ≥0∞) (hz : z.Inv g) (hv : ∀ a (y : Upst G), y.2.2 = true → F (a, y) = 0)
      (hF : ∀ a z', Upst.Inv g z' → avg (unif (Fin G.maxKeys → Omega)) (fun n => F (a, z'.fam G.maxKeys n)) ≤ z'.pot g G.maxKeys) :
      avg (unif (Fin G.maxKeys → Omega)) (fun n => avg (upStep g x (z.fam G.maxKeys n)) F) ≤ z.pot g G.maxKeys := by
    by_cases hr : Reveals g x z
    · exact famReveal_rest ok good lost rest x z F hz hr hv hF
    have eq' : ∀ n, avg (upStep g x (z.fam G.maxKeys n)) F = avg (upStep0 g x z) fun r => avg (unif Omega) fun ω =>
        F (r.1, r.2.plant (update (fun k => if h : k < G.maxKeys then n ⟨k, h⟩ else 0) z.makes ω)) :=
      fun n => Key.KP.commute_first g Key.wellLate ok hk x z hz hr _ F hv
    simp only [eq']
    rw [Key.avg_comm]
    refine (avg_le_avg fun r hr' => ?_).trans ((avg_le_avg fun r hr' => Key.famKeeps_pot keeps planned passed ok x z hz hr r hr').trans_eq (Key.avg_const _ _))
    have i := inv x z 0 hz (fun m h => absurd rfl h) r (by rw [Key.plant_zero]; exact hr')
    have b := famBelow (g := g) r.2 i; have bz := famBelow (g := g) z hz
    rw [redraw_eq r.2 z.makes (by omega) fun y => F (r.1, y)]
    exact hF r.1 r.2 i
  have := mixedDead (unif (Fin G.maxKeys → Omega)) (h := fun x z => upStep g x (lateUp x z))
    (fin := fun a z => payOn g (fun s => (Kept.Torn s.stored fun ρ => g (.a ρ)) ∧ ¬ s.Split) a z.2) (fun z => z.2.2 = true)
    (fun a z d => by simp [payOn, d]) (fun x z d r hr => lost x (lateUp x z) d r hr) (fun z n => z.fam G.maxKeys n) (Upst.Inv g)
    (fun z => z.pot g G.maxKeys) ?last (fun x z F hz hv hF => ?step) (A ()) _ (famInit (g := g) kept_holds ok)
  · have e : ∀ n, Upst.fam (G := G) (World.empty, GameState.init.2, false) G.maxKeys n = (World.empty, GameState.init.2, false) := fun _ => rfl
    simp only [e, Key.avg_const] at this
    exact this.trans_eq (pot_init g G.maxKeys)
  case last =>
    intro a z hz
    rw [show (fun n => payOn g (fun s => (Kept.Torn s.stored fun ρ => g (.a ρ)) ∧ ¬ s.Split) a (z.fam G.maxKeys n).2) =
      fun _ => payOn g (fun s => (Kept.Torn s.stored fun ρ => g (.a ρ)) ∧ ¬ s.Split) a z.2 from rfl, Key.avg_const]
    unfold payOn
    split_ifs with h1 h2
    · exact zero_le
    · obtain ⟨m, hm⟩ := last_torn ok (hz.2.2.resolve_left h1) h2.1 h2.2
      rw [Upst.pot, if_pos ⟨m, hm⟩]
      exact le_self_add
    · exact zero_le
  case step =>
    simp only [Upst.fam, plant_late]
    exact (one x (lateUp x z) F (inv_late ok hz) (fun a y d => hv (a, y) d) hF).trans_eq (pot_late ok hz.1 _)
/-- The verdict on stored shares. -/
abbrev tornAt (α : Type) : α → State G → X Bool := fun _ s => Kept.torn s.stored
theorem fixed_torn_le (A : Adversary G Unit) (ok : G.Ok) (g : Oracles) (h : G.maxKeys = 0 ∨ Up.Good g) :
    fixed g ((gameLate (tornAt Unit)).play A) true ≤ (G.maxRuns / 2 ^ 690 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  rw [endsLate]
  refine (engineLate checkSound redrawsLate (later G g) (paid g (tornAt Unit)) (A ()) _ ok (ends G Unit g (tornAt Unit) A ok fun _ _ _ => rfl).1).trans
    (add_le_add (le_trans ?_ (add_le_add (handsSplitLate g (A ()) ok) (family_torn g A ok h))) le_rfl)
  simp only [worthLate, Hop.val]
  rw [← avg_add']
  refine avg_le_avg fun r _ => ?_
  simp only [paid, payOn, fixed_torn, PMF.pure_apply, true_eq_decide_iff]
  by_cases l : r.2.2.2 <;> by_cases a : Kept.Torn r.2.2.1.stored (fun ρ => g (.a ρ)) <;> by_cases b : r.2.2.1.Split <;> simp [l, a, b]
theorem torn_unit (A : Adversary G Unit) (ok : G.Ok) : (gameLate (tornAt Unit)).chance A ≤ checkError G + G.maxKeys / 2 ^ 146 := by
  have e : (gameLate (G := G) (tornAt Unit)).chance A = (lazy Ora.law ((gameLate (tornAt Unit)).play A) (fun _ => none) true).toReal := by
    have := chance_on Ora.law (pure ((), GameState.init)) (hostLate (mode realHooks fun _ _ _ => pure 0)) (fun a z => tornAt Unit a z.2) A
    rw [← play_on] at this
    exact this
  set D : ℝ≥0∞ := (G.maxRuns / 2 ^ 690 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) with hD
  have bound : lazy Ora.law ((gameLate (tornAt Unit)).play A) (fun _ => none) true ≤ D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) := by
    by_cases z : G.maxKeys = 0
    · have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
      have := lazy_le Ora.law ((gameLate (tornAt Unit)).play A) (pure false) (pure false) 0 D fun g =>
        (fixed_torn_le A ok g (.inl z)).trans (by rw [zero_mul, zero_add]; exact le_add_self)
      rw [if_pos z, add_zero]
      refine this.trans (le_of_eq ?_)
      rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
      simp
    · rw [if_neg z]
      exact Up.rarely _ D fun g good => fixed_torn_le A ok g (.inr good)
  have fin : D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) ≠ ⊤ := by
    split_ifs <;> simp [hD, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have real := ENNReal.toReal_mono fin bound
  rw [← e] at real
  refine real.trans ?_
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  by_cases z : G.maxKeys = 0
  · simp only [z, if_true, add_zero, hD, Nat.cast_zero, zero_mul, checkError] at real ⊢
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, add_zero,
      zero_div]
    nlinarith
  · have one : (1 : ℝ) ≤ G.maxKeys := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
    simp only [z, if_false, hD, checkError]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith
theorem storedConsistent : StoredConsistent := fun G α A ok => by
  refine Eq.trans_le ?_ (torn_unit (fun i => (fun _ => ()) <$> A i) ok)
  rw [gameLate, gameLate, chance_on, chance_on]
  simp only [Hop.play, Common.serve_map, bind_map_left]
theorem binds : Binds := fun G l A ok n x mx => by
  obtain ⟨k, u⟩ := not_not.1 fun w => n ⟨x, mx, w⟩
  obtain ⟨-, a, -, b, -⟩ := u x mx rfl
  refine ⟨k, a, b, fun key s v e sub big held => ?_⟩
  obtain ⟨j, mj⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨r, -, p, t, c, c0, q⟩ := u _ (held j mj) e
  refine ⟨Prod.ext r (t.symm.trans b), p, ?_⟩
  rw [← c0, show through G.point s v 0 = through G.point s (fun j => curve (G.f key.committee) c (G.point j)) 0 from
    sum_congr rfl fun j m => by rw [q j (sub m) _ (held j m)],
    through_curve ((ok.2 key.committee).1.injOn.mono sub) (fun j _ => (ok.1 j).2) big]
  simp [curve, sum_range_succ']
theorem givesReported : GivesReported := fun G s A n x mx => by
  obtain ⟨k, u⟩ := not_not.1 fun w => n ⟨x, mx, w⟩
  refine ⟨k, fun y my e all => ?_⟩
  obtain ⟨r, a, p, t, c, c0, q⟩ := u y my e
  exact ⟨a, p, r ▸ t, c, c0, fun j m => let ⟨v, mv⟩ := all j m; q j (mem_sdiff.1 m).1 v mv ▸ mv⟩
end MoulinMajority.LateNames
