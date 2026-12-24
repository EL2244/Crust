import MoulinMajority.Threshold.Refused.Statement
import MoulinMajority.Threshold.Proof.Claims
import Common.Threshold.Refused.Proof.Bearing
/-! # The last step of the translation reads only that the key was born -/
open Common Common.Hop Common.Threshold Shared.Gauss Moulin.Proof.OneKey MoulinMajority.Lineage
noncomputable section
namespace MoulinMajority.Threshold.Refused.Proof
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (early late pubs)
open Common (Game Layer Nothing Gains onBelow)
open Common.Hop (tools)
open Common.Hop (second on_le on_via comp_on chance_on fixed_bind fixed_map avg_le_avg)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 6000
variable {G : Setup} {α β σ Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
open Common.Threshold.Refused.Proof (new_bearing bearingPlain new_four)
/-- Each holding on the line of a key lies with a committee that was fixed in advance, so fewer of its parties than its threshold are dishonest. -/
theorem few (hG : G.Ok) {w st z} (J : Inv (G := G) w st z) {h₀ h} (born : w.Born h₀) (l : (model G).Line w true h₀ h) :
    #{c ∈ h.com.parties | ¬ (model G).Honest w h c} < h.com.T := by
  have told {i n c k} (s : w.Started i n c) (nt : w.Noted i n (.key k)) : ∃ t, c = commandOf t := by
    obtain ⟨key, wr, -⟩ := J.noted _ _ _ nt
    obtain ⟨-, t, s', -⟩ := J.wrote _ _ _ wr
    exact ⟨t, J.once _ _ _ _ s s'⟩
  obtain ⟨ρ, j, e, m⟩ : ∃ ρ j, h.com = committee G ρ ∧ j ∈ h.com.parties := by
    cases l with
    | first =>
      obtain ⟨c, m, i, -, n, aux, s, nt⟩ := born.resolve_left id
      obtain ⟨t, e⟩ := told s nt
      cases t with
      | keygen ρ => exact ⟨ρ, c, (Command.keygen.inj e).1, m⟩
      | _ => cases e
    | next _ _ m p =>
      obtain ⟨i, -, n, aux, s, nt⟩ := p
      obtain ⟨t, e⟩ := told s nt
      cases t with
      | reshare S key ρ => exact ⟨ρ, _, (Command.reshare.inj e).2.1, m⟩
      | _ => cases e
  have a : #{c ∈ h.com.parties | ¬ (model G).Honest w h c} ≤ #(G.members ρ ∩ G.corrupt) := card_le_card fun c hc =>
    mem_inter.2 ⟨show c ∈ (committee G ρ).parties from e ▸ (mem_filter.1 hc).1, (J.bad c).1 (by_contra fun u => (mem_filter.1 hc).2 (honest_iff.2 u))⟩
  rw [e] at m
  obtain ⟨-, b, c⟩ := hG.2 ρ
  have c := c.resolve_left fun u => notMem_empty j (u ▸ (show j ∈ G.members ρ from m))
  refine (a.trans b).trans_lt (e ▸ show G.f ρ < G.threshold ρ from ?_)
  first | exact c.1.2 | (have := c.1; unfold Setup.f; omega)
def ToGame (level : Fin 5) : Prop := ∀ (G : Setup) A, G.Ok → forgery G level A ≤ (game (KeyOnly.stock false false)).chance ((toGame G).run A)
def AgainstClassical (level : Fin 5) : Prop := ∀ (G : Setup) (M n : ℕ) (A : Threshold.Adversary (scheme G) (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 2)) →
  n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Common.Sends Threshold.Move.isOracle A M → let N : ℝ := 5 * (M + 2) + 2
  forgery G level A ≤ KeyOnly.bound G false ((toGame G).run A) ((n + 4096 * N) / 2 ^ 512) + (n + 1024 * N) ^ 2 / 2 ^ 513
def AgainstQuantum (level : Fin 5) : Prop := ∀ (G : Setup) (M n d h : ℕ)
  (A : Quantum.Attacker _ (Threshold.Move (scheme G)) Threshold.Move.Reply (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 2)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Common.Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 2) + 2; let v := Gains.quantum n d h
  forgery G level A.shadow ≤ KeyOnly.bound G false ((toGame G).run A.shadow) (v.search 1 (4096 * N) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * N) (1 / 2 ^ 512)
theorem forgery_eq (level) (A) :
    forgery G level A = (common G fun f c => (fun b => decide b) <$> (model G).bearing.unapproved level f c).chance A := by
  rw [forgery, Model.adv, pr_lazy, common, chance_on]
  refine congrArg (fun p => (lazy Box.Ora.law p (fun _ => none) true).toReal) (Eq.trans ?_
    (_root_.map_bind _ ((A (input G)).serve (model G).answer (start G)) fun r => (model G).bearing.unapproved level r.1 r.2))
  show _ <$> ((A ((), _)).serve _ _ >>= _) = _ <$> ((A ((), _)).serve _ _ >>= _)
  congr! 6
  split_ifs <;> rfl
theorem last_step (level) (hG : G.Ok) (o : Oracles) (f : Threshold.Forgery (types G)) (c : Config (scheme G)) (J : Inv c.log c.state c.shared) :
    fixed o ((fun b => decide b) <$> (model G).bearing.unapproved level f c) true ≤
      fixed o (KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2) true := by
  obtain ⟨v, hv⟩ : ∃ v, fixed o (verify hash ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ f.msg f.sig) = .pure v := ⟨_, rfl⟩
  have e : fixed o ((fun b => decide b) <$> (model G).bearing.unapproved level f c) = .pure (decide (((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧
      (model G).bearing.Protects c.log (strictAt level) f.origin) ∧ (model G).bearing.New c.log c.log.Approved false level f)) := by
    show fixed o (.ask (.a _) fun A => _ <$> (((verify hash ⟨_, A, _⟩ f.msg f.sig >>= _) >>= _) >>= _)) = _
    rw [fixed]
    simp only [fixed_map, fixed_bind, hv, PMF.pure_bind, fixed_pure]
    exact (PMF.pure_map ..).trans (congrArg _ (decide_eq_decide.2 Iff.rfl))
  rw [e]
  by_cases u : ((v ∧ KeyOnly.weight f.sig.h ≤ 55) ∧ (model G).bearing.Protects c.log (strictAt level) f.origin) ∧ (model G).bearing.New c.log c.log.Approved false level f
  swap; · simp [u]
  obtain ⟨⟨j, key, sh⟩, hx, ho, fr⟩ := fresh_message hG J u.1.2.1 (new_four (fun _ => few hG J u.1.2.1) (new_bearing.1 u.2))
  obtain ⟨mu, hm⟩ : ∃ mu, fixed o (digest hash (key.pk (o (.a key.rho))) f.msg) = .pure mu := ⟨_, rfl⟩
  have pk : key.pk (o (.a key.rho)) = ⟨f.origin.key.1, o (.a f.origin.key.1), f.origin.key.2⟩ := by rw [← ho]; rfl
  have e' : fixed o (KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2) = .pure true := by
    simp only [KeyOnly.stock, winOf, adversaryWins, Option.mem_def.1 hx, Option.elim, fixed_map]
    show (fixed o (.ask (.a key.rho) fun A => verify hash (key.pk A) f.msg f.sig >>= _)).map _ = _
    rw [fixed, fixed_bind, pk, hv, PMF.pure_bind, ← pk, fixed_bind, hm, PMF.pure_bind]
    refine (PMF.pure_map ..).trans (congrArg _ ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨u.1.1.1, fr⟩, decide_eq_true u.1.1.2⟩
  rw [e']; exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
theorem toGame_holds (level) : ToGame level := fun G A hG => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have : ∀ z : (toGame G).Z ⊕ Box.Ora, Countable (Two (toGame G).V Box.Ora.Ans z) := fun z => by rcases z with z | z; exacts [z.elim, this z]
  rw [forgery_eq]
  refine (Four.last_le _ (l' := fun f c => KeyOnly.stock false false (winOf c.log (pubs c.shared) f) c.shared.2)
    (l'' := fun _ _ => pure false) (fun _ (c : Config (scheme G)) => Inv c.log c.state c.shared) (fun g => at_pure inv_first) (fun g x c J => answer_keeps hG g x c J)
    (fun g f c J => (last_step level hG g f c J).trans le_self_add) A).trans ?_
  rw [Four.chance_false, add_zero, game, comp_on,
    ← on_via (ν' := laws (toGame G).ν Box.Ora.law) (fun z => call (Sum.inr z)) (lazy_second tools _ _)]
  refine on_le _ (fun _ c t => t = ((c.log, c.state), c.shared)) (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g f c t e => ?_) A
  · exact (avg_pure ..).trans_le ((h _ _ _ rfl).trans_eq (avg_pure ..).symm)
  · subst e
    show avg (fixed g (second _)) F ≤ avg (fixed g (_ <$> (down (front x _)).serve _ _)) F'
    rw [fixed_second', answer_eq, avg_map]
    refine le_of_le_of_eq ?_ (congrArg (avg · F') ((fixed_map ..).trans (congrArg _ (fixed_down g _ _))).symm)
    exact le_of_le_of_eq (avg_le_avg fun r _ => h _ _ _ rfl) (avg_map ..).symm
  · subst e; exact le_rfl
theorem againstQuantum (level) : AgainstQuantum level := fun G M n d h A ok hs hn hA hM => by
  obtain ⟨hv, hS⟩ := passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h hA) hM
  refine (toGame_holds level G _ ok).trans (KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
    (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) false).2
  · simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]
    have : (j : ℝ) ≤ (4096 * (5 * (M + 2) + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (sq_nonneg _) ?_
    gcongr
  · simp only [Gains.quantum, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
theorem againstClassical (level) : AgainstClassical level := fun G M n A ok hs hn hA hM => by
  intro N
  obtain ⟨hv, hS⟩ := passes ((tools.meets _ _ _ _ Threshold.Move.isOracle).1 A n hA) hM
  have N0 : 0 ≤ N := by positivity
  refine (toGame_holds level G _ ok).trans ((KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv hS
    (e := (n + 4096 * N) / 2 ^ 512) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, Real.sqrt_nonneg _⟩) false).2.trans (add_le_add le_rfl ?_))
  · simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]
    have : (j : ℝ) ≤ 4096 * N := by simp only [N]; exact_mod_cast hj
    refine max_le (div_nonneg (by positivity) (pow_nonneg zero_le_two _)) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + j) (by omega) hs.2.2.1
    simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]; exact_mod_cast this
  · simp only [Gains.counted, Gains.under, id, mul_zero, add_zero]
    rw [show ((1024 * (5 * (M + 2) + 2) : ℕ) : ℝ) = 1024 * N by simp only [N]; push_cast; rfl, Nat.cast_one, one_mul,
      show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    have : (0 : ℝ) ≤ n + 1024 * N := by positivity
    generalize (n + 1024 * N : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
theorem inOurGame : InOurGame := fun G level A => ⟨(((bearingPlain _ _ _ _ (model G)).2.2.2 _ _ level).1 A).1,
  toGame_holds level G A⟩
theorem unforgeable : Unforgeable := fun G M n level A ok s c a m => 
  ((againstClassical level G M n A ok s c a m).trans_eq (by
    rw [MoulinMajority.Forms.bound_eq]; unfold fixedPoint collision; push_cast; rfl))
theorem quantum : UnforgeableQuantum := fun G M n d h level A ok s c a m => 
  ((againstQuantum level G M n d h A ok s c a m).trans_eq (congrArg (· + _) (MoulinMajority.Forms.bound_eq ..)))
theorem standard : UnforgeableFromStandard := fun G M n level A ok s c a m =>
  have h : MoulinMajority.Classical G ((toGame G).run A) n (5 * (M + 2)) := ⟨ok, s, c, Forms.counted G M n A a m⟩
  ⟨fun L pre S l₁ l₂ => ((inOurGame G level A).2 ok).trans (MoulinMajority.Forms.fromStock G _ n _ h L pre S l₁ l₂),
    ((inOurGame G level A).2 ok).trans (MoulinMajority.Forms.fromLattices G _ n _ h)⟩
end MoulinMajority.Threshold.Refused.Proof
