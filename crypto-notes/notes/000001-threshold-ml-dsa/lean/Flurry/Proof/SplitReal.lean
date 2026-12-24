import Flurry.Proof.BaseRun
import Flurry.Proof.Plan
import Common.Basic
import Common.Prog
import Common.Oracle
import Common.OracleGames.Proof.Relabel
import Common.OracleGames.Proof.Move
import Common.MLDSA
import Common.Tools.Mean
import Common.Coin
import Common.OracleGames.Statement.Base
import Common.Dist
import Common.Laws
/-! # Split: the real game is at most the game with a log -/
noncomputable section
open Common
namespace Flurry.Cut
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

def lowLaw : (z : Bytes ⊕ GIn G) → PMF (Low G z) | .inl _ => unif Out | .inr x => x.law
def toPlain : Bytes ⊕ GIn G → Bytes ⊕ Own G | .inl y => .inl y | .inr x => .inr (.g x)
def fromPlain : (z : Bytes ⊕ GIn G) → Plain G (toPlain z) → Low G z | .inl _, v => v | .inr _, v => v
theorem fixed_renamed (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    Common.fixed g (renamed e m p) = Common.fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem Pr_low (p : Prog (Bytes ⊕ GIn G) (Low G) Prop) :
    Pr (aside GIn.law p) = (chance (renamed toPlain fromPlain p)).toReal := by
  have a : law (aside GIn.law p) (fun _ => none) = lazy lowLaw p fun _ => none := by
    rw [older.1]
    refine (Common.moved _ _ _ _ _ _ _ p _ _).trans ?_
    congr 1 <;> funext z <;> cases z <;> rfl
  rw [Pr, a, chance, lazy_renamed (ν := lowLaw) (T := fun _ => none)]
  · rintro (_ | _) (_ | _) h <;> cases h <;> rfl
  · rintro (_ | _) <;> exact PMF.map_id _
  · exact fun _ => rfl

/-- The secrets of the real code are those of the code with a log. -/
structure Match (m : Mem G) (s : Secrets G) (K : Mid G) : Prop where
  pair : s.pair = (pairKey · K.pair)
  seed : s.seed = K.seed
  share : s.F = K.F
  nonce : ∀ τ a, m.tokens τ = some a → τ < m.next ∧ s.y τ = modq (K.x τ).1
theorem Match.mono {m m' : Mem G} {s K} (h : Match m s K) (hn : m.next ≤ m'.next)
    (ht : ∀ τ a, m'.tokens τ = some a → ∃ a', m.tokens τ = some a') : Match m' s K :=
  ⟨h.pair, h.seed, h.share, fun τ a e => by
    obtain ⟨a', e'⟩ := ht τ a e; exact ⟨(h.nonce τ a' e').1.trans_le hn, (h.nonce τ a' e').2⟩⟩
theorem kept_token {m : Mem G} {τ τ' : ℕ} {a a' : Token G} {o : Option (Token G)} (h : m.tokens τ = some a)
    (e : update m.tokens τ o τ' = some a') : ∃ b, m.tokens τ' = some b := by
  by_cases n : τ' = τ
  · exact ⟨a, n ▸ h⟩
  · exact ⟨a', by rwa [update_of_ne n] at e⟩
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (m : Mem G)
abbrev lowOf : (z : Bytes ⊕ GIn G) → Low G z := fun z => fromPlain z (g (toPlain z))
theorem key_le (i j : Party G) (x : Paired G) :
    ALe (lowOf g) g (Match m) (paired m i j x) (withKey m i j x) fun _ => Match m := by
  rintro ⟨_, _, _, _⟩ K h F F' _ hF
  obtain rfl := h.pair
  simp only [paired, withKey, act_run_bind, get_run, pure_bind, up_run, fx_map, own, fx_call, mean_map, mean_pure]
  exact hF _ _ _ h
theorem keys_le (J : Finset (Party G)) {f : Party G → Act (Secrets G) (Low G) Share} {f' : Party G → MidAct G Share}
    (h : ∀ j, ALe (lowOf g) g (Match m) (f j) (f' j) fun _ => Match m) :
    ALe (lowOf g) g (Match m) (each G.N fun j => if j ∈ J then f j else pure 0)
      (each G.N fun j => if j ∈ J then f' j else pure 0) fun _ => Match m :=
  .each fun j => .ite _ (fun _ => h j) fun _ => .pure _ fun _ _ h => h
theorem share_le (κ k r w sum) : ALe (lowOf g) g (Match m) (share m κ k r w sum) (shareBy withKey m κ k r w sum)
    fun _ => Match m := by
  unfold share shareBy
  refine (keys_le g m _ fun j => key_le g m k.i j (.deal k.grp j k.i (k.ds j))).bind (fun u => ?_) fun _ _ h => h
  refine .modify_bind _ _ (key_le g m k.i k.i (.keep k.i k.grp r k.ds _)) fun s K h => ⟨h.pair, h.seed, ?_, h.nonce⟩
  show update s.F κ _ = update K.F κ _
  rw [h.share]
/-- close and shut. If y holds, the nonce at the next number is that of x. -/
theorem shut_le (st x v) (y : Prop) : ALe (lowOf g) g (fun s K => Match m s K ∧ (y → s.y m.next = modq x.1))
    (close m st v) (shut m st x v) fun r s K => r ≠ none ∧ Match m s K ∧ (y → s.y m.next = modq (K.x m.next).1) := by
  intro s K h F F' _ hF
  simp only [close, shut, act_run_bind, up_run, fx_bind, fx_map, fx_sample, own, fx_call, mean_bind, mean_map, mean_pure,
    modify_run, fx_pure, act_run_pure]
  refine mean_mono _ fun sd _ => hF _ _ _ ⟨by simp, ⟨h.1.pair, ?_, h.1.share, fun τ a e => ⟨(h.1.nonce τ a e).1, ?_⟩⟩, ?_⟩
  · show update s.seed _ _ = update K.seed _ _
    rw [h.1.seed]
  · show s.y τ = modq (update K.x m.next x τ).1
    rw [update_of_ne (h.1.nonce τ a e).1.ne]; exact (h.1.nonce τ a e).2
  · show y → s.y m.next = modq (update K.x m.next x m.next).1
    rw [update_self]; exact h.2
theorem commit_le (A : Mat) (k : Key G) : ALe (lowOf g) g (Match m) ((real A).commit m k) ((logged A).commit m k)
    fun r s K => r ≠ none ∧ Match m s K ∧ (True → s.y m.next = modq (K.x m.next).1) := by
  intro s K h F F' hB hF
  simp only [real, logs, act_run_bind, up_run, fx_bind, fx_map, fx_sample, mean_bind, mean_map, modify_run, pure_bind]
  refine mean_mono _ fun x _ => shut_le g m (k.token k.i) x (tokenPad A k x) True
    { s with y := update s.y m.next (modq x.1) } K ⟨⟨h.pair, h.seed, h.share, fun τ a e => ⟨(h.nonce τ a e).1, ?_⟩⟩,
    fun _ => update_self ..⟩ F F' hB hF
  show update s.y m.next _ τ = _
  rw [update_of_ne (h.nonce τ a e).1.ne]; exact (h.nonce τ a e).2
/-- A relation with no bad states is a Hook. -/
theorem hook {σ τ α : Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z} {S : Mem G → σ → τ → Prop} {Pre Pre' : σ → τ → Prop}
    {p : Act σ V α} {p' : Act τ V' α} {Post} {m0 : Mem G} {e : α → Mem G} (h : ALe g g' Pre p p' Post)
    (i : ∀ s t, Pre' s t → Pre s t) (j : ∀ r s t, Post r s t → S (r.elim m0 e) s t) :
    Hook g g' (fun _ => True) S (fun _ _ => False) Pre' p p' m0 e :=
  h.conseq i (fun r s t h => .inl (j r s t h)) fun _ _ h => h.elim
theorem Match.after {s K} (h : Match m s K) {α} (r : Option α) {m0 : Mem G} {e : α → Mem G} (h0 : Match m0 s K)
    (he : ∀ a, m.next ≤ (e a).next ∧ ∀ τ b, (e a).tokens τ = some b → ∃ b', m.tokens τ = some b') :
    Match (r.elim m0 e) s K := by
  cases r with
  | none => exact h0
  | some a => exact h.mono (he a).1 (he a).2
theorem real_hooks (rho : Rho) (A : Mat) : Hooks (lowOf g) g (real A) (logged A) rho A (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ => True) Match (fun _ _ => False) m := by
  have same {s K} (h : Match m s K) {m' : Mem G} (e : m'.tokens = m.tokens) (n : m.next ≤ m'.next) : Match m' s K :=
    h.mono n fun _ a ha => ⟨a, e ▸ ha⟩
  have seed (o : ℕ) : ALe (lowOf g) g (Match m) (do pure ((← get).seed o)) (do pure ((← get).seed o)) fun _ => Match m :=
    .get_bind fun s K h => by rw [h.seed]; exact .pure _ (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ h => ⟨h.pair, h.seed, h.share, h.nonce⟩,
    fun _ _ _ _ h => same h rfl le_rfl, fun _ _ _ _ _ _ _ _ _ h => same h rfl le_rfl,
    fun _ _ _ _ _ _ ha _ _ h => h.mono le_rfl fun _ _ e => kept_token ha e, fun grp i _ => ?_, fun o e a sum kid _ _ => ?_,
    fun κ k j _ _ => ?_, fun κ k d tag _ _ _ => ?_,
    fun κ k sp sum pad w _ _ => ?_, fun κ k _ => ?_, fun κ τ k d a mu salt T L sum msg _ _ ha _ => ?_,
    fun τ sd a ct k pad w out o β ha _ _ => ?_, fun grp i r ds sum v w _ _ _ => ?_, fun κ k j nu γ _ _ _ => ?_,
    fun κ k nu J γ tag _ _ => ?_⟩
  · refine hook (Post := fun _ => Match m) ?_ (fun _ _ h => h) fun r s K h =>
      h.after m r h fun _ => ⟨Nat.le_succ _, fun _ b e => ⟨b, e⟩⟩
    refine (ALe.sample (Post := fun _ => Match m) _ fun _ _ _ _ h => h).bind (fun x => ?_) fun _ _ h => h
    refine ALe.bind (Mid := fun _ => Match m)
      ((shut_le g m _ x _ False).conseq (fun _ _ h => ⟨h, False.elim⟩) (fun _ _ _ h => .inl h.2.1) fun _ _ h => h)
      (fun sent => ?_) fun _ _ h => h
    exact (ALe.each fun j => key_le g m i j (.deal grp i j sent.1)).bind (fun _ => .pure _ fun _ _ h => h) fun _ _ h => h
  · exact hook (seed o) (fun _ _ h => h.1) fun r s K h => h.after m r h fun _ => ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
  · exact hook (key_le g m k.i j (.tag k.kid k.i j (.agree k.sum))) (fun _ _ h => h) fun r s K h =>
      h.after m r h fun _ => ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
  · refine hook (Post := fun _ => Match m) ?_ (fun _ _ h => h) fun r s K h =>
      h.after m r h fun _ => by split_ifs <;> exact ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
    exact .each fun j => .ite _ (fun _ => (key_le g m k.i j (.tag k.kid j k.i (.agree k.sum))).bind
      (fun _ => .pure _ fun _ _ h => h) fun _ _ h => h) fun _ => .pure _ fun _ _ h => h
  · exact hook (share_le g m _ _ _ _ _) (fun _ _ h => h.1) fun r s K h => h.after m r h fun _ => ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
  · refine hook (commit_le g m A k) (fun _ _ h => h) ?_
    · rintro (_ | out) s K ⟨h0, h, hy⟩
      · exact (h0 rfl).elim
      · refine ⟨h.pair, h.seed, h.share, fun τ a e => ?_⟩
        by_cases n : τ = m.next
        · subst n; exact ⟨Nat.lt_succ_self _, hy trivial⟩
        · have := h.nonce τ a ((update_of_ne n _ _).symm.trans e)
          exact ⟨this.1.trans (Nat.lt_succ_self _), this.2⟩
  · exact hook (seed τ) (fun _ _ h => h.1) fun r s K h => h.after m r h fun _ => ⟨le_rfl, fun _ _ e => kept_token ha e⟩
  · refine hook (Post := fun _ => Match m) ?_ (fun _ _ h => h.1) fun r s K h =>
      h.after m r (h.mono le_rfl fun _ _ e => kept_token ha e) fun _ => ⟨le_rfl, fun _ _ e => kept_token ha e⟩
    refine (keys_le g m _ fun j => key_le g m k.i j (.mask k.kid β _ _)).bind (fun v => .get_bind fun s K h => ?_)
      fun _ _ h => h
    rw [(h.nonce τ a ha).2, h.share]
    exact .pure _ (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  · refine hook (Post := fun _ => Match m) ?_ (fun _ _ h => h.1) fun r s K h =>
      h.after m r h fun _ => ⟨Nat.le_succ _, fun _ b e => ⟨b, e⟩⟩
    exact (share_le g m _ _ _ _ _).bind (fun _ => .test_bind _ (fun _ => .sample _ fun _ _ _ _ h => h) fun _ _ _ h => h)
      fun _ _ h => h
  · exact hook (key_le g m k.i j (.tag k.kid k.i j (.gift nu γ))) (fun _ _ h => h) fun r s K h =>
      h.after m r h fun _ => ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
  · refine hook (Post := fun _ => Match m) ?_ (fun _ _ h => h) fun r s K h =>
      h.after m r h fun _ => ⟨le_rfl, fun _ b e => ⟨b, e⟩⟩
    exact .each fun j => .ite _ (fun _ => (key_le g m k.i j (.tag k.kid j k.i (.gift nu (γ j)))).bind
      (fun _ => .pure _ fun _ _ h => h) fun _ _ h => h) fun _ => .pure _ fun _ _ h => h
theorem real_le (E : Event G) (𝒜 : Attacker G) : odds 𝒜 E ≤ (keyedGame (fun f ok _ m _ => E f ok m) 𝒜).toReal := by
  rw [odds, Pr_low]
  refine ENNReal.toReal_mono (chance_ne_top _) (le_trans (chance_le 1 0 fun g => ?_) (by rw [one_mul, add_zero]; rfl))
  rw [one_mul, add_zero, fixed_renamed, mean_game]
  simp only [play, fx_bind, fx_sample, mean_bind, fixed_serve, fx_pure, mean_pure, mean_map']
  refine mean_mono _ fun A _ => mean_mono _ fun p _ => mean_mono _ fun rho _ => ?_
  exact worth_rel (g := lowOf g) (c := real A) (W := fun f ok _ m _ => E f ok m) sees_true (fun m _ => real_hooks g m rho A)
    (fun _ _ _ _ _ => trivial) (fun _ _ h => h.elim) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ _ _ _ h => h) _ (.empty, ⟨(pairKey · p), 0, 0, 0⟩) _ ⟨rfl, trivial, rfl, rfl, rfl, fun _ _ h => by cases h⟩
end Flurry.Cut
