import Refine.Nunatak.Proof.Signer.Methods
import Refine.Nunatak.Proof.Dealer.Proofs
import Refine.Nunatak.Proof.Dealer.Levels
import Refine.Nunatak.Proof.Dealer.Chain
import Refine.Nunatak.Proof.Check.Congr
import Refine.Nunatak.Proof.Adder
/-! # The signers as verifiers of the dealer's proof -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

/-- The two ends of a call that follows a reader. -/
theorem follows_cases {α β : Type} {r : Reader α} {y a} {res : core.result.Result β Abort} {a' Q} (h : Follows r y a res a' Q) :
    (∃ e, r ((bytes y.val).drop a) = .error e ∧ res = .Err e) ∨ ∃ v z, r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a') ∧
      res = .Ok z ∧ a ≤ a' ∧ a' ≤ y.val.length ∧ Q v z := by
  unfold Follows at h
  split at h
  · exact .inl ⟨_, ‹_›, h⟩
  · obtain ⟨z, a, b, c, rfl, d⟩ := h; exact .inr ⟨_, z, ‹_›, a, b, c, d⟩
theorem val_dealerCoins (g : Replies) (gs : Fin 6 → B64) : val g (I.dealerCoins gs) =
    (weightsFrom (g (.coin I.sid ((List.ofFn gs).take 1) [])).1, fun k : Fin 5 => pointOfChain g I.sid (List.ofFn gs) k) := by
  simp only [Nunatak.Engine.Inputs.dealerCoins, val_bind, val_ask, val_pure]
  refine Prod.ext rfl (funext fun k => ?_)
  fin_cases k <;> rfl
theorem flat_take (gs : List B64) (n : ℕ) : (gs.flatMap b64Bytes).take (64 * n) = (gs.take n).flatMap b64Bytes := by
  induction gs generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons, ← ih, List.take_append, b64Bytes_length,
        List.take_of_length_le (by rw [b64Bytes_length]; omega), show 64 * (n + 1) - 64 = 64 * n by omega]
theorem levels5 : nunatak.params.LEVELS.val = 5 := by unfold nunatak.params.LEVELS; rfl

variable [nunatak.Ext] {p : Plan} {s : Sid} {g : Oracle} {tr : Bytes} (L : Check.GfLaws) (G : Answers tr p g)
  {sid : Arr 64#usize} (hs : bytes sid.val = b64Bytes s) {d : Slice U8} {gs : List B64}
  (hd : bytes d.val = gs.flatMap b64Bytes) (six : gs.length = 6) {C : Check.Coins Check.gfReading}
  (hw : C.w = weightsFrom (g (.coin s (gs.take 1) [])).1) (hp : ∀ k : Fin 5, C.pts k = pointOfChain g s gs k)
include G hs hd six in
theorem last_point_spec : nunatak.engine.last_point sid d ⦃ r => ∃ ρ, r = .Ok ρ ∧ gf ρ = pointOfChain g s gs 4 ⦄ := by
  unfold nunatak.engine.last_point
  step with chain_coin_spec G sid hs d hd (k := 5) six le_rfl as ⟨c, hc⟩
  obtain ⟨ρ, rfl, e⟩ := (if_neg (by omega)).mp hc
  exact (WP.spec_ok _).2 ⟨ρ, rfl, e⟩
include L G hs hd six hw hp
theorem chain_at_spec {n : ℕ} (hn : n ≤ 2 ^ 24) (level : Usize) (h₁ : 1 ≤ level.val) (h₅ : level.val ≤ 5) :
    nunatak.engine.chain_coin_at sid d level ⦃ c => Check.Agrees Check.gfReading gfInst C n (level.val - 1) c ∧
      ¬ Check.WrongCoin Check.gfReading (level.val - 1) c ⦄ := by
  have len : d.val.length = 384 := by have := congrArg List.length hd; rw [digests_length, six] at this; simpa using this
  unfold nunatak.engine.chain_coin_at
  step as ⟨i, hi⟩
  step as ⟨y, hy, hy'⟩
  have e : bytes y.val = (gs.take level.val).flatMap b64Bytes := by
    rw [← flat_take, ← hd, hy, ← hi]; simp [bytes, List.slice, List.map_take]
  refine WP.spec_mono (chain_coin_spec G sid hs y e (k := level.val - 1) (by simp; omega) (by omega)) fun c hc => ?_
  split at hc
  · rename_i z
    obtain ⟨a, rfl, ha⟩ := hc
    have one : level.val = 1 := by omega
    rw [one] at ha
    exact ⟨agrees_oracle L G hs rfl C hn (by rw [hw, ha]) _, fun w => w z⟩
  · rename_i z
    obtain ⟨ρ, rfl, hρ⟩ := hc
    have same : pointOfChain g s (gs.take level.val) (level.val - 1 - 1) = pointOfChain g s gs (level.val - 1 - 1) := by
      unfold pointOfChain
      rw [List.take_take, coinsAfter_take g s gs (by omega), Nat.min_eq_left (by omega)]
    rw [same] at hρ
    refine ⟨fun _ _ => ⟨trivial, hρ.trans (hp ⟨_, _⟩).symm⟩, fun w => w.elim z fun w => ?_⟩
    have w' : Check.IsNode gfOf (gf ρ) := w
    rw [hρ] at w'
    exact point_not_node _ w'
variable (H : Check.Proves Check.gfReading gfInst)
include H
theorem first_levels_spec {pr u l f} (hn : pr.length ≤ 2 ^ 24)
    (hu : C.u0 = Check.drawn Check.gfReading f 0 (Check.offset pr.sum 4)) {V stream} (hf : Mldsa.Gives stream f 0)
    (hV : Check.SideAt V.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) 0) :
    nunatak.engine.first_levels V sid d stream ⦃ r => ∃ V', r = .Ok V' ∧
      Check.SideAt V'.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) 5 ⦄ := by
  have loop : nunatak.engine.first_levels_loop ⟨1#usize, nunatak.params.LEVELS, false⟩ sid d V stream true .Proof ⦃ r =>
      r.2.1 = true ∧ Check.SideAt r.1.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) 5 ⦄ := by
    unfold nunatak.engine.first_levels_loop
    refine incl_loop (fun y : _ × _ × _ × _ × _ => nunatak.engine.first_levels_loop.body sid d y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
      (fun j x => x.2.2.1 = true ∧
        Check.SideAt x.1.side true pr u l C (Check.given₁ pr.sum (Check.drawn Check.gfReading f 0)) (j - 1) ∧
        Mldsa.Gives x.2.1 f (Check.place Check.gfReading f 0 (Check.used pr.sum (j - 1)))) _ _ _ rfl
      (by show 1 ≤ nunatak.params.LEVELS.val; rw [levels5]; omega) ⟨rfl, hV, hf⟩ ?_ ?_
    · rintro j it it' ⟨V, st, _, why⟩ h₁ h₅ e ⟨rfl, a, b⟩
      have h₁ : 1 ≤ j.val := h₁
      have h₅ : j.val ≤ 5 := levels5 ▸ h₅
      simp only [nunatak.engine.first_levels_loop.body, e, bind_tc_ok, if_true]
      step with chain_at_spec L G hs hd six hw hp hn j h₁ h₅ as ⟨x, ag, good⟩
      obtain ⟨⟨r, V', st'⟩, e', post⟩ := WP.spec_imp_exists (H.first_level V pr u l C _ x st f 0 a ag (fun _ => trivial) b hu)
      simp only [e', bind_tc_ok]
      cases r with
      | Ok _ =>
        obtain ⟨-, -, a', b'⟩ := post
        rw [show j.val - 1 + 1 = j.val + 1 - 1 by omega] at a' b'
        exact ⟨_, rfl, rfl, a', b'⟩
      | Err _ => exact post.2.2.elim (fun x => absurd x.1 (by omega)) fun x => absurd x.2.1 good
    · rintro it it' ⟨V, st, _, why⟩ e ⟨rfl, a, -⟩
      rw [show nunatak.params.LEVELS.val + 1 - 1 = 5 by rw [levels5]] at a
      simp only [nunatak.engine.first_levels_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, a⟩
  unfold nunatak.engine.first_levels
  simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
  step with loop as ⟨V', fine, why, good, hV'⟩
  rw [if_pos good]
  exact (WP.spec_ok _).2 ⟨V', rfl, hV'⟩
/-- The values of level k of the dealer's proof in the bytes y, whose levels begin at a. -/
def levelIn (ns : ℕ) (y : Bytes) (a : ℕ) (k : Fin 5) : ℕ → GF :=
  Check.readVals (R := Check.gfReading) ((y.drop (a + 32 * Check.offset ns k)).take (32 * Check.count ns k))
theorem check_levels_spec (M : Methods S I P) {pr v l f} (hn : pr.length ≤ 2 ^ 24) (small : pr.sum ≤ 2 ^ 20)
    (hv : C.v0 = Check.drawn Check.gfReading f 0 0) (y : Slice U8) (short : y.val.length < 2 ^ 40) (sizes : Slice Usize)
    (hz : nats sizes.val = (List.range 5).map (32 * Check.count pr.sum ·)) (c : nunatak.engine.DealerCheck)
    (room : c.at.val + 32 * Check.offset pr.sum 5 ≤ y.val.length) (hf : Mldsa.Gives c.with_p f 0)
    (hV : ∀ given, Check.SideAt c.v2.side false pr v l C given 0) :
    nunatak.engine.check_levels c y sizes sid d ⦃ r => ∃ c', r = .Ok c' ∧
      Check.SideAt c'.v2.side false pr v l C (Check.given₂ pr.sum (levelIn pr.sum (bytes y.val) c.at.val)) 5 ⦄ := by
  have zl : sizes.val.length = 5 := by simpa [nats] using congrArg List.length hz
  have mono {j : ℕ} (h : j < 5) : Check.offset pr.sum j + Check.count pr.sum j ≤ Check.offset pr.sum 5 := by
    interval_cases j <;> simp only [Check.offset] <;> omega
  have loop : nunatak.engine.check_levels_loop ⟨1#usize, nunatak.params.LEVELS, false⟩ y sizes sid d c true .Proof ⦃ r =>
      r.2.1 = true ∧ Check.SideAt r.1.v2.side false pr v l C (Check.given₂ pr.sum (levelIn pr.sum (bytes y.val) c.at.val)) 5 ⦄ := by
    unfold nunatak.engine.check_levels_loop
    refine incl_loop (fun z : _ × _ × _ × _ => nunatak.engine.check_levels_loop.body y sizes sid d z.1 z.2.1 z.2.2.1 z.2.2.2)
      (fun j x => x.2.1 = true ∧ x.1.at.val = c.at.val + 32 * Check.offset pr.sum (j - 1) ∧
        Check.SideAt x.1.v2.side false pr v l C (Check.given₂ pr.sum (levelIn pr.sum (bytes y.val) c.at.val)) (j - 1) ∧
        Mldsa.Gives x.1.with_p f (Check.place Check.gfReading f 0 (if j - 1 = 5 then 1 else 0))) _ _ _ rfl
      (by show 1 ≤ nunatak.params.LEVELS.val; rw [levels5]; omega) ⟨rfl, rfl, hV _, hf⟩ ?_ ?_
    · rintro j it it' ⟨k, _, why⟩ h₁ h₅ e ⟨rfl, pos, a, b⟩
      have h₁ : 1 ≤ j.val := h₁
      have h₅ : j.val ≤ 5 := levels5 ▸ h₅
      dsimp only at pos a b
      simp only [nunatak.engine.check_levels_loop.body, e, bind_tc_ok, if_true]
      step as ⟨i, hi⟩
      step as ⟨n, hn'⟩
      have size : n.val = 32 * Check.count pr.sum (j.val - 1) := by
        have := congrArg (·[i.val]?) hz
        simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < sizes.val.length by omega),
          List.getElem?_range (show i.val < 5 by omega), Option.map_some, Option.some.injEq] at this
        rw [← hi, ← this, hn']
      have m := mono (show j.val - 1 < 5 by omega)
      have cap := count_le' small (show j.val - 1 ≤ 4 by omega)
      step with chain_at_spec L G hs hd six hw hp hn j h₁ h₅ as ⟨x, ag, good⟩
      unfold nunatak.engine.DealerCheck.level
      obtain ⟨⟨r₀, a'⟩, e₀, F⟩ := WP.spec_imp_exists (M.take y k.at n (by omega) short (by omega))
      have cutv : cut n.val ((bytes y.val).drop k.at.val) = .ok (((bytes y.val).drop k.at.val).take n.val,
          ((bytes y.val).drop k.at.val).drop n.val) := if_neg (by simp [bytes]; omega)
      rcases follows_cases F with ⟨_, z, -⟩ | ⟨w, z, F', rfl, -, -, hz', ea⟩
      · rw [cutv] at z; cases z
      obtain rfl : w = ((bytes y.val).drop k.at.val).take n.val := by rw [cutv] at F'; exact (Prod.mk.inj (Except.ok.inj F')).1.symm
      obtain ⟨⟨r, V', st'⟩, e', post⟩ := WP.spec_imp_exists (H.second_level k.v2 pr v l C _ _ x z k.with_p f 0 a ag
        (fun _ => trivial) b hv)
      simp only [e₀, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
      rw [e']
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      cases r with
      | Ok _ =>
        obtain ⟨lt, -, -, a', b'⟩ := post
        have up : Function.update (levelIn pr.sum (bytes y.val) c.at.val) ⟨_, lt⟩ (Check.readVals (R := Check.gfReading)
            (bytes z.val)) = levelIn pr.sum (bytes y.val) c.at.val := by
          rw [hz', pos, size]; exact Function.update_eq_self _ _
        replace a' := (congrArg (fun m => Check.SideAt V'.side false pr v l C (Check.given₂ pr.sum m) (j.val - 1 + 1)) up).mp a'
        rw [show j.val - 1 + 1 = j.val + 1 - 1 by omega] at a'
        rw [show j.val - 1 + 1 = j.val + 1 - 1 by omega] at b'
        refine (WP.spec_ok _).2 ⟨_, rfl, rfl, ?_, a', b'⟩
        show _ = c.at.val + 32 * Check.offset pr.sum (j.val + 1 - 1)
        rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, Check.offset, ea, pos, size]; omega
      | Err _ =>
        have read : Check.Readable (R := Check.gfReading) pr.sum (j.val - 1) (bytes z.val) := by
          have lz : (bytes z.val).length = 32 * Check.count pr.sum (j.val - 1) := by rw [hz']; simp [bytes]; omega
          exact ⟨lz, fun q hq => Option.some_ne_none _⟩
        rcases post.2.2 with w | w | w
        exacts [absurd w.1 (by omega), absurd read w.2.1, absurd w.2.2.1 good]
    · rintro it it' ⟨k, _, why⟩ e ⟨rfl, -, a, -⟩
      rw [show nunatak.params.LEVELS.val + 1 - 1 = 5 by rw [levels5]] at a
      simp only [nunatak.engine.check_levels_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, a⟩
  unfold nunatak.engine.check_levels
  simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
  step with loop as ⟨c', fine, why, good, hc'⟩
  rw [if_pos good]
  exact (WP.spec_ok _).2 ⟨c', rfl, hc'⟩

end Refine.Nunatak.Engine.Exchange
