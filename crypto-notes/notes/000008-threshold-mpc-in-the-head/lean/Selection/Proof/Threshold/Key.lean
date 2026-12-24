import Selection.Proof.Threshold.KeyMath
import Selection.Spec.ThresholdSanity
/-! The box against the functionality with the simulator. -/
namespace Selection.Thr.Key
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (samples_random samples_bits)
open Protocol
variable {G : Protocol} {B : Box} {α β σ : Type} (F : G.S.Functions) (h : Handler G.PrfSig G.S.All σ)
  {pk : G.S.PK} {w : G.S.Key} {ε : Rat}

theorem X_share {S : Sig} {τ : Type} {m} (g : Handler S G.S.All τ) (x : Vector G.K m) (s U) :
    X F g (G.share x) s U = avg fun co => U (G.shareOf x co) s := by
  simp only [share_eq, X_bind, X_pure, X_samples _ _ (((samples_random _).vec _).vec _)]

theorem X_deal (s U) : X F h (G.deal B w) s U = dealt B w (U · s) := by
  simp only [deal, bind_eq, X_bind, X_samples _ _ (samples_random _), X_share]; rfl

theorem below_X {P : α → Prop} {p : Prog G.PrfSig α} (hp : All P p) (T : σ) {U V : Shares G → α → σ → Rat}
    (hb : ∀ r T, P r → Below B w ε (U · r T) (V · r T)) :
    Below B w ε (fun a => X F h p T (U a)) fun a => X F h p T (V a) :=
  by
  have all := hp.simulate h T
  unfold X
  generalize p.simulate h T = p at all
  have all' : All (fun r : α × σ => Below B w ε (U · r.1 r.2) (V · r.1 r.2)) p := All.mono all fun r hr => hb r.1 r.2 hr
  exact below_ex (G := G) (B := B) (w := w) (ε := ε) (O := G.S.All) (H := F) (p := p) (U := fun r a => U a r.1 r.2)
    (V := fun r a => V a r.1 r.2) all'

theorem presign_stores (sid given s) :
    All (fun r => r.1.isSome → (r.2.sessions.lookup sid).isSome) (G.oracles pk w (.presign sid given) s) := by
  simp only [oracles, bind_eq, pure_eq]
  split
  · exact nofun
  · exact all_then fun _ => all_then fun _ => all_then fun _ => all_then fun _ => fun _ => by simp

theorem X_check (a first given keys s T U) (nd : first.Nodup ∧ first.length = G.t) :
    X F h (G.boxOracles B pk w a (.check first given) (keys, s)) T U = avg fun ω : G.K =>
      if ω * check B (G.input a first given) ≠ 0 then U (some (ω * check B (G.input a first given)), keys ++ [none], s) T
      else U (some 0, keys ++ [some (G.keyOf (G.input a first given))], s) T := by
  simp only [boxOracles, not_not_intro nd, ite_false, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (samples_random _)]
  refine avg_congr fun ω => ?_
  unfold check
  generalize ω * (_ + G.tag B _ _) = v
  by_cases e : v = 0 <;> simp [e]

/-- A session under the key `key`. -/
theorem X_presign {a b sid given keys s key} (e : keys.getD b none = some key) (T U) :
    X F h (G.boxOracles B pk w a (.presign b sid given) (keys, s)) T U =
      X F h (G.oracles pk key (.presign sid given) s) T fun r T => match r.1 with
        | some blob => avg fun p => U (.ok blob p, keys, r.2) T
        | none => U (.refused, keys, r.2) T := by
  simp only [boxOracles, e, bind_eq, pure_eq, X_bind]
  refine expect_congr_on (all_lift _ ((presign_stores sid given s).simulate h T)) ?_
  rintro ⟨⟨blob, s'⟩, T'⟩ hr
  cases blob with
  | none => rfl
  | some blob =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hr rfl)
    dsimp only at hx ⊢
    simp only [hx, X_bind, X_pure, X_samples _ _ ((samples_random _).vec _)]
    exact reg_left x.1.2.1 fun p => U (.ok blob p, keys, s') T'

def keysOf (w : G.S.Key) (passed : List Bool) : List (Option G.S.Key) := passed.map fun b => if b then some w else none

theorem keysOf_getD (passed : List Bool) (b) : (keysOf w passed).getD b none = if passed.getD b false then some w else none := by
  rw [keysOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases passed[b]? <;> rfl

variable (pk w) in
def left (Φ : α → State G → Rat) (A : Prog (G.BoxApi B) α) (keys : List (Option G.S.Key)) (s : State G) (T : σ) (a : Shares G) : Rat :=
  X F h (A.simulate (G.boxOracles B pk w a) (keys, s)) T fun r _ => Φ r.1 r.2.2
variable (pk w) in
def right (Φ : α → State G → Rat) (A : Prog (G.BoxApi B) α) (passed : List Bool) (s : State G) (T : σ) (a : Shares G) : Rat :=
  X F h ((A.simulate (G.boxSimulator B a) passed).simulate (G.oracles pk w) s) T fun r _ => Φ r.1.1 r.2

variable {Φ : α → State G → Rat}

theorem left_query (q k keys s T a) : left F h pk w Φ (.query (S := G.BoxApi B) q k) keys s T a =
    X F h (G.boxOracles B pk w a q (keys, s)) T fun r T => left F h pk w Φ (k r.1) r.2.1 r.2.2 T a := by
  simp only [left, simulate_query, X_bind]
theorem right_query (q k passed s T a) : right F h pk w Φ (.query (S := G.BoxApi B) q k) passed s T a =
    X F h ((G.boxSimulator B a q passed).simulate (G.oracles pk w) s) T fun r T => right F h pk w Φ (k r.1.1) r.1.2 r.2 T a := by
  simp only [right, simulate_query, simulate_bind, X_bind]

theorem run (hG : G.Valid) (hc : G.corrupt.length < G.t) (hB : B.Fits G) (h0 : ∀ x s, 0 ≤ Φ x s) (h1 : ∀ x s, Φ x s ≤ 1)
    (A : Prog (G.BoxApi B) α) (n : Nat) (hA : A.AtMost BoxCall.isCheck n) (passed s T) :
    Below B w (((B.degree * n : Nat) : Rat) / 2 ^ G.S.lam) (left F h pk w Φ A (keysOf w passed) s T)
      (right F h pk w Φ A passed s T) := by
  induction A generalizing n passed s T with
  | pure x => exact (below_const hG hc (Φ x s)).mono (div_nonneg _ _)
  | unif m c ih =>
    refine (below_avg fun i => ih i n (hA i) passed s T).congr (fun a => ?_) fun a => ?_
    · simp only [left, simulate_unif, X_unif]
    · simp only [right, simulate_unif, X_unif]
  | query q k ih =>
    obtain ⟨hq, hA⟩ := atMost_query.1 hA
    refine Below.congr ?_ (left_query F h q k _ s T) (right_query F h q k _ s T)
    cases q with
    | check first given =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hq rfl; omega⟩
      replace ih := fun r => ih r n (hA r)
      have e : ((B.degree * (n + 1) : Nat) : Rat) / 2 ^ G.S.lam =
          ((B.degree * n : Nat) : Rat) / 2 ^ G.S.lam + (B.degree : Rat) / 2 ^ G.S.lam := by
        rw [Nat.mul_succ, Rat.natCast_add]; grind
      rw [e]
      by_cases nd : first.Nodup ∧ first.length = G.t
      · have no : keysOf w passed ++ [none] = keysOf w (passed ++ [false]) := by simp [keysOf]
        have yes : keysOf w passed ++ [some w] = keysOf w (passed ++ [true]) := by simp [keysOf]
        refine (below_check hG hc hB (G.interpolate first) (G.input · first given)
          (fun x co => interpolate_shareOf hG (Nat.zero_lt_of_lt hc) nd.1 (Nat.le_of_eq nd.2.symm) x co) (local_shift first given)
          (fun v => left F h pk w Φ (k (some v)) (keysOf w passed ++ [none]) s T)
          (fun v => right F h pk w Φ (k (some v)) (passed ++ [false]) s T)
          (fun x => left F h pk w Φ (k (some 0)) (keysOf w passed ++ [some x]) s T)
          (right F h pk w Φ (k (some 0)) (passed ++ [true]) s T)
          (fun _ _ => expect_nonneg _ fun _ => h0 ..) (fun _ _ => expect_le _ fun _ => h1 ..)
          (fun _ => no ▸ ih _ _ _ _) (yes ▸ ih _ _ _ _)).congr (fun a => X_check F h a first given _ s T _ nd) fun a => ?_
        simp only [boxSimulator, not_not_intro nd, ite_false, simulate_ite, X_ite, bind_eq, pure_eq, simulate_bind, simulate_pure,
          (samples_random _).simulate, X_bind, X_pure, X_samples _ _ (samples_random _)]
      · simp only [boxOracles, boxSimulator, ite_eq_left nd]
        exact (ih none passed s T).mono (le_add_nonneg (div_nonneg _ _))
    | presign b sid given =>
      replace ih := fun r => ih r n (hA r)
      have ck := keysOf_getD (w := w) passed b
      cases e : passed.getD b false
      · rw [e] at ck
        refine (below_avg fun v => ih (.stopped v) passed s T).congr (fun a => ?_) fun a => ?_
        · simp only [boxOracles, ck, Bool.false_eq_true, ite_false, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (samples_bits _)]
        · simp only [boxSimulator, e, Bool.false_eq_true, not_false_eq_true, ite_true, bind_eq, pure_eq, simulate_bind, simulate_pure,
            (samples_bits _).simulate, X_bind, X_pure, X_samples _ _ (samples_bits _)]
      · rw [e] at ck
        simp only [X_presign F h ck, boxSimulator, e, not_true, ite_false, simulate_query, X_bind]
        refine below_X F h (all_of_forall (fun _ => trivial) _) T ?_
        rintro ⟨blob, s'⟩ T' -
        cases blob with
        | none => exact ih .refused passed s' T'
        | some blob =>
          simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, ((samples_random _).vec _).simulate, X_bind, X_pure,
            X_samples _ _ ((samples_random _).vec _)]
          exact below_avg fun p => ih (.ok blob p) passed s' T'
    | _ =>
      simp only [boxOracles, boxSimulator, bind_eq, pure_eq, simulate_query, simulate_pure, X_bind, X_pure]
      exact below_X F h (all_of_forall (fun _ => trivial) _) T fun r T' _ => ih r.1 n (hA r.1) passed r.2 T'

theorem play_le (hh : Passes h) (hG : G.Valid) (hc : G.corrupt.length < G.t) (hB : B.Fits G) (A : G.BoxForger B) (n : Nat)
    (hA : ∀ pk sh, (A pk sh).AtMost BoxCall.isCheck n) (Ψ : G.Outcome → Rat) (h0 : ∀ o, 0 ≤ Ψ o) (h1 : ∀ o, Ψ o ≤ 1) (T) :
    X F h (G.boxPlay B A) T (fun o _ => Ψ o) ≤
      X F h (G.play (G.ofBox B A)) T (fun o _ => Ψ o) + ((B.degree * n : Nat) : Rat) / 2 ^ G.S.lam := by
  simp only [boxPlay, play, ofBox, bind_eq, pure_eq, X_bind, X_pure, X_call F hh, X_deal, simulate_bind, simulate_pure, share_eq,
    (((samples_random _).vec _).vec _).simulate, X_samples _ _ (((samples_random _).vec _).vec _)]
  refine ex_le_add F _ fun kp => ?_
  have := below_split (g := G.leak) (fun a b e => funext fun i => by unfold leak; split; rw [e i ‹_›]; rfl)
    (fun l => run (pk := kp.1) (w := kp.2) (Φ := fun o s => Ψ (kp.1, o, s)) F h hG hc hB (fun _ _ => h0 _) (fun _ _ => h1 _)
      (A kp.1 l) n (hA _ l) [] {} T) (fun _ => 1) (fun _ => by decide) fun _ _ _ => rfl
  simpa only [Rat.one_mul, zeroed, avg_add, avg_const, left, right, keysOf, List.map_nil] using this

theorem honest_run {a : Shares G} {keys} {g : (q : Call G) → Prog (G.BoxApi B) (G.Api.R q)}
    (hg : ∀ q s T U, X F h ((g q).simulate (G.boxOracles B pk w a) (keys, s)) T U =
      X F h (G.oracles pk w q s) T fun r T => U (r.1, keys, r.2) T)
    (A : Prog G.Api α) (s T) (U : α → State G → Rat) :
    X F h ((A.lift (S := G.Api) g).simulate (G.boxOracles B pk w a) (keys, s)) T (fun r _ => U r.1 r.2.2) =
      X F h (A.simulate (G.oracles pk w) s) T fun r _ => U r.1 r.2 := by
  induction A generalizing s T with
  | pure x => rfl
  | unif m c ih => simp only [lift_unif, simulate_unif, X_unif, ih]
  | query q k ih => simp only [lift_query, simulate_bind, simulate_query, X_bind, hg, ih]

theorem X_checks {a first} (nd : first.Nodup ∧ first.length = G.t) (l : List (Vector G.Tagged G.n)) (keys s T U) {c : Rat}
    (hU : ∀ x keys', keys'.length = keys.length + l.length → U (x, keys', s) T = c) :
    X F h ((mapList (β := Option G.K) (fun given => ask (S := G.BoxApi B) (.check first given)) l).simulate
      (G.boxOracles B pk w a) (keys, s)) T U = c := by
  induction l generalizing keys U with
  | nil => exact hU _ _ rfl
  | cons g l ih =>
    simp only [mapList, simulate_bind, simulate_ask (S := G.BoxApi B), simulate_pure, X_bind, X_pure]
    rw [X_check F _ _ _ _ _ _ _ _ nd]
    refine (avg_congr fun ω => ?_).trans (avg_const _)
    split <;> exact ih _ _ fun _ _ e => hU _ _ (by simp at e ⊢; omega)

theorem game_eq (f) (A : G.Forger) : G.S.probWith F (G.game f A) = G.S.probWith F (G.withPrf f (G.play A) >>= G.wins) := by
  simp only [probWith_eq, game, experiment, bind_eq, ex_bind, ex_withPrf, X_bind, X_call F (passes_real f)]

end Selection.Thr.Key

namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
open Faest.GF (sumOver)
open Selection.Thr Selection.Thr.Key

theorem keyCheckSound : KeyCheckSound := fun G hG hc B hB F f A q hA test => by
  simp only [probWith_eq, bind_eq, ex_bind, ex_withPrf]
  exact play_le F _ (passes_real f) hG hc hB A q hA _ (fun _ => expect_nonneg _ fun _ => ind_nonneg _)
    (fun _ => expect_le _ fun _ => ind_le_one _) _

theorem onBox_of (h : Unforgeable) (hw : WrapperCalls) : UnforgeableOnBox := fun G hG hc B hB F f A q q₂ hA => by
  have a := keyCheckSound G hG hc B hB F f A q (fun pk sh => (hA pk sh).1) G.wins
  have b := h G hG hc F f (G.ofBox B A) q₂ ((hw G).1 B A _ q₂ fun pk sh => (hA pk sh).2)
  rw [game_eq] at b
  rw [Rat.natCast_add, show G.boxGame B f A = G.withPrf f (G.boxPlay B A) >>= G.wins from rfl]
  exact (by intros; grind : ∀ x y z u v N : Rat, x ≤ y + u / N → y ≤ z + v / N → x ≤ z + (u + v) / N) _ _ _ _ _ _ a b

theorem Sanity.honestBox : Sanity.HonestBox := fun G hG ht B first nd len earlier F f A test => by
  simp only [probWith_eq, bind_eq, ex_bind, ex_withPrf, boxPlay, play, pure_eq, X_bind, X_pure, X_call F (passes_real f), X_deal]
  refine congrArg _ (funext fun kp => ?_)
  refine (avg_congr fun ξ => (avg_congr fun co => ?_).trans (avg_const _)).trans (avg_const _)
  have e : G.input (G.shareOf (tagged B kp.2 ξ) co) first (.ofFn fun i => (G.leak (G.shareOf (tagged B kp.2 ξ) co) i).getD zeros) =
      tagged B kp.2 ξ := by
    refine Eq.trans (interpolate_congr fun i _ => ?_) (interpolate_shareOf hG ht nd (Nat.le_of_eq len.symm) _ co)
    split
    · rw [get_ofFn, leak, ite_eq_left ‹_›]; rfl
    · rfl
  simp only [Sanity.onBox, bind_eq, simulate_bind, simulate_query, X_bind]
  refine X_checks F _ ⟨nd, len⟩ _ _ _ _ _ fun _ keys hk => ?_
  dsimp only
  rw [X_check F _ _ _ _ _ _ _ _ ⟨nd, len⟩]
  simp only [e, check_tagged, GF.mul_zero, ne_eq, not_true, ite_false, keyOf_tagged, avg_const]
  refine honest_run F _ (fun q s T U => ?_) (A kp.1) {} [] fun o s => ex F (test (kp.1, o, s)) fun b => ind (b = true)
  cases q with
  | presign sid given =>
    simp only [simulate_query, X_bind]
    rw [X_presign F _ (key := kp.2) (by simp [← show keys.length = earlier.length by simpa using hk])]
    refine congrArg _ (funext fun ⟨blob, s'⟩ => funext fun T' => ?_)
    cases blob with
    | none => rfl
    | some blob => exact avg_const (α := G.S.Hidden) (U (some blob, keys ++ [some kp.2], s') T')
  | _ => simp only [ask, simulate_query, simulate_pure, boxOracles, bind_eq, pure_eq, X_bind, X_pure]

theorem Sanity.thiefWins : Sanity.ThiefWins := fun G hG ht B victims nd len hv F f msg => by
  have fwd {α} (pk w a) (p : Prog G.S.All α) (s) : (p.lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q)).simulate
      (G.boxOracles B pk w a) s = (G.call p).bind fun x => .pure (x, s) :=
    simulate_forward' (fun _ => rfl) p
  simp only [probWith_eq, boxGame, Sanity.correct, Sanity.thief, bind_eq, ex_bind, ex_withPrf, boxPlay, pure_eq, X_bind, X_pure,
    X_call F (passes_real f), X_deal, simulate_bind, simulate_pure, fwd, wins, forged, ex_pure, ex_mu F hG]
  refine congrArg _ (funext fun kp => ?_)
  refine (avg_congr fun ξ => (avg_congr fun co => ?_).trans (avg_const _)).trans (avg_const _)
  dsimp only
  rw [interpolate_congr (b := G.shareOf (tagged B kp.2 ξ) co) fun i hi => by rw [leak, ite_eq_left (hv i hi)]; rfl,
    interpolate_shareOf hG ht nd len, keyOf_tagged]
  simp [signed, singleUse]

theorem Sanity.smallDegreeFails : Sanity.SmallDegreeFails := fun G hG hr w => by
  have := hG.isField
  have two' (r : Nat) (e : r = 2) (f : Fin r → G.K) : sumOver f = f ⟨0, e ▸ Nat.zero_lt_two⟩ + f ⟨1, e ▸ Nat.one_lt_two⟩ := by
    subst e
    exact congrArg (f 0 + ·) (GF.add_zero (f 1))
  have two := two' _ hr
  refine ⟨⟨.replicate _ 1, 1, w[0] + w[1] + 1, fun e => ?_, fun ξ => ?_⟩, w[0] + w[1] + 1, fun ξ => ?_⟩
  · have := congrArg (·[0]'(by omega)) e
    simp only [Vector.getElem_replicate, zeros_nat] at this
    exact GF.zero_ne_one_of_pos hG.pos this.symm
  all_goals
    simp only [tag, two, Fin.getElem_fin, plus_nat, Vector.getElem_replicate, GF.pow_succ, GF.pow_zero]
    generalize w[0] = a, w[1] = b
    grind

end Selection.Protocol
