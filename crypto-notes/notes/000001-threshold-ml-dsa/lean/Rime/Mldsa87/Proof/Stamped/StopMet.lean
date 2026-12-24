import Common.Hops.Proof.SolveBirth
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.InvTidy
import Rime.Mldsa87.Proof.Stamped.StopLog
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (C' : PieceSet (Gs ρ W))
attribute [local irreducible] accept narrow low bare outer shareOf

def isTok : Low ρ W → Bool | .tok _ => true | _ => false
abbrev Drawn (ρ : Row) (W : World ρ.n) := Tab (Low.Ans (ρ := ρ) (W := W))
theorem lazy_quiet {p : L ρ W α} (h : Law.Calls isTok p 0) {P : α → Prop} (l : Leaves P p) (T : Drawn ρ W) :
    ∀ r ∈ (lazyT (Low.law false) p T).support, P r.1 ∧ ∀ n, r.2 (.tok n) = T (.tok n) := by
  induction p generalizing T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨l, fun _ => rfl⟩
  | draw q k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) (l b) T r hr
  | ask z k ih =>
    intro r hr
    have h' (v) : Law.Calls isTok (k v) 0 := Law.calls_mono (h.2 v) (Nat.sub_le _ _)
    rcases e : T z with _ | v
    · rw [lazyT_ask_none _ e] at hr
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨a, b⟩ := ih v (h' v) (l v) _ r hr
      exact ⟨a, fun n => (b n).trans (update_of_ne (fun q => by subst q; exact absurd h.1 (by simp [isTok])) _ _)⟩
    · rw [lazyT_ask_some _ e] at hr
      exact ih v (h' v) (l v) T r hr
theorem mute (z : Low ρ W) (h : isTok z = false) : Law.Calls isTok (call z : L ρ W _) 0 := calls_call _ (by rw [h]; rfl)
theorem mute_reads (b : Book ρ W) (x : Pt ρ W) : Law.Calls isTok (reads call true false b x) 0 := by
  cases x <;> simp only [reads] <;> try exact mute _ rfl
  · exact calls_elim (calls_then (mute _ rfl) le_rfl fun _ => Law.calls_map.2 (mute _ rfl)) fun _ => calls_pure _
  · exact calls_elim (mute _ rfl) fun _ => calls_pure _
abbrev LS (ρ : Row) (W : World ρ.n) := KS ρ W (Low.Ans (ρ := ρ) (W := W))
abbrev Mute (p : LS ρ W α) : Prop := KC isTok p 0
theorem mute_bind {p : LS ρ W α} {f : α → LS ρ W β} (h : Mute p) (h' : ∀ a, Mute (f a)) : Mute (p >>= f) := kc_bind h h'
theorem mute_each {j : ℕ} {f : Fin j → LS ρ W α} (h : ∀ i, Mute (f i)) : Mute (each j f) := kc_each (n := 0) h
theorem mute_look (x : Pt ρ W) : Mute (look salted x) := ⟨fun _ => Law.calls_map.2 (mute_reads _ x)⟩
theorem mute_onF (p : P α) (K : Kept ρ W) : Law.Calls isTok (onF salted p K) 0 := by
  induction p generalizing K with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b K
  | ask y k ih => exact ⟨le_rfl, fun o => ih o _⟩
theorem mute_offer : Mute (offer (salted (ρ := ρ) (W := W))) := by
  unfold offer; exact mute_bind (kc_up (calls_sample _)) fun _ => mute_look _
theorem mute_plan (g i a c) : Mute ((salted (ρ := ρ) (W := W)).plan g i a c) := ⟨fun K => by
  show Law.Calls _ (planning call (fun _ y => call (Low.f y)) g i a c K) 0
  unfold planning
  refine calls_ite (calls_then (mute _ rfl) le_rfl fun _ => calls_then (k := 0) (calls_each (n := 0) fun j => ?_) le_rfl fun _ =>
    calls_then (mute _ rfl) le_rfl fun _ => calls_pure _) (calls_pure _)
  exact calls_ite (calls_pure _) (calls_ite (calls_elim (Law.calls_map.2 (mute _ rfl)) fun _ => calls_pure _) (calls_pure _))⟩
theorem mute_answers (g i E k a total D mu ct d) : Mute (answers (salted (ρ := ρ) (W := W)) g i E k a total D mu ct d) := by
  unfold answers
  refine mute_bind (mute_each fun _ => mute_look _) fun _ => mute_bind ⟨mute_onF _⟩ fun _ => mute_bind (mute_look _) fun _ =>
    mute_bind (kc_up (calls_sample _)) fun _ => mute_bind (mute_each fun _ => kc_elim (kc_pure _) fun _ => ?_) fun _ => kc_pure _
  rw [share]
  refine kc_ite (mute_bind (mute_look _) fun _ => kc_map some ⟨fun _ => Law.calls_map.2 (calls_each (n := 0) fun _ => ?_)⟩) (kc_pure _)
  exact calls_ite (mute _ rfl) (calls_pure _)
def isCommit : Req ρ W → Bool | .commit .. => true | _ => false
theorem mute_step (g i E k room n x l) (h : isCommit x = false) : Mute (step (salted (ρ := ρ) (W := W)) g i E k room n x l) := by
  cases x with
  | offer => rw [step]; exact kc_ite (mute_bind mute_offer fun _ => kc_pure _) (kc_pure _)
  | commit u salt S => cases h
  | bind u cms total =>
    rw [step]
    split
    · exact kc_ite (kc_ite (mute_bind (mute_plan ..) fun _ => mute_bind kc_get fun _ => mute_bind (kc_up fun _ _ _ _ => trivial) fun _ =>
        mute_bind (kc_modify _) fun _ => kc_pure _) (kc_pure _)) (kc_pure _)
    · exact kc_pure _
  | sign u sd ctr ctx M =>
    rw [step]
    split
    · refine kc_ite (mute_bind (mute_each fun _ => kc_ite (mute_look _) (kc_pure _)) fun _ => kc_ite ?_ (kc_pure _)) (kc_pure _)
      refine mute_bind (mute_look _) fun _ => mute_bind ⟨mute_onF _⟩ fun _ => mute_bind (mute_look _) fun _ =>
        mute_bind (kc_modify _) fun _ => kc_ite ?_ (kc_pure _)
      refine mute_bind (mute_each fun _ => mute_look _) fun _ => kc_ite ?_ (kc_pure _)
      exact mute_bind (kc_up (calls_sample _)) fun _ => kc_ite (kc_pure _) (mute_bind (mute_answers ..) fun _ => kc_pure _)
    · exact kc_pure _
theorem any {P : β × Kept ρ W → Prop} (p : LS ρ W α) {f : α → LS ρ W β} {K} (h : ∀ a K', Leaves P (f a K')) :
    Leaves P ((p >>= f) K) := Lv.bind (leaves_true _) fun y _ => h y.1 y.2
def Plain {γ : Type} (p : LS ρ W (γ × Link ρ W × List (Note (Gs ρ W)))) : Prop :=
  ∀ K, Leaves (fun r => r.1.2.2.countP (· matches .commit) = 0) (p K)
theorem plain_step (g i E k room n x l) (h : isCommit x = false) : Plain (step (salted (ρ := ρ) (W := W)) g i E k room n x l) := by
  cases x with
  | offer => rw [step]; exact fun _ => Lv.ite (fun _ => any _ fun _ _ => rfl) fun _ => rfl
  | commit u salt S => cases h
  | bind u cms total =>
    rw [step]
    split
    · exact fun _ => Lv.ite (fun _ => Lv.ite (fun _ => any _ fun _ _ => any _ fun _ _ => any _ fun _ _ => any _ fun _ _ => rfl)
        fun _ => rfl) fun _ => rfl
    · exact fun _ => rfl
  | sign u sd ctr ctx M =>
    rw [step]
    split
    · exact fun _ => Lv.ite (fun _ => any _ fun _ _ => Lv.ite (fun _ => any _ fun _ _ => any _ fun _ _ => any _ fun _ _ =>
        any _ fun _ _ => Lv.ite (fun _ => any _ fun _ _ => Lv.ite (fun _ => any _ fun _ _ =>
          Lv.ite (fun _ => rfl) fun _ => any _ fun _ _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl
    · exact fun _ => rfl

def Fine (K : Kept ρ W) : Prop := K.seen.length ≤ ρ.t * K.book.plans.length ∧ (K.book.plans.map (·.n)).Nodup
theorem move_fine {G i room n l l' notes} {K K' : Kept ρ W} (m : Move G i room n l K l' notes K') :
    (Fine K → Fine K') ∧ (notes.countP (· matches .commit) = 0 → K'.met = K.met) := by
  cases m with
  | idle => exact ⟨id, fun _ => rfl⟩
  | offer u _ h => obtain ⟨_, rfl⟩ := h; exact ⟨id, fun _ => rfl⟩
  | void => exact ⟨id, fun _ => rfl⟩
  | commit u' a _ _ _ _ h => obtain ⟨_, rfl⟩ := h; exact ⟨id, fun e => nomatch e⟩
  | drop _ h => obtain ⟨_, rfl⟩ := h; exact ⟨id, fun _ => rfl⟩
  | bind a c K₁ sd pad _ _ h =>
    rcases h with rfl | ⟨o, sl, tr, D, -, rfl⟩
    · exact ⟨id, fun _ => rfl⟩
    · refine ⟨fun f => ⟨?_, List.nodup_cons.2 ⟨o.2, f.2⟩⟩, fun _ => rfl⟩
      have few : ((List.finRange ρ.n).filter fun j => j ∈ a.S.1 ∧ (sl j).isRight).length ≤ ρ.t := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        exact (Finset.card_le_card fun j hj => (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hj)).2).1).trans a.S.2.le
      show (List.map _ _ ++ K.seen).length ≤ ρ.t * (K.book.plans.length + 1)
      rw [List.length_append, List.length_map, Nat.mul_succ]
      exact (Nat.add_le_add few f.1).trans_eq (Nat.add_comm _ _)
  | sign a c e K₁ _ _ _ h _ _ h' => obtain ⟨_, rfl⟩ := h; obtain ⟨_, _, rfl⟩ := h'; exact ⟨id, fun _ => rfl⟩
def owe (e : ℝ≥0∞) (c : ℕ) (K : Kept ρ W) (T : Drawn ρ W) : ℝ≥0∞ :=
  if Fine K ∧ ∀ n : Fin W.qC, c ≤ n.val → T (.tok n) = none then (if K.met then 1 else 0) + (W.qC - c : ℕ) * e else ⊤
variable {e : ℝ≥0∞} {c c' : ℕ} {K K' : Kept ρ W} {T T' : Drawn ρ W}
theorem owe_le (f : Fine K → Fine K') (m : K'.met = K.met) (l : c ≤ c') (t : ∀ n, T' (.tok n) = T (.tok n)) :
    owe e c' K' T' ≤ owe e c K T := by
  unfold owe
  by_cases h : Fine K ∧ ∀ n : Fin W.qC, c ≤ n.val → T (.tok n) = none
  · rw [if_pos h, if_pos ⟨f h.1, fun n q => (t n).trans (h.2 n (l.trans q))⟩, m]
    gcongr
  · rw [if_neg h]; exact le_top
theorem owe_draw {γ : ℝ≥0∞} (hγ : ∀ d, unif Dig d ≤ γ) (he : (ρ.t * W.qC : ℕ) * γ ≤ e) (i) (n : Fin W.qC)
    (h : Fine K ∧ ∀ m : Fin W.qC, n.val ≤ m.val → T (.tok m) = none) :
    (avg (unif Dig) fun d => owe e (n + 1) (K.made i n d) (update T (.tok n) (some d))) ≤ owe e n K T := by
  have one (d : Dig) : owe e (n + 1) (K.made i n d) (update T (.tok n) (some d)) ≤
      ((if K.met then 1 else 0) + (W.qC - (n + 1) : ℕ) * e) + if d ∈ K.seen then 1 else 0 := by
    unfold owe
    rw [if_pos ⟨h.1, fun m q => (update_of_ne (fun r => by rw [Low.tok.inj r] at q; omega) _ _).trans (h.2 m (by omega))⟩,
      add_right_comm]
    refine add_le_add_left ?_ _
    show (if (K.met || decide (d ∈ K.seen)) = true then 1 else 0 : ℝ≥0∞) ≤ _
    by_cases a : d ∈ K.seen <;> cases K.met <;> simp [a]
  refine (avg_le_avg _ fun d _ => one d).trans ?_
  have len : (K.seen.length : ℝ≥0∞) ≤ (ρ.t * W.qC : ℕ) := Nat.cast_le.2 (h.1.1.trans (Nat.mul_le_mul_left _ (length_le h.1.2)))
  have mem := (Made.avg_mem _ hγ K.seen).trans ((mul_le_mul_left len _).trans he)
  rw [owe, if_pos h, show W.qC - n = W.qC - (n + 1) + 1 by have := n.2; omega, Nat.cast_add, add_mul, Nat.cast_one, one_mul, ← add_assoc]
  unfold avg
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  generalize unif Dig = p at mem ⊢
  gcongr
  refine le_trans (le_of_eq (tsum_congr fun a => ?_)) mem
  by_cases m : a ∈ K.seen <;> simp [m]
theorem owe_step {γ : ℝ≥0∞} (hγ : ∀ d, unif Dig d ≤ γ) (he : (ρ.t * W.qC : ℕ) * γ ≤ e) (g i E k room x l) :
    (avg (lazyT (Low.law false) (step salted g i E k room c x l K) T)
      fun r => owe e (r.1.1.2.2.countP (· matches .commit) + c) r.1.2 r.2) ≤ owe e c K T := by
  cases q : isCommit x
  · refine (avg_le_avg _ fun r hr => ?_).trans (avg_const _ _).le
    obtain ⟨a, t⟩ := lazy_quiet ((mute_step g i E k room c x l q).run K) (step_move (tame_phase keeps_inner false false) E k x) T r hr
    obtain ⟨z, -⟩ := lazy_quiet ((mute_step g i E k room c x l q).run K) (plain_step g i E k room c x l q K) T r hr
    exact owe_le (move_fine a).1 ((move_fine a).2 z) (Nat.le_add_left ..) t
  · cases x with
    | commit u salt S =>
      by_cases ok : Fine K ∧ ∀ n : Fin W.qC, c ≤ n.val → T (.tok n) = none
      swap
      · rw [owe, if_neg ok]; exact le_top
      rw [step]
      split_ifs with h
      · refine (avg_bind _ _ _).le.trans ((avg_le_avg _ fun b _ => ?_).trans (avg_const _ _).le)
        cases b with
        | none => exact (avg_pure _ _).le.trans (owe_le id rfl (Nat.le_add_left ..) fun _ => rfl)
        | some b =>
          refine le_trans ?_ (owe_draw hγ he i ⟨c, h.1⟩ ok)
          erw [lazyT_ask_none _ (ok.2 ⟨c, h.1⟩ le_rfl)]
          refine (avg_bind _ _ _).le.trans (avg_le_avg _ fun d _ => (avg_le_avg _ fun r hr => ?_).trans (avg_const _ _).le)
          obtain ⟨⟨z, _, a⟩, t⟩ := lazy_quiet ((mute_bind mute_offer fun _ => kc_pure _).run (K.made i ⟨c, h.1⟩ d))
            (P := fun r => r.1.2.2.countP (· matches .commit) = 1 ∧ Grows (K.made i ⟨c, h.1⟩ d) r.2)
            (Lv.bind (Lv.offer _) fun _ y => ⟨rfl, y⟩) _ r hr
          exact owe_le (fun f => a ▸ f) (a ▸ rfl) (by rw [z, Nat.add_comm]) t
      · exact (avg_pure _ _).le.trans (owe_le id rfl (Nat.le_add_left ..) fun _ => rfl)
    | _ => cases q
theorem owe_answer {γ : ℝ≥0∞} (hγ : ∀ d, unif Dig d ≤ γ) (he : (ρ.t * W.qC : ℕ) * γ ≤ e) (x) (s : State ρ W) :
    (avg (lazyT (Low.law false) (answer C' salted x s) T) fun r => owe e (commits r.1.2.base.log) r.1.2.kept r.2) ≤
      owe e (commits s.base.log) s.kept T := by
  rcases is_request x with q | ⟨i, l, free, y, rfl⟩
  · refine (avg_le_avg _ fun r hr => ?_).trans (avg_const _ _).le
    have quiet : Law.Calls isTok (answer C' salted x s) 0 := by
      cases x with
      | s x => exact Law.calls_map.2 (mute_reads _ x)
      | f y => exact Law.calls_map.2 (mute (.f y) rfl)
      | request i l free y => exact (q _ _ _ _ rfl).elim
      | _ => exact Law.calls_map.2 (calls_drawn _ _)
    obtain ⟨a, t⟩ := lazy_quiet quiet (other_quiet C' salted x q s) T r hr
    have k : r.1.2.kept = s.kept := by have := congrArg State.kept a.2; exact this
    exact owe_le (k ▸ id) (k ▸ rfl) (a.1.1 ▸ le_rfl) t
  · rw [answer]
    split
    · rw [lazyT_map, avg_map]
      refine le_trans (le_of_eq (congrArg _ (funext fun r => ?_))) (owe_step hγ he _ i _ _ _ y _)
      exact congrArg (owe e · _ _) (commits_append ..)
    · exact (avg_pure _ _).le
theorem met_le (T : Tools) (B : Player ρ W) :
    (judged C' fun r => r.2.met).chance B ≤ ((ρ.t + 1) * W.qC) ^ 2 / 2 ^ 513 := by
  let γ : ℝ≥0∞ := .ofReal (1 / 2 ^ 512)
  have hγ (d : Dig) : unif Dig d ≤ γ := (PMF.toOuterMeasure_apply_singleton _ d).ge.trans (mass_dig _ id (PMF.map_id _) d)
  let Ψ (s : State ρ W × Drawn ρ W) : ℝ≥0∞ := owe ((ρ.t * W.qC : ℕ) * γ) (commits s.1.base.log) s.1.kept s.2
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), T.valued]
  refine (avg_le_avg _ fun y hy => ?_).trans (avg_const _ _).le
  refine (val_le_falls Ψ (fun a s => ?_) (fun x s => ?_) _ _).trans ?_
  · show lazy (Low.law false) (raise (lower _)) s.2 true ≤ owe ..
    rw [raise_lower, owe]
    split_ifs with f m
    · exact (PMF.coe_le_one _ _).trans le_self_add
    · refine (Rule.lazy_le _ (E' := fun _ => false) ?_ _).trans (((congrArg (· true) (lazy_const _ _ false _)).trans (PMF.pure_apply_of_ne _ _ (by decide))).le.trans bot_le)
      unfold ending
      split_ifs
      · exact m
      · cases s.1.base.group with
        | none => exact m
        | some g => exact Lv.imp (Lv.onF _ _) fun r ⟨_, a⟩ q => m (by rwa [a] at q)
    · exact le_top
  · show avg ((lazyT (Low.law false) (raise (lower _)) s.2).map _) _ ≤ _
    erw [raise_lower, avg_map]
    exact owe_answer C' hγ le_rfl x s.1
  · change y ∈ (lazyT (Low.law false) (raise (lower begin)) _).support at hy
    rw [raise_lower] at hy
    obtain ⟨⟨a, b⟩, t⟩ := lazy_quiet calls_begin (P := fun r => r.2.kept = .empty ∧ r.2.base.log = []) (fun _ _ _ => ⟨rfl, rfl⟩) _ y hy
    show owe _ (commits y.1.2.base.log) y.1.2.kept y.2 ≤ _
    rw [a, b]
    refine (if_pos ⟨⟨Nat.zero_le _, List.nodup_nil⟩, fun n _ => t n⟩).le.trans ?_
    show (0 : ℝ≥0∞) + (W.qC : ℕ) * _ ≤ _
    rw [zero_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ) ^ 513 = 2 ^ 512 * 2 from pow_succ 2 512]
    refine ENNReal.ofReal_le_ofReal ?_
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = x at p ⊢
    push_cast
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (ρ.t : ℝ)) (sq_nonneg (W.qC : ℝ)), sq_nonneg (W.qC : ℝ)]
end Rime.Mldsa87.Share.Cnt
