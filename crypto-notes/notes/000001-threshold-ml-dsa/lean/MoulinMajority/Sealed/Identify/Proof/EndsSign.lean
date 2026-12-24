import MoulinMajority.Sealed.Identify.Signs
import MoulinMajority.Sealed.Identify.Proof.EndsTop
import MoulinMajority.Sealed.Identify.Proof.EndsKey
import MoulinMajority.Sealed.Identify.Proof.Forms
/-! # True lists and a whole key give the signature -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Correct (Short offset assemble)
theorem endOf_at {u : Task G} {ts : List ℕ} {x : OutputShares} {pk : ℕ → Option Moulin.Proof.Pick} {a b d : Vals} {τ}
    (mem : τ ∈ (ts.filter (pk · ≠ none)).filter fun τ => (([a, b, d] ++ endOf u ts x pk).getD 4 0 ((ts.filter (pk · ≠ none)).idxOf τ)).1 = 1) :
    ([a, b, d] ++ endOf u ts x pk).getD 5 0 = ofQ (byAttempt ((ts.filter (pk · ≠ none)).filter fun τ =>
      (([a, b, d] ++ endOf u ts x pk).getD 4 0 ((ts.filter (pk · ≠ none)).idxOf τ)).1 = 1) 1280 fun τ => nth (signZ (fun τ => (pk τ).map (·.c)) x τ)) := by
  have lv : ts.filter (pk · ≠ none) = ts.filter fun τ => (pk τ).map (·.c) ≠ none := List.filter_congr fun τ _ => decide_eq_decide.2 (by cases pk τ <;> simp)
  rw [lv] at mem ⊢
  unfold endOf at mem ⊢
  dsimp only at mem ⊢
  rw [if_neg (List.ne_nil_of_mem (List.mem_filter.1 mem).1)] at mem ⊢
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] at mem ⊢
  rw [if_neg (List.ne_nil_of_mem mem), List.getD_cons_zero]
theorem noDraw_accepts (pk m σ) : NoDraw (KeyOnly.accepts hash 55 pk m σ : X Prop) := by
  unfold KeyOnly.accepts verify recompute digest
  repeat' first | exact trivial | exact Hop.noDraw_call _ | refine Hop.noDraw_bind ?_ fun _ => ?_
theorem noDraw_answered (x : Ask) : NoDraw (answered x) := (show answered x = x.code by cases x <;> rfl) ▸ noDraw_code x
theorem forms_at {g : Oracles} {A : Mat} {key : KeyInfo} {r s} {x : OutputShares} {part : Moulin.Proof.Both Common.Fq} {ts : List ℕ} {m τ y wt} {tk : List ℕ} {c} {wts : ℕ → Option Digits}
    (img : Common.image A s = key.t) (hk : x .key = keyAndGram (G.params key.committee).row s) (mem : τ ∈ ts) (mt : τ ∈ tk) (hc : c τ = some y.c)
    (hw : wt = enc' 14 fun k => (cut (0, 1536 * ts.length) (signW A ts x) (1536 * ts.idxOf τ + k)).2 + (A.app part.1 + part.2) k) (hw' : wts τ = some wt)
    (hp : (Ask.offsets r A ((Ask.spend key A m).at g) wts).at g τ = some y) :
    let σ := assemble (key.pk A) wt y ((fun k : Fin (5 * 256) => (ofQ (byAttempt tk 1280 fun τ => nth (signZ c x τ)) (1280 * tk.idxOf τ + k)).2) + offset y.k + part.1)
    let nonce := both (fun k => (x (.nonce τ) k).2) + part
    σ.z = nonce.1 + offset y.k + scale y.c (modq s.1) ∧ (Short A s nonce y σ → eval g (KeyOnly.accepts hash 55 (key.pk A) m σ)) := by
  intro σ nonce
  have hz : σ.z = nonce.1 + offset y.k + scale y.c (modq s.1) := by
    have e : (fun i : Fin (5 * 256) => (x .key i).2) = modq s.1 := funext fun i => by
      have := i.2
      simp [hk, keyAndGram, cut, flat, nth, modq, show i.val < 1280 by omega, show i.val < 2816 by omega]
    funext i
    simp only [σ, nonce, assemble, Pi.add_apply, ofQ, byTry_at _ (idxOf?_get mt).2 (show i.val < 1280 from i.2), nth_fin, signZ, hc, Option.getD_some, e, both, Prod.fst_add]
    ring
  refine ⟨hz, fun sh => ?_⟩
  have hwt : wt = enc' 14 (A.app nonce.1 + nonce.2) := by
    rw [hw]; refine congrArg (enc' 14) (funext fun i => ?_)
    have lt : 1536 * ts.idxOf τ + i.val < 1536 * ts.length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin, imageOf, nonce, Prod.fst_add, Prod.snd_add,
      Correct.app_add, Pi.add_apply]
    ring
  have pk : key.pk A = ⟨key.rho, A, high (Common.image A s)⟩ := by rw [img]; rfl
  have es : σ = assemble (key.pk A) wt y (nonce.1 + offset y.k + scale y.c (modq s.1)) := congrArg (assemble (key.pk A) wt y) hz
  have picked : Correct.Picked g r (key.pk A) m wt y := by
    rw [Ask.at, Ask.code, eval_map, eval_each] at hp
    split_ifs at hp
    dsimp only at hp
    rw [hw', Option.elim_some] at hp
    refine (Hop.fixed_eval g (Hop.noDraw_bind (noDraw_code (.spend key A m)) fun mu => noDraw_steer' (fun _ => Hop.noDraw_call _) r A mu (some wt))).trans ?_
    rw [eval_bind]; exact congrArg _ hp
  have := Correct.honest g r key.rho A s m nonce y
  rw [es] at sh ⊢
  rw [hwt, pk] at sh picked ⊢
  have acc := (Hop.fixed_eval g (noDraw_accepts _ _ _)).symm.trans (this picked sh)
  exact of_eq_true ((PMF.mem_support_pure_iff ..).1 (acc ▸ (PMF.mem_support_pure_iff ..).2 rfl))
theorem signs_of (hG : G.Ok) {g : Oracles} {st} {q : Party G → Desk G V} {p : ReadyBatch} {part ts m τ} {o : Party G → OutputShares} (ok : t.Ok) {S K} (ht : t = .batch S p.key K)
    (hx : whole q t c = secretOf t.afterCommit.parties t.afterCommit.f o) (wh : Whole st (g (.a p.key.rho)) p.key)
    (keyed : ∀ j ∈ t.signers \ G.corrupt, (j, p.key, o j .key) ∈ st j) (im : ∀ τ ∈ ts, p.image τ = some ((g (.a p.key.rho)).app (part τ).1 + (part τ).2)) :
    eval g (Outcome.signs st q τ (.phase t c p part ts m (eval g (trueLists t.afterCommit p ts m (whole q t c))))) := by
  obtain ⟨⟨s, rng, pass, img, cv, c0, hc⟩, one⟩ := wh
  have home : t.committee = p.key.committee := by rw [ht]; rfl
  have key : whole q t c .key = keyAndGram (G.params p.key.committee).row s := by
    rw [hx, ← c0]
    refine (curve_total hG (ok.after hG) (.name .key) fun j hj => ?_).symm
    rw [Task.after_old] at hj
    rw [Task.after_f, Task.f, home]
    exact one j _ _ (keyed j hj) (hc j (mem_sdiff.2 ⟨home ▸ ok.1 (signers_sub (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩))
  have ea (y : Ask) : eval g (answered y) = y.at g := by cases y <;> rfl
  rw [show trueLists t.afterCommit p ts m (whole q t c) = trueLists t.afterCommit { p with A := g (.a p.key.rho) } ts m (whole q t c) from rfl,
    eval_trueLists _ _ _ _ rfl, tildes_eq, Task.after_row, Outcome.signs, eval_bind, Hop.eval_call, eval_bind, ea]
  dsimp only
  rw [eval_bind, ea, show ∀ (a b d : Vals) l, ([a, b, d] ++ l).getD 1 0 = b from fun _ _ _ _ => rfl]
  generalize hp : Ask.at g (.offsets ..) = pk
  split
  swap; · trivial
  rename_i y wt e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rw [eval_bind, eval_pure]
  intro mt
  have mem : τ ∈ ts := (List.mem_filter.1 (List.mem_filter.1 mt).1).1
  rw [endOf_at mt]
  refine ⟨s, ⟨rng, pass, img, cv, c0, hc⟩, forms_at (G := G) img key mem mt (congrArg (Option.map _) e₁) ?_ e₂ ((congrFun hp τ).trans e₁)⟩
  rw [(idxOf?_get mem).1, Option.map_some, im τ mem] at e₂
  exact (Option.some.inj e₂).symm
theorem Right.signs (hG : G.Ok) {e : Outcome G} (u : Right w z e) (wh : ∀ key ∈ w.pub.1, Whole (fun i => (w.st i).1) (ora w (.a key.rho)) key) (τ) :
    eval (ora w) (e.signs (fun i => (w.st i).1) (fun i => (z.1.state i).2) τ) := by
  cases e with
  | load => trivial
  | phase t c p part ts m got =>
    obtain ⟨o, own, ⟨rfl, S, K, ht⟩, ok, kept, keyed, im⟩ := u
    rw [← own.whole]
    exact signs_of hG ok ht own.whole (wh _ kept) keyed im
theorem noDraw_signs (st) (q : Party G → Desk G V) (τ) (e : Outcome G) : NoDraw (e.signs st q τ) := by
  cases e with
  | load => trivial
  | phase =>
    refine Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => ?_
    dsimp only
    split
    exacts [Hop.noDraw_bind (noDraw_accepts _ _ _) fun _ => trivial, trivial]
theorem endsSign : EndsSign := fun G V D dec B n _ _ hG reads rep gr hv hM =>
  clash_or_key hG rep gr hv hM (fun z => by have := tally_joined dec B n z; rw [same G V D dec B n z] at this; exact Tally.unmap this) _
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (fun _ => Hop.noDraw_map _ (Hop.noDraw_each fun _ => noDraw_signs ..)) _) fun _ _ => trivial))
    fun o y m bad => by
      obtain ⟨w, tr, rfl, b, u⟩ := ends_right hG reads B n o y m
      refine u.imp_right fun u => by_contra fun no => ?_
      rw [faulty, eval_map, eval_via, Seen.eval_mapM] at bad
      obtain ⟨P, hP, n⟩ := bad
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hP
      have st : (fun i => (y.2.state i).1.1) = fun i => (w.st i).1 := funext fun i => congrArg (·.1) (b.st i)
      refine n ?_
      rw [allSign, eval_map, eval_each, st]
      refine fun τ => (u e he).signs hG (fun key kept => by_contra fun c => no ⟨key, (show y.2.log.pub = w.pub from b.pub) ▸ kept, st ▸ c⟩) τ
set_option exponentiation.threshold 600 in
theorem signFigures : SignFigures := fun G h r => by
  have r' : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast r
  have a : 0 ≤ checkError G := by unfold checkError; positivity
  have b : checkError G ≤ 1 / 2 ^ 265 := (div_le_div_of_nonneg_right r' (by positivity)).trans (by norm_num)
  have c : (0 : ℝ) ≤ G.maxKeys / 2 ^ 146 := by positivity
  simp only [blameError, Gains.counted, Sealed.own, h]
  generalize checkError G = x at a b
  refine ⟨fun k => ?_, fun k => ?_, le_trans ?_ (add_le_add (add_nonneg (mul_nonneg zero_le_two a) c) le_rfl)⟩
  iterate 2
    rw [k]
    exact ⟨le_trans (by norm_num) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a zero_le_two) le_rfl) le_rfl),
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b zero_le_two) le_rfl) le_rfl).trans (by norm_num)⟩
  norm_num
theorem keptTied : KeptTied := fun G V D dec n z => by
  refine ⟨fun B o q => by rw [same G V D dec B n z]; exact Law.calls_map.symm, ?_⟩
  have e : (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) =
      Prod.map id Prod.fst <$> (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) :=
    bind_eq fun a => by rw [lifetime_eq, bind_map_left]; exact bind_eq fun y => (map_pure ..).symm
  unfold coordCode keptCode
  dsimp only
  rw [e, StateT.run_map, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl
/-- Each end of the code meets P. -/
def Always (P : α → Prop) (p : Coordinator D α) : Prop := ∀ m, Leaves (fun y => P y.1) (p m)
theorem Always.any (p : Coordinator D α) : Always (fun _ => True) p := fun m => by
  generalize p m = q
  induction q with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask _ k ih => exact ih
theorem Always.bind {P : α → Prop} {Q : β → Prop} {p : Coordinator D α} {f : α → Coordinator D β} (u : Always P p) (v : ∀ a, P a → Always Q (f a)) : Always Q (p >>= f) := fun m => by
  show Leaves _ ((p m).bind fun y => f y.1 y.2)
  have := u m
  generalize p m = q at this
  induction q with
  | ret a => exact v _ this _
  | draw _ k ih => exact fun b => ih b (this b)
  | ask _ k ih => exact fun r => ih r (this r)
theorem phases_log {pub i part} (n : ℕ) : ∀ p (signed : Bool), Always (fun y => y.1.2 → signed ∨ ∃ t c p part ts msg got, .phase t c p part ts msg got ∈ y.2)
    (phasesKept (D := D) dec t pub i c h part n p signed) := by
  cases n with
  | zero => exact fun _ _ _ u => .inl u
  | succ n =>
    intro p signed
    rw [phasesKept]
    refine (Always.any _).bind fun a _ => ?_
    split
    swap; · exact fun _ u => .inl u
    refine (Always.any _).bind fun y _ => ?_
    rcases y with ⟨y | y, z⟩
    · exact fun _ u => .inl u
    · exact (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ _ _ => .inr ⟨_, _, _, _, _, _, _, List.mem_cons_self⟩
theorem batchLogs : BatchLogs := fun G V D dec pub S i key K n => by
  change Always (fun y : (Option (Finding G) × Bool) × List (Outcome G) => (y.1.1 = none → ∃ t c got l, y.2 = .load t c key got :: l) ∧
    (y.1.2 → ∃ t c p part ts msg got, .phase t c p part ts msg got ∈ y.2)) (batchKept (D := D) dec pub S i key K n)
  rw [batchKept]
  refine (Always.any _).bind fun a _ => (Always.any _).bind fun _ _ => (Always.any _).bind fun y _ => ?_
  dsimp only
  split
  · exact fun _ => ⟨nofun, nofun⟩
  refine (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ => (Always.any _).bind fun y _ => ?_
  rcases y with y | ⟨κ, h, x⟩
  · exact fun _ => ⟨nofun, nofun⟩
  refine (Always.any _).bind fun y _ => ?_
  rcases y with y | ⟨_ | p, h'⟩
  · exact fun _ => ⟨nofun, nofun⟩
  · exact fun _ => ⟨fun _ => ⟨_, _, _, _, rfl⟩, nofun⟩
  · refine (phases_log _ _ _).bind fun y u _ => ?_
    exact And.intro (fun _ => ⟨_, _, _, _, rfl⟩) fun s => let ⟨a, b, c, d, e, f, g, v⟩ := (u s).resolve_left nofun; ⟨a, b, c, d, e, f, g, .tail _ v⟩
open One in
theorem signAlone (h : EndsSign) : EndsSignAlone := fun G V D dec n A m v ok rd rep cap => by
  obtain ⟨u, s⟩ := One.passed (H := keptCode dec n) (n := n) direct_joined ⟨fun z => owed_kept z (small_code.1 z), fun z => owed_kept z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).kept dec n = _ := funext (One.kept_eq _)
  have := h G V D dec (cheaters A) n _ _ ok rd rep (cap.gains.1.under _) (e ▸ u) (e ▸ s)
  rw [adv_eq', e] at this
  intro c
  rw [adv_eq']
  refine (pads_chance _ _ _ _ (run_pads (H := keptCode dec n) A call fun _ => sample (unif Dig))).trans_le (this.trans_eq ?_)
  simp only [c, Gains.under, id, one_mul]
end MoulinMajority.Sealed.Identify.Sure
