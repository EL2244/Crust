import MoulinHelped.Proof.Blame.Plan
import MoulinHelped.Proof.FlowStBasic
import MoulinHelped.Proof.Simulation.Lin
open Shared.Gauss MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {o : Party G → OutputShares} {α β γ : Type} {φ : β → γ} {i : Party G}

theorem run_map_late (ψ : β → γ) (p : PostCommit G β) : PartySteps.run g (ψ <$> p) = ψ <$> p.run g := by
  induction p with
  | ask x k ih => exact ih _
  | _ => rfl
theorem Alike.map (ψ : β → γ) {p : PostCommit G β} {q : Party G → PostCommit G β} {due} (h : Alike t g i o id p q due) :
    Alike t g i o ψ p (fun j => ψ <$> q j) due := by
  induction p generalizing q due with
  | ask x k ih => exact ih _ h
  | fail => trivial
  | done b => exact fun j hj => by rw [run_map_late, h j hj]; rfl
  | send s k ih =>
    obtain ⟨h1, s', k', h2, h3⟩ := h
    exact ⟨h1, s', fun j r l => ψ <$> k' j r l, fun j hj => ⟨by rw [run_map_late, (h2 j hj).1]; rfl, (h2 j hj).2⟩, fun b hb =>
      ⟨(h3 b hb).1, (h3 b hb).2.1, fun a f e e' => ih _ _ ((h3 b hb).2.2 a f e e')⟩⟩
theorem Alike.ask {x : Ask} {k : x.Ans → PostCommit G β} {k' : Party G → x.Ans → PostCommit G γ} {due}
    (h : Alike t g i o φ (k (x.at g)) (fun j => k' j (x.at g)) due) : Alike t g i o φ (.ask x k) (fun j => .ask x (k' j)) due := by
  change Alike t g i o φ (k (x.at g)) _ due
  generalize k (x.at g) = p at h ⊢
  induction p with
  | ask y k ih => exact ih _ h
  | _ => exact h
theorem Alike.require {p : Prop} {k : Unit → PostCommit G β} {k' : Party G → Unit → PostCommit G γ} {due}
    (h : Alike t g i o φ (k ()) (k' · ()) due) : Alike t g i o φ (MoulinHelped.require p >>= k) (fun j => MoulinHelped.require p >>= k' j) due := by
  simp only [st_require_bind]
  split_ifs
  · exact h
  · trivial
def OnLine (t : Task G) (o : Party G → OutputShares) (x : OutputShares → Vals) : Prop := ∃ A, ∀ j ∈ t.parties \ G.corrupt, x (o j) = curve t.f A (G.point j)
theorem Lined.onLine (ho : Lined t o) {x : OutputShares → Vals} (hx : Lin x) (hp : ∀ o, x (Function.update o .pad 0) = x o) : OnLine t o x := by
  obtain ⟨c, hc⟩ := ho
  exact ⟨_, fun j hj => by rw [← hp, hc j hj]; exact map_curve (hx.mk' x) _ c _⟩
theorem Lined.part (ho : Lined t o) : Lined t fun j => Function.update (o j) .part 0 := by
  obtain ⟨c, hc⟩ := ho
  refine ⟨fun k => Function.update (c k) .part 0, fun j hj => funext fun x => ?_⟩
  have e := congrFun (hc j hj) x
  simp only [curve, Finset.sum_apply, Pi.smul_apply] at e ⊢
  by_cases hx : x = .part
  · subst hx; simp
  by_cases hp : x = .pad
  · subst hp; simpa using e
  · simpa [Function.update_of_ne hx, Function.update_of_ne hp] using e
theorem Lined.onLine_part (ho : Lined t fun j => Function.update (o j) .part 0) {x : OutputShares → Vals} (hx : Lin x)
    (hp : ∀ o, x (Function.update o .pad 0) = x o) (hq : ∀ o, x (Function.update o .part 0) = x o) : OnLine t o x :=
  (ho.onLine hx hp).imp fun _ h j hj => (hq (o j)).symm.trans (h j hj)
theorem symbols_short (f : ℕ) (n : ℕ × ℕ) (y : Vals) (e : ℕ) :
    cat (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1)) (codeword f (cut n y) e) 0 = codeword f (cut n y) e := by
  have far (m k r : ℕ) (h : ¬ k < ceilDiv m (f + 1)) : ¬ (f + 1) * k + r < m := fun h' => h (by
    have : (f + 1) * (k + 1) ≤ m + (f + 1) - 1 := by rw [mul_add]; omega
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos f)).2 (by rwa [mul_comm]))
  funext k
  ext <;> simp only [cat] <;> split_ifs with h <;> try rfl
  all_goals simp [codeword, curve, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, cut, far _ _ _ h]

variable (hG : G.Ok) (ok : t.Ok)
def listFlight (t : Task G) (j : Party G) (x : OutputShares → Vals) (step : Step) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if j ∈ t.parties then x o else 0 }, echo := t.parties, lists := j ∈ t.parties, step := step }
include ok in
theorem alike_list {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step due} {k : (ℕ → Vals) → PostCommit G β} {k' : Party G → (ℕ → Vals) → PostCommit G γ}
    (hx : ∃ A, ∀ j ∈ t.parties \ G.corrupt, x j (o j) = curve t.f A (G.point j))
    (hd : ∀ j ∈ t.parties \ G.corrupt, ∀ d ∈ due, x j (o j) = codeword t.f d (G.point j)) (h : ∀ c, Alike t g i o φ (k c) (k' · c) none) :
    Alike t g i o φ (.send (listFlight t i x₀ step) fun _ l => (fit G.point t.parties t.f l).elim .fail k)
      (fun j => .send (listFlight t j (x j) step) fun _ l => (fit G.point t.parties t.f l).elim .fail (k' j)) due := by
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties \ G.corrupt) : shownAt (listFlight t i x₀ step) b j = x j (o j) := by
    simp [shownAt, listFlight, ok.2.1.ne_empty, hb j hj, (mem_sdiff.1 hj).1]
  refine ⟨fun j hj d hd' => (e j hj).trans (hd j hj d hd'), fun _ => fit_isSome.2 (hx.imp fun A hA j hj => (e j hj).trans (hA j hj)),
    fun a f _ _ => ?_⟩
  simp only [hubEntries, listFlight, Bool.false_eq_true, if_false]
  cases fit G.point t.parties t.f (formReply t false a b {}).broadcast.list
  · trivial
  · exact h _
theorem opened_bind (x : OutputShares → Vals) (step : Step) (k : Vals → PostCommit G β) : openChecked t i x step >>= k =
    .send (listFlight t i x step) fun _ l => (fit G.point t.parties t.f l).elim .fail fun c => k (c 0) := by
  refine congrArg (PartySteps.send _) (funext fun r => funext fun l => ?_)
  change (fitted t.parties t.f l >>= _) >>= k = _
  rw [PartySteps.st_bind_assoc, st_fitted_bind]
  rfl
include ok in
theorem alike_opened {x step} {k : Vals → PostCommit G β} {k' : Party G → Vals → PostCommit G γ} (hx : OnLine t o x)
    (h : ∀ v, Alike t g i o φ (k v) (k' · v) none) :
    Alike t g i o φ (openChecked t i x step >>= k) (fun j => openChecked t j x step >>= k' j) none := by
  simp only [opened_bind]
  exact alike_list ok hx nofun fun c => h (c 0)
def spreadFlight (t : Task G) (n : ℕ × ℕ) (x : OutputShares → Vals) (step : Step) : Outgoing G OutputShares :=
  { echo := t.parties, lists := true, spread := true, step := step, body := fun o =>
    { toCoordinator := cut n (x o), entry := fun j => if j ∈ t.parties then codeword t.f (cut n (x o)) (G.point j) else 0 } }
theorem spread_bind (n : ℕ × ℕ) (x : OutputShares → Vals) (step : Step) (k : Vals × Vals → PostCommit G β) : openBatched t i n x 0 step >>= k =
    .send (spreadFlight t n x step) fun _ l => (fit G.point t.parties t.f l).elim .fail fun own =>
      let m := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
      .send (listFlight t i (fun _ => cat m (own 0) 0) .other) fun _ l => (fit G.point t.parties t.f l).elim .fail fun c =>
        k (cut n fun e => c (e % (t.f + 1)) (e / (t.f + 1)), skip m (c 0)) := by
  refine congrArg (PartySteps.send _) (funext fun r => funext fun l => ?_)
  change (fitted t.parties t.f l >>= _) >>= k = _
  rw [PartySteps.st_bind_assoc, st_fitted_bind]
  congr 1
  funext own
  refine congrArg (PartySteps.send _) (funext fun r => funext fun l => ?_)
  change (fitted t.parties t.f l >>= _) >>= k = _
  rw [PartySteps.st_bind_assoc, st_fitted_bind]
  rfl
include hG ok in
theorem alike_spread (hn : t.receivers = ∅) {n x step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} (hx : OnLine t o x)
    (h : ∀ v, Alike t g i o φ (k v) (k' · v) none) :
    Alike t g i o φ (openBatched t i n x 0 step >>= k) (fun j => openBatched t j n x 0 step >>= k' j) none := by
  simp only [spread_bind]
  obtain ⟨A, hA⟩ := hx
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun i hi => if_pos hi⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties \ G.corrupt) : shownAt (spreadFlight t n x step) b j = curve t.f (fun m => cut n (A m)) (G.point j) := by
    rw [shownAt, if_pos (.inl rfl), hb j hj]
    exact (congrArg (cut n) (hA j hj)).trans (map_curve (cutL n) ..)
  refine ⟨nofun, fun _ => fit_isSome.2 ⟨_, e⟩, fun a F hF _ => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have inj : Set.InjOn G.point t.parties := (point_injOn hG _).mono (coe_subset.2 ok.1)
  have top (a) (_ : a ∈ t.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
    have := card_sdiff_add_card_inter t.parties G.corrupt
    have := corrupt_le hG ok
    have := (f_bounds hG ok hn).2
    omega
  have F0 : F 0 = cut n (A 0) := fit_agree inj top hF sdiff_subset many e 0 (Nat.zero_le _)
  have own (j : Party G) : ∃ c, fit G.point t.parties t.f (fun i => codeword t.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword t.f (F 0) (G.point j) := by
    have on (i) (hi : i ∈ t.parties) : codeword t.f (b i).toCoordinator (G.point j) =
        curve t.f (fun m => codeword t.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword t.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve on
    exact ⟨c, hc, fit_unique inj top (many.trans (card_le_card sdiff_subset)) hc on 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  simp only [hubEntries, spreadFlight, formReply, if_true, hc, Option.elim, c0, F0, symbols_short]
  exact alike_list ok ⟨_, fun j _ => symbols_eq ..⟩ (fun j _ d hd => by cases hd; rfl) fun c => h _

theorem alike_told {x : OutputShares → Vals} (hx : OnLine t o x) : Alike t g i o φ (.send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail)
    (fun _ => .send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail) none := by
  refine ⟨empty_subset _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb => ⟨nofun, fun _ => ?_, fun _ _ _ h => absurd rfl h⟩⟩
  exact fit_isSome.2 (hx.imp fun A hA j hj => by rw [← hA j hj, shownAt, if_pos (.inr rfl), hb j hj])

theorem alike_load (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) (ho : Lined t o) (i : Party G) (key word told) :
    Alike t g i o some (openMaskedKey t i key word told) (fun j => some <$> openMaskedKey t j key word told) none :=
  Alike.map _ (alike_spread hG ok hn (ho.onLine ((Lin.name .key).sub (.name .keyMask)) fun o => by simp) fun _ => Alike.ask fun _ _ => rfl)
theorem gvPoint_pad (d c τ) (o : OutputShares) : testShare t d c τ (Function.update o .pad 0) = testShare t d c τ o := by
  have h (x : Output) (hx : x ≠ .pad) : Function.update o .pad 0 x = o x := Function.update_of_ne hx _ _
  rw [testShare, testShare, h (.cross τ) nofun, h (.nonce τ) nofun, h .key nofun, h (.noise τ) nofun]
theorem gvPoint_part (d c τ) (o : OutputShares) : testShare t d c τ (Function.update o .part 0) = testShare t d c τ o := by
  have h (x : Output) (hx : x ≠ .part) : Function.update o .part 0 x = o x := Function.update_of_ne hx _ _
  rw [testShare, testShare, h (.cross τ) nofun, h (.nonce τ) nofun, h .key nofun, h (.noise τ) nofun]
variable (ho : Lined t fun j => Function.update (o j) .part 0)
include ho
theorem alike_signEnd (c live acc) : Alike t g i o id (signEnd (G := G) c live acc) (fun _ => signEnd c live acc) none :=
  Alike.require (alike_told (ho.onLine_part (lin_signZs c _) (fun o => by unfold signZ; simp) fun o => by unfold signZ; simp))
include ok
theorem alike_signAcc (c live v) : Alike t g i o id (signAcc t i c live v) (fun j => signAcc t j c live v) none :=
  alike_opened ok (ho.onLine_part (lin_accPoints t live _) (fun o => by simp [accPoints]) fun o => by simp [accPoints])
    (alike_signEnd ho c live)
theorem alike_signGv (p ts mu z) : Alike t g i o id (signGv t i p ts mu z) (fun j => signGv t j p ts mu z) none := by
  have go (c : ℕ → Option Chal) (live : List ℕ) : Alike t g i o id
      (require (live ≠ []) >>= fun _ => openChecked t i (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t i c live)
      (fun j => require (live ≠ []) >>= fun _ => openChecked t j (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t j c live) none :=
    Alike.require (alike_opened ok (ho.onLine_part (lin_gvPoints t p.maskedKey _ _) (fun o => by simp only [gvPoints, gvPoint_pad])
      fun o => by simp only [gvPoints, gvPoint_part]) (alike_signAcc ok ho _ _))
  have e (j : Party G) : signGv t j p ts mu z = .ask (.offsets t.row p.A mu (tildes p ts z.1)) fun pick =>
      let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      require (live ≠ []) >>= fun _ => openChecked t j (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t j c live := rfl
  simp only [e]
  exact Alike.ask (go _ _)
omit ok ho
theorem alike_sign (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) (ho : Lined t fun j => Function.update (o j) .part 0) (i : Party G)
    (p : ReadyBatch) (ts msg) :
    Alike t g i o (fun _ => (none : Option ReadyBatch)) (signing t i p ts msg) (fun j => (fun _ => none) <$> signing t j p ts msg) none := by
  refine Alike.map _ ?_
  simp only [signing_eq]
  refine Alike.ask ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb =>
    ⟨nofun, fun h => absurd h (by simp [ok.2.1.ne_empty]), fun a f _ _ => ?_⟩⟩
  exact alike_spread hG ok hn (ho.onLine_part (lin_signW p.A ts) (fun o => by simp [signW]) fun o => by simp [signW])
    (alike_signGv ok ho p ts _)
end MoulinHelped
