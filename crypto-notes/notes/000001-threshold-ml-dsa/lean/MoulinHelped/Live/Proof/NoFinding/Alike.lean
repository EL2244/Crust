import MoulinHelped.Live.Proof.NoFinding.Plan
import MoulinHelped.Proof.Blame.Alike
import MoulinHelped.Proof.Fast.AlgTag
open MoulinMajority
open MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {o : Party G → OutputShares} {β γ δ : Type} {i : Party G}
  {fin fin' : β → (Party G → PostCommit G γ) → Prop} {keep : Bool}

theorem AlikeA.run' {p : PostCommit G β} {q q' : Party G → PostCommit G γ} {due} (hq : ∀ j ∈ t.parties, (q j).run g = (q' j).run g)
    (hf : ∀ b, p.run g = .done b → fin b q → fin b q') (h : AlikeA g t i o fin keep p q due) : AlikeA g t i o fin keep p q' due := by
  induction p generalizing due with
  | ask x k ih => exact ih _ (fun b e => hf b e) h
  | fail => trivial
  | done b => exact hf b rfl h
  | send s k ih =>
    obtain ⟨h1, s', k', h2, h3⟩ := h
    exact ⟨h1, s', k', fun j hj => ⟨(hq j hj).symm.trans (h2 j hj).1, (h2 j hj).2⟩, h3⟩
theorem AlikeA.map (ψ : γ → δ) {fin' : β → (Party G → PostCommit G δ) → Prop} (hf : ∀ b q, fin b q → fin' b fun j => ψ <$> q j)
    {p : PostCommit G β} {q : Party G → PostCommit G γ} {due} (h : AlikeA g t i o fin keep p q due) :
    AlikeA g t i o fin' keep p (fun j => ψ <$> q j) due := by
  induction p generalizing q due with
  | ask x k ih => exact ih _ h
  | fail => trivial
  | done b => exact hf b q h
  | send s k ih =>
    obtain ⟨h1, s', k', h2, h3⟩ := h
    exact ⟨h1, s', fun j r l => ψ <$> k' j r l, fun j hj => ⟨by rw [run_map_late, (h2 j hj).1]; rfl, (h2 j hj).2⟩, fun b hb =>
      ⟨(h3 b hb).1, (h3 b hb).2.1, fun a f e e' => ih _ _ ((h3 b hb).2.2 a f e e')⟩⟩
theorem AlikeA.ask {x : Ask} {k : x.Ans → PostCommit G β} {k' : Party G → x.Ans → PostCommit G γ} {due}
    (hf : ∀ b, (k (x.at g)).run g = .done b → fin b (fun j => k' j (x.at g)) → fin b fun j => .ask x (k' j))
    (h : AlikeA g t i o fin keep (k (x.at g)) (fun j => k' j (x.at g)) due) : AlikeA g t i o fin keep (.ask x k) (fun j => .ask x (k' j)) due :=
  AlikeA.run' (p := k (x.at g)) (q := fun j => k' j (x.at g)) (fun _ _ => rfl) hf h
theorem AlikeA.require {p : Prop} {k : Unit → PostCommit G β} {k' : Party G → Unit → PostCommit G γ} {due}
    (h : AlikeA g t i o fin keep (k ()) (k' · ()) due) : AlikeA g t i o fin keep (MoulinHelped.require p >>= k) (fun j => MoulinHelped.require p >>= k' j) due := by
  simp only [st_require_bind]
  split_ifs
  · exact h
  · trivial

def OnLineA (t : Task G) (o : Party G → OutputShares) (x : OutputShares → Vals) : Prop := ∃ A, ∀ j ∈ t.parties, x (o j) = curve t.f A (G.point j)
theorem curve_eval (f : ℕ) (c : ℕ → OutputShares) (e : ℕ) (x : Output) : curve f c e x = curve f (fun k => c k x) e :=
  map_curve (LinearMap.proj (R := Twin) (φ := fun _ : Output => Vals) x) f c e
def Blind (x : OutputShares → Vals) : Prop := ∀ o, x (Function.update (Function.update o .pad 0) .wideMask 0) = x o
theorem LinedOn.aff (ho : LinedOn t o) {x L : OutputShares → Vals} (hx : Aff x L) (hp : Blind x) : OnLineA t o x := by
  obtain ⟨c, hc⟩ := ho
  let c' (k : ℕ) : OutputShares := Function.update (Function.update (c k) .pad 0) .wideMask 0
  have e (j) (hj : j ∈ t.parties) : Function.update (Function.update (o j) .pad 0) .wideMask 0 = curve t.f c' (G.point j) := by
    funext n
    rw [curve_eval]
    by_cases h1 : n = .wideMask
    · subst h1; simp [c', curve]
    by_cases h2 : n = .pad
    · subst h2; simp [c', curve]
    · rw [Function.update_of_ne h1, Function.update_of_ne h2, hc j hj n h2 h1, curve_eval]
      exact congrArg (curve t.f · _) (funext fun k => by simp only [c', Function.update_of_ne h1, Function.update_of_ne h2])
  exact ⟨_, fun j hj => by rw [← hp, e j hj]; exact hx.curve _ _ _⟩
theorem LinedOn.onLine (ho : LinedOn t o) {x : OutputShares → Vals} (hx : Lin x) (hp : Blind x) : OnLineA t o x := ho.aff hx.aff hp
theorem LinedOn.offPart (ho : LinedOn t fun j => Function.update (o j) .part 0) {x : OutputShares → Vals} (hx : Lin x) (hp : Blind x)
    (hq : ∀ o, x (Function.update o .part 0) = x o) : OnLineA t o x := (ho.onLine hx hp).imp fun _ h j hj => (hq (o j)).symm.trans (h j hj)
theorem blind_name (x : Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) : Blind (· x) := fun o => by
  simp only [Function.update_of_ne h2, Function.update_of_ne h1]

variable (hG : G.Ok) (ok : t.Ok)
include ok in
theorem alike_listA {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step due} {step' : Party G → Step} {k : (ℕ → Vals) → PostCommit G β}
    {k' : Party G → (ℕ → Vals) → PostCommit G γ} (hx : ∃ A, ∀ j ∈ t.parties, x j (o j) = curve t.f A (G.point j))
    (hd : ∀ j ∈ t.parties, ∀ d ∈ due, x j (o j) = codeword t.f d (G.point j)) (h : ∀ c, AlikeA g t i o fin keep (k c) (k' · c) none) :
    AlikeA g t i o fin keep (.send (listFlight t i x₀ step) fun _ l => (fit G.point t.parties t.f l).elim .fail k)
      (fun j => .send (listFlight t j (x j) (step' j)) fun _ l => (fit G.point t.parties t.f l).elim .fail (k' j)) due := by
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties) : shownAt (listFlight t i x₀ step) b j = x j (o j) := by
    simp [shownAt, listFlight, ok.2.1.ne_empty, hb j hj, hj]
  obtain ⟨A, hA⟩ := hx
  refine ⟨fun j hj d hd' => (e j hj).trans (hd j hj d hd'), ?_, fun a f _ _ => ?_⟩
  · unfold tested
    split_ifs
    exacts [fit_isSome.2 ⟨A, fun j hj => (e j hj).trans (hA j hj)⟩, rfl]
  simp only [hubEntries, listFlight, Bool.false_eq_true, if_false, and_false]
  cases fit G.point t.parties t.f (formReply t false a b {}).broadcast.list
  · trivial
  · exact h _
include ok in
theorem alike_openedA {x step} {step' : Party G → Step} {k : Vals → PostCommit G β} {k' : Party G → Vals → PostCommit G γ} (hx : OnLineA t o x)
    (h : ∀ v, AlikeA g t i o fin keep (k v) (k' · v) none) :
    AlikeA g t i o fin keep (openChecked t i x step >>= k) (fun j => openChecked t j x (step' j) >>= k' j) none := by
  simp only [opened_bind]
  exact alike_listA ok hx nofun fun c => h (c 0)
theorem spread_bind' (n : ℕ × ℕ) (x more : OutputShares → Vals) (step : Step) (k : Vals × Vals → PostCommit G β) : openBatched t i n x more step >>= k =
    .send (spreadFlight t n x step) fun _ l => (fit G.point t.parties t.f l).elim .fail fun own =>
      let m := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
      .send (listFlight t i (fun o => cat m (own 0) (more o)) .other) fun _ l => (fit G.point t.parties t.f l).elim .fail fun c =>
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
theorem alike_spreadA (hn : t.receivers = ∅) {n x more step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} (hx : OnLineA t o x)
    (hm : OnLineA t o more) (h0 : keep = true → more = 0) (h : ∀ v, AlikeA g t i o fin keep (k v) (k' · v) none) :
    AlikeA g t i o fin keep (openBatched t i n x more step >>= k) (fun j => openBatched t j n x more step >>= k' j) none := by
  simp only [spread_bind']
  obtain ⟨A, hA⟩ := hx
  obtain ⟨M, hM⟩ := hm
  refine ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun i hi => if_pos hi⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ t.parties) : shownAt (spreadFlight t n x step) b j = curve t.f (fun m => cut n (A m)) (G.point j) := by
    rw [shownAt, if_pos (.inl rfl), hb j hj]
    exact (congrArg (cut n) (hA j hj)).trans (map_curve (cutL n) ..)
  refine ⟨nofun, by rw [tested, if_pos (.inl rfl)]; exact fit_isSome.2 ⟨_, e⟩, fun a F hF _ => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have inj : Set.InjOn G.point t.parties := (point_injOn hG _).mono (coe_subset.2 ok.1)
  have top (a) (_ : a ∈ t.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
    have := card_sdiff_add_card_inter t.parties G.corrupt
    have := corrupt_le hG ok
    have := (f_bounds hG ok hn).2
    omega
  have F0 : F 0 = cut n (A 0) := fit_agree inj top hF sdiff_subset many (fun j hj => e j (mem_sdiff.1 hj).1) 0 (Nat.zero_le _)
  have own (j : Party G) : ∃ c, fit G.point t.parties t.f (fun i => codeword t.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword t.f (F 0) (G.point j) := by
    have on (i) (hi : i ∈ t.parties) : codeword t.f (b i).toCoordinator (G.point j) =
        curve t.f (fun m => codeword t.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword t.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve on
    exact ⟨c, hc, fit_unique inj top (many.trans (card_le_card sdiff_subset)) hc on 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  simp only [hubEntries, spreadFlight, formReply, if_true, hc, Option.elim, c0, F0]
  refine alike_listA ok ⟨fun m => cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (groups t.f (cut n (A 0)) m) (M m), fun j hj => ?_⟩
    (fun j _ d hd => ?_) fun c => h _
  · rw [symbols_eq, hM j hj, cat_curve]
  · cases keep
    · simp at hd
    · simp only [true_and, if_true, Option.mem_def, Option.some.injEq] at hd
      subst hd
      rw [h0 rfl, Pi.zero_apply, symbols_short]
theorem alike_toldA {x : OutputShares → Vals} (hx : OnLineA t o x) :
    AlikeA g t i o fin keep (.send { body := fun o => { toCoordinator := x o } } fun _ _ => (.fail : PostCommit G β))
      (fun _ => .send { body := fun o => { toCoordinator := x o } } fun _ _ => (.fail : PostCommit G γ)) none := by
  refine ⟨empty_subset _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb => ⟨nofun, ?_, fun _ _ _ h => absurd rfl h⟩⟩
  obtain ⟨A, hA⟩ := hx
  rw [tested, if_pos (.inr rfl)]
  exact fit_isSome.2 ⟨A, fun j hj => by rw [← hA j hj, shownAt, if_pos (.inr rfl), hb j hj]⟩

theorem loadAlike : LoadAlike := fun G g t i o key word told hG ok hn ho => by
  refine AlikeA.map (fin := fun p q => ∀ j ∈ t.parties, (q j).run g = .done p) some (fun b q h j hj => by rw [run_map_late, h j hj]; rfl)
    (alike_spreadA hG ok hn (ho.onLine ((Lin.name .key).sub (.name .keyMask)) fun o => by simp) ⟨0, fun j _ => by simp [curve]⟩ (fun _ => rfl)
      fun _ => AlikeA.ask (fun _ _ h j hj => h j hj) fun _ _ => rfl)
theorem signAlike : SignAlike := fun G g t i o p ts msg hG ok hn ho => by
  have gvP (d c τ) (o : OutputShares) : testShare t d c τ (Function.update (Function.update o .pad 0) .wideMask 0) = testShare t d c τ o := by
    have h (x : Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) : Function.update (Function.update o .pad 0) .wideMask 0 x = o x := by
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    rw [testShare, testShare, h (.cross τ) nofun nofun, h (.nonce τ) nofun nofun, h .key nofun nofun, h (.noise τ) nofun nofun]
  have sEnd (c live acc) : AlikeA g t i o (fun _ _ => False) true (signEnd (G := G) c live acc) (fun _ => signEnd c live acc) none :=
    AlikeA.require (alike_toldA (ho.offPart (lin_signZs c _) (fun o => by unfold signZ; simp) fun o => by unfold signZ; simp))
  have sAcc (c live v) : AlikeA g t i o (fun _ _ => False) true (signAcc t i c live v) (fun j => signAcc t j c live v) none :=
    alike_openedA ok (ho.offPart (lin_accPoints t live _) (fun o => by simp [accPoints]) fun o => by simp [accPoints]) (sEnd c live)
  have go (c : ℕ → Option Shared.Gauss.Chal) (live : List ℕ) : AlikeA g t i o (fun _ _ => False) true
      (require (live ≠ []) >>= fun _ => openChecked t i (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t i c live)
      (fun j => require (live ≠ []) >>= fun _ => openChecked t j (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t j c live) none :=
    AlikeA.require (alike_openedA ok (ho.offPart (lin_gvPoints t p.maskedKey _ _) (fun o => by simp only [gvPoints, gvP])
      fun o => by simp only [gvPoints, gvPoint_part]) (sAcc _ _))
  have sGv (mu z) : AlikeA g t i o (fun _ _ => False) true (signGv t i p ts mu z) (fun j => signGv t j p ts mu z) none :=
    AlikeA.ask nofun (go _ _)
  refine AlikeA.map (fin := fun _ _ => False) _ nofun ?_
  simp only [signing_eq]
  refine AlikeA.ask nofun ⟨Subset.refl _, _, _, fun j _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun b hb =>
    ⟨nofun, by simp [tested, ok.2.1.ne_empty], fun a f _ _ => ?_⟩⟩
  exact alike_spreadA hG ok hn (ho.offPart (lin_signW p.A ts) (fun o => by simp [signW]) fun o => by simp [signW]) ⟨0, fun j _ => by simp [curve]⟩ (fun _ => rfl) (sGv _)

theorem alike_require_last {p : Prop} {fin₁ : Unit → (Party G → PostCommit G γ) → Prop} {k' : Party G → Unit → PostCommit G γ} {due}
    (h : AlikeA g t i o fin₁ keep (.done () : PostCommit G Unit) (k' · ()) due) :
    AlikeA g t i o fin₁ keep (require p) (fun j => require p >>= k' j) due := by
  simp only [st_require_bind]
  unfold require
  split_ifs
  · exact h
  · trivial
theorem keyRest_eq (j : Party G) (rid : Dig) (no of : ℕ) (r : Broadcast G) : keyRest t j rid no of r = (do
    let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
    let ω : Omega := (fun v l => (v l).1) (← openChecked t j (· .seedCoin))
    let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights rid ω)
    let (Tz, y) ← openBatched t j (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
    require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * q)
    require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Fq) =
      (y l).2 + (rowsOn g r.sum l).2)
    tagTest t j of 6 (keyTagged r.sum) (skip (4253, 2597) r.sum) 0
    storing t.parties ⟨no, of, t.committee, rhoOf ω, reduced fun c => (Tz c).1⟩ (keyTagged r.sum)) := rfl
theorem tagList_eq (ok : t.Ok) (hn : t.receivers = ∅) (j k of x s y) : tagList t j k of x s y = openChecked t j y (.tag k of x s) := by
  have : t.degree true = t.f := by
    cases t with
    | reshare S k ρ => exact absurd hn (Finset.nonempty_iff_ne_empty.1 ok.2.2.2.2.2)
    | _ => rfl
  rw [tagList, openChecked, this, show t.testers = t.parties from if_pos hn]
theorem blind_tagged (r : Vals) : Blind (keyTagged r) := fun o => by simp [keyTagged, keyWithMasks]
theorem alike_tagA (ok : t.Ok) (hn : t.receivers = ∅) (ho : LinedOn t o) {r s : Vals} {of : Party G → ℕ} {fin₁ : Unit → (Party G → PostCommit G γ) → Prop}
    {k' : Party G → Unit → PostCommit G γ} (h : AlikeA g t i o fin₁ keep (.done () : PostCommit G Unit) (k' · ()) none) :
    AlikeA g t i o fin₁ keep (tagTest t i 0 6 (keyTagged r) s 0) (fun j => tagTest t j (of j) 6 (keyTagged r) s 0 >>= k' j) none := by
  have b (o : OutputShares) : Function.update (Function.update o .pad 0) .wideMask 0 .tagTest = o .tagTest := blind_name .tagTest nofun nofun o
  simp only [tested_eq, testedKey, testedGap, testedTest, tagList_eq ok hn, PartySteps.st_bind_assoc]
  exact alike_openedA ok (ho.onLine (lin_entryCoin 6) fun o => by simp only [entryCoin, b]) fun _ =>
    alike_openedA ok (ho.aff (aff_entryKey (aff_keyTagged r) ⟨Lin.zero', fun _ => by simp⟩) fun o => by simp only [entryKey, b, blind_tagged r o, Pi.zero_apply]) fun _ =>
    alike_openedA ok (ho.aff (aff_entryGap (aff_keyTagged r) s _) fun o => by simp only [entryGap, b, blind_tagged r o]) fun _ =>
    alike_openedA ok (ho.aff (aff_entryTest s _) fun o => by simp only [entryTest, b]) fun _ => alike_require_last h
theorem keyAlike : KeyAlike := fun G g t i o rid r no of hG ok hn ho => by
  let fin₀ : Unit → (Party G → PostCommit G Unit) → Prop := fun _ q => ∃ rho T share u, ∀ j ∈ t.parties,
    q j = storing t.parties ⟨no j, of j, t.committee, rho, T⟩ share ∧ share (o j) = curve t.f u (G.point j)
  refine AlikeA.map (fin := fin₀) (q := fun j => keyRest t j rid (no j) (of j) r) _ (fun b q hq => by
    obtain ⟨rho, T, share, u, h⟩ := hq
    exact ⟨rho, T, share, u, fun j hj => ⟨show (fun _ => none) <$> q j = _ by rw [(h j hj).1], (h j hj).2⟩⟩) ?_
  dsimp only [keyTests]
  have blind (x : Output) (h1 : x ≠ .pad) (h2 : x ≠ .wideMask) (o : OutputShares) : Function.update (Function.update o .pad 0) .wideMask 0 x = o x := by
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have movedB (o : OutputShares) : movedValues (Function.update (Function.update o .pad 0) .wideMask 0) = movedValues o := by
    unfold movedValues; rw [blind .key nofun nofun, blind .tieMask nofun nofun]
  refine alike_openedA ok (ho.onLine (Lin.name .seedCoin) (blind_name .seedCoin nofun nofun)) fun v => ?_
  refine AlikeA.ask (fun _ e => nomatch e) (AlikeA.ask (fun _ e => nomatch e) ?_)
  refine alike_spreadA hG ok hn (ho.onLine (lin_tzPoints _) fun o => by simp only [publicVectorShares, blind .key nofun nofun, blind .quotient nofun nofun])
    (ho.onLine (Lin.cat (2, 0) (Lin.name .testBits) (lin_rowsOn _ lin_moved)) fun o => by simp only [blind .testBits nofun nofun, movedB]) nofun
    fun ⟨Tz, y⟩ => AlikeA.require (AlikeA.require (alike_tagA ok hn ho ?_))
  obtain ⟨A, hA⟩ := ho.aff (aff_keyTagged r.sum) (blind_tagged _)
  exact ⟨_, _, _, A, fun j hj => ⟨rfl, hA j hj⟩⟩
end MoulinHelped.Live
