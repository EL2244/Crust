import Shamir.EndToEnd.Defs
import Shamir.EndToEnd.Ids
import Shamir.EndToEnd.SanityNet
import Rep3.EndToEnd.Sanity
import Potluck.Threshold.Assemble
/-! The propositions of Shamir/Spec/RealSanity.lean. -/
namespace Faest.Shamir.E2E.Sanity
open Rep3 (Output withHash)
open Rep3.E2E (slice)
open Rep3.E2E.Parse (At)
open Prog hiding pure bind
open List (range finRange)
variable {α β σ : Type} {D : Scenario}

theorem all_keys (h : Handler (Boxes D.G) Sig.empty σ) (Q : α → σ → Prop) (p : Prog (Needs D.G) α) (ring : Static.Keyring D.G) (s)
    (hp : ∀ κ : KeyFn D.G, (∀ n v, ring.lookup n = some v → κ n = v) → All (fun r => Q r.1 r.2) ((p.lift (D.fixKeys κ)).simulate h s)) :
    All (fun r => Q r.1.1 r.2) ((p.simulate (keys D.G) ring).simulate h s) := by
  have all_forall {γ ι : Type} (P : ι → Prop) (R : ι → γ → Prop) (x : Prog Sig.empty γ) (H : ∀ i, P i → All (R i) x) :
      All (fun a => ∀ i, P i → R i a) x := by
    induction x with
    | pure a => exact H
    | unif n k ih => exact fun j => ih j fun i e => H i e j
    | query q => exact nomatch q
  induction p generalizing ring s with
  | pure a => exact hp (fun n => (ring.lookup n).getD 0) fun n v e => by rw [e]; rfl
  | unif n k ih => exact fun i => ih i ring s fun κ e => hp κ e i
  | query q k ih =>
    cases q with
    | box m => exact all_bind.2 ((all_forall _ _ (h m s) fun κ e => all_bind.1 (hp κ e)).mono fun r H => ih r.1 ring r.2 H)
    | key name =>
      rw [simulate_query]
      simp only [keys, Group.lazily]
      split
      next v e => exact ih v ring s fun κ H => H _ _ e ▸ hp κ H
      next e =>
        refine fun i => ih _ _ s fun κ H => ?_
        have := hp κ fun n v e' => H n v (by
          rw [List.lookup_cons]; split
          next b => rw [eq_of_beq b, e] at e'; cases e'
          next => exact e')
        exact H name _ List.lookup_cons_self ▸ this

abbrev Nets (D : Scenario) := Job D.G → Net D.G.n Output

def W (D : Scenario) (κ : KeyFn D.G) (owner : Option (Owner D.G)) (p : Prog (Api D.G) α) (s : Memory D.G) (n : Nets D)
    (Q : α → Memory D.G → Nets D → Prop) : Prop :=
  All (fun r => Q r.1.1 r.1.2 r.2) (((p.simulate (D.parties owner) s).lift (S := Needs D.G) (D.fixKeys κ)).simulate (realBoxes D) n)

variable {κ : KeyFn D.G} {owner : Option (Owner D.G)} {s : Memory D.G} {n : Nets D} {o : Owner D.G}

theorem W.pure {a : α} {Q} (h : Q a s n) : W D κ owner (.pure a) s n Q := h
theorem W.mono {p : Prog (Api D.G) α} {P Q : α → Memory D.G → Nets D → Prop} (h : W D κ owner p s n P) (k : ∀ a s n, P a s n → Q a s n) :
    W D κ owner p s n Q := All.mono h fun _ => k _ _ _
theorem W.bind {p : Prog (Api D.G) α} {f : α → Prog (Api D.G) β} {Q} (h : W D κ owner p s n fun a s n => W D κ owner (f a) s n Q) :
    W D κ owner (p.bind f) s n Q := by
  unfold W; rw [simulate_bind, lift_bind, simulate_bind]; exact all_bind.2 h
theorem W.ask {q : Call D.G} {Q x} (e : (D.parties owner q s).lift (S := Needs D.G) (D.fixKeys κ) = x)
    (h : All (fun r => Q r.1.1 r.1.2 r.2) (x.simulate (realBoxes D) n)) : W D κ owner (ask (S := Api D.G) q) s n Q := by
  unfold W; rw [simulate_ask, e]; exact h

theorem W.all {p : Prog (Api D.G) α} {Q : α → Memory D.G → Prop} (h : ∀ κ, W D κ owner p s n fun a s _ => Q a s) :
    All (fun r => Q r.1.1.1 r.1.1.2) (((p.simulate (D.parties owner) s).simulate (keys D.G) []).simulate (realBoxes D) n) :=
  all_keys _ (fun (r : α × Memory D.G) _ => Q r.1 r.2) _ _ _ fun κ _ => h κ

theorem lift_expand (o : Owner D.G) (ses i) : (D.expand o.pk ses i).lift (S := Needs D.G) (D.fixKeys κ) = .pure (D.coinsOf κ o ses i) := rfl

theorem sizes (h : D.Standard) : 1 ≤ D.G.t ∧ D.G.t ≤ D.G.n := by
  obtain ⟨-, -, -, a, b, c, -⟩ := h; omega

theorem first_eq (h : D.Standard) : (everyone D).first.toList = (finRange D.G.n).take D.G.t := by
  have := (sizes h).2
  refine List.ext_getElem (by simp; omega) fun i a b => ?_
  have : i < D.G.n := by simp at a; omega
  simp [everyone, this]

theorem proper (h : D.Standard) : (everyone D).proper = true := by
  have := (sizes h).2
  simp only [Batch.proper, first_eq h, decide_eq_true_eq]
  exact ⟨Nat.le_refl _, (List.nodup_finRange _).sublist (List.take_sublist ..), List.nodup_finRange _, by simpa [everyone], by simp [everyone]⟩

def Calm (s : Memory D.G) : Prop := s.votes = [] ∧ s.signed = [] ∧ (s.started = [] ∨ s.started = [(everyone D, [])])

theorem corrupted (hc : D.corrupt = []) : D.corrupted = fun _ => false := by funext i; simp [Scenario.corrupted, hc]

def Joined (D : Scenario) (input : D.G.Party → Input) (l : List D.G.Party) (N : Net D.G.n Output) : Prop :=
  (N.arrived = fun _ _ => []) ∧ ∀ i, if i ∈ l then ∃ expand fresh, N.proc i = some (leaky.start D.ids expand fresh i [] (input i)) else N.proc i = none

theorem w_joins (hD : D.Standard) (hc : D.corrupt = []) (hq : 1 ≤ D.qp) (hl : ∀ job pk, D.protocol job pk = leaky)
    (l done : List D.G.Party) (nd : (done ++ l).Nodup) (hs : Calm s)
    (hn : Joined D (D.honestInput κ o (everyone D) []) done (n (.presign (everyone D) []))) :
    W D κ (some o) (mapList (β := Option (View D.G.n Bits)) (fun i => ask (S := Api D.G) (.join (.presign (everyone D) []) i [])) l) s n
      fun _ s n => Calm s ∧ Joined D (D.honestInput κ o (everyone D) []) (done ++ l) (n (.presign (everyone D) [])) := by
  induction l generalizing done s n with
  | nil => exact W.pure ⟨hs, by simpa using hn⟩
  | cons i l ih =>
    have new : i ∉ done := fun h => (List.nodup_append.1 nd).2.2 _ h _ (.head _) rfl
    have hi : i ∈ (everyone D).signers := List.mem_finRange i
    have e : D.starting s.started (everyone D) [] i = some [(everyone D, [])] := by
      have : (everyone D).size = 1 := rfl
      rcases hs.2.2 with e | e <;> simp [Scenario.starting, e, hi, proper hD, this, hq]
    have hold : D.holding (some o) s i = some (o.pk, o.share i) := by simp [Scenario.holding, hc]
    refine W.bind (W.ask (by
      simp only [Scenario.parties, hold, e, bind_eq, lift_bind, lift_mapList, lift_expand, Rep3.E2E.Sanity.mapList_pure]; rfl) ?_)
    simp only [Scenario.move, lift, Scenario.fixKeys, ask, Prog.bind, simulate_query, realBoxes, bind_eq, pure_eq, all_bind, all_pure,
      simulate_pure]
    refine all_of_forall (fun fresh => W.bind (W.mono (ih (done ++ [i]) (by simpa using nd) ?_ ⟨?_, fun j => ?_⟩) fun _ _ _ h => ?_)) _
    · exact ⟨hs.1, hs.2.1, .inr rfl⟩
    · rw [update_same]; exact hn.1
    · rw [update_same]
      have a := hn.2 j
      have b := hn.2 i
      rw [ite_eq_right new] at b
      simp only [Net.act, corrupted hc, and_true, b, hl]
      by_cases x : j = i
      · subst x; rw [ite_eq_left (by simp), ite_eq_left rfl]; exact ⟨_, _, rfl⟩
      · simpa [x] using a
    · exact W.pure (by simpa using h)

theorem w_delivers (job) (l : List (Fin D.G.n × Fin D.G.n)) (hs : Calm s) :
    W D κ owner (mapList (β := View D.G.n Bits) (fun c : Fin _ × Fin _ => ask (S := Api D.G) (.deliver job c.1 c.2)) l) s n
      fun _ s n' => Calm s ∧ n' job = l.foldl deliver (n job) := by
  induction l generalizing s n with
  | nil => exact W.pure ⟨hs, rfl⟩
  | cons c l ih =>
    refine W.bind (W.ask rfl (all_pure.2 (W.bind (W.mono (ih ?_) fun _ _ _ h => ?_))))
    · exact hs
    refine W.pure ⟨h.1, h.2.trans ?_⟩
    dsimp only
    rw [update_same]; rfl

theorem wins_fresh {strong x} (hc : D.corrupt = []) (hs : Calm s) (h : withHash D.H (D.C.verifyBits' o.pk [] x) = true) :
    D.wins (some o) strong ([], [x]) s = true := by
  have t : D.timesSigned s [] = 0 := by rw [Scenario.timesSigned, hs.1, hs.2.1]; rfl
  have u : D.G.singleUse { corrupt := D.corrupt, votes := s.votes } = true := by rw [hs.1]; rfl
  have v : ((finRange D.G.n).any fun i => (D.holding (some o) s i).any fun h =>
      [x].all fun σ => withHash D.H (D.C.verifyBits' h.1 [] σ)) = true :=
    List.any_eq_true.2 ⟨D.someone, List.mem_finRange _, by simp [Scenario.holding, hc, h]⟩
  simp only [Scenario.wins, t, u, v]; simp

theorem fine (h : D.Standard) (hT : D.C.TablesOK) : D.C.OK ∧ D.C.P.lam = 128 := by
  obtain ⟨⟨s, T, b, e, lam⟩, -⟩ := h
  unfold Scenario.C at hT ⊢
  rw [e] at hT ⊢; exact ⟨faest_OK s T b hT, lam⟩

theorem w_thief (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = []) (hq : 1 ≤ D.qp) (hl : ∀ job pk, D.protocol job pk = leaky)
    (valid : D.C.validKey o.pk o.k = true) {ξ r} (e : o.share = D.G.shareOf #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r) (strong) :
    W D κ (some o) (thief D (D.told (some o))) {} (fun _ => {}) fun out s _ =>
      D.wins (some o) strong out s = (withHash D.H (D.C.sign' o.k o.pk [] 0)).isSome := by
  have ⟨ok, lam⟩ := fine hD hT
  refine W.bind ((w_joins hD hc hq hl (finRange _) [] (List.nodup_finRange _) ⟨rfl, rfl, .inl rfl⟩ ⟨rfl, fun _ => by simp⟩).mono fun _ s n ⟨hs, hn⟩ => ?_)
  refine W.bind ((w_delivers _ _ hs).mono fun _ s n' ⟨hs, hn'⟩ => W.bind (W.ask rfl (all_pure.2 ?_)))
  have status (i) := leaky_status _ _ D.ids hn.1 (fun i => (ite_eq_left (List.mem_finRange i) ▸ hn.2 i :)) i
  rw [← hn'] at status
  have key : Checks.total (everyone D).first.toList (fun i => D.G.weight (everyone D).first.toList i * (⟨slice ((outputs (shown
      ((n' (.presign (everyone D) [])).view D.corrupted)) i).getD []) (D.C.P.lam * (everyone D).blockAt i) _⟩ : D.C.K)) = ⟨o.k⟩ := by
    have p := proper hD
    simp only [Batch.proper, decide_eq_true_eq] at p
    refine (Checks.total_congr fun i hi => congrArg _ ?_).trans
      (Checks.interp ok (sizes hD).1 (lam ▸ hD.2.2.1) #v[⟨o.k⟩, ξ, ξ ^ 3 + ξ * ⟨o.k⟩] r _ p.2.1 (by simp) 0 (by decide))
    have m : i ∈ (everyone D).signers := List.mem_finRange i
    simp only [outputs, shown, Net.view, status i, Option.getD_some, Scenario.honestInput, signerInput, ne_eq, not_true_eq_false, m,
      or_self, ite_false, ite_eq_left hi, ← e]
    rw [← Nat.zero_add (_ * _)]
    refine ((At.refl _).sliceK _ (by simp; omega)).trans ?_
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]; simp
  refine W.pure ?_
  simp only [Net.act, corrupted hc, Bool.false_eq_true, ite_false] at key ⊢
  simp only [key, Scenario.told, Option.map_some, Option.elim_some]
  cases h : withHash D.H (D.C.sign' o.k o.pk [] 0) with
  | none => simp [Scenario.wins]
  | some σ =>
    simp only [Ctx.sign', bind_eq, Rep3.E2E.Sanity.withHash_bind] at h
    have std : Rep3.E2E.Parse.Fits D.C := by
      obtain ⟨⟨s, T, b, e, lam⟩, -⟩ := hD
      exact (Rep3.E2E.Parse.standard (D := ⟨D.C, D.H, ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩, fun _ => [],
        fun _ => [], D.counter, true, 0, none, fun _ _ _ _ _ _ _ => .stop, none, 0⟩) ⟨s, T, b, e, lam⟩).2
    exact wins_fresh hc hs (Rep3.E2E.Sanity.Fine.verify ⟨ok, by rw [lam]; decide, std⟩ valid h)

theorem simulate_owner {S S' : Sig} (h : Handler S S' σ) (t) : D.drawOwner.simulate h t = D.drawOwner.bind fun a => .pure (a, t) := by
  have k : (D.C.keyGen).simulate h t = D.C.keyGen.bind fun a => .pure (a, t) := rfl
  unfold Scenario.drawOwner
  split
  · simp only [bind_eq, pure_eq, simulate_bind, k, bind_assoc', pure_bind', Thr.Asm.simulate_deal (G := D.G), simulate_pure]
  · rfl

theorem leakyProtocolLoses : LeakyProtocolLoses := fun D hD hT hc hd hq hl => by
  refine ⟨fun start => ?_, fun strong => ?_⟩
  · have run (c : Call D.G → Bool) (h1 : ∀ a b d, c (.join a b d) = false) (h2 : ∀ a b d, c (.deliver a b d) = false)
        (h3 : ∀ a b d e, c (.send a b d e) = false) : (thief D start).AtMost c 0 := by
      have z {q} (h : c q = false) : (ask (S := Api D.G) q).AtMost c 0 := (atMost_ask (S := Api D.G) (p := c) q).mono (by simp [h])
      exact AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h1 ..)) fun _ =>
        AtMost.bind (n := 0) (m := 0) (atMost_mapList (n := 0) fun _ _ => z (h2 ..)) fun _ => AtMost.map (z (h3 ..)) _
    constructor <;> exact run _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  simp only [Scenario.advantage, Scenario.experiment, bind_eq, pure_eq, simulate_bind, simulate_owner, simulate_pure, bind_assoc', pure_bind']
  simp only [prob_eq, Scenario.drawOwner, hd, ite_true, Group.deal, bind_eq, pure_eq, expect_bind, expect_pure]
  have const {α} {x : Prog Sig.empty α} {f : α → Rat} {c : Rat} (h : All (fun a => f a = c) x) : x.expect f = c :=
    (expect_congr_on h (f := f) (g := fun _ => c) fun _ e => e).trans (expect_const _ _)
  refine expect_congr_on Ctx.keyGen_valid fun key h => const (all_of_forall (fun ξ => const (all_of_forall (fun r => const ?_) _)) _)
  exact (W.all fun κ => w_thief (o := ⟨key.1, key.2, _⟩) hD hT hc hq hl h rfl strong).mono fun r e => by rw [← e]

theorem standardExists : StandardExists := fun D L s T sk t f lam h1 h2 e hc hd => by
  have n : D.G.n = 2 * t - 1 := by rw [e]
  have t' : D.G.t = t := by rw [e]
  refine ⟨⟨s, T, sk, by rw [show (D.running L).G = D.G from rfl, e], lam⟩, by rw [show (D.running L).G = D.G from rfl, e], ?_, ?_, ?_, ?_,
    Committee.ids_nodup _⟩
  · show D.G.n < _; omega
  · show D.corrupt.length < D.G.t; omega
  · show D.G.t ≤ L.scheme.d + 1; omega
  · show 2 * L.scheme.d < D.G.n; omega

end Faest.Shamir.E2E.Sanity
