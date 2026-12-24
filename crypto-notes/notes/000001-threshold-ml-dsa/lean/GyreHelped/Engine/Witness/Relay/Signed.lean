import GyreHelped.Engine.Witness.Relay.Counts
/-! # The relay signs

Read the tapes of key generation's batch 1 and of the signing batch in the clear, from the game's table and the corrupt parties'
coins. Let them give a key, a live lane and an attempt that passes (`Passing`). Then every path of the relay (`relaySigner`), on any
answers of the private oracles with coins off the nodes and any seeds, ends in the attempt's signature, which the stock verifier
accepts, and no party refuses (`relay_signs_of`); and if the attempt fails, no move of round 3 is answered (`relay_refuses_of`). Tables
that pass exist beside any keys, blinds and covers, and any points at `h` helpers (`exists_passing`). Each claim takes the relay of key
generation as a premise (`KeyRelays`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open Gyre.Online (cOf ctOf muOf passOut_valid)
open GyreHelped.Layer (packE highOfPacked)
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L}

theorem low_weight {V : Type} [AddCommGroup V] [Module Fq V] {N d : ℕ} (hN : N < q) {S : Finset (Fin N)} {f : Fq → V}
    (hf : Parts.Low d f) (hd : d < #S) : ∑ j ∈ S, Layer.weight S j • f (helperPt j) = f 0 := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • c e) (Layer.sum_weight_pow hN S (by have := Finset.mem_range.1 he; omega))

theorem hid_range (δ : Circuit.Draw) : InRange δ.hid.2.1 :=
  ⟨fun i => by have := (δ.2.1 i).2; simp only [Circuit.Draw.hid]; omega,
    fun c => by have := (δ.2.2.1 c).2; simp only [Circuit.Draw.hid]; omega⟩

/-- Takes of one label with one group give at most `κ` lanes. -/
theorem lanes_le {s : State p L} {lab : Label p} (h : ∀ y ∈ s.takes, y.2.1 = lab) (hg : lab.req.groups = [0]) (r : Run p) :
    (s.lanes r).length ≤ p.κ := by
  unfold State.lanes
  have nd : ((s.takes.map (·.2.1)).reverse.dedup.reverse.filter (·.rid.run = r)).Nodup :=
    (List.nodup_reverse.2 (List.nodup_dedup _)).filter _
  have all : ∀ x ∈ (s.takes.map (·.2.1)).reverse.dedup.reverse.filter (·.rid.run = r), x = lab := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_dedup.1 (List.mem_reverse.1 (List.mem_of_mem_filter hx))))
    exact h y hy
  generalize (s.takes.map (·.2.1)).reverse.dedup.reverse.filter (·.rid.run = r) = D at nd all
  rcases D with _ | ⟨a, _ | ⟨b, D⟩⟩
  · simp
  · obtain rfl := all a (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hg, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · have := (all a (by simp)).trans (all b (by simp)).symm
    simp [this] at nd

section Quiet
variable {O : Fix p L} {ω : Table p L} {φ : ReplyMark p L} {pass : Prop} (hφ : Spares O φ pass)
include hφ
theorem Spares.never {α : Type} {q : Prg p L α} (h : q.Calls (fun mv => (kindOf mv).isSome) 0) (s : State p L) :
    Never O H E sl ω φ q s := never_of_calls (fun mv y h => hφ.other mv y (by simpa using h)) h s
theorem Spares.key (r : Run p) (s : State p L) : Never O H E sl ω φ (relayKey E sl w r) s :=
  hφ.never ((relayKey_calls (a := 0) (b := 0) (fun st n _ => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r
    (fun _ => rfl) fun _ _ => rfl).mono (by simp [kindOf])) s
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
theorem Spares.batch (hM : p.M ≤ p.procs) (r : Run p) (t : TaskNo p) {pk : Rho × Vec 6 Fq} {s : State p L} (hs : s.batches = [])
    (hk : ∀ j, j ∉ p.Ch → ∃ o, helperKey E sl ω s j r = some o ∧ (o.rho, o.t) = pk) : Never O H E sl ω φ (relayBatch E sl w r t pk) s := by
  have hc := batch_coins t (E pk.1)
  unfold relayBatch
  generalize signOn (0 : _ →ₗ[Fq] Unit) t (E pk.1) 0 0 = c at hc ⊢
  refine (never_each (χ := fun j a => j ∉ p.Ch → ∃ n, a = some n) (fun j => Shows.ite (fun _ => shows_pure _ _) fun hj =>
    shows_move _ fun y hy => ?_) ((starts_must hM r t hs hk).mono fun ns _ h j hj => ⟨_, (h.2 j).1.trans (if_neg hj)⟩)).bind
    ((must_true _ _).mono fun ns s₁ _ => hφ.never ?_ s₁)
  · obtain ⟨n, rfl⟩ := hy hj
    exact hφ.start ..
  · exact c0_bind (c0_each fun j => (pure_zero _).ite (move_zero rfl)) fun _ =>
      c0_bind ((drive_calls (a := 0) (b := 0) (fun st n _ => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) _ _ _ 10 hc).mono
        (by simp)) fun _ => pure_zero _
end Quiet

section Main
variable (hp : p.Ok) (hM : p.M + p.N ≤ p.procs) {r : Run p} (hK : KeyRelays H E sl w r) {t : TaskNo p} (ht : t.val = 1)
  {S : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} (hS : #S = p.T) (hl : level ∈ p.levels)
  (h1 : p.D₀ + p.h + level - 1 < #senders) (h2 : p.M + p.h < 2 * #senders) (l : Fin p.κ) (msg : Bytes)

variable (H E w) in
/-- The attempt on the draws passes the public test. -/
def Tested (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (l : Fin p.κ) (msg : Bytes) (k : KeyDraw) (δ : Circuit.Draw) :
    Prop := (clearSig H E w ω r t h0 l msg k δ).isSome
variable (H E w) in
/-- What the relay of the attempt leaves: the run alone counts, its key is the draw's, the honest signers hold the message and the true
view, no other message was asked, at most `κ` lanes are taken, and the output is the attempt's signature if it passes. -/
def Relayed (ω : Table p L) (r : Run p) (t : TaskNo p) (h0 : 0 < t.val) (S : Finset (Fin p.N)) (senders : Finset (Fin p.M))
    (l : Fin p.κ) (msg : Bytes) (k : KeyDraw) (δ : Circuit.Draw) (σ : Sig) (s : State p L) : Prop :=
  let A := E k.2.2
  let d : Vec 6 Fq := fun c => (clearOut w ω r t h0 A).d c l
  let mu := muOf H (.of (k.2.2, A) (image A k.key)) msg
  let w1 := rounded d (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) δ.hid.2.2
  let v := viewOf A k.key (image A δ.hid.2.1) d δ.hid.1 δ.hid.2.2 (cOf H mu w1)
  s.born = [r] ∧ keyOf E ω s r = ((k.2.2, A), image A k.key) ∧
    (∃ lab : Label p, lab.rid = relayRid w r t ∧ lab.req.signers = S ∧ lab.req.senders = senders ∧
      Name.pub (lab, 0, l) = some (false, Bare.lowD d) ∧ ∀ j ∈ S \ p.Cs, s.msg1 (lab, 0, l) j = some msg ∧
        s.e2 (lab, 0, l) j = some (packE (digits d w1)) ∧ s.v3 (lab, 0, l) j = some v.2) ∧
    (∀ a j m, s.msg1 a j = some m → m = msg) ∧ (s.lanes r).length ≤ p.κ ∧
    ∀ σ', clearSig H E w ω r t h0 l msg k δ = some σ' → σ = σ'

include hp hM ht hS hl h1 h2 in
attribute [local irreducible] Circuit.groups in
theorem attempt_smooth (h0 : 0 < t.val) {ω : Table p L} {k : KeyDraw} {δ : Circuit.Draw} (hd : Drawn E w ω r t h0 l k δ) {O : Fix p L}
    (hO : O.Ok) (hc : ∀ z, Off (O (.coin z))) {φ : ReplyMark p L} (hφ : Spares O φ (Tested H E w ω r t h0 l msg k δ)) {K : KeyEnd p}
    {s₀ : State p L} (hs₀ : KeyDone E sl w ω r k K s₀) :
    Smooth O H E sl ω φ (relayAttempt H E sl w r t S level senders l msg K) s₀ (Relayed H E w ω r t h0 S senders l msg k δ) := by
  let A := E k.2.2
  let d : Vec 6 Fq := fun c => (clearOut w ω r t h0 A).d c l
  let mu := muOf H (.of (k.2.2, A) (image A k.key)) msg
  let w1 := rounded d (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) δ.hid.2.2
  let v := viewOf A k.key (image A δ.hid.2.1) d δ.hid.1 δ.hid.2.2 (cOf H mu w1)
  have hcl : clearSig H E w ω r t h0 l msg k δ = if Passes d (image A k.key) (cOf H mu w1) v then
      some (Gyre.Online.signature A (image A k.key) (ctOf H mu w1) (cOf H mu w1) v δ.hid.2.1.1) else none := by
    unfold clearSig tryOut
    exact apply_ite Prod.snd _ _ _
  have htest : Tested H E w ω r t h0 l msg k δ = Passes d (image A k.key) (cOf H mu w1) v := by
    rw [Tested, hcl]
    split_ifs with ok <;> simp [ok]
  rw [htest] at hφ
  obtain ⟨oK, hρ, htt, hlev, hhelp⟩ := hs₀.helper
  obtain ⟨f, hf, hf0, hhold⟩ := hs₀.holder
  unfold relayAttempt
  rw [hs₀.pk]
  have hkeys (j) (hj : j ∉ p.Ch) : ∃ o, helperKey E sl ω s₀ j r = some o ∧ (o.rho, o.t) = (k.2.2, image A k.key) :=
    ⟨_, (if_neg hj).mp (hhelp j), Prod.ext hρ htt⟩
  refine Smooth.bind ⟨batch_must (pk := (k.2.2, image A k.key)) hp (le_of_add_le_left hM) hc r ht (by rw [hs₀.rest]; rfl) hkeys,
    hφ.batch (le_of_add_le_left hM) r t (by rw [hs₀.rest]; rfl) hkeys⟩ fun B s₁ hB => ?_
  obtain ⟨o, D, ho, hproc, hpass⟩ := hB.passed
  have e₁ := hB.rest
  refine Smooth.bind ⟨nonces_must (le_of_add_le_right hM) (by rw [e₁, hs₀.rest]; rfl),
    hφ.never (by exact c0_each fun j => (pure_zero _).ite (move_zero rfl)) _⟩ fun hn s₂ ⟨en, e₂, hnon⟩ => ?_
  have eo : clearOut w ω r t h0 A = (o ⟨0, h0⟩).map (toLanes p.κ) := (congrFun ho.1 ⟨0, h0⟩).symm
  have epub : B.2.1 = fun l => ((o ⟨0, h0⟩).void l, Bare.lowD fun c => (o ⟨0, h0⟩).d c l) :=
    hB.pub.trans (congrArg (fun (u : Circuit.Out p.κ (Fin p.κ → Fq)) l => (u.void l, Bare.lowD fun c => u.d c l)) eo)
  rw [hB.rid_eq, epub, hproc]
  generalize hq : (⟨[0], S, fun i => w.nonce (hn i), level, senders⟩ : Request p) = rq
  have qS : rq.signers = S := by rw [← hq]
  have qH : rq.senders = senders := by rw [← hq]
  have qG : rq.groups = [0] := by rw [← hq]
  have hR : rq.Rules := by rw [← hq]; exact ⟨by simp, by simp, hS, hl, h1, h2⟩
  have qN (i) (hi : i ∉ p.Cs) : (rq.nonces i).val = rank p.Cs i.val := by
    rw [← hq, en]; simp only [if_neg hi]; exact Own.nonce_val ((rank_lt_card hi).trans_le (le_of_add_le_right hM))
  generalize hlab : (⟨relayRid w r t, rq, [fun l => ((o ⟨0, h0⟩).void l, Bare.lowD fun c => (o ⟨0, h0⟩).d c l)]⟩ : Label p) = lab
  have lr : lab.req = rq := by rw [← hlab]
  have li : lab.rid = relayRid w r t := by rw [← hlab]
  have lrun : lab.rid.run = r := by rw [li]; rfl
  have hh := handoff_must (O := O) (H := H) (xs := K.xs) (s := s₂) (key := oK) (relayRid_inj (le_of_add_le_left hM) r t) h0 hR qG
    (by rw [e₂, e₁, hs₀.rest]; rfl) (fun j => ⟨fun hj => by rw [e₂]; exact (hpass j).1 hj, (hpass j).2⟩)
    (fun j => by rw [e₂, e₁]; exact hhelp j) hlab.symm
  refine Smooth.bind ⟨hh, never_each (χ := fun b a => b ∈ lab.req.senders → ∃ x, a = [x]) (fun b => Shows.ite (fun hb =>
    Shows.ite (fun _ => shows_pure _ _) fun _ => shows_move _ fun y hy => by obtain ⟨x, rfl⟩ := hy hb; exact hφ.handoff ..)
    fun _ => shows_pure _ _) (hh.mono fun sent _ h b hb => ⟨_, (congrFun h.1 b).trans (if_pos (lr ▸ hb))⟩)⟩
    fun sent s₃ ⟨es, e₃, hsaid⟩ => ?_
  have hkey (i) (hi : i ∉ p.Cs) : holderKey E sl ω s₃ i lab.rid.run = some (f (helperPt i), k.2.2, image A k.key) := by
    rw [lrun, e₃, e₂, e₁]; exact (if_neg hi).mp (hhold i)
  subst lr
  clear hq hh
  subst qS qH
  have htk := takes_must (O := O) (H := H) (w := w) (s := s₃) hR qN (by rw [e₃, e₂, e₁, hs₀.rest]; rfl)
    (fun i hi => by rw [e₃]; exact hnon i hi) hsaid (by rw [lrun, e₃, e₂, e₁, hs₀.rest]; simp) fun i hi => by rw [hkey i hi]; rfl
  refine Smooth.bind ⟨htk, never_each (χ := fun i a => i ∈ lab.req.signers ∧ i ∉ p.Cs → a = true) (fun i => Shows.ite
    (fun hi => shows_move _ fun y hy => by rw [hy hi]; exact hφ.take ..) fun _ => shows_pure _ _) (htk.mono fun _ _ h => h.2.2.1)⟩
    fun _ s₄ ⟨e₄, htook, _, hone⟩ => ?_
  have hne : (lab.req.signers \ p.Cs).Nonempty := by
    by_contra h
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 h))
    have := hp.2.2.2.2.2.1
    omega
  have hpub : Name.pub (lab, 0, l) = some (false, Bare.lowD d) := by
    have hv : (o ⟨0, h0⟩).void l = false := by have := hd.2.1; rwa [eo] at this
    have : lab.pub = [fun l => ((o ⟨0, h0⟩).void l, Bare.lowD fun c => (o ⟨0, h0⟩).d c l)] := by rw [← hlab]
    simp only [Name.pub, qG, this, d, eo]
    simp [hv, Circuit.Out.map]
  have hsum := low_weight (lt_of_le_of_lt hp.2.2.2.1 (by norm_num [q])) (S := lab.req.signers) hf (by have := hp.2.1; omega)
  rw [hf0] at hsum
  have tot := handoff_total (O := O) (w := w) hp hR l (ho.2 ⟨0, h0⟩) hlev
  rw [← eo, hd.2.2] at tot
  have tot' : Deal.handoffHeld lab.req.senders (fun b => (sent b).headD 0) l + ∑ j ∈ lab.req.signers, w.share O lab l j =
      Parts.shareOfVals L lab.req.signers δ.hid.1 (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) (digits d w1) (modq δ.hid.2.1.1)
        (w.key ω lab.rid.run) := by rw [es, lrun]; exact tot
  have hr := rounds_must (H := H) (E := E) (sl := sl) (rho := k.2.2) (k := k.key) (kf := fun j => f (helperPt j))
    (ks := ownKey E sl w r K) (s := s₄) (φ := φ) hO hne hpub (fun j hj => (if_pos hj).mp (hhold j))
    (by simpa [Prod.fst_sum] using congrArg Prod.fst hsum)
    (fun i a => by rw [lrun]; simpa [Prod.snd_sum, Finset.sum_apply] using congrArg (·.2 i a) hsum) (hid_range δ).1 tot'
    (htook 0 l) (fun j hj => by rw [e₄]; exact hkey j hj)
    (fun j => by rw [e₄, e₃, e₂, e₁, hs₀.rest]; exact ⟨rfl, rfl, rfl⟩) msg
    (fun a j m h => by rw [e₄, e₃, e₂, e₁, hs₀.rest] at h; cases h) hφ
  refine hr.mono fun σ s₅ ⟨e₅, hmsg, hrec, hσ⟩ => ?_
  refine ⟨by rw [e₅, e₄, e₃, e₂, e₁, hs₀.rest], by rw [e₅, e₄, e₃, e₂, e₁]; exact hs₀.key,
    ⟨lab, li, rfl, rfl, hpub, fun j hj => hrec j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2⟩, hmsg,
    lanes_le (lab := lab) (by rw [e₅]; exact hone) qG r, fun σ' h => ?_⟩
  rw [hcl] at h
  split_ifs at h with ok
  exact (hσ ok).trans (Option.some.inj h)

include hp hM hK ht hS hl h1 h2
theorem signer_smooth (h0 : 0 < t.val) {ω : Table p L} {k : KeyDraw} {δ : Circuit.Draw} (hd : Drawn E w ω r t h0 l k δ) {O : Fix p L}
    (hO : O.Ok) (hc : ∀ z, Off (O (.coin z))) {φ : ReplyMark p L} (hφ : Spares O φ (Tested H E w ω r t h0 l msg k δ)) :
    Smooth O H E sl ω φ (relaySigner H E sl w r t S level senders l msg) State.empty fun y s =>
      y.1 = r ∧ y.2.1 = msg ∧ Relayed H E w ω r t h0 S senders l msg k δ y.2.2 s :=
  Smooth.bind ⟨hK ω k O hd.1 hO hc, hφ.key r _⟩ fun _ _ hs₀ =>
    (attempt_smooth hp hM ht hS hl h1 h2 l msg h0 hd hO hc hφ hs₀).bind fun _ _ h => smooth_pure ⟨rfl, rfl, h⟩

omit hM hK ht hl h1 h2 in
theorem honest_signer : (S \ p.Cs).Nonempty := by
  by_contra h
  have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 h))
  have := hp.2.2.2.2.2.1
  omega
omit hp hM hK ht hS hl h1 h2 in
theorem Passing.accepted {h0 : 0 < t.val} {ω k δ σ} (h : Passing H E w ω r t h0 l msg k δ σ) :
    Accepted H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg σ :=
  passOut_valid (a := (k.2.2, E k.2.2)) (m := msg) (draw_short k) (forward (draw_short k) (hid_range δ) (Prod.ext rfl h.2)).1

/-- **The relay signs.** -/
theorem relay_signs_of (h0 : 0 < t.val) : SignsRelayed H E sl w r t h0 S level senders l msg := by
  intro ω k δ σ hσ
  refine ⟨hσ.accepted l msg, fun O hO hc => (signer_smooth hp hM hK ht hS hl h1 h2 l msg h0 hσ.1 hO hc
    (spares_refused (by rw [Tested, hσ.2]; rfl))).imp_left fun h => h.mono ?_⟩
  rintro ⟨_, _, σ'⟩ s ⟨rfl, rfl, a1, a2, ⟨lab, b1, b2, b3, b4, b5⟩, -, -, a3⟩
  have ok := hσ.2
  unfold clearSig tryOut at ok
  dsimp only at ok
  split_ifs at ok with ok'
  refine ⟨by rw [← a3 σ hσ.2], a1, a2, ⟨(lab, 0, l), by rw [b1]; rfl, b2 ▸ honest_signer hp hS, fun j hj => (b5 j (b2 ▸ hj)).1⟩,
    lab, b1, b2, b3, fun j hj => ⟨_, _, _, _, _, b4, (b5 j hj).1, (b5 j hj).2.1, (b5 j hj).2.2, ?_⟩⟩
  rw [← (Bare.readsLow _).2.2.2.2.2.1, Layer.highOfPacked_packE, ← (Bare.readsLow _).2.2.2.2.2.2]
  exact ok'

/-- **The relay's signers refuse an attempt that fails.** -/
theorem relay_refuses_of (h0 : 0 < t.val) : RefusesRelayed H E sl w r t h0 S level senders l msg := by
  intro ω k δ hd hσ O hO hc
  refine (signer_smooth hp hM hK ht hS hl h1 h2 l msg h0 hd hO hc (spares_answered3 (by rw [Tested, hσ]; simp))).imp_left
    fun h => h.mono ?_
  rintro y s ⟨-, -, -, -, ⟨lab, b1, b2, -, -, b5⟩, -⟩
  exact ⟨lab, b1, b2, fun j hj => by rw [(b5 j hj).2.2]; rfl⟩
end Main

/-- **Tables that pass.** Beside any table, with its keys, blinds and covers and the points of the helpers `C'`, there is one on which
key generation gives any draw and the attempt passes. -/
theorem exists_passing (hp : p.Ok) (r : Run p) {t : TaskNo p} (ht : t.val = 1) (h0 : 0 < t.val) (ω₁ : Table p L) (k : KeyDraw)
    (l : Fin p.κ) (msg : Bytes) : ∃ ω δ σ, Keeps w ω₁ ω (relayRid w r t) ∧ Passing H E w ω r t h0 l msg k δ σ := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_table w hp ω₁ (relayRid w r t) ht E k zeroDraw
  obtain ⟨x, σ, hz⟩ := GyreHelped.Witness.attempt_zero_accepted H (E k.2.2) (draw_short k)
    (fun c => (clearOut w ω r t h0 (E k.2.2)).d c l) (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg)
  refine ⟨ω, zeroDraw, σ, h1, ⟨h2, h3 l⟩, ?_⟩
  unfold clearSig
  rw [zeroDraw_hid]
  exact congrArg Prod.snd hz

/-! ## The chance -/

/-- An event that holds at the end of every path from a good table, off a bad state of the private oracles, has at least the chance of
a good table less the chance of the bad state. -/
theorem chance_of_paths (𝒜 : Adversary p L) (φ : Run p × Bytes × Sig → State p L → Table p L → Prop) (G : Table p L → Prop)
    (Bad : Tab p L → Prop) {ε : ℝ≥0∞} (fin : ε ≠ ⊤)
    (hb : ∀ ω, mean (lawWith (host H E sl ω) 𝒜 (State.empty, fun _ => none)) (fun y => ind (Bad y.2.2)) ≤ ε)
    (h : ∀ ω, G ω → ∀ y ∈ (lawWith (host H E sl ω) 𝒜 (State.empty, fun _ => none)).support, ¬ Bad y.2.2 → φ y.1 y.2.1 ω) :
    Env.closed.Pr (G <$> sample (unif (Table p L))) - ε.toReal ≤
      Env.closed.Pr ((fun z => φ z.1 z.2.1 z.2.2) <$> play (Q := Empty) (R := fun _ => Unit) H E sl 𝒜) := by
  have hf := pr_fail (H := H) (E := E) (sl := sl) φ 𝒜
  have bound : (mean (unif (Table p L)) fun ω => mean (lawWith (host H E sl ω) 𝒜 (State.empty, fun _ => none))
      fun y => ind (¬ φ y.1 y.2.1 ω)) ≤ ε + mean (unif (Table p L)) fun ω => ind (¬ G ω) := by
    refine (mean_le_add_bad _ (g' := fun _ => ε) (fun ω => mean_ind_le_one _ _) fun ω _ hω => ?_).trans
      (add_le_add (mean_const _ _).le le_rfl)
    exact (mean_ind_mono _ fun y hy hφ => by_contra fun hn => hφ (h ω (not_not.1 hω) y hy hn)).trans (hb ω)
  have hP : (mean (unif (Table p L)) fun ω => ind (¬ G ω)).toReal = 1 - Env.closed.Pr (G <$> sample (unif (Table p L))) := by
    rw [← Env.pr_not, Env.Pr, Env.law_map, Env.law_map, Env.law_sample, ← mean_ind_true, mean_map, mean_map]
  have hle := toReal_le_add fin (mean_ind_ne_top _ _) bound
  rw [hP, ← hf] at hle
  linarith

theorem node_fin : (31 * (1 + p.M) : ℕ) * (33 / (q : ℝ≥0∞) ^ 16) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top (by simp) (pow_ne_zero _ (by norm_num [q])))
theorem node_real : ((31 * (1 + p.M) : ℕ) * (33 / (q : ℝ≥0∞) ^ 16)).toReal = nodeTerm p := by
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, nodeTerm]
  push_cast; ring
/-- The term for nodes is below `2^-347`. -/
theorem nodeTerm_le (hp : p.Ok) : nodeTerm p ≤ 1 / 2 ^ 347 := by
  have hM : (p.M : ℝ) ≤ 1024 := by exact_mod_cast hp.1.2.2.2
  refine le_trans (show _ ≤ (33 * (31 * 1025) : ℕ) / (q : ℝ) ^ 16 by unfold nodeTerm; push_cast; gcongr; linarith) ?_
  rw [div_le_div_iff₀ (by norm_num [q]) (by positivity), one_mul]
  have : (33 * (31 * 1025) : ℕ) * 2 ^ 347 ≤ q ^ 16 := by decide +kernel
  exact_mod_cast this

section Chance
variable {r : Run p} {t : TaskNo p} {h0 : 0 < t.val} {S : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} {l : Fin p.κ}
  {msg : Bytes} (h : SignsRelayed H E sl w r t h0 S level senders l msg)
include h
theorem SignsRelayed.ends {ω k δ σ} (hσ : Passing H E w ω r t h0 l msg k δ σ) {O : Fix p L} (hO : O.Ok) (hc : ∀ z, Off (O (.coin z))) :
    Must O H E sl ω (relaySigner H E sl w r t S level senders l msg) State.empty fun y s => SignedEnd H E r S l msg y s ω := by
  refine ((h ω k δ σ hσ).2 O hO hc).1.mono ?_
  rintro _ s ⟨rfl, a1, a2, a3, lab, b1, b2, -, b4⟩
  rw [SignedEnd, a2]
  exact ⟨rfl, rfl, (h ω k δ σ hσ).1, by simp [a1], a3, lab, by rw [b1]; rfl, b2, b4⟩

/-- **The chance of signing** is positive, and at least the chance that the attempt passes in the clear, less the chance that a coin
falls on a node. -/
theorem SignsRelayed.chance (hp : p.Ok) (ht : t.val = 1) :
    0 < signChance H E sl w r t S level senders l msg ∧ SignsAsOften H E sl w r t h0 S level senders l msg := by
  constructor
  · obtain ⟨ω, δ, σ, -, hσ⟩ := exists_passing (H := H) (E := E) (w := w) hp r ht h0 0 (0, 0, fun _ => 0) l msg
    obtain ⟨y, s, h1, h2⟩ := (h.ends hσ zeroFix_ok fun _ => offNode_ne).does
    exact pr_pos_of _ (h2.play zeroFix_ok) _ h1
  have e : signChance H E sl w r t S level senders l msg = Env.closed.Pr ((fun z => SignedEnd H E r S l msg z.1 z.2.1 z.2.2) <$>
      play (Q := Empty) (R := fun _ => Unit) H E sl (relaySigner H E sl w r t S level senders l msg)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [SignsAsOften, e, ← node_real]
  refine chance_of_paths _ _ _ NodeHit node_fin (fun ω => node_chance ω
    (total_tosses r t S ▸ relaySigner_calls tally_tosses r t S level senders l msg) State.empty) fun ω ⟨k, δ, σ, hσ⟩ y hy hn => ?_
  obtain ⟨O, hO, hA, hoff⟩ := exists_fix ω hy hn
  exact (h.ends hσ hO hoff).support hy hA
end Chance
end GyreHelped.Engine.Witness
