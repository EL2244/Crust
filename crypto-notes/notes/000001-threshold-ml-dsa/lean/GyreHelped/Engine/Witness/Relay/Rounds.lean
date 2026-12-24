import GyreHelped.Engine.Witness.Relay.Handoff
import GyreHelped.Proof.Layer.Locks
/-! # The relay of the three rounds

From shares that add up to an attempt's values and tags, and key shares that add up to `s₁` and each `σᵢ`, the sums of rounds 1 and 2
give the attempt's view. If it passes the test, each signer answers round 3, the sum of the locks gives every seed that was drawn,
and the coordinator removes `G` and forms the attempt's signature; if it fails, no signer answers round 3 (`rounds_must`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common
open Finset hiding image
open Gyre.Online (cOf ctOf muOf)
open GyreHelped.Layer (Share KeyShare packE packMask highOfPacked lockOf)
open Parts (shareOfVals)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L}

theorem round_must {Γ β : Type} {S : Finset (Fin p.N)} {own ask : Fin p.N → Prg p L (Option Γ)} (get : State p L → Fin p.N → Option β)
    (Fr : State p L → Prop) (val : β) (R : Fin p.N → Option Γ → Prop)
    (hown : ∀ j ∈ S, j ∈ p.Cs → ∀ s, Must O H E sl ω (own j) s fun a s' => R j a ∧ s' = s)
    (hask : ∀ j ∈ S, j ∉ p.Cs → ∀ s, Fr s → get s j = none →
      Must O H E sl ω (ask j) s fun a s' => R j a ∧ Fr s' ∧ get s' = update (get s) j (some val))
    {s : State p L} (hs : Fr s) (h0 : ∀ j, get s j = none) :
    Must O H E sl ω (relayRound S own ask) s fun rs s' => (∀ j ∈ S, R j (rs j)) ∧ Fr s' ∧ ∀ j ∈ S, j ∉ p.Cs → get s' j = some val := by
  refine (must_each (fun m s₁ => Fr s₁ ∧ ∀ j : Fin p.N, m ≤ j.val → get s₁ j = none)
    (fun j a s₁ => j ∈ S → R j a ∧ (j ∉ p.Cs → get s₁ j = some val)) (fun i s₁ ⟨a1, a2⟩ => ?_) ⟨hs, fun j _ => h0 j⟩).mono
    fun rs s' ⟨⟨e, _⟩, h⟩ => ⟨fun j hj => (h j hj).1, e, fun j hj => (h j hj).2⟩
  by_cases hi : i ∈ S
  swap
  · rw [if_neg hi]; exact ⟨⟨a1, fun j h => a2 j (by omega)⟩, fun h => (hi h).elim, fun _ _ _ h => h⟩
  by_cases hc : i ∈ p.Cs
  · rw [if_pos hi, if_pos hc]
    refine (hown i hi hc s₁).mono ?_
    rintro a _ ⟨h, rfl⟩
    exact ⟨⟨a1, fun j h => a2 j (by omega)⟩, fun _ => ⟨h, fun h' => (h' hc).elim⟩, fun _ _ _ h => h⟩
  · rw [if_pos hi, if_neg hc]
    refine (hask i hi hc s₁ a1 (a2 i le_rfl)).mono fun a s' ⟨h1, h2, h3⟩ => ⟨⟨h2, fun j hj => ?_⟩, fun _ => ⟨h1, fun _ => ?_⟩,
      fun j hj b h h' => ⟨(h h').1, fun hc' => ?_⟩⟩
    · rw [h3, update_of_ne (by rintro rfl; omega)]; exact a2 j (by omega)
    · rw [h3, update_self]
    · rw [h3, update_of_ne hj.ne]; exact (h h').2 hc'

variable {φ : ReplyMark p L}
variable (O φ) in
/-- The mark `φ` falls on no reply that an honest relay gets, when the attempt passes (`pass`) or fails. -/
structure Spares (pass : Prop) : Prop where
  other : ∀ mv y, kindOf mv = none → φ mv y = false
  start : ∀ j r t n, φ (.start j r t) (some n) = false
  handoff : ∀ n rq nm x, φ (.handoff n rq nm) [x] = false
  take : ∀ i lab nm, φ (.accept i lab nm) true = false
  round1 : ∀ a j m y, φ (.round1 a j m) (some y) = false
  round2 : ∀ a j e y, φ (.round2 a j e) (some y) = false
  answer : pass → ∀ a j u v y, φ (.round3 a j u v) (some y) = false
  silent : ¬ pass → ∀ a j u v, φ (.round3 a j u v) none = false
  g : ∀ z, φ (.oracle z) (O (.g z)) = false
theorem spares_refused {pass : Prop} (h : pass) : Spares O refused pass :=
  ⟨fun mv _ h => (by cases mv <;> first | rfl | cases h), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun h' => (h' h).elim, fun _ => rfl⟩
theorem spares_answered3 {pass : Prop} (h : ¬ pass) : Spares O answered3 pass :=
  ⟨fun mv _ h => (by cases mv <;> first | rfl | cases h), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun h' => (h h').elim, fun _ _ _ _ _ => rfl, fun _ => rfl⟩
theorem spares_unheard {pass : Prop} (h : pass) (hg : ∀ z, O (.g z) ≠ 0) : Spares O unheard pass :=
  ⟨fun mv _ h => (by cases mv <;> first | rfl | cases h), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun h' => (h' h).elim, fun z => decide_eq_false (hg z)⟩

theorem never_pure {β : Type} (a : β) (s : State p L) : Never O H E sl ω φ (pure a) s := trivial
theorem never_oracle {β : Type} (hg : ∀ z, φ (.oracle z) (O (.g z)) = false) (z : GIn p L) (f : (Fin 640 → Fq) → β) (s : State p L) :
    Never O H E sl ω φ (move (.oracle z) >>= fun m => pure (f m)) s := ⟨hg z, trivial⟩
theorem round_smooth {Γ β : Type} {S : Finset (Fin p.N)} {own ask : Fin p.N → Prg p L (Option Γ)}
    (get : State p L → Fin p.N → Option β) (Fr : State p L → Prop) (val : β) (R : Fin p.N → Option Γ → Prop)
    (hown : ∀ j ∈ S, j ∈ p.Cs → ∀ s, Must O H E sl ω (own j) s fun a s' => R j a ∧ s' = s)
    (hask : ∀ j ∈ S, j ∉ p.Cs → ∀ s, Fr s → get s j = none →
      Must O H E sl ω (ask j) s fun a s' => R j a ∧ Fr s' ∧ get s' = update (get s) j (some val))
    {s : State p L} (hs : Fr s) (h0 : ∀ j, get s j = none) (nown : ∀ j s, Never O H E sl ω φ (own j) s)
    (nask : ∀ j, Shows O H E sl ω φ (ask j) (R j)) :
    Smooth O H E sl ω φ (relayRound S own ask) s fun rs s' =>
      (∀ j ∈ S, R j (rs j)) ∧ Fr s' ∧ ∀ j ∈ S, j ∉ p.Cs → get s' j = some val := by
  have hm := round_must get Fr val R hown hask hs h0
  refine ⟨hm, never_each (χ := fun j a => j ∈ S → R j a) (fun j => Shows.ite (fun hj => Shows.ite (fun _ s _ => nown j s)
    fun _ s h => nask j s (h.mono fun _ _ h => h hj)) fun _ => shows_pure _ _) (hm.mono fun _ _ h => h.1)⟩

theorem masks_must (d : Bare.D3 (Name p)) (g : Fin p.N → L.F) (s : State p L) :
    Must O H E sl ω (askMasks d g) s fun G s' => G = (fun j => if j ∈ d.1.1.req.signers then O (.g (d, j, g j)) else 0) ∧ s' = s :=
  must_each_eq (fun _ s' => s' = s) (fun i s' h => by
    by_cases hi : i ∈ d.1.1.req.signers
    · simp only [if_pos hi]; exact ⟨rfl, h⟩
    · simp only [if_neg hi]; exact ⟨rfl, h⟩) rfl

theorem masks_smooth (hg : ∀ z, φ (.oracle z) (O (.g z)) = false) (d : Bare.D3 (Name p)) (g : Fin p.N → L.F) (s : State p L) :
    Smooth O H E sl ω φ (askMasks d g) s fun G s' =>
      G = (fun j => if j ∈ d.1.1.req.signers then O (.g (d, j, g j)) else 0) ∧ s' = s :=
  ⟨masks_must d g s, never_each (χ := fun _ _ => True) (fun j => Shows.ite (q := move (.oracle (d, j, g j)))
    (fun _ _ _ => ⟨hg _, trivial⟩) fun _ => shows_pure _ _) ((must_true _ _).mono fun _ _ _ _ => trivial)⟩

theorem narrow_pack {m : Vec 5 ℤ} (hm : ∀ i, -292 ≤ m i ∧ m i ≤ 283) : Narrow (packMask (modq m)) := fun g => by
  have ha := hm ⟨2 * g.val, by have := g.2; omega⟩
  have hb := hm ⟨2 * g.val + 1, by have := g.2; omega⟩
  have hv : (packMask (modq m) g).valMinAbs = m ⟨2 * g.val, by have := g.2; omega⟩ + 1024 * m ⟨2 * g.val + 1, by have := g.2; omega⟩ := by
    rw [ZMod.valMinAbs_spec]
    have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
    refine ⟨by simp only [packMask, modq]; push_cast; ring, ?_, ?_⟩ <;> rw [hq] <;> omega
  rw [hv]; omega

theorem pads_sum {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] {S : Finset (Fin p.N)} (hS : (S \ p.Cs).Nonempty)
    {v : Fin p.N → Γ} (hv : v ∈ (Layer.fill (S \ p.Cs) 0).support) : (∀ j ∈ p.Cs, v j = 0) ∧ ∑ j ∈ S, v j = 0 := by
  obtain ⟨h1, h2⟩ := (Layer.mem_support_fill hS).1 hv
  refine ⟨fun j hj => h1 j (by simp [hj]), ?_⟩
  rw [← h2]
  exact (Finset.sum_subset Finset.sdiff_subset fun j _ hj => h1 j hj).symm

/-- **The rounds.** Each honest signer records the message and the attempt's true view, and answers rounds 1 and 2. If the view passes
the test, each answers round 3 and the coordinator ends in the attempt's signature, whatever seeds are drawn; else none answers. -/
theorem rounds_must (hO : O.Ok) {lab : Label p} (hS : (lab.req.signers \ p.Cs).Nonempty) {l : Fin p.κ} {rho : Rho} {k : Pair}
    {d : Vec 6 Fq} (hpub : Name.pub (lab, 0, l) = some (false, Bare.lowD d)) {kf ks : Fin p.N → KeyShare L p.N}
    (hks : ∀ j ∈ p.Cs, ks j = kf j) (hw : ∑ j ∈ lab.req.signers, Layer.weight lab.req.signers j • (kf j).1 = modq k.1)
    (hσ : ∀ i a, ∑ j ∈ lab.req.signers, Layer.weight lab.req.signers j • (kf j).2 i a =
      Layer.sigma L (E rho) k (w.key ω lab.rid.run i) a)
    {own : Share L p.N} {xi : Vec 5 Fq} {X : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {m : Vec 5 ℤ} (hm : ∀ i, -292 ≤ m i ∧ m i ≤ 283)
    (tot : own + ∑ j ∈ lab.req.signers, w.share O lab l j =
      shareOfVals L lab.req.signers xi X (digits d w1) (modq m) (w.key ω lab.rid.run)) {s : State p L}
    (ht : ∀ j ∈ lab.req.signers, j ∉ p.Cs → s.took (lab, 0, l) j = some fun g b => w.O (.stream lab g b j))
    (hk : ∀ j, j ∉ p.Cs → holderKey E sl ω s j lab.rid.run = some (kf j, rho, image (E rho) k))
    (h0 : ∀ j, s.msg1 (lab, 0, l) j = none ∧ s.e2 (lab, 0, l) j = none ∧ s.v3 (lab, 0, l) j = none) (msg : Bytes)
    (h1 : ∀ a j m, s.msg1 a j = some m → m = msg) :
    let mu := muOf H (.of (rho, E rho) (image (E rho) k)) msg
    let c := cOf H mu w1
    let v : Gyre.Online.View := (w1, xi + 8 • scale c (modq k.1), X - 16 • scale c (modq k.2))
    Spares O φ (Passes d (image (E rho) k) c v) →
    Smooth O H E sl ω φ (relayRounds H E w (rho, image (E rho) k) (lab, 0, l) own ks msg) s fun σ s' =>
      s' = { s with msg1 := s'.msg1, e2 := s'.e2, v3 := s'.v3 } ∧ (∀ a j m, s'.msg1 a j = some m → m = msg) ∧
      (∀ j ∈ lab.req.signers, j ∉ p.Cs → s'.msg1 (lab, 0, l) j = some msg ∧ s'.e2 (lab, 0, l) j = some (packE (digits d w1)) ∧
        s'.v3 (lab, 0, l) j = some v.2) ∧
      (Passes d (image (E rho) k) c v → σ = Gyre.Online.signature (E rho) (image (E rho) k) (ctOf H mu w1) c v m) := by
  intro mu c v hφ
  set A := E rho
  set S := lab.req.signers
  set sh := w.share O lab l
  set K := w.key ω lab.rid.run
  have t1 : own.1 + ∑ j ∈ S, (sh j).1 = xi := by simpa [Prod.fst_sum, shareOfVals] using congrArg (·.1) tot
  have t2 : own.2.1 + ∑ j ∈ S, (sh j).2.1 = X := by simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.1) tot
  have t3 : own.2.2.1 + ∑ j ∈ S, (sh j).2.2.1 = packE (digits d w1) := by
    simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.2.1) tot
  have t4 : own.2.2.2.1 + ∑ j ∈ S, (sh j).2.2.2.1 = packMask (modq m) := by
    simpa [Prod.fst_sum, Prod.snd_sum, shareOfVals] using congrArg (·.2.2.2.1) tot
  have t5 (i) (hi : i ∈ S) : ∑ j ∈ S \ ∅, (sh j).2.2.2.2 i = Layer.dot L (K i) (L.pack (packE (digits d w1), xi, X)) - own.2.2.2.2 i := by
    rw [Finset.sdiff_empty, eq_sub_iff_add_eq']
    simpa [Prod.snd_sum, shareOfVals, hi] using congrArg (·.2.2.2.2 i) tot
  have p1 (z) := pads_sum hS (hO (.pad1 ((lab, 0, l), z)))
  have p2 (z) := pads_sum hS (hO (.pad2 ((lab, 0, l), z)))
  have p3 (z) := pads_sum hS (hO (.pad3 ((lab, 0, l), z)))
  have hhigh : highOfPacked (Bare.lowD d) (packE (digits d w1)) = w1 := by
    rw [← (Bare.readsLow d).2.2.2.2.2.1, Layer.highOfPacked_packE]
  have hown (j) (hj : j ∈ p.Cs) : ownShare w (lab, 0, l) j = sh j := ownShare_eq lab l hj
  have hd : ((Name.pub (lab, 0, l)).map (·.2)).getD 0 = Bare.lowD d := by rw [hpub]; rfl
  unfold relayRounds
  dsimp only
  rw [hd]
  -- round 1
  refine (round_smooth (fun s => s.msg1 (lab, 0, l))
    (fun s₁ => s₁ = { s with msg1 := s₁.msg1 } ∧ ∀ a j m, s₁.msg1 a j = some m → m = msg) msg
    (fun j a => a = some ((sh j).2.2.1 + O (.pad1 ((lab, 0, l), msg)) j))
    (fun j _ hj s₁ => ?_) (fun j hj hc s₁ ⟨a1, a0⟩ a2 => ?_) ⟨rfl, h1⟩ (fun j => (h0 j).1) (fun _ _ => ?_)
    fun j => shows_move _ fun y hy => by rw [hy]; exact hφ.round1 ..).bind fun r1 s₁ ⟨q1, ⟨e₁, n₁⟩, m₁⟩ => ?_
  · exact must_pure.2 ⟨by rw [hown j hj, (p1 msg).1 j hj, add_zero], rfl⟩
  · have ht' : s₁.took (lab, 0, l) j = some fun g b => w.O (.stream lab g b j) := by rw [a1]; exact ht j hj hc
    rw [must_move]
    simp only [answer, answerWith, ht', hpub]
    rw [if_pos ⟨hc, a2⟩]
    refine (shareOf_goes lab l hc).bind_eq ⟨rfl, ⟨by rw [a1], fun a i m hm => ?_⟩, update_self ..⟩
    by_cases ea : a = (lab, 0, l)
    · subst ea
      by_cases ei : i = j
      · subst ei; simpa using hm.symm
      · exact a0 _ i m (by simpa [ei] using hm)
    · exact a0 a i m (by simpa [ea] using hm)
  · exact never_pure _ _
  have r1e : own.2.2.1 + ∑ j ∈ S, (r1 j).getD 0 = packE (digits d w1) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [q1 j hj, Option.getD_some], Finset.sum_add_distrib, (p1 msg).2, add_zero, t3]
  rw [r1e, hhigh]
  -- round 2
  refine (round_smooth (fun s => s.e2 (lab, 0, l)) (fun s₂ => s₂ = { s₁ with e2 := s₂.e2 }) (packE (digits d w1))
    (fun j a => a = some (((sh j).1 + 8 • scale c (Layer.weight S j • (kf j).1), (sh j).2.1 + 16 • A.app (scale c
      (Layer.weight S j • (kf j).1))) + O (.pad2 ((lab, 0, l), msg, packE (digits d w1))) j))
    (fun j _ hj s₂ => ?_) (fun j hj hc s₂ a1 a2 => ?_) rfl (fun j => by rw [e₁]; exact (h0 j).2.1) (fun _ _ => ?_)
    fun j => shows_move _ fun y hy => by rw [hy]; exact hφ.round2 ..).bind fun r2 s₂ ⟨q2, e₂, m₂⟩ => ?_
  · exact must_pure.2 ⟨by rw [hown j hj, hks j hj, (p2 _).1 j hj, add_zero], rfl⟩
  · have ht' : s₂.took (lab, 0, l) j = some fun g b => w.O (.stream lab g b j) := by rw [a1, e₁]; exact ht j hj hc
    have hm' : s₂.msg1 (lab, 0, l) j = some msg := by rw [a1]; exact m₁ j hj hc
    have hk' : holderKey E sl ω s₂ j lab.rid.run = some (kf j, rho, image A k) := by rw [a1, e₁]; exact hk j hc
    rw [must_move]
    simp only [answer, answerWith, ht', hpub, hm', hk']
    rw [if_pos a2, hhigh]
    refine Goes.bind_eq (a := mu) ?_ ((shareOf_goes lab l hc).bind_eq ⟨rfl, by rw [a1], update_self ..⟩)
    exact (rfl : mu = mu)
  · exact never_pure _ _
  have r2e : (own.1, own.2.1) + ∑ j ∈ S, (r2 j).getD 0 = (xi + 8 • scale c (modq k.1), X + 16 • A.app (scale c (modq k.1))) := by
    rw [Finset.sum_congr rfl fun j hj => show _ = ((sh j).1, (sh j).2.1) +
        (8 • scale c (Layer.weight S j • (kf j).1), 16 • A.app (scale c (Layer.weight S j • (kf j).1))) +
        O (.pad2 ((lab, 0, l), msg, packE (digits d w1))) j by rw [q2 j hj]; rfl,
      Finset.sum_add_distrib, (p2 _).2, add_zero, Finset.sum_add_distrib, Layer.sum_keyAt, hw, ← add_assoc, ← t1, ← t2]
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [r2e]
  dsimp only
  rw [← Layer.round2_eq, add_sub_cancel_right, ← (Bare.readsLow d).2.2.2.2.2.2]
  -- round 3
  let d3 : Bare.D3 (Name p) := ((lab, 0, l), msg, packE (digits d w1), v.2)
  let r3 (j : Fin p.N) (g : L.F) : Layer.Third L p.N := ((sh j).2.2.2.1 + O (.g (d3, j, g)),
    lockOf L S j (sh j) (kf j) (K j) g c (image A k) (L.pack d3.2.2)) + O (.pad3 d3) j
  refine (round_smooth (fun s => s.v3 (lab, 0, l)) (fun s₃ => s₃ = { s₂ with v3 := s₃.v3 }) v.2
    (fun j a => (Passes d (image A k) c v → ∃ g, a = some (r3 j g)) ∧ (¬ Passes d (image A k) c v → a = none))
    (fun j _ hj s₃ => ?_) (fun j hj hc s₃ a1 a2 => ?_) rfl (fun j => by rw [e₂, e₁]; exact (h0 j).2.2) (fun j s => ?_)
    fun j => shows_move _ fun y hy => ?_).bind fun a3 s₃ ⟨q3, e₃, m₃⟩ => ?_
  · split_ifs with ok
    · refine ⟨⟨fun _ => ⟨w.g j, ?_⟩, fun h => (h ok).elim⟩, rfl⟩
      simp only [r3, show O (.pad3 d3) j = 0 from (p3 d3.2).1 j hj, add_zero, hown j hj, hks j hj, K, Own.key, Own.tab, Role.Bad, hj, if_true]
      rfl
    · exact ⟨⟨fun h => (ok h).elim, fun _ => rfl⟩, rfl⟩
  · have ht' : s₃.took (lab, 0, l) j = some fun g b => w.O (.stream lab g b j) := by rw [a1, e₂, e₁]; exact ht j hj hc
    have hm' : s₃.msg1 (lab, 0, l) j = some msg := by rw [a1, e₂]; exact m₁ j hj hc
    have he' : s₃.e2 (lab, 0, l) j = some (packE (digits d w1)) := by rw [a1]; exact m₂ j hj hc
    have hk' : holderKey E sl ω s₃ j lab.rid.run = some (kf j, rho, image A k) := by rw [a1, e₂, e₁]; exact hk j hc
    have hK : ω.key lab.rid.run j = K j := by simp [K, Own.key, Own.tab, Role.Bad, hc]
    rw [must_move]
    simp only [answer, answerWith, ht', hpub, hm', he', hk', hK]
    rw [if_pos a2, hhigh, ← (Bare.readsLow d).2.2.2.2.2.2]
    refine Goes.bind_eq (a := mu) ?_ ?_
    · exact (rfl : mu = mu)
    change Goes O (if Passes d (image A k) c (w1, v.2.1, v.2.2) then _ else _) _
    split_ifs with ok
    · exact fun g _ => (shareOf_goes lab l hc).bind_eq ⟨⟨fun _ => ⟨g, rfl⟩, fun h => (h ok).elim⟩, by rw [a1], update_self ..⟩
    · exact ⟨⟨fun h => (ok h).elim, fun _ => rfl⟩, by rw [a1], update_self ..⟩
  · split_ifs
    · exact never_oracle hφ.g _ _ _
    · trivial
  · by_cases ok : Passes d (image A k) c v
    · obtain ⟨g, hg⟩ := hy.1 ok
      rw [hg]; exact hφ.answer ok ..
    · rw [hy.2 ok]; exact hφ.silent ok ..
  refine (masks_smooth hφ.g d3 _ s₃).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine smooth_pure ⟨by rw [e₃, e₂, e₁], by rw [e₃, e₂]; exact n₁,
    fun j hj hc => ⟨by rw [e₃, e₂]; exact m₁ j hj hc, by rw [e₃]; exact m₂ j hj hc, m₃ j hj hc⟩, fun ok => ?_⟩
  choose! g hg using fun j hj => (q3 j hj).1 ok
  have locks (i) (hi : i ∈ S) : (own.2.2.2.2 + ∑ j ∈ S, ((a3 j).getD 0).2) i = g i := by
    have h1 := congrFun (Layer.lock_sum_honest L (S := S) (C := ∅) A k (share := sh) (key := kf) K g c (L.pack d3.2.2)
      (fun i _ a => hσ i a) t5) i
    have h2 := congrFun (congrArg Prod.snd (p3 d3.2).2) i
    simp only [Finset.sdiff_empty, hi, if_true, Finset.notMem_empty, if_false, Finset.inter_empty, Finset.sum_empty, zero_add,
      Finset.sum_apply] at h1
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_zero, Pi.zero_apply] at h2
    rw [Finset.sum_congr rfl fun j hj => by rw [hg j hj, Option.getD_some]]
    simp only [r3, Prod.snd_add, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
    erw [h1, h2, sub_self]
    simp [Layer.dot]
  refine (congrArg (fun y => if Narrow y then GyreHelped.Witness.signatureOf A (image A k) (ctOf H mu w1) c v y
    else GyreHelped.Witness.LayerGame.blank) (?_ : _ = packMask (modq m))).trans
    ((if_pos (narrow_pack hm)).trans (GyreHelped.Witness.signatureOf_modq _ _ _ _ _ _ hm))
  rw [Finset.sum_congr rfl fun j hj => show _ = (sh j).2.2.2.1 + (O (.pad3 d3) j).1 by
    beta_reduce
    rw [if_pos (show j ∈ d3.1.1.req.signers from hj), show (own.2.2.2.2 + ∑ j ∈ lab.req.signers, ((a3 j).getD 0).2) j = g j from
      locks j hj, hg j hj]
    simp only [r3, Option.getD_some, Prod.fst_add]
    abel, Finset.sum_add_distrib, ← Prod.fst_sum (f := fun j => O (.pad3 d3) j), (p3 d3.2).2, ← t4]
  simp [S]
end GyreHelped.Engine.Witness
