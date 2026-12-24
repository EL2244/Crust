import Refine.Gyre.Witness.Signed
import Gyre.Party.Witness.WideSigns
/-! # An honest run of the code signs with wide masks, with no premise but the word size -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust Classical Polynomial
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness
open _root_.Gyre.Circuit (keyPrepare keyFinish KeyDraw size_key)

attribute [local irreducible] Band.Circuit.prepare Band.Circuit.finish Circuit.Circ.run Band.shown sampleInBall take w1Encode in
/-- Under every hash, matrix and key some tape for wide masks gives a signature on the commitment to zero high bits. -/
theorem wide_zero (H : Bytes → Out) (A : Mat) (k : KeyDraw) (mu : Bytes) : ∃ τ r σ, (Band.Circuit.prepare A τ).run.2 = some r ∧
    (Band.Circuit.finish H A (image A k.key) (modq k.key.1) r mu).run.2 = some σ ∧ σ.ct = take 48 (H (mu ++ w1Encode 0)) := by
  obtain ⟨τ, r, h1, -⟩ := Band.Circuit.Witness.ten_rounds A
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.prepares A
  obtain ⟨x, σ, h⟩ := Band.zero_accepted H A (size_key k) r.d mu
  let δ : Band.Circuit.Draw := (Online.wide 0, 0, 0)
  have e : Band.Circuit.outcome H A k.key r.d mu δ = Band.tryOut H A k.key r.d mu 0 (Online.wide 0) 0 := rfl
  refine ⟨(Φ (τ, δ)).1, δ.ready A r.d, σ, by rw [hΦ, h1]; rfl, by rw [Band.Circuit.finish_run, e, h], ?_⟩
  have w := (Online.low_chosen (A := A) (d := r.d) (W := 0) (m' := 0) (y := 0) (by simp)
    (fun k => by simp [Mat.app, ringMul, modq]) (by simp) (Online.bounds 0 (size_key k) (image A k.key))).1
  rw [show Online.maskSample A (0, 0) = 0 from Band.hidden_zero] at w
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 (Prod.ext_iff.1 h).2
  exact congrArg (Online.ctOf H mu) w
attribute [local irreducible] Band.Circuit.finish Band.Circuit.prepare Band.Engine.atLeast Circuit.finish Circuit.prepare
/-- **An honest run of the code signs with wide masks.** At 3 of 4, under a key that KeyGen gives, the translated coordinator and
members lock a batch, take the empty message and reach a signature that Verify_internal of FIPS 204 accepts under the task's key.
The seed, matrix and `t` that the code computes with are those of a short secret of that key, and the members hold shares of its `s₁`.
The hash tables and the KEM are chosen, and the nonce of the proof's run is zero. -/
theorem signsWide (w : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh held, task.committee.t.val = 3 ∧ task.committee.keys.val.length = 4 ∧ task.form = .Wide ∧
      ∃ g ∈ task.sharing, Generated (bytes g.key.encoded.val) ∧
      (∃ k : KeyDraw, KeyIs g.key k.2.2 (image (E k.2.2) k.key) ∧ Shared O k me task link fresh held) ∧
      ∃ (none' : Slice U8) (n n' : ℕ), none'.val = [] ∧
      ∃ s ∈ Run.start me task link fresh held [1, 2, 3, 4], ∃ y ∈ Run.drive me n s, y.1 = .Ready ∧ ∃ z ∈ Run.ask y.2 none' none', z.1 = true ∧
        ∃ e ∈ Run.drive me n' z.2, ∃ b k, e.1 = .Signature b k ∧
          Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (bytes g.key.encoded.val) [0, 0] (bytes b.val) = some true := by
  obtain ⟨vk, sk, h⟩ := signers
  obtain ⟨m, hm⟩ : ∃ m : Slice U8, m.val = [] := ⟨(alloc.vec.Vec.new U8).deref, by simp [Rust.deref_val]⟩
  have e0 : formatted (bytes m.val) (bytes m.val) = [0, 0] := by rw [hm]; rfl
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  obtain ⟨k, hE, hG, hb⟩ := real_key
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let g : Sharing := ⟨k.2.2, image (E k.2.2) k.key, zeros 64⟩
  have board' (τ : ℕ → Fq) : (⟨.sign, board τ vk sk, some g, 1, 1, true, none⟩ : Task).suite = Band.Engine.band := suite_true _ rfl
  obtain ⟨τ₀, r₀, σ, h1, h2, hct⟩ := wide_zero H (E k.2.2) k (muOf H E g [0, 0])
  let τ (t : ℕ) : Fq := Circuit.nth τ₀ (t - 2944)
  let x : Task := ⟨.sign, board τ vk sk, some g, 1, 1, true, none⟩
  obtain ⟨τ', r, et, g1, g2⟩ : ∃ τ' r, (∀ i, Circuit.nth τ' i = Circuit.nth τ₀ i) ∧ Party.Gives (x.suite.prepare (E g.rho) τ') (some r) ∧
      Party.Gives (x.suite.finish H (E g.rho) g.t k.material.s1 r (muOf H E g [0, 0])) (some σ) := by
    rw [board' τ]
    exact ⟨τ₀, r₀, fun _ => rfl, (show Party.Gives (Band.Circuit.prepare _ τ₀) (some r₀) from h1),
      gives_at (n := 3) (show Party.Gives (Band.Circuit.finish H _ _ (modq k.key.1) r₀ _) (some σ) from h2)⟩
  have hlen : x.suite.len = 155759 := by rw [board' τ]; rfl
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  have hC := committed' τ h rfl v
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  have z64 : (zeros 64).length = 64 := List.length_replicate
  choose me eme using held_who h
  choose lk elk using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose fr efr using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  obtain ⟨g', eg⟩ := held_sharing g hE z64
  obtain ⟨task, ht, es'⟩ := held_task x v ⟨List.length_replicate, z64, List.length_replicate⟩ nofun (by simp [x]) (some g') (.some eg)
  have sh : ∀ i, i ∈ upTo 4 → ∃ a, ShareIs a ⟨g, x.who.name (field τ), i, true, fun j => (P j).eval (i : Fq), link i⟩ := fun i hi =>
    held_share _ hE z64 ((sound' τ).long.1 ..) (by have := (mem_upTo.1 hi).2; dsimp only; omega) (List.length_ofFn ..)
  choose held eh using sh
  obtain ⟨dec, hs⟩ := Main.runSigns (field τ) w hA
  have hs := hs me task x lk fr (fun i => if hi : i ∈ upTo 4 then some (held i hi) else none) (upTo 4) g (Ψ (κ₀, k)).1 k.material P m m
  dsimp only at hs
  rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr, e0] at hs
  obtain ⟨c', xs, st, hl, s, es, q⟩ := hs ht (sound' τ) rfl rfl hC (fun i hi => by rw [dif_pos hi]; exact .some (eh i hi)) (by simp [hm])
    (by simp [hm]) hk (hf E k) fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  obtain ⟨b1, b2, b3⟩ := start_batch (sound' τ) st
  replace hl : c'.batch.listed = upTo 4 := hl
  have len : c'.batch.len = 52917 := by
    rw [b3, hl]
    show (2944 + 1 * x.suite.len) ⌈/⌉ ((if Kind.sign = .sign then 4 else 3) - 1) + 16 = 52917
    rw [hlen]; simp [Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨n, -, y, ey, y1, z, ez, z1, z2⟩ := (q fun i hi => works' τ h rfl (hl ▸ hi) (by simp) _ _).resolve_left fun e =>
    not_zero τ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)) ((zero_same τ _ _).1 e)
  obtain ⟨w1, hw⟩ := signed_some H E g2
  have one := ready_one (τ := Party.clear (field τ) x link fresh c'.batch) (fun i => by
    have hi : i.val < x.suite.len := i.2
    refine (clear_eq τ x (t := 2944 + i) hl b2 b1 (by omega) (by omega)).trans ?_
    simp only [τ, Nat.add_sub_cancel_left, ← et]
    simp only [Circuit.nth, dif_pos hi]) g1
  rw [show x.attempts = 1 from rfl, one] at z1 z2
  obtain ⟨n', -, e, ee, z2⟩ := z2 (List.cons_ne_nil _ _)
  rw [show List.findSome? (signed H E x.suite g k.material.s1 [0, 0]) [r] = some (σ, w1) from first_one hw] at z2
  obtain ⟨-, ⟨t, -, ev⟩, ok⟩ := z2
  have ball : (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome := by
    rw [hct, muOf]; exact hb
  obtain ⟨b, eb, vb⟩ := ok ball
  have shared : Shared (field τ) k me task lk fr fun i => if hi : i ∈ upTo 4 then some (held i hi) else none := by
    unfold Shared
    rw [show Run.ids me = who vk sk from funext eme, show Run.seeds lk = link from funext elk, show Run.seeds fr = fresh from funext efr]
    exact ⟨x, g, P, ht, rfl, rfl, rfl, rfl, sound' τ, hC, fun j => ⟨natDegree_X_add_C _, by simp [P, KeyDraw.material]⟩,
      fun i hi => ⟨held i hi, dif_pos (show i ∈ upTo 4 from hi), eh i hi⟩⟩
  refine ⟨X₀, _, hA, me, task, lk, fr, _, (congrArg (·.T) ht.who).symm,
    by simpa [committee, strings, x, board, upTo] using (congrArg (·.keys.length) ht.who).symm, ht.wide.1 rfl, g', es', eg.1.encoded ▸ hG,
    ⟨k, eg.1, shared⟩, m, n, n', hm, s, es, y, ey, by revert y1; cases y.1 <;> simp [EventIs], z, ez, z1.2 (List.cons_ne_nil _ _), e, ee, ?_⟩
  rw [Option.mem_def.1 eb] at ev
  revert ev; cases e.1 <;> simp only [EventIs, Option.elim_some, false_imp_iff]
  exact fun ev => ⟨_, _, rfl, ev.1 ▸ eg.1.encoded ▸ vb⟩
end Refine.Gyre.Witness
