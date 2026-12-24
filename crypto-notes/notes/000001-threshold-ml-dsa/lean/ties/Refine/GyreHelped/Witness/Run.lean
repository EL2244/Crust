import Refine.GyreHelped.Witness
import Refine.GyreHelped.Proof.Joined
import Refine.GyreHelped.Proof.OnCode
import Refine.GyreHelped.Proof.HandsOff
import Refine.GyreHelped.Proof.HandOff
import Gyre.Online.Proof.LawView
/-! # One honest run, from a hand-off to a signature -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
attribute [-simp] List.ofFn_succ

/-- **The shares of a hand-off are those that signing takes.** Let an honest hand-off go to signers that hold no attempt and keep
the model's shares of the key, and let a lane that is not void hold the values of an attempt. Then the coordinator opens the lane,
and the three rounds end as the model's attempt ends. -/
theorem hand_off_then_sign (O : Oracles) (P : Setting) (B : Batch P) (s e : Pair) (c1 : Fin (P.T - 1) → Vec 5 Fq)
    (cσ : Fin P.N → Fin (P.T - 1) → Fin 256 → F11) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (D : Vec 6 Fq) (msg : Bytes) (hB : B.Honest)
    (ht : P.t = image P.a.2 s) (hs : Gyre.Online.Short s) (he : InRange e) (hm : msg.length < 2 ^ 31)
    (keys : ∀ j ∈ B.r.S P, (B.signer j).held = [] ∧ (B.signer j).key.K = B.K j ∧
      (B.signer j).key.share =
        (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock P.a.2 s (B.K i)) (cσ i) j) ∧
      ∀ i ∈ B.r.S P, (B.signer j).key.holder i = (B.signer i).key.holder j ∨ i = j)
    (p : Fin B.r.groups.length) (l : Fin P.k) :
    let y := scaled P.a.2 xi (image P.a.2 e) u
    let w1 := rounded D y u
    let ct := take 48 (H (P.mu msg ++ w1Encode w1))
    let v := viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct))
    let σ := Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v e.1
    let g := B.group B.r.groups[p] (P.points.lane l)
    (g.xi, g.x, g.e, g.m, g.lane l) = (xi, y, digits D w1, modq e.1, false, D) →
    ∃ replies h got x, B.Ran O replies h got ∧ h.open O p l msg = .ok (x, request1 (x.a.id, msg)) ∧ x.a.S = B.r.S P ∧
      let take (j) := (B.signer j).take O (h.takes.getD ((B.r.S P).idxOf j) [])
      (∀ j ∈ B.r.S P, (take j).1 = .ok (got j).length) ∧
      run O x msg (fun j => (take j).2) = if Passes D P.t (sampleInBall (H ct)) v
        then .ok (Fips204.sigEncode Fips204.ml65 ct (rows (centred σ.z)) (rows σ.h)) else .error .Failed := by
  intro y w1 ct v σ g hg
  obtain ⟨replies, h, got, ran, lanes⟩ := handsOff O P B hB
  obtain ⟨label, r, lane, share, takes⟩ := h
  obtain rfl : r = B.r := ran.2.2.1
  simp only [Prod.mk.injEq] at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  obtain ⟨void, rest⟩ := lanes p l
  have live : (lane p l).1 = false := void.trans (congrArg Prod.fst g5)
  obtain ⟨a, ha, sum⟩ := rest live
  have found (j) (hj : j ∈ B.r.S P) := take_finds (ran.2.2.2 j hj) (ha j hj).1 (by simp [(keys j hj).1])
  have nd : (B.r.S P).Nodup ∧ (B.r.S P).length = P.T := by
    obtain ⟨-, -, hT, nd, lt, -⟩ := hB.rules
    have : (B.r.S P).map (fun j => (j.val : Fq)) = B.r.signers := by
      rw [Request.S, List.map_filterMap]
      conv_rhs => rw [← List.filterMap_some (l := B.r.signers)]
      exact List.filterMap_congr fun j hj => by simp [lt j hj]
    exact ⟨List.Nodup.of_map _ (this ▸ nd), by rw [← hT, ← this, List.length_map]⟩
  obtain ⟨j0, hj0⟩ := List.exists_mem_of_length_pos (l := B.r.S P) (by have := P.signers; omega)
  let n : Name := (label, .ofNat _ B.r.groups[p].val, .ofNat _ l.val)
  refine ⟨replies, _, got, ⟨⟨n, B.r.S P, (lane p l).d, share p l⟩, P.mu msg, firstLink O n msg, none, none⟩, ran, ?_, rfl,
    fun j hj => (found j hj).1, ?_⟩
  · rw [Handed.open, dif_pos ⟨p.2, l.2⟩, if_neg (by simpa using live)]; rfl
  have low (k) : ((lane p l).d k).val = (D k).val % 1024 := by
    rw [← (ha j0 hj0).2.2.2.1, (ha j0 hj0).2.2.2.2 k]; exact congrArg (fun z : Bool × Vec 6 Fq => (z.2 k).val % 1024) g5
  refine completes O P s e B.K c1 cσ xi u D msg _ _ a ht hs.1 hs.2 he.1 he.2
    (by simp only [Small, request1, List.length_append, Name.bytes_length, le_length]; omega)
    ⟨nd.1, nd.2, fun k => by rw [low]; omega⟩ low rfl rfl rfl rfl (fun j hj => ?_) (sum.trans (by
      change Share.flat _ (total B.K g.xi g.x g.e g.m) = _
      rw [g1, g2, g3, g4]))
  obtain ⟨-, key, at'⟩ := found j hj
  rw [(ha j hj).2.1] at at'
  refine ⟨key ▸ (hB.signers j hj).1, key ▸ (keys j hj).2.1, key ▸ (keys j hj).2.2.1, fun i hi => ?_, at', (ha j hj).2.2.1, (ha j hj).2.2.2.1⟩
  rw [key, (found i hi).2.1]
  exact (keys j hj).2.2.2 i hi

theorem forall₂_of_mapM {α β ε : Type} {f : α → Except ε β} : ∀ {S : List α} {l}, S.mapM f = .ok l → List.Forall₂ (fun a b => f a = .ok b) S l
  | [], l, h => by cases h; exact .nil
  | a :: S, l, h => by
    rw [List.mapM_cons] at h
    rcases e : f a with _ | b <;> rw [e] at h
    · cases h
    rcases e' : S.mapM f with _ | l' <;> rw [e'] at h <;> cases h
    exact .cons e (forall₂_of_mapM e')
theorem lift_forall₂ {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop} {f : γ → β} {S l} (h : List.Forall₂ R S l)
    (k : ∀ a b, R a b → ∃ v, Q a v ∧ f v = b) : ∃ V, List.Forall₂ Q S V ∧ V.map f = l := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons r _ ih =>
    obtain ⟨V, h1, rfl⟩ := ih
    obtain ⟨v, h2, rfl⟩ := k _ _ r
    exact ⟨v :: V, .cons h2 h1, rfl⟩
theorem Gives.ok {α β : Type} {R : α → β → Prop} {r b} (h : Gives R r (.ok b)) : ∃ a, r = .Ok a ∧ R a b := by
  cases r
  exacts [⟨_, rfl, h⟩, h.elim]

variable {O : Oracles} {P : Setting}
theorem collect_small {rid shown b replies h} (e : collect O P rid shown b replies = .ok h) :
    (∀ x ∈ replies, Small x) ∧ h.takes.length = P.T := by
  unfold collect at e
  split at e
  · cases e
  rename_i r hr
  split_ifs at e
  · split at e <;> cases e
  split at e
  swap
  · cases e
  rename_i got _ all
  cases e
  refine ⟨fun x hx => ?_, List.length_ofFn⟩
  obtain ⟨⟨r', fits⟩, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  have : ∃ y, read (replyBytes (r'.groups.length * P.width) P.T) x = some y := by
    clear * - all hx
    induction replies generalizing got with
    | nil => cases hx
    | cons a l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at all
      obtain ⟨y, hy, l', hl, -⟩ := all
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨y, hy⟩, ih hx _ hl]
  obtain ⟨y, hy⟩ := this
  have hT := P.signers
  have : r'.groups.length * P.width ≤ 1024 * 15028 := Nat.mul_le_mul fits.1 (by unfold Setting.width; omega)
  rw [← read_some hy, Small, replyBytes, List.length_append, wire_length, List.length_ofFn,
    flatMap_ofFn_length (n := 32) fun _ => List.length_ofFn]
  omega
theorem accept_small {key : HolderKey P} {nonces b l} (e : (accept O key nonces b).1 = .ok l) : Small b := by
  unfold accept at e
  split at e
  · cases e
  rename_i r rid shown given fits hr
  obtain ⟨f, h1, h2, h3⟩ := fits
  dsimp only at f h1 h2 h3
  have := Request.bytes_length f
  have k := P.helpers
  have : r.groups.length * P.k ≤ 1024 * 1024 := Nat.mul_le_mul f.1 (by omega)
  rw [← read_some hr, Small, takeBytes]
  simp only [List.length_append]
  omega

theorem signature_valid {s e : Pair} {xi D u msg} (ht : P.t = image P.a.2 s) (hs : Gyre.Online.Short s) (he : InRange e) :
    let ct := take 48 (H (P.mu msg ++ w1Encode (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)))
    let v := viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct))
    Passes D P.t (sampleInBall (H ct)) v → accepts (LowerBounds.Exact.fixedHash H) 55 P.pk msg
      (Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v e.1) = pure True := by
  obtain ⟨a, t, _⟩ := P
  dsimp only at ht
  subst ht
  exact fun ok => Gyre.Online.passOut_valid hs (_root_.GyreHelped.forward (H := H) hs he (if_pos ok)).1

theorem evalAt_single {M : Type} [AddCommGroup M] [Module Fq M] {n : ℕ} (v : M) (x : Fq) :
    evalAt (Pi.single (0 : Fin (n + 1)) v) x = v := by
  rw [evalAt, sum_eq_single 0 (fun i _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]; simp
theorem app_zero (A : Mat) : A.app 0 = 0 := by funext k; simp [Mat.app, ringMul]
theorem scale_zero {n : ℕ} {S : Type} [CommRing S] (c : Fin 256 → ℤ) : scale c (0 : Vec n S) = 0 := by funext k; simp [scale, ringMul]
theorem modq_zero {n : ℕ} : modq (0 : Vec n ℤ) = 0 := by funext k; simp [modq]
theorem image_zero (A : Mat) : image A 0 = 0 := by simp [Common.image, modq_zero, app_zero]
/-- Under the zero key, the attempt with `ξ = 8 · 523776` and all else zero passes the test, whatever the challenge. -/
theorem passes_zero (A : Mat) (c : Fin 256 → ℤ) : Passes 0 0 c (viewOf A 0 (image A 0) 0 (fun _ => 4190208) 0 c) := by
  have v : (4190208 : Fq).val = 4190208 := rfl
  have y : scaled A (fun _ => 4190208) (image A 0) 0 = fun _ => 4190208 := by
    funext k
    have : (fun _ : Fin (5 * 256) => (((4190208 : Fq).val / 8 : ℕ) : Fq) - 523776) = 0 := by funext i; rw [v]; norm_num
    simp only [scaled, this, app_zero, image_zero, Pi.zero_apply, ZMod.val_zero]; norm_num
  have o : offset 0 = -1 := by simp [offset, q]
  have w : rounded 0 (fun _ => 4190208) 0 = 0 := by
    funext k
    have : GyreHelped.lift 0 4190208 = 4190208 := lift_eq (by norm_num) (by rw [o]; norm_num) (by rw [o]; norm_num [q])
    simp only [rounded, Pi.zero_apply, this]; decide
  have l : low 0 = 0 := by funext k; simp [low_form, modpm]
  simp only [Passes, viewOf, y, w, Prod.fst_zero, Prod.snd_zero, modq_zero, scale_zero, smul_zero, add_zero, sub_zero, l, Pi.zero_apply, o, v,
    ZMod.val_zero]
  norm_num [q]

/-- **One honest run on the code.** For any oracles and any message, three helpers hand a group off, the coordinator collects,
both holders take their shares, and the three rounds give a signature that the stock verifier of the model accepts. -/
theorem honest_run [Wide] [X : Ext] (hX : Plays X O) (msg : Slice U8) (hm : msg.val.length < 2 ^ 31) :
    ∃ (P : Setting) (p : key.Public) (rid : _) (b shown : Slice U8) (sender : Fin P.m → hand_off.Sender) (replies : Slice _)
      (handed : hand_off.Handed) (signer signer' : Fin P.N → sign.Signer) (x : finish.Session) (first sig : alloc.vec.Vec U8) (σ : Sig),
      IsPublic p P ∧ List.Forall₂ (fun a v => ∃ y, (sender a).hand_off p b = ok (.Ok v, y)) (List.finRange P.m) replies.val ∧
      hand_off.collect p rid shown b replies = ok (.Ok handed) ∧
      (∀ j, ∃ t ∈ handed.takes.val[j.val]?, ∃ n, (signer j).take p t.deref = ok (.Ok n, signer' j)) ∧
      finish.Session.open p handed 0#usize 0#usize msg = ok (.Ok (x, first)) ∧
      runCode p x (List.finRange P.N) msg first.deref signer' = ok (.Ok sig) ∧
      bytes sig.val = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧
      accepts (LowerBounds.Exact.fixedHash H) 55 P.pk (bytes msg.val) σ = pure True := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let z : Bytes := List.replicate 32 0
  let xi : Vec 5 Fq := fun _ => 4190208
  let y := scaled P.a.2 xi (image P.a.2 0) 0
  let G : Ready P.k := ⟨xi, y, digits 0 (rounded 0 y 0), 0, fun _ => (false, 0)⟩
  let B : Batch P := ⟨asked, List.replicate 64 0, fun a => ⟨⟨a, 0, fun _ => z, fun _ => z⟩, List.replicate 64 0, [(G, false)], P.kid⟩,
    fun j => ⟨⟨j, 0, 0, 0, fun _ => z, fun _ => z⟩, asked.nonces, [], 0⟩, 0, 0, fun _ => Pi.single 0 (G.xi, G.x, G.e), 0, fun _ => G.lane⟩
  have group (n x) : B.group n x = G := by
    simp only [Batch.group, B, evalAt_single]
    simp [evalAt, G]
  have eS : B.r.S P = List.finRange 2 := rfl
  have eA : B.r.A P = List.finRange 3 := rfl
  have hB : B.Honest := ⟨asked_fits, asked_rules _, rfl, fun _ _ => by simp [B, evalAt],
    fun a _ => ⟨rfl, rfl, fun _ => by simp [B, evalAt], fun n hn => by rw [group, List.mem_singleton.1 hn]; rfl, fun _ _ => rfl⟩,
    fun j _ => ⟨rfl, by
      rw [eS]; exact (by decide : ∀ j : Fin 2, asked.nonces.getD ((List.finRange 2).idxOf j) [] ∈ asked.nonces) j⟩, fun _ _ => rfl⟩
  have ht : P.t = image P.a.2 0 := (image_zero _).symm
  have hs : Gyre.Online.Short 0 := by simp [Gyre.Online.Short, size]
  have he : InRange 0 := by simp [InRange]
  obtain ⟨replies, h, got, s, ⟨r1, r2, -, r4⟩, opened, sS, took, ends⟩ := hand_off_then_sign O P B 0 0 0 0 xi 0 0 (bytes msg.val) hB ht hs he
    (by simpa using hm) (fun j _ => ⟨rfl, rfl, by
      refine Prod.ext ?_ (funext fun i => funext fun k => ?_) <;> simp [B, HolderKey.share, Layer.shamir, modq_zero, Layer.sigma, Layer.dot],
      fun _ _ => .inl rfl⟩) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ (by rw [group, Prod.fst_zero, modq_zero])
  have pass := passes_zero P.a.2 (sampleInBall (H (take 48 (H (P.mu (bytes msg.val) ++ w1Encode (rounded 0 y 0))))))
  rw [if_pos pass] at ends
  rw [eA] at r1
  rw [eS] at r4 sS took ends
  obtain ⟨b, hb⟩ := exists_slice (b := asked.bytes) ((Request.bytes_length asked_fits).trans (by norm_num))
  have sb : Small b.val := by rw [Small, ← bytes_length, hb]; exact (Request.bytes_length asked_fits).trans (by norm_num)
  have ls : Small B.shown := by
    simp only [Batch.shown, B, asked, List.flatMap_singleton, Ready.shown, shownBytes, Small]
    rw [flatMap_ofFn_length fun _ => flatMap_ofFn_length lane_length _]
    exact (by norm_num : 1 * (1 * 3073) < 2 ^ 32)
  obtain ⟨shown, hsh⟩ := exists_slice ls
  obtain ⟨rid, hr⟩ := exists_array 64#usize (b := B.rid) rfl
  choose sender hsender using fun a => exists_sender (B.sender a) (fun _ => rfl) (fun _ => rfl) rfl (by simp [B, Small]) rfl
  choose signer hsigner using fun j => exists_signer O (B.signer j) (fun _ => rfl) (fun _ => rfl) (by simp [B, asked, Small])
    (by simp [B, Small]) (by simp [B])
  obtain ⟨V, sent, eV⟩ := lift_forall₂ (Q := fun a v => ∃ y, (sender a).hand_off p b = ok (.Ok v, y)) (f := fun v => bytes v.val)
    (forall₂_of_mapM r1) fun a r e => by
      obtain ⟨⟨u, y⟩, e1, g, -⟩ := WP.spec_imp_exists (((sends O P p hX hp).2.2 _ _ (hsender a)).2 b sb)
      rw [hb, show ((B.sender a).handOff O asked.bytes).1 = _ from e] at g
      obtain ⟨v, rfl, hv⟩ := Gives.ok g
      exact ⟨v, ⟨y, e1⟩, hv⟩
  obtain ⟨small, lt⟩ := collect_small r2
  have lV : V.length ≤ Usize.max := by have := sent.length_eq; have := usize_big; simp at *; omega
  obtain ⟨u, e2, g⟩ := WP.spec_imp_exists (collects O P p rid shown b (.from V lV) hX hp (by rwa [Small, ← bytes_length, hsh]) sb
    fun v hv => by rw [Small, ← bytes_length]; exact small _ (eV ▸ List.mem_map_of_mem (by simpa using hv)))
  rw [hr, hsh, hb, show owned (Slice.from V lV).val = replies by simpa [owned] using eV, show collect O P B.rid B.shown asked.bytes replies = _ from r2] at g
  obtain ⟨handed, rfl, hh⟩ := Gives.ok g
  have each (j : Fin 2) : ∃ y, (∃ t ∈ handed.takes.val[j.val]?, ∃ n, (signer j).take p t.deref = ok (.Ok n, y)) ∧
      IsSigner O y ((B.signer j).take O (h.takes.getD ((List.finRange 2).idxOf j) [])).2 := by
    have lj : j.val < handed.takes.val.length := by
      have := congrArg List.length hh.takes
      rw [owned, List.length_map, lt] at this
      exact this ▸ j.2
    have et : bytes handed.takes.val[j.val].deref.val = h.takes.getD ((List.finRange 2).idxOf j) [] := by
      rw [List.idxOf_finRange, ← hh.takes, deref_val]; simp [owned, lj]
    obtain ⟨⟨u, y⟩, e3, g, hy⟩ := WP.spec_imp_exists ((((signs O P p hX hp).2 _ _ (hsigner j)).2.2.2 handed.takes.val[j.val].deref
      (by rw [Small, ← bytes_length, et]; exact accept_small (r4 j (List.mem_finRange j)))).1 (by simp [B, Small]))
    rw [et] at g hy
    rw [took j (List.mem_finRange j)] at g
    obtain ⟨n, rfl, -⟩ := Gives.ok g
    exact ⟨y, ⟨_, List.getElem?_eq_getElem lj, n, e3⟩, hy⟩
  choose signer' take held using each
  obtain ⟨u, e4, g⟩ := WP.spec_imp_exists ((leads O P p hX hp).1 handed h 0#usize 0#usize msg hh (by unfold Small; omega))
  rw [show h.open O (0#usize).val (0#usize).val (bytes msg.val) = _ from opened] at g
  obtain ⟨⟨x, first⟩, rfl, hx, hf⟩ := Gives.ok g
  have ef : bytes first.deref.val = request1 (s.a.id, bytes msg.val) := by rw [deref_val]; exact hf
  obtain ⟨u, e5, g⟩ := WP.spec_imp_exists (runsOnCode O P p x s signer' _ msg first.deref hX hp hx (fun j _ => held j)
    (by rw [Small, ← bytes_length, ef]; simp only [request1, List.length_append, Name.bytes_length, le_length, bytes_length]; omega) ef)
  rw [ends] at g
  obtain ⟨sig, rfl, hsig⟩ := Gives.ok g
  exact ⟨P, p, rid, b, shown, sender, .from V lV, handed, signer, signer', x, first, sig, _, hp, by simpa using sent, e2, take, e4,
    sS ▸ e5, by exact hsig, signature_valid ht hs he pass⟩
end Refine.GyreHelped.Witness
