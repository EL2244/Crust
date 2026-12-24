import Refine.GyreHelped.Witness.Lead
/-! # The game on the code reaches a signature -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
attribute [-simp] List.ofFn_succ

variable {O : Oracles} {P : Setting} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes} {p : gyre_helped.key.Public}
  {y : Fin P.N → HolderKey P} {id : Name} {S : List (Fin P.N)} {sh : Fin P.N → Share P.N}

theorem unlocked_at {d : Bytes} {g : Fin P.N → F11} {L : List (Fin P.N × (Fin 640 → Fq))} {G : Fin P.N → Fin 640 → Fq}
    (h : ∀ x ∈ L, x.2 = G x.1) {i} (hi : ∃ x ∈ L, x.1 = i) : unlocking (unlocked O d g L) d i (g i) = G i := by
  funext c
  simp only [unlocking, unlocked]
  split
  · rename_i x e
    have := List.find?_some e
    simp only [true_and, decide_eq_true_eq, List.cons.injEq] at this
    rw [h x (List.mem_of_find?_eq_some e), ← le4_fin this.1, getD_fin]
  · rename_i e
    obtain ⟨x, hx, rfl⟩ := hi
    simpa using List.find?_eq_none.1 e x hx
theorem pads_cancel {Γ : Type} [AddCommGroup Γ] (hT : S.length = P.T) (u : Pairs P.N Γ) : ∑ j ∈ S.toFinset, padsOf S.toFinset u j = 0 := by
  have ne : S.toFinset.Nonempty := by
    have := P.signers
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (show 0 < S.length by omega)
    exact ⟨j, List.mem_toFinset.2 hj⟩
  have m : padsOf S.toFinset u ∈ (padsOf (Γ := Γ) S.toFinset).range := AddMonoidHom.mem_range.2 ⟨u, rfl⟩
  rw [padsOf_range ne, Layer.mem_zeroSum] at m
  exact m.2
theorem same_entry {α β γ : Type} {l : List α} {l' : List β} {t : Option γ} {R : α → β → γ → Prop} [Nonempty γ]
    (h : List.Forall₂ (fun a b => ∃ u, t = some u ∧ R a b u) l l') : ∃ u, List.Forall₂ (R · · u) l l' := by
  rcases t with _ | u
  · exact ⟨Classical.arbitrary γ, h.imp fun _ _ ⟨_, e, _⟩ => by cases e⟩
  · exact ⟨u, h.imp fun _ _ ⟨_, e, r⟩ => Option.some.inj e ▸ r⟩
theorem choose_each {N : ℕ} {β γ : Type} {l : List (Fin N)} {l' : List β} {R : Fin N → β → γ → Prop} [Nonempty γ] (nd : l.Nodup)
    (h : List.Forall₂ (fun a b => ∃ g, R a b g) l l') : ∃ g : Fin N → γ, List.Forall₂ (fun a b => R a b (g a)) l l' := by
  induction h with
  | nil => exact ⟨fun _ => Classical.arbitrary γ, .nil⟩
  | @cons a b l l' h _ ih =>
    obtain ⟨g, hg⟩ := ih (List.nodup_cons.1 nd).2
    obtain ⟨x, hx⟩ := h
    have ne : ∀ i ∈ l, i ≠ a := fun i hi e => (List.nodup_cons.1 nd).1 (e ▸ hi)
    refine ⟨update g a x, .cons (by rwa [update_self]) (((List.forall₂_and_left _ _).2 ⟨ne, hg⟩).imp fun i b t => ?_)⟩
    rw [update_of_ne t.1]; exact t.2

theorem All.can {α : Type} {Q : α → Prop} {p : Pg α} (h : All Q p) : ∃ a, Can a p ∧ Q a :=
  let ⟨a, ha⟩ := (Env.closed.law p).support_nonempty
  ⟨a, ha, h a ha⟩
theorem lead_can {host : (x : W.Q ⊕ Ask P.N) → State P.N → Pg (Two W.R Ask.Reply x × State P.N)} {D own msg st st' r st''}
    (h : Can (true, st') (host (.inr (.handoff id D S 0 own)) st))
    (h' : Can (r, st'') ((rounds O ⟨⟨id, S, fun k => ((D k).val % 1024 : ℕ), own⟩, P.mu msg, firstLink O id msg, none, none⟩ msg).serve host st')) :
    Can ((msg, r.toOption.getD []), st'') (((fun r => (msg, r.toOption.getD [])) <$> lead O P id S D own msg).serve host st) := by
  rw [serve_map, ← bind_pure_comp]
  refine Can.bind (a := (r, st'')) ?_ (.pure rfl)
  rw [lead, serve_seq, serve_ask]
  exact Can.bind (a := (true, st')) h h'
theorem onReplies_ok {l step k r b} {x : Session P} (h : l.mapM _root_.id = .ok r) (h' : step r = (.ok b, x)) : onReplies l step k = k b x := by
  simp only [onReplies, h, h']
theorem onReplies_err {l step k r e} {x : Session P} (h : l.mapM _root_.id = .ok r) (h' : step r = (.error e, x)) :
    onReplies l step k = pure (.error e) := by
  simp only [onReplies, h, h']

variable [Wide] (hp : IsPublic p P) (nd : S.Nodup) (hT : S.length = P.T) {s e : Pair} {c1 : Fin (P.T - 1) → Vec 5 Fq}
  {cσ : Fin P.N → Fin (P.T - 1) → Fin 256 → F11} (ht : P.t = image P.a.2 s) (hs : Gyre.Online.Short s) (he : InRange e)
  (hy : ∀ j, (y j).me = j ∧ (y j).holder = key j)
  (keys : ∀ j, (y j).K = K j ∧ (y j).share = GyreHelped.Witness.keyOf lock P.T P.a.2 s K c1 cσ j)
include hp nd hT ht hs he hy keys

/-- After the hand-off, on every path, the rounds end as the model's attempt, and all signers have answered on the message. -/
theorem rounds_all {xi u D own msg st} (hm : Small (request1 (id, msg)))
    (sum : own + ∑ j ∈ S.toFinset, sh j = total K xi (scaled P.a.2 xi (image P.a.2 e) u)
      (digits D (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)) (modq e.1))
    (h : Stand O y id S (fun k => ((D k).val % 1024 : ℕ)) sh (fun _ => .held) (fun _ => True) st) :
    let ct := take 48 (H (P.mu msg ++ w1Encode (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)))
    let v := viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct))
    All (fun r => (r.2.failed = false ∧ ∃ ρ ∈ r.2.logs, ρ.S = S ∧ ∀ j ∈ S, ρ.msg j = some msg) ∧
        r.1 = if Passes D P.t (sampleInBall (H ct)) v then P.signature ct v (modq e.1) else .error .Failed)
      ((rounds O ⟨⟨id, S, fun k => ((D k).val % 1024 : ℕ), own⟩, P.mu msg, firstLink O id msg, none, none⟩ msg).serve
        (Host O P p ∅ K key) st) := by
  intro ct v
  set Y := scaled P.a.2 xi (image P.a.2 e) u with hY
  set d : Vec 6 Fq := fun k => ((D k).val % 1024 : ℕ) with hd
  obtain ⟨E, hE⟩ : ∃ E, E = Layer.packE (digits D (rounded D Y u)) := ⟨_, rfl⟩
  have low (k) : (d k).val = (D k).val % 1024 := val_low _
  have high : Layer.highOfPacked d E = rounded D Y u := by rw [highOfPacked_mod low, hE, Layer.highOfPacked_packE]
  have hc : Wrapped.chal H (P.mu msg) (rounded D Y u) = sampleInBall (H ct) := rfl
  have s1 := congrArg (·.1) sum
  have s2 := congrArg (·.2.1) sum
  have s3 := congrArg (·.2.2.1) sum
  have s4 := congrArg (·.2.2.2.1) sum
  have s5 := congrArg (·.2.2.2.2) sum
  simp only [total, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, ← hE] at s1 s2 s3 s4 s5
  have done {t live st} (h : Stand O y id S d sh t live st) (m : ∀ j, (t j).msg = some msg) :
      st.failed = false ∧ ∃ ρ ∈ st.logs, ρ.S = S ∧ ∀ j ∈ S, ρ.msg j = some msg := by
    obtain ⟨h0, r, h1, -, h3, h4⟩ := h
    exact ⟨h0, r, by simp [h1], h3, fun j hj => (h4 j hj).1.trans (m j)⟩
  have move {a b : Stage} {j : Fin P.N} {T : List (Fin P.N)} (n : (j :: T).Nodup) (i) :
      (if i ∈ T then a else b) = update (fun i => if i ∈ j :: T then a else b) j b i := by
    by_cases c : i = j
    · rw [c, update_self, if_neg (List.nodup_cons.1 n).1]
    · simp [update_of_ne c, c]
  simp only [rounds]
  rw [serve_seq]
  refine (All.each _ _ (I := fun T st => T.Nodup ∧ (∀ j ∈ T, j ∈ S) ∧
      Stand O y id S d sh (fun i => if i ∈ T then .held else .first msg) (fun _ => True) st)
    (Good := fun j a st => ∃ w, st.pairs1 (0, msg) = some w ∧ a = .ok (wire (ofFn (send1 (sh j) (padsOf S.toFinset w j)))))
    (fun j a st st' ⟨w, g1, g2⟩ g => ⟨w, g.one _ _ g1, g2⟩) (fun j T st ⟨n, sub, h⟩ =>
      (first_step hp hy (sub j List.mem_cons_self) h trivial hm (if_pos List.mem_cons_self)).mono fun r ⟨k1, k2⟩ =>
        ⟨⟨n.of_cons, fun i hi => sub i (List.mem_cons_of_mem _ hi), k1.congr (fun i _ => move n i) fun _ _ => _root_.id⟩, k2⟩)
    S st ⟨nd, fun _ => _root_.id, h.congr (fun j hj => if_pos hj) fun _ _ => _root_.id⟩).bind ?_
  rintro ⟨one, st1⟩ ⟨⟨-, -, h1⟩, g1, -⟩
  obtain ⟨u1, g1⟩ := same_entry g1
  rw [onReplies_ok (replies_ok g1) (b := request2 (id, E)) (x := ⟨⟨id, S, d, own⟩, P.mu msg, nextLink O (firstLink O id msg) (ofFn E), some E, none⟩)
    (by simp only [Session.roundTwo, sum_first nd hT s3 (pads_cancel hT u1), Session.claimOne]), serve_seq]
  refine (All.each _ _ (I := fun T st => T.Nodup ∧ (∀ j ∈ T, j ∈ S) ∧
      Stand O y id S d sh (fun i => if i ∈ T then .first msg else .second msg E) (fun _ => True) st)
    (Good := fun j a st => ∃ w, st.pairs2 (0, msg, E) = some w ∧
      let o := send2 S.toFinset j (sh j) (y j).share P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d E)) (padsOf S.toFinset w j)
      a = .ok (wire (ofFn o.1 ++ ofFn o.2)))
    (fun j a st st' ⟨w, g1, g2⟩ g => ⟨w, g.two _ _ g1, g2⟩) (fun j T st ⟨n, sub, h⟩ =>
      (second_step hp hy (sub j List.mem_cons_self) h trivial E (if_pos List.mem_cons_self)).mono fun r ⟨k1, k2⟩ =>
        ⟨⟨n.of_cons, fun i hi => sub i (List.mem_cons_of_mem _ hi), k1.congr (fun i _ => move n i) fun _ _ => _root_.id⟩, k2⟩)
    S st1 ⟨nd, fun _ => _root_.id, h1.congr (fun j hj => by simp [hj]) fun _ _ => _root_.id⟩).bind ?_
  rintro ⟨two, st2⟩ ⟨⟨-, -, h2⟩, g2, -⟩
  obtain ⟨u2, g2⟩ := same_entry g2
  have sum2 := sum_second (n := id) (d := d) (mu := P.mu msg) (ch := nextLink O (firstLink O id msg) (ofFn E)) (K := K) (c1 := c1) (cσ := cσ)
    (E := E) (psi0 := none) nd hT ht s1 s2 (pads_cancel hT u2)
  have pass : Passes d P.t (sampleInBall (H ct)) (rounded D Y u, v.2) ↔ Passes D P.t (sampleInBall (H ct)) v := passes_mod low _ _ _
  simp only [high, hc] at sum2 g2
  simp only [(keys _).2] at g2
  change _ = Except.ok v.2 at sum2
  have r2 := replies_ok g2
  obtain ⟨L, hL⟩ : ∃ L, two.mapM _root_.id = .ok L ∧ Session.sumTwo (P := P)
    ⟨⟨id, S, d, own⟩, P.mu msg, nextLink O (firstLink O id msg) (ofFn E), some E, none⟩ L = .ok v.2 := ⟨_, r2, sum2⟩
  have step3 : Session.roundThree O (P := P) ⟨⟨id, S, d, own⟩, P.mu msg, nextLink O (firstLink O id msg) (ofFn E), some E, none⟩ L =
      (if Passes D P.t (sampleInBall (H ct)) v then .ok (request3 (id, v.2)) else .error .Failed, ⟨⟨id, S, d, own⟩, P.mu msg,
        nextLink O (nextLink O (firstLink O id msg) (ofFn E)) (ofFn v.2.1 ++ ofFn v.2.2), some E, some v.2⟩) := by
    simp only [Session.roundThree, hL.2, Session.claimTwo, Session.c, high, hc, pass, decide_eq_true_eq, Bind.bind, Except.bind]
  by_cases ok : Passes D P.t (sampleInBall (H ct)) v
  swap
  · rw [if_neg ok] at step3
    simp only [if_neg ok]
    rw [onReplies_err hL.1 step3]
    exact .pure ⟨done h2 fun _ => rfl, rfl⟩
  rw [if_pos ok] at step3
  simp only [if_pos ok]
  rw [onReplies_ok hL.1 step3, serve_seq]
  refine (All.each _ _ (I := fun T st => T.Nodup ∧ (∀ j ∈ T, j ∈ S) ∧ Stand O y id S d sh (fun _ => .second msg E) (· ∈ T) st)
    (Good := fun j a st => ∃ w g G, st.pairs3 (0, msg, E, v.2) = some w ∧ st.table ((0, msg, E, v.2), j, g) = some G ∧
      a = .ok (wire (Third.flat S (send3 S.toFinset j (sh j) (y j).share (y j).K g G
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d E)) P.t (pack (E, v.2)) (padsOf S.toFinset w j)))))
    (fun j a st st' ⟨w, g, G, g1, g2, g3⟩ k => ⟨w, g, G, k.three _ _ g1, k.table _ _ g2, g3⟩) (fun j T st ⟨n, sub, h⟩ =>
      (third_step hp hy (sub j List.mem_cons_self) h List.mem_cons_self v.2 rfl (by rw [high, hc]; exact pass.2 ok)).mono fun r ⟨k1, k2⟩ =>
        ⟨⟨n.of_cons, fun i hi => sub i (List.mem_cons_of_mem _ hi), k1.congr (fun _ _ => rfl) fun i _ hi =>
          ⟨List.mem_cons_of_mem _ hi, fun c => (List.nodup_cons.1 n).1 (c ▸ hi)⟩⟩, k2⟩)
    S st2 ⟨nd, fun _ => _root_.id, h2.congr (fun j hj => by simp) fun _ _ _ => trivial⟩).bind ?_
  rintro ⟨three, st3⟩ ⟨⟨-, -, h3⟩, g3, -⟩
  obtain ⟨u3, g3⟩ := same_entry (R := fun j a w => ∃ z : F11 × (Fin 640 → Fq), st3.table ((0, msg, E, v.2), j, z.1) = some z.2 ∧
      a = Except.ok (wire (Third.flat S (send3 S.toFinset j (sh j) (y j).share (y j).K z.1 z.2
        (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d E)) P.t (pack (E, v.2)) (padsOf S.toFinset w j)))))
    (g3.imp fun j a ⟨w, g, G, k1, k2⟩ => ⟨w, k1, (g, G), k2⟩)
  obtain ⟨z, g3⟩ := choose_each nd g3
  have r3 := replies_ok (g3.imp fun _ _ t => t.2)
  obtain ⟨Z, hZ, z1, z2⟩ := sum_third (n := id) (d := d) (own := own) (mu := P.mu msg)
    (ch := nextLink O (nextLink O (firstLink O id msg) (ofFn E)) (ofFn v.2.1 ++ ofFn v.2.2)) (E := E) (v := v.2) nd hT
    fun j => send3 S.toFinset j (sh j) (y j).share (y j).K (z j).1 (z j).2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d E)) P.t
      (pack (E, v.2)) (padsOf S.toFinset u3 j)
  generalize S.map _ = L3 at r3 hZ
  have e3 : (three.mapM _root_.id >>= fun l => (l, ·) <$> Session.locks (P := P) ⟨⟨id, S, d, own⟩, P.mu msg,
      nextLink O (nextLink O (firstLink O id msg) (ofFn E)) (ofFn v.2.1 ++ ofFn v.2.2), some E, some v.2⟩ l) = .ok (L3, Z) := by
    rw [r3]; exact congrArg (fun w => (L3, ·) <$> w) hZ
  simp only [e3, Option.getD_some]
  rw [serve_seq]
  refine (All.each _ _ (I := fun _ st => Stand O y id S d sh (fun _ => .second msg E) (fun _ => False) st)
    (Good := fun i a st => st.table ((0, msg, E, v.2), i, Z.2 i) = some a) (fun j a st st' g k => k.table _ _ g) (fun j T st h => ?_)
    S st3 (h3.congr (fun _ _ => rfl) fun _ _ => False.elim)).bind ?_
  · rw [serve_ask]
    simp only [Host, holders]
    exact (draw_all _ _).bind fun ⟨a, tab⟩ ⟨k1, k2⟩ => .pure ⟨h, k1, .refl _, .refl _, .refl _, k2⟩
  rintro ⟨G, st4⟩ ⟨h4, g4, grow⟩
  refine .pure ⟨done h4 fun _ => rfl, ?_⟩
  let Gf (i : Fin P.N) (g : F11) : Fin 640 → Fq := (st4.table ((0, msg, E, v.2), i, g)).getD 0
  have own3 (j) (hj : j ∈ S) : (z j).2 = Gf j (z j).1 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    have := ((List.forall₂_iff_get.1 g3).2 i hi (g3.length_eq ▸ hi)).1
    exact (congrArg (·.getD 0) (grow.table _ _ this)).symm
  have third (j) (hj : j ∈ S.toFinset) : send3 S.toFinset j (sh j) (y j).share (y j).K (z j).1 (z j).2
      (Wrapped.chal H (P.mu msg) (Layer.highOfPacked d E)) P.t (pack (E, v.2)) (padsOf S.toFinset u3 j) =
      GyreHelped.Witness.third lock P.T P.a.2 s K S.toFinset sh c1 cσ (fun j => (z j).1) Gf (padsOf S.toFinset u3) (sampleInBall (H ct))
        (GyreHelped.Witness.trueV lock s xi Y E (sampleInBall (H ct))) j := by
    rw [own3 j (List.mem_toFinset.1 hj), (keys j).1, (keys j).2, high, hc, ht]; rfl
  have hN := P.signers
  have open3 := GyreHelped.Witness.opens lock P.T P.a.2 s K S.toFinset xi Y E sh own c1 cσ (by unfold q; omega)
    ((List.toFinset_card_of_nodup nd).trans hT) (fun i _ => by rw [add_comm, ← Finset.sum_apply]; exact congrFun s5 i) (modq e.1)
    (by rw [add_comm]; exact s4) (fun j => (z j).1) Gf (padsOf S.toFinset u3) (pads_cancel hT u3) (sampleInBall (H ct))
  have mask : Z.1 - ∑ i ∈ S.toFinset, unlocking (unlocked O (nextLink O (nextLink O (firstLink O id msg) (ofFn E))
      (ofFn v.2.1 ++ ofFn v.2.2)) Z.2 (S.zip G)) (nextLink O (nextLink O (firstLink O id msg) (ofFn E)) (ofFn v.2.1 ++ ofFn v.2.2)) i (Z.2 i) =
      packMask (modq e.1) := by
    rw [← open3, z1]
    refine congrArg₂ (· - ·) (congrArg (· + _) (sum_congr rfl fun j hj => by rw [third j hj])) (sum_congr rfl fun i hi => ?_)
    have hi' := List.mem_toFinset.1 hi
    rw [unlocked_at (G := fun i => Gf i (Z.2 i)) (fun x hx => (congrArg (·.getD 0) (List.forall₂_zip g4 (show (x.1, x.2) ∈ _ from hx))).symm)
      (by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi'
          exact ⟨(S.zip G)[k]'(by simp [← g4.length_eq, hk]), List.getElem_mem _, by simp⟩), z2 i hi']
    exact congrArg (Gf i) (congrArg (· + _) (sum_congr rfl fun j hj => by rw [third j hj]))
  simp only [Session.finish, Session.unlock, hZ, Bind.bind, Except.bind, Pure.pure, Except.pure, mask, unpack_pack e.1 he.1, Option.getD_some, high]
  rfl

omit nd hT hy keys in
theorem attempt_verifies {xi u D msg} :
    let ct := take 48 (H (P.mu msg ++ w1Encode (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)))
    let v := viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct))
    Passes D P.t (sampleInBall (H ct)) v → ∃ b, P.signature ct v (modq e.1) = .ok b ∧
      ∃ σ : Sig, b = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧ accepts W.hash 55 P.pk msg σ = pure True ∧
        ((Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∀ u v : Slice U8, bytes u.val = msg → bytes v.val = b →
          mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) := fun pass =>
  have h := signature_ok ht hs he pass
  ⟨_, h, signature_verifies (v := viewOf P.a.2 s (image P.a.2 e) D xi u _) hp h⟩

omit ht hs he hy keys in
/-- The hand-off can draw any values of an attempt. -/
theorem handoff_can {f : Fin P.N → sign.Signer} (hf : ∀ j, IsSigner O (f j) ⟨y j, [], [], 0⟩ ∧ (y j).me = j) (xi u D own) {e}
    (he : e ∈ maskKey.support) : ∃ sh st, Can (true, st) (Host O P p ∅ K key (.inr (.handoff id D S 0 own))
        ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) ∧
      own + ∑ j ∈ S.toFinset, sh j = total K xi (scaled P.a.2 xi (image P.a.2 e) u)
        (digits D (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)) (modq e.1) ∧
      Stand O y id S (fun k => ((D k).val % 1024 : ℕ)) sh (fun _ => .held) (fun _ => True) st := by
  have c : Takes P.T ([] : List (Log P.N)) id S := ⟨nd, hT, by simp, by simp [Small]⟩
  have ne : (S.toFinset \ ∅).Nonempty := by
    have := P.signers
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (show 0 < S.length by omega)
    exact ⟨j, by simpa using hj⟩
  obtain ⟨sh, hsh⟩ := (Layer.fill (S.toFinset \ ∅) (total K xi (scaled P.a.2 xi (image P.a.2 e) u)
    (digits D (rounded D (scaled P.a.2 xi (image P.a.2 e) u) u)) (modq e.1) - (∑ c ∈ S.toFinset ∩ ∅, (0 : Fin P.N → Share P.N) c) - own)).support_nonempty
  have step (j) (hj : j ∈ S) := store_spec (a := ⟨id, S, fun k => ((D k).val % 1024 : ℕ), sh j⟩) (hf j).1 (by simp [Small])
    ⟨nd, hT, fun c => by rw [val_low]; exact Nat.mod_lt _ (by decide)⟩ (by rw [show _ = j from (hf j).2]; exact hj)
  simp only [Host, holders]
  rw [if_neg (not_not.2 c)]
  refine ⟨sh, _, .bind (.sample (PMF.mem_support_uniformOfFintype xi)) (.bind (.sample (PMF.mem_support_uniformOfFintype u))
    (.bind (.sample he) (.bind (.sample hsh) (.pure rfl)))), ?_, ?_, _, rfl, rfl, rfl, fun j hj => ⟨rfl, rfl, fun _ => ?_⟩⟩
  · have := Layer.fill_sum ne hsh
    rw [sdiff_empty] at this
    rw [this]; simp
  · simp only [Bool.false_or, decide_eq_false_iff_not, not_exists, sdiff_empty, List.mem_toFinset]
    intro i
    split_ifs with c
    · obtain ⟨x', e, -⟩ := step i c
      simp [e]
    · simp
  · obtain ⟨x', e, k⟩ := step j hj
    simpa only [sdiff_empty, List.mem_toFinset, if_pos hj, e, Option.getD_some, List.nil_append] using k

omit hp nd hT ht hs he hy keys [Wide]
/-- The lines of `game`, with `missing` where the signers have no values and the event `last` at the end. -/
def play (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) (missing : Prop)
    (last : Setting → gyre_helped.key.Public → Finset (Fin P₀.N) → Bytes × Bytes → State P₀.N → Prop) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let P : Setting := { P₀ with a := a, t := image a.2 s }
  let ((C, named), pair, x) ← B.first (a, P.t)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock a.2 s (K i)) (cσ i) j)
    let key : Fin P.N → Fin P.N → Bytes := fun j i => ofFn (pair j i)
    match some? (IsPublic · P), some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
        y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
    | none, _ => pure False
    | some _, none => pure missing
    | some p, some f => do
      let ((m, sig), st) ← (B.rest x fun j => if j ∈ C then some (share j) else none).serve
        (holders (fun y => call y) O P p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
      pure (last P p C (m, sig) st)
theorem game_eq_play (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : game O P₀ B = play O P₀ B True fun _ p C out st =>
    st.failed ∨ ((∃ u v : Slice U8, bytes u.val = out.1 ∧ bytes v.val = out.2 ∧
      mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧ ¬ ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some out.1) := rfl

theorem play_mono {O : Oracles} {P₀ : Setting} {B : Forger P₀.N} {missing} {a b} (h : ∀ P p C out st, a P p C out st → b P p C out st) :
    W.Pr (play O P₀ B missing a) ≤ W.Pr (play O P₀ B missing b) := by
  refine Prog.Below.pr (.right _ fun _ => .right _ fun _ => .right _ fun ⟨⟨C, _⟩, _, _⟩ => ?_) _
  dsimp only
  split_ifs
  · exact .pure fun t => t
  refine .right _ fun _ => .right _ fun _ => .right _ fun _ => ?_
  split
  · exact .pure fun t => t
  · exact .pure fun t => t
  · exact .right _ fun ⟨⟨_, _⟩, _⟩ => .pure (h _ _ _ _ _)

/-- The honest coordinator as a forger: it corrupts nobody, and hands in its message with the signature that it made. -/
def honest (O : Oracles) (P₀ : Setting) (pair : Pairs P₀.N (Fin 32 → Fin 256)) (id : Name) (S : List (Fin P₀.N)) (D : Vec 6 Fq)
    (own : Share P₀.N) (msg : Bytes) : Forger P₀.N where
  σ := (Rho × Mat) × Vec 6 Fq
  first pk := pure ((∅, 0), pair, pk)
  rest pk _ := (fun r => (msg, r.toOption.getD [])) <$> lead O { P₀ with a := pk.1, t := pk.2 } id S D own msg
/-- No call failed, all signers answered on the message, the model's verifier accepts the signature, and so does the translated
one where SampleInBall ends. -/
def Reached {N : ℕ} (S : List (Fin N)) (msg : Bytes) (P : Setting) (p : gyre_helped.key.Public) (out : Bytes × Bytes) (st : State N) : Prop :=
  st.failed = false ∧ (∃ r ∈ st.logs, r.S = S ∧ ∀ j ∈ S, r.msg j = some msg) ∧ out.1 = msg ∧
    ∃ σ : Sig, out.2 = Fips204.sigEncode Fips204.ml65 σ.ct (rows (centred σ.z)) (rows σ.h) ∧ accepts W.hash 55 P.pk msg σ = pure True ∧
      ((Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome → ∀ u v : Slice U8, bytes u.val = msg →
        bytes v.val = out.2 → mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true)

/-- **The game on the code reaches a signature.** For all oracles, settings, signers, opened values and messages, and for each
seed on which ExpandA ends and each secret key, the game draws that key and the honest coordinator ends with a signature that
verifies, with positive chance. -/
theorem reaches [Wide] (O : Oracles) (P₀ : Setting) (pair id) {S : List (Fin P₀.N)} (nd : S.Nodup) (hT : S.length = P₀.T) (D own) {msg}
    (hm : Small (request1 (id, msg))) {rho : Rho} {A} (hA : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn rho) = some A)
    {s : Pair} (hs : Gyre.Online.Short s) : 0 < W.Pr (play O P₀ (honest O P₀ pair id S D own msg) False fun P p _ out st =>
      P.pk = PK.of (rho, expand rho) (image (expand rho) s) ∧ Reached S msg P p out st) := by
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (?_ : Can True _)) (PMF.apply_ne_top _ _)
  have ea : expand rho = Fips204.toMat A := by rw [expand, hA]; rfl
  have c1 : Can (rho, Fips204.toMat A) W.matrix :=
    Can.bind (f := fun rho => pure (rho, expand rho)) (.sample (PMF.mem_support_uniformOfFintype rho)) (.pure (by rw [ea]))
  have c2 : s ∈ Stock.key.support := by
    simp only [Stock.key, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, in_box hs.1, _, in_box hs.2, rfl⟩
  refine c1.bind (.bind (.sample c2) (.bind (.pure rfl) ?_))
  dsimp only
  rw [if_neg (by have := P₀.signers; rw [card_empty]; omega)]
  refine .some fun K₀ => .some fun c1 => .some fun cσ => ?_
  let P : Setting := { P₀ with a := (rho, Fips204.toMat A), t := image (Fips204.toMat A) s }
  split
  · rename_i e
    obtain ⟨p, e', -⟩ := some?_exists (exists_public P P₀.kid_length ⟨A, hA, rfl⟩)
    cases e'.symm.trans e
  · rename_i e
    obtain ⟨f, e', -⟩ := some?_exists (exists_signers P _ _ pair)
    cases e'.symm.trans e
  rename_i p f hp hf
  have hp : IsPublic p P := some?_spec (R := (IsPublic · P)) hp
  choose k y h1 h2 h3 h4 h5 h6 using some?_spec hf
  have start (j) : IsSigner O (f j) ⟨y j, [], [], 0⟩ ∧ (y j).me = j := by
    obtain ⟨x, e, hx⟩ := WP.spec_imp_exists ((@signs _ O.ext O P p (plays_ext O) hp).1 _ _ (h1 j)).1
    obtain rfl : x = f j := by simpa using e.symm.trans (h6 j)
    exact ⟨hx, h2 j⟩
  have e0 : (0 : Pair) ∈ maskKey.support := by
    have z {n : ℕ} (a : ℤ) (w : ℕ) (h : 0 ≤ -a ∧ -a ≤ w) : (0 : Vec n ℤ) ∈ (boxInt n a w).support := by
      rw [boxInt, PMF.monad_map_eq_map, PMF.support_map]
      exact ⟨fun _ => ⟨(-a).toNat, by omega⟩, PMF.mem_support_uniformOfFintype _, funext fun i => by simp only [Pi.zero_apply]; omega⟩
    simp only [maskKey, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, z _ _ (by omega), _, z _ _ (by omega), rfl⟩
  obtain ⟨sh, st, g1, g2, g3⟩ := handoff_can (P := P) (id := id) (K := fun i => if i ∈ (∅ : Finset (Fin P.N)) then (0 : Fin P.N → Fin 284 → F11) i else K₀ i)
    (key := fun j i => ofFn (pair j i)) hp nd hT start (fun _ => 4190208) 0 D own e0
  have all := rounds_all (P := P) hp nd hT rfl hs (e := 0) (by simp [InRange]) (fun j => ⟨h2 j, h5 j⟩) (fun j => ⟨h4 j, h3 j⟩) hm g2 g3
  obtain ⟨⟨r, st'⟩, hr, ⟨k1, k2⟩, k3⟩ := all.can
  obtain ⟨b, hb, ok⟩ := attempt_verifies (P := P) (e := 0) (msg := msg) hp rfl hs (by simp [InRange]) (passes_middle _ hs D _)
  dsimp only at k3
  rw [if_pos (show Passes D P.t _ _ from passes_middle P.a.2 hs D _), hb] at k3
  subst k3
  refine Can.bind (a := ((msg, b), st')) ?_ (.pure (eq_true ⟨by rw [ea]; rfl, k1, k2, rfl, ?_⟩).symm)
  · exact lead_can g1 hr
  · exact ok

/-- The premises are met in each setting: the first `T` holders sign the empty message. -/
theorem reaches_met [Wide] (O : Oracles) (P₀ : Setting) : ∃ S : List (Fin P₀.N), S.length = P₀.T ∧
    0 < W.Pr (play O P₀ (honest O P₀ 0 0 S 0 0 []) False fun P p _ => Reached S [] P p) := by
  obtain ⟨rho, A, hA⟩ := expands
  have hT : ((List.finRange P₀.N).take P₀.T).length = P₀.T := by have := P₀.signers; simp; omega
  refine ⟨_, hT, (reaches O P₀ 0 0 ((List.nodup_finRange _).sublist (List.take_sublist _ _)) hT 0 0 (msg := [])
    (by simp [Small, request1, Name.bytes_length]) hA (s := 0) (by simp [Gyre.Online.Short, size])).trans_le ?_⟩
  exact play_mono fun _ _ _ _ _ h => h.2
end Refine.GyreHelped.Witness
