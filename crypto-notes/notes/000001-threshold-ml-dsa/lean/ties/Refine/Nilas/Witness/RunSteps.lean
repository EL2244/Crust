import Refine.Nilas.Witness.RunBytes
import Nilas.Statement.Correct
/-! # Each call of the crate passes where the model's step passes -/
noncomputable section
namespace Refine.Nilas.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem eval_eq {IK α : Type} {b : ℕ} {f : _root_.Nilas.Oracles IK b} {p : Nilas.Code IK b α} {x v : α} (hg : Nilas.Gives f p x)
    (h : eval f p = some v) : v = x := by
  have e : PMF.pure v = PMF.pure x := (fixed_of_eval f p v h).symm.trans hg
  have := congrArg PMF.support e
  rwa [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at this
theorem eval_ite {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) (c : Prop) [Decidable c] (p p' : Prog Q R α) :
    eval f (if c then p else p') = if c then eval f p else eval f p' := by split <;> rfl
theorem firstBad_two {α : Type} {a b : α} {ok : ℕ → α → Prop} (ha : ok 0 a) (hb : ok 1 b) :
    Nilas.firstBad [1, 2] [a, b] ok = none := by simp [Nilas.firstBad, List.zipIdx, ha, hb]
theorem lengths_two {a b : Bytes} {n : ℕ} (ha : a.length = n) (hb : b.length = n) : lengthsOf [1, 2] [a, b] n = .ok () := by
  rw [lengthsOf, if_neg (by simp), firstBad_two (ok := fun _ (x : Bytes) => x.length = n) ha hb]

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {X : nilas.Ext} {grp : list.Group}
theorem commit_keeps {f : _root_.Nilas.Oracles Bytes P.b} {a y op e} {r r' : Nilas.Run Bytes P.b}
    (h : eval f (Nilas.commit P a y op r) = some (e, r')) : r'.opened = r.opened ∧ r'.i = r.i := by
  unfold Nilas.commit at h
  split at h
  · rw [eval_ite] at h
    split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
theorem reveal_keeps {f : _root_.Nilas.Oracles Bytes P.b} {a n salt ds sum ctx M e} {r r' : Nilas.Run Bytes P.b}
    (h : eval f (Nilas.reveal P a n salt ds sum ctx M r) = some (e, r')) : r'.opened = r.opened ∧ r'.i = r.i := by
  unfold Nilas.reveal at h
  split at h
  · simp only [digest, eval_ite, eval_pure, eval_bind, eval_hashH, Option.bind_some] at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
theorem place_val {x r o} (h : HoldsSigner O set P L x r) (ho : r.opened = some o) : x.share.place.val = r.place o.S := by
  obtain ⟨o', t, e, -, hs, -⟩ := h
  cases ho.symm.trans e
  exact hs.2.2.2.2.2.1

variable (hX : Runs X O) (hg : GroupIs O grp P L set)
include hX hg
theorem offer_goes (H : Offers O set P L) (i : U8) (seed lasting : Std.Array U8 64#usize) (h1 : 1 ≤ i.val) (h2 : i.val ≤ L.n) :
    ∃ x reply s op v, @party.Offer.new X grp i seed lasting = ok (.Ok (x, reply)) ∧
      Nilas.Gives (ans O set P.b) (Nilas.offer P (aOf O) 0 L i.val s op) v ∧ HoldsOffer O set P L x v.1 ∧
      bytes reply.val = List.ofFn v.2.1 ++ bodyBytes v.2.2 := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp i seed lasting 0 hX hg)
  rcases res with ⟨x, reply⟩ | k
  · obtain ⟨-, h⟩ := h
    split at h
    · next ev => exact ⟨x, reply, _, _, _, e, fixed_of_eval _ _ _ ev, h.1, h.2⟩
    · exact h.elim
  · exact absurd ⟨h1, h2⟩ h.2
theorem open_goes (H : Opens O set P L) {x r request τ n S ds salt sum op r'} (hx : HoldsOffer O set P L x r)
    (hl : request.val.length + 256 ≤ Usize.max) (h1 : termsOf (bytes request.val) = some (terms τ, n))
    (h2 : openOf P.T ((bytes request.val).drop n) = some (S, ds, salt, sum))
    (hm : Nilas.Gives (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) r) (.ok op, r')) :
    ∃ y reply, @party.Offer.open X x grp request τ = ok (.Ok (y, reply)) ∧ HoldsOpened O set P L y r' ∧
      bytes reply.val = List.ofFn op := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x r request τ hX hg hx hl)
  rw [h1] at h
  dsimp only at h
  rw [if_neg (not_not.2 rfl), h2] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  rcases res with ⟨y, reply⟩ | k
  · exact fun h => ⟨y, reply, e, h.1, h.2.2⟩
  · exact False.elim
theorem finish_goes (H : Finishes O set P L) {x r request ops m r'} (hx : HoldsOpened O set P L x r)
    (h1 : openingsOf P.T (bytes request.val) = some ops)
    (hm : Nilas.Gives (ans O set P.b) (Nilas.finish P (aOf O) ops r) (.ok m, r')) :
    ∃ y st, @party.Opened.finish X x grp request = ok (.Ok (y, st)) ∧ HoldsSigner O set P L y r' ∧
      (Nilas.formatted Nilas.vouchContext (bytes st.bytes.val) = m ∧ 1 ≤ st.party.val ∧ st.party.val ≤ L.n) ∧
      st.party.val = r'.i := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x r request hX hg hx)
  rw [h1] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.finish P (aOf O) ops r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  have keep : r'.i = r.i := by
    unfold Nilas.finish at ev
    split at ev
    · simp only [eval_ite, eval_pure, eval_bind] at ev
      split_ifs at ev
      · cases ev
      obtain ⟨got, -, ev⟩ := Option.bind_eq_some_iff.1 ev
      split_ifs at ev <;> cases ev
      rfl
    · cases ev
  rcases res with ⟨y, st⟩ | k
  · obtain ⟨o, -, -, ⟨⟨-, -, ri, lo, hi⟩, -⟩, -⟩ := hx
    exact fun h => ⟨y, st, e, h.1, ⟨h.2.2.2, by rw [h.2.2.1, ri]; exact lo, by rw [h.2.2.1, ri]; exact hi⟩,
      h.2.2.1.trans keep.symm⟩
  · exact False.elim
theorem commit_goes (H : Commits O set P L) {x r o cm r'} (seed : Std.Array U8 64#usize) (hx : HoldsSigner O set P L x r)
    (ho : r.opened = some o) {d} (hd : d = nonceDraw O grp.row (bytes seed.val) (bytes x.share.secret.hedge.val) o.kid r.made)
    (hm : Nilas.Gives (ans O set P.b) (Nilas.commit P (aOf O) d.1 d.2 r) (.ok cm, r')) :
    ∃ c reply y e, @party.Signer.commit X x grp seed = ok (.Ok (c, reply), y) ∧ HoldsSigner O set P L y r' ∧
      r'.opened = some o ∧ r'.nonces r.made = some e ∧ HoldsNonce P c o.kid y.share.place.val e ∧
      bytes reply.val = List.ofFn cm.1 ++ padBytes cm.2 := by
  obtain ⟨⟨res, y⟩, e, -, o', ho', h⟩ := spec_imp_exists (H.2 X grp x r seed hX hg hx)
  cases ho.symm.trans ho'
  dsimp only at h
  rw [← hd] at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.commit P (aOf O) d.1 d.2 r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  rcases res with ⟨c, reply⟩ | k
  · rintro ⟨p1, ⟨u, p2, p3⟩, p4⟩
    have k := commit_keeps ev
    have o1 := k.1.trans ho
    refine ⟨c, reply, y, u, e, p1, o1, p2, ?_, p4⟩
    rwa [place_val p1 o1, Nilas.Run.place, k.2, ← Nilas.Run.place, ← place_val hx ho]
  · exact False.elim
theorem reveal_goes (H : Reveals O set P L) {x r o c n u salt ds sum op r'} {request ctx M : Slice U8}
    (hx : HoldsSigner O set P L x r) (ho : r.opened = some o) (hu : r.nonces n = some u)
    (hc : HoldsNonce P c o.kid x.share.place.val u)
    (h1 : revealOf P.T P.b (bytes request.val) = some (salt, ds, sum, bytes ctx.val, bytes M.val))
    (hm : Nilas.Gives (ans O set P.b) (Nilas.reveal P (aOf O) n salt ds sum (bytes ctx.val) (bytes M.val) r) (.ok op, r')) :
    ∃ b reply y e, @party.Signer.reveal X x grp c request ctx M = ok (.Ok (b, reply), y) ∧ HoldsSigner O set P L y r' ∧
      r'.opened = some o ∧ r'.nonces n = some e ∧ HoldsBound O set P b o.kid y.share.place.val e ∧
      bytes reply.val = List.ofFn op := by
  obtain ⟨⟨res, y⟩, e, -, h⟩ := spec_imp_exists (H X grp x r c n u o request ctx M hX hg hx ho hu hc)
  rw [h1] at h
  dsimp only at h
  rw [if_neg (not_not.2 rfl)] at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.reveal P (aOf O) n salt ds sum (bytes ctx.val) (bytes M.val) r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  rcases res with ⟨b, reply⟩ | k
  · rintro ⟨p1, p4, u', p2, p3⟩
    have k := reveal_keeps ev
    have o1 := k.1.trans ho
    refine ⟨b, reply, y, u', e, p1, o1, p2, ?_, p4⟩
    rwa [place_val p1 o1, Nilas.Run.place, k.2, ← Nilas.Run.place, ← place_val hx ho]
  · exact False.elim
theorem answer_goes (H : Answers O set P L) {x r o b n u ops z r'} {request : Slice U8}
    (hx : HoldsSigner O set P L x r) (ho : r.opened = some o) (hu : r.nonces n = some u)
    (hb : HoldsBound O set P b o.kid x.share.place.val u) (h1 : openingsOf P.T (bytes request.val) = some ops)
    (hm : Nilas.Gives (ans O set P.b) (Nilas.answer P (aOf O) n ops r) (.ok z, r')) :
    ∃ reply y, @party.Signer.answer X x grp b request = ok (.Ok reply, y) ∧ reply.val.length = 160 * grp.row.z_bits.val := by
  obtain ⟨⟨res, y⟩, e, -, h⟩ := spec_imp_exists (H X grp x r b n u o request hX hg hx ho hu hb)
  rw [h1] at h
  dsimp only at h
  revert h
  rcases ev : eval (ans O set P.b) (Nilas.answer P (aOf O) n ops r) with _ | v
  · exact False.elim
  obtain rfl := eval_eq hm ev
  rcases res with reply | k
  · rintro ⟨-, p⟩
    have := congrArg List.length p
    rw [bytes_length, responseBytes, bitPack_length] at this
    exact ⟨reply, y, e, by omega⟩
  · exact False.elim

theorem new_goes (H : CoordinatorOpens O set P L) {S offers salt τ o S' ds salt' sum}
    (h1 : (nats S.val).length = P.T ∧ _root_.Nilas.Rising L (nats S.val)) (h2 : (terms τ).Fit L)
    (h3 : lengthsOf (nats S.val) (replies offers) (64 + 4416) = .ok ())
    (h4 : Nilas.firstBad (nats S.val) (replies offers) (fun _ x => ∀ i < 1536, field 23 (x.drop 64) i < q) = none)
    (hm : Nilas.Opening.new P (ans O set P.b) L (nats S.val) ((replies offers).map offerOf) (Rust.fixed 32 salt.val) (terms τ) =
      .ok (o, S', ds, salt', sum)) :
    ∃ x req, @coordinator.Opening.new X grp S offers salt τ = ok (.Ok (x, req)) ∧ HoldsOpening O set P L x o ∧
      bytes req.val = (terms τ).bytes ++ byteList S' ++ joined ds ++ List.ofFn salt' ++ bodyBytes sum := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp S offers salt τ hX hg)
  dsimp only at h
  rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2), h3] at h
  dsimp only at h
  rw [h4] at h
  dsimp only at h
  rw [hm] at h
  obtain ⟨x, req, rfl, p⟩ := h
  exact ⟨x, req, e, p⟩
theorem key_goes (H : CoordinatorFinishes O set P L) (hE : ExpandsA O) {x o ops k ops'} (hx : HoldsOpening O set P L x o)
    (h1 : lengthsOf o.S (replies ops) 48 = .ok ())
    (hm : Nilas.Opening.finish P (ans O set P.b) L o ((replies ops).map (fix 48)) = .ok (k, ops')) :
    ∃ y req, @coordinator.Opening.finish X x grp ops = ok (.Ok (y, req)) ∧ HoldsKey O set P L y k ∧
      bytes req.val = (ops'.map List.ofFn).flatten := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x o ops hX hE hg hx)
  rw [h1] at h
  dsimp only at h
  rw [hm] at h
  obtain ⟨y, req, rfl, p⟩ := h
  exact ⟨y, req, e, p⟩
theorem session_goes (H : CoordinatorReveals O set P L) {x k cms salt s salt' ds sum} {ctx M : Slice U8}
    (hx : HoldsKey O set P L x k) (hl : ctx.val.length + M.val.length + 2 ^ 14 ≤ Usize.max)
    (h1 : lengthsOf k.S (replies cms) (64 + 192 * P.b) = .ok ())
    (hm : Nilas.KeyState.reveal P (ans O set P.b) (aOf O) k ((replies cms).map (commitmentOf P.b)) (Rust.fixed 32 salt.val)
      (bytes ctx.val) (bytes M.val) = .ok (s, salt', ds, sum)) :
    ∃ y req, @coordinator.Key.reveal X x grp cms salt ctx M = ok (.Ok (y, req)) ∧ HoldsSession P y s ∧ y.kid = x.kid ∧
      bytes req.val = List.ofFn salt' ++ joined ds ++ padBytes sum ++ Nilas.le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x k cms salt ctx M hX hg hx hl)
  rw [h1] at h
  dsimp only at h
  rw [hm] at h
  obtain ⟨y, req, rfl, p⟩ := h
  exact ⟨y, req, e, p⟩
theorem asked_goes (H : CoordinatorAnswers O set P L) {x k y s ops a ops'} (hx : HoldsKey O set P L x k) (hy : HoldsSession P y s)
    (hk : y.kid = x.kid) (h1 : lengthsOf k.S (replies ops) 48 = .ok ())
    (hm : Nilas.Session.answer P (ans O set P.b) (aOf O) k s ((replies ops).map (fix 48)) = .ok (a, ops')) :
    ∃ z req, @coordinator.Session.answer X y grp x ops = ok (.Ok (z, req)) ∧ HoldsAsked O P z a ∧ z.kid = x.kid ∧
      bytes req.val = (ops'.map List.ofFn).flatten := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x k y s ops hX hg hx hy hk)
  rw [h1] at h
  dsimp only at h
  rw [hm] at h
  obtain ⟨z, req, rfl, p⟩ := h
  exact ⟨z, req, e, p⟩
theorem vouch_goes (H : Vouches O set P L) {st : party.Statement} {id rnd} {k : Nilas.KeyState} (hs : Signs O id)
    (hm : Nilas.formatted Nilas.vouchContext (bytes st.bytes.val) = k.vouchString (ans O set P.b) (aOf O) L ∧
      1 ≤ st.party.val ∧ st.party.val ≤ L.n) (hk : L.key st.party.val = some (bytes id.public.val)) :
    ∃ σ, @party.Statement.vouch X st grp id rnd = ok (.Ok σ) ∧ (bytes σ.val).length = 3309 ∧
      O.verify 65 (bytes id.public.val) (k.vouchString (ans O set P.b) (aOf O) L) (bytes σ.val) = true := by
  have eb : bytes st.bytes.val = _ := List.append_cancel_left (List.cons.inj (List.cons.inj hm.1).2).2
  simp only [Nilas.Vouch.bytes, List.append_assoc] at eb
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp st id rnd hX hg hm.2.1 hm.2.2 (by
    rw [← bytes_length, eb, List.length_append, List.length_ofFn]; omega))
  rw [if_neg (not_not.2 (by rw [eb]; exact fix_append _ _)), if_pos hk, hm.1, hs.1] at h
  obtain ⟨σ, e1, l, v⟩ := hs.2 (k.vouchString (ans O set P.b) (aOf O) L) (Rust.fixed 32 rnd.val)
  rw [show setNo .MlDsa65 = 65 from rfl, e1] at h
  rcases res with s | f
  · cases (show bytes s.val = σ from h); exact ⟨s, e, l, v⟩
  · exact h.elim
theorem certificate_goes (H : CoordinatorCertifies O set P L) (h65 : set = 65) {x k key key'} {u v : alloc.vec.Vec U8}
    (hx : HoldsKey O set P L x k) (hS : k.S = [1, 2]) (k1 : L.key 1 = some key) (k2 : L.key 2 = some key')
    (hu : (bytes u.val).length = 3309 ∧ O.verify 65 key (k.vouchString (ans O set P.b) (aOf O) L) (bytes u.val) = true)
    (hv : (bytes v.val).length = 3309 ∧ O.verify 65 key' (k.vouchString (ans O set P.b) (aOf O) L) (bytes v.val) = true) :
    ∃ c, @coordinator.Key.certificate X x grp (two u v) = ok (.Ok c) ∧ bytes c.val =
      2 :: 1 :: 2 :: ((PK.of (aOf O) k.t).encode ++ (k.terms.bytes ++ (bytes u.val ++ bytes v.val))) := by
  subst h65
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X grp x k (two u v) hX hg hx)
  have ok' := firstBad_two (ok := fun j σ => ∃ key, (k.S[j]? >>= L.key) = some key ∧
    O.verify 65 key (k.vouchString (ans O 65 P.b) (aOf O) L) σ = true)
    ⟨key, by rw [hS]; exact k1, hu.2⟩ ⟨key', by rw [hS]; exact k2, hv.2⟩
  rw [← hS, Nilas.KeyState.vouchString] at ok'
  rw [replies_two, if_pos rfl, show lengthsOf k.S _ _ = _ from hS ▸ lengths_two hu.1 hv.1] at h
  dsimp only at h
  rw [Nilas.KeyState.certificate, if_neg (by rw [hS]; simp)] at h
  dsimp only at h
  rw [ok'] at h
  obtain ⟨c, rfl, p⟩ := h
  refine ⟨c, e, ?_⟩
  rw [p, certificateBytes]
  dsimp only
  rw [hS, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.append_assoc]
  rfl
omit hg in
theorem check_goes (H : Checks O 65 L) {v} (hL : ListHolds O 65 L v) (nd : L.keys.Nodup) (ht : L.t = 2) (hn : 2 ≤ L.n) {x : Slice U8}
    {pk σ₁ σ₂ key key' : Bytes} (hx : bytes x.val = 2 :: 1 :: 2 :: (pk ++ (List.replicate 17 0 ++ (σ₁ ++ σ₂))))
    (lp : pk.length = 1952) (k1 : L.key 1 = some key) (k2 : L.key 2 = some key') {m}
    (hm : m = Nilas.formatted Nilas.vouchContext (List.ofFn (Rust.fixed 64 v.hash.val) ++ Nilas.le 1 L.t ++
      byteList [1, 2] ++ pk ++ Nilas.Terms.bytes ⟨0, 0, []⟩))
    (h1 : σ₁.length = 3309 ∧ O.verify 65 key m σ₁ = true) (h2 : σ₂.length = 3309 ∧ O.verify 65 key' m σ₂ = true) :
    ∃ k, @certificate.check X v x = ok (.Ok k) ∧ nats k.signers.val = [1, 2] ∧ bytes k.pk.val = pk ∧
      terms k.terms = ⟨0, 0, []⟩ := by
  have big := max_ge
  have len : (bytes x.val).length = 8590 := by
    simp only [hx, List.length_cons, List.length_append, List.length_replicate, lp, h1.1, h2.1]
  obtain ⟨res, e, h⟩ := spec_imp_exists (H X v x hX hL (by rw [← bytes_length, len]; omega))
  rw [if_neg (not_not.2 nd)] at h
  have d0 : (bytes x.val).drop (1 + L.t) = pk ++ (List.replicate 17 0 ++ (σ₁ ++ σ₂)) := by rw [ht, hx]; rfl
  have d : ∀ n, (bytes x.val).drop (1 + L.t + (1952 + n)) = (List.replicate 17 0 ++ (σ₁ ++ σ₂)).drop n := fun n => by
    rw [drop_add, d0, drop_add, List.drop_left' lp]
  have zero : number [0, 0, 0, 0, 0, 0, 0, 0] = 0 := by decide
  have a0 : ((bytes x.val).getD 0 0).val = L.t := by rw [ht, hx]; rfl
  have a1 : ((bytes x.val).getD (1 + L.t + 1952 + 16) 0).val = 0 := by
    rw [getD_drop, show 1 + L.t + 1952 + 16 = 1 + L.t + (1952 + 16) by omega, d]; rfl
  have a2 : (((bytes x.val).drop 1).take L.t).map Fin.val = [1, 2] := by rw [ht, hx]; rfl
  have a3 : ((bytes x.val).drop (1 + L.t)).take 1952 = pk := by rw [d0, List.take_left' lp]
  have a4 : number (((bytes x.val).drop (1 + L.t + 1952)).take 8) = 0 := by
    rw [show 1 + L.t + 1952 = 1 + L.t + (1952 + 0) by omega, d]; exact zero
  have a5 : number (((bytes x.val).drop (1 + L.t + 1960)).take 8) = 0 := by
    rw [show 1 + L.t + 1960 = 1 + L.t + (1952 + 8) by omega, d]; exact zero
  have a6 : ∀ j, (bytes x.val).drop (1 + L.t + 1952 + 17 + 0 + sigLen 65 * j) = (σ₁ ++ σ₂).drop (3309 * j) := fun j => by
    rw [show 1 + L.t + 1952 + 17 + 0 + sigLen 65 * j = 1 + L.t + (1952 + (17 + 3309 * j)) by simp only [sigLen, if_true]; omega, d,
      drop_add, List.drop_left' List.length_replicate]
  have key0 : ∀ j {key}, L.key (j + 1) = some key → L.keys.getD j [] = key := fun j key c => by
    rw [List.getD_eq_getElem?_getD, show L.keys[j]? = some key from c]; rfl
  have sl : sigLen 65 = 3309 := if_pos rfl
  have a7 : 1 + L.t + 1952 + 17 + 0 - (1 + L.t + 1969) = 0 := by omega
  simp only [a1, a2, a3, a4, a5, a7, len, List.take_zero] at h
  split_ifs at h with c1 c2 c3 c4 c5 c6
  · omega
  · omega
  · rw [sl] at c3; omega
  · obtain ⟨j, hj, c⟩ := c6
    rw [← hm] at c
    rw [a6, sl] at c
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [show ([1, 2] : List ℕ).getD 0 0 - 1 = 0 from rfl, key0 0 k1, mul_zero, List.drop_zero, List.take_left' h1.1, h1.2] at c
      cases c
    · rw [show ([1, 2] : List ℕ).getD 1 0 - 1 = 1 from rfl, key0 1 k2, mul_one, List.drop_left' h1.1,
        List.take_of_length_le h2.1.le, h2.2] at c
      cases c
  · obtain ⟨k, rfl, -, p⟩ := h
    exact ⟨k, e, p⟩
  · exact absurd ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩ c5
  · exact absurd (by rw [a2]; exact ⟨by simp, by simp; omega⟩) c4

end Refine.Nilas.Witness
