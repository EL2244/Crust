import Sylvanite.Proof.Leak.Code.Defs
import Sylvanite.Proof.Impl.ApiServer
/-! What the functions of api.rs declassify. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Api Leak.Of.sylvanite_core

theorem same_bytes_eq (a b : Slice U8) : api.same_bytes a b = .ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (same_bytes_spec a b)
  rw [e]; congr 1; rw [Bool.eq_iff_iff, h, decide_eq_true_iff]

theorem same_dec (a b : Slice U8) (h : a.length = b.length) :
    api.same_bytes.dec a b = .ok [[(decide (a = b)).toNat]] := by
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists (gather_spec a b 0#u8 h)
  unfold api.same_bytes.dec
  dsimp only
  rw [if_neg (by scalar_tac), e, bind_tc_ok]
  simp [hx]

theorem pair_dec (a) : api.same_pair.dec a a = .ok [[1]] := by
  obtain ⟨p, s⟩ := a
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists (gather_spec p.deref p.deref 0#u8 rfl)
  obtain ⟨y, e', hy⟩ := WP.spec_imp_exists (gather_spec s.deref s.deref x rfl)
  unfold api.same_pair.dec
  simp [uncurry, e, e', hy.2 ⟨hx.2 ⟨rfl, rfl⟩, rfl⟩]

theorem damaged_dec (s : api.Server) : api.Server.damaged.dec s = .ok
    (if s.check ∧ s.key.st.length = s.second.length then [[(decide (s.key.st ≠ s.second)).toNat]] else []) := by
  unfold api.Server.damaged.dec
  split; swap
  · rename_i c; simp [c]
  rename_i c
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]
  have l : s.key.st.length = s.second.length := by scalar_tac
  obtain ⟨x, e, hx⟩ := WP.spec_imp_exists (gather_words_spec s.key.st.deref s.second.deref
    (by simpa only [Slice.length, deref_val] using l))
  rw [Slice.eq_iff, deref_val, deref_val, ← alloc.vec.Vec.eq_iff] at hx
  rw [e, bind_tc_ok, if_pos ⟨c, l⟩]
  by_cases z : x = 0#u64
  · simp [z, hx.1 z]
  · simp [z, mt hx.2 z]

theorem seed_of_bytes (sk : Slice U8) (h : num(digestBytes + 2) ≤ sk.length) :
    api.seed_of sk ⦃ s => bytesV s.val = ((bytesV sk.val).drop 2).take num(digestBytes) ⦄ := by
  unfold api.seed_of params.DIGEST_BYTES
  step as ⟨s, back, hs, hback⟩
  rw [add_lit num(digestBytes + 2)#usize (by simp), bind_tc_ok]
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by simpa using l1), h1]
  simp [bytesV, List.slice, List.map_take, List.map_drop]

theorem releases_dec {srv pk v} (h : api.Server.owns.dec srv pk = .ok v) :
    api.Server.releases.dec srv pk = .ok ([pk.val.map (·.val)] ++ v) := by
  simp only [api.Server.releases.dec, sylvanite_ct.public_slice, bind_tc_ok, h]; rfl

variable {cx : params_ctx.Ctx} (hc : api.context cx.s.id = .ok (some cx)) (S : Server cx)

include hc
theorem api_gen_eq {seed d r} (h : Same seed d) (e : keygen.generate cx d = .ok r) :
    api.generate cx.s.id seed = via (.ok r) good := by
  cases r <;> simp [api.generate, hc, from_bytes_eq h, e, good, bad, widen_eq]

theorem api_gen_dec {seed d} (h : Same seed d) : api.generate.dec cx.s.id seed = keygen.generate.dec cx d := by
  simp [api.generate.dec, hc, from_bytes_eq h]

theorem api_load_dec (sk) : api.Server.load.dec cx.s.id sk = server.load_sk.dec cx sk := by
  simp [api.Server.load.dec, hc]

include S
theorem apiShows : ApiShows cx where
  load := api_load_dec hc
  loadEk b := by simp [api.Evaluator.load.dec, hc]
  generateErr seed d e g h e1 e2 := by
    simp [api.Server.generate.dec, api.Server.from_seed.dec, api_gen_dec hc h, api_gen_eq hc h e1, e2, bad,
      sylvanite_ct.hide_ref, api.from_pair.dec, api.twice.dec, twice_eq]
  generateOk seed d k g l h e1 e2 e3 := by
    obtain ⟨pk, sk⟩ := k
    simp [api.Server.generate.dec, api.Server.from_seed.dec, api_gen_dec hc h, api_gen_eq hc h e1, e2, good,
      sylvanite_ct.hide_ref, api.from_pair.dec, api.twice.dec, api.agreed.dec, pair_dec, twice_eq, api.finish.dec, api_load_dec hc, e3]
  expecting seed r srv pk a v e1 e2 e3 := by
    have hs : IsServer cx srv := by
      obtain ⟨d, -, h⟩ := WP.spec_imp_exists (from_bytes_spec seed)
      rw [S.generate _ _ h] at e1
      obtain ⟨_ | _, -, e1⟩ := Leak.bind_eq_ok (m := keygen.generate cx d) e1
      · obtain ⟨_ | _, e, e1⟩ := Leak.bind_eq_ok (m := server.load_sk cx _) e1
        · cases Result.ok_injective e1; exact ⟨_, _, true, e, rfl⟩
        · cases Result.ok_injective e1
      · cases Result.ok_injective e1
    obtain ⟨k, ek, hk⟩ := WP.spec_imp_exists (S.keyRef srv hs)
    have iff : k.to_slice = r.to_slice ↔ IsRef r cx.s.id srv.key.key.kid :=
      ⟨fun h => Leak.to_slice_inj h ▸ hk, fun h => by rw [hk.unique h]⟩
    have hv := releases_dec e3
    rw [deref_val] at hv
    simp only [api.Server.from_seed_expecting.dec, api.expecting.dec, e1, e2, bind_tc_ok, uncurry, ek, lift,
      same_dec k.to_slice r.to_slice (by simp), same_bytes_eq, hv, decide_eq_true_eq]
    by_cases c : IsRef r cx.s.id srv.key.key.kid
    · simp [c, iff.2 c]
    · simp [c, mt iff.1 c]
  publicKey srv d pk g v hs hl hd e1 e2 e3 := by
    obtain ⟨seed, es, h⟩ := WP.spec_imp_exists
      (seed_of_bytes srv.sk.deref (by simpa only [Slice.length, deref_val] using hl))
    rw [deref_val, ← hd] at h
    have hv := releases_dec e3
    rw [deref_val] at hv
    simp only [api.Server.public_key.dec, es, hs, bind_tc_ok, api_gen_dec hc h, api_gen_eq hc h e1, e2, via_ok, good,
      uncurry, same_dec _ _ rfl, same_bytes_eq, decide_true, hv]
    obtain ⟨y, e, -⟩ := WP.spec_imp_exists (erase_bytes_spec srv.sk.slice)
    simp [lift, alloc.vec.Vec.deref_mut, e]
  blind key xs info rnd d h := by simp [api.PublicKey.blind.dec, from_bytes_eq h]
  finalize key s resp := by
    unfold api.PublicKey.finalize.dec api.PublicKey.outputs.dec
    by_cases u : s.used = true <;> by_cases i : s.id = cx.s.id <;> simp [u, i]
  evaluate srv x info h := by subst h; rfl
  evaluator _ _ _ := rfl
  verify _ _ _ _ := rfl
  blindEvaluate srv req info r v hs e1 e2 lo hi el eh := by
    have hcx : srv.cx = cx := by obtain ⟨_, _, _, -, rfl⟩ := hs; rfl
    rw [S.blindEvaluate _ _ _ hs] at e1
    obtain ⟨r0, e0, e1⟩ := Leak.bind_eq_ok (m := server.blind_evaluate cx srv.key info req) e1
    have dd : api.Server.damaged.dec srv = .ok (if srv.check then [[0]] else []) := by
      rw [damaged_dec]; obtain ⟨_, _, _, -, rfl⟩ := hs; simp [serverOf]
    have de : srv.damaged = .ok false := by rw [damaged_eq]; simp [hs.whole]
    simp only [api.Server.blind_evaluate.dec, server.blind_evaluate.dec, hcx, el, eh, bind_tc_ok, e2, e0, dd, de]
    split
    · rw [if_neg (by scalar_tac)]
    split
    · rw [if_neg (by scalar_tac)]
    rw [if_pos (by scalar_tac : lo.val ≤ req.length ∧ req.length ≤ hi.val)]
    cases r0 with
    | Err e => cases Result.ok_injective e1; simp
    | Ok y =>
      cases Result.ok_injective e1
      have := S.again srv req info srv.key.st srv.key.st y hs e0
      rw [show ({ srv with key := { srv.key with st := srv.key.st }, second := srv.key.st } : api.Server) = srv by
        obtain ⟨_, _, _, -, rfl⟩ := hs; rfl, show ({ srv.key with st := srv.key.st } : server.ServerKey) = srv.key from rfl,
        e0, via_ok] at this
      obtain ⟨o, eo, this⟩ := Leak.bind_eq_ok (m := api.Server.again srv req info) this
      cases Result.ok_injective this
      by_cases c : srv.check = true <;> simp [c, sylvanite_ct.hide_ref, eo, api.Server.conclude.dec, dd, de, api.settle.dec, same_dec _ _ rfl]

omit hc S in
theorem apiShows_of {s n} (h : Api.Refines s n) {cx} (e : params_ctx.Ctx.new s = .ok cx) : ApiShows cx := by
  obtain ⟨cx', e', rfl, -, sh, -, S, -⟩ := h
  cases Result.ok_injective (e.symm.trans e')
  exact apiShows (by simp [api.context, sh.suite, e]) S

end Sylvanite.LeakCode
