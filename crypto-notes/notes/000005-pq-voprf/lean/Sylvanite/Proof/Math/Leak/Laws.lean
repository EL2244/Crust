import Sylvanite.Spec.Math.Leak.Laws
import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.ClientVerif
import Sylvanite.Proof.Math.Final.Zero
/-! The laws of Proof/Math/Final for the parties with the leakage of the code. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem exists_of_val_snd {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R (α × β)} {b}
    (h : (Prod.snd <$> c).val H = some b) : ∃ a, Gives H c (a, b) := by
  rw [val_map] at h
  obtain ⟨⟨a, _⟩, g, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, eval_of_val g⟩

theorem may_bind_of {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α}
    {f : α → Comp Q R β} {a b} (h : May H c a) (h' : May H (f a) b) : May H (c >>= f) b := by
  rw [May, eval_bind, PMF.mem_support_bind_iff]; exact ⟨a, h, h'⟩

theorem may_map_of {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {a} (f : α → β)
    (h : May H c a) : May H (f <$> c) (f a) := by
  rw [May, eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩

theorem may_firstL {Q T α : Type} {R : Q → Type} {H : ∀ q, R q}
    {c : T → Comp Q R (Words × Option α)} {ts l a} (h : May H (Leak.firstL c ts) (l, some a)) :
    ∃ t l', May H (c t) (l', some a) := by
  induction ts generalizing l with
  | nil => cases may_pure h
  | cons t ts ih =>
    obtain ⟨⟨l', _ | b⟩, h1, h2⟩ := may_bind h
    · obtain ⟨⟨_, _⟩, g, e⟩ := may_map h2
      cases e; exact ih g
    · cases may_pure h2; exact ⟨t, l', h1⟩

namespace Setting
variable (T : Setting C N) (L : N.Shows)

variable {L} (hL : L.Ok) {H : ∀ q, TR C N q}
include hL

theorem plain_leak : T.Plain (Leak.parties L T.W) where
  keyGen H s := by
    obtain ⟨o, h⟩ := (T.det_keyGen s).eval_pure H
    obtain ⟨l, g⟩ := exists_of_val_snd
      ((Leak.val_keyGenLoad hL H s).trans ((T.det_keyGen s).val_of_eval h))
    exact (congrArg _ g).trans ((PMF.pure_map ..).trans h.symm)
  validate H b := by
    obtain ⟨o, h⟩ := (T.det_wValidate (cut b)).eval_pure H
    exact ⟨(0, []), o, by simp [Leak.parties, h, PMF.pure_map], h⟩
  load H b := by
    obtain ⟨o, h⟩ := (det_loadShort (C := C) (N := N) b).eval_pure H
    exact ⟨(0, []), o, by simp [Leak.parties, h, PMF.pure_map], h⟩
  blind H k t xs r := by
    rw [← Leak.count_blind hL, eval_map, PMF.map_comp]; rfl
  evaluate H k t x := by
    obtain ⟨l, g⟩ := exists_of_val_snd ((Leak.val_evaluate T.W H k t x).trans
      ((T.det_wPrf ..).val_of_eval (T.wPrf_gives H ..)))
    exact (congrArg _ g).trans ((PMF.pure_map ..).trans (T.wPrf_gives H ..).symm)

include T in
theorem attempt_may {H ck t h τ l r c}
    (g : May H (Leak.attempt L ck t h (fun _ => none) τ) (l, some (r, c))) :
    May H ((C.suite N).dummyAttempt ck t h) (some (r, P.slots c.w)) := by
  classical
  unfold Leak.attempt at g
  split at g
  swap; · cases may_pure g
  rename_i c' hc
  dsimp only at g
  split at g
  swap; · cases may_pure g
  rename_i ρ _
  obtain ⟨⟨l₃, o⟩, g1, g2⟩ := may_bind g
  rcases o with _ | π
  · cases may_pure g2
  have e := (Prod.mk.inj (may_pure g2)).2
  by_cases hs : c'.wit.Short ck.K h (c'.ct ck.K)
  swap; · erw [if_neg hs] at e; cases e
  erw [if_pos hs] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hπ : May H (N.proveCl ⟨ck.kid, t, h, c.ct ck.K⟩ ck.K c.wit c.mask ρ) (some π) := by
    exact hL.cl .. ▸ may_map_of Prod.snd g1
  obtain ⟨o, ho⟩ := (T.detCl ⟨ck.kid, t, h, c.ct ck.K⟩ ck.K c.wit c.mask ρ).eval_pure H
  cases may_eq hπ ho
  have hπ' := T.supported.cl _ _ _ _ _ _ _ ((T.detCl ..).val_of_eval ho)
  have hc' := T.supported.enc _ _ _ _ hc
  refine may_bind_of (a := some c) (Eq.mpr (congrArg (_ ∈ PMF.support ·) (eval_coin ..)) hc')
    (may_bind_of (a := some π) hπ' (may_of ?_))
  exact congrArg _ (if_pos hs)

include T in
/-- A request simulated on tapes is one that ideal coins can give. -/
theorem dummy_may (h0 : 0 < P.blindTries) {H ck t l r z}
    (h : May H (Leak.dummyBlind L ck t) (l, some (r, z))) :
    May H ((C.suite N).dummyBlind ck t) (1, some (r, z)) := by
  obtain ⟨raw, h1, h2⟩ := may_bind h
  cases may_eq h1 (eval_hash ..)
  split at h2
  swap; · cases may_pure h2
  rename_i hv hh
  obtain ⟨ts, -, h3⟩ := may_bind h2
  obtain ⟨⟨l', o⟩, h4, h5⟩ := may_bind h3
  obtain rfl : some (r, z) = o := (Prod.mk.inj (may_pure h5)).2
  rw [May, eval_liftCl] at h4
  obtain ⟨τ, l₁, h6⟩ := may_firstL h4
  obtain ⟨⟨l₂, o⟩, h7, e⟩ := may_map h6
  obtain ⟨⟨r', c⟩, rfl, e'⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj e).2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  simp only [May, dummyBlind, eval_bind, eval_hash, PMF.pure_bind]
  erw [hh]
  dsimp only
  rw [eval_liftCl, show (C.suite N).P.blindTries = n + 1 from hn, retryN, eval_bind,
    PMF.mem_support_bind_iff]
  exact ⟨_, T.attempt_may hL h7, by simp⟩

variable {T} (h0 : 0 < P.blindTries)
include h0

theorem start_may {ck t lens l o} (h : May H ((T.XL L).start ck t lens) (l, some o)) :
    May H (T.X₀.start ck t lens) (1, some o) := by
  dsimp only [XL, Leak.clientSim] at h
  dsimp only [X₀, clientSim]
  split at h
  swap; · cases may_pure h
  rename_i t' ht
  split_ifs at h with c
  · cases may_pure h
  obtain ⟨⟨n, o⟩, h', e⟩ := may_map h
  obtain ⟨⟨r, z⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj e).2
  simp only [ht]
  rw [if_neg c, May, eval_map, eval_zf, eval_induced]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, T.dummy_may hL h0 (may_zlift (may_liftR h')), rfl⟩

omit hL h0 in
theorem finish_may {st r o} (h : May H ((T.XL L).finish st r) o) :
    ∃ l, May H (T.X₀.finish st r) ((l, o.1.2), o.2) := by
  obtain ⟨o', g, rfl⟩ := may_map h
  exact ⟨_, g⟩

omit h0 in
theorem keyLaws_leak (hH : T.Ok H) : (T.SL L).KeyLaws H := keyLaws (T.plain_leak hL) hH

omit h0 in
theorem names_leak : (T.XL L).Names H where
  det _ _ _ _ := ⟨_, (eval_zf ..).trans (T.keyFn_gives ..)⟩
  full _ _ _ _ h _ _ := (eval_zf ..).trans (fn_eq (T.plain_leak hL) h ..).symm

omit h0 in
theorem namesShort_leak (hH : T.Ok H) : (T.XL L).NamesShort H :=
  fun pk r l ck sh l' ck' h hs h' t x => by
  have k := keyLaws_leak hL hH
  obtain ⟨_, g⟩ := k.validate pk r
  obtain ⟨_, gs⟩ := k.shorten pk
  obtain ⟨_, g'⟩ := k.stored sh ((T.SL L).cref ck)
  cases may_eq h g; cases may_eq hs gs; cases may_eq h' g'
  rw [k.short _ _ _ _ _ _ _ g gs g']
  exact (names_leak hL).full _ _ _ _ h t x

theorem width_leak : (T.XL L).Width H := fun _ _ _ _ ⟨_, _⟩ h => by
  obtain ⟨_, _, _, -, hn, -⟩ := of_start (start_may hL h0 h)
  exact hn.le

theorem honestLaws_leak (hn : T.Lens) :
    (T.SL L).HonestLaws (T.XL L) (T.EL L).reply (T.EL L).again H where
  names := names_leak hL
  consistent := consistent (T.plain_leak hL) hn
  loads s _ l sk pk h := let ⟨l', g⟩ := loads (T.plain_leak hL) hn h; ⟨l', _, g, rfl⟩
  answer s _ l sk pk h l' ck g t lens l₁ req st hs := by
    obtain ⟨_, g'⟩ := loads (T.plain_leak hL) hn h
    cases eq_of_pure (g.symm.trans g')
    obtain ⟨seed, a, hk, rfl⟩ := of_keyGen (T.plain_leak hL) h
    obtain ⟨t', r, z, ht, hm, -, hd, rfl, rfl⟩ := of_start (start_may hL h0 hs)
    obtain ⟨hz, h1, h2⟩ := answer hn hk ht hd
    refine ⟨T.W.resp (replyOf (induced (zf H)) sk.1.kid t' r.ct z), ?_, fun req' e => ?_,
      fun o ho => ?_, fun o ho => ?_⟩
    · refine (eval_zf ..).trans ((eval_map ..).trans ?_)
      rw [eval_induced, respond_gives, PMF.pure_map]
    · refine (eval_zf ..).trans ((eval_map ..).trans (Eq.symm ((eval_map ..).trans ?_)))
      rw [eval_zf, h2 req' e]
    · obtain ⟨a, ha, rfl⟩ := may_map (may_liftR ho)
      exact may_eq ha h1
    · obtain ⟨_, ho⟩ := finish_may ho
      rcases (of_finish ho).2 with e | ⟨r', ok, e, ha, e'⟩
      · rw [Function.partialInv_left T.resp_inj] at e; cases e.2
      rw [Function.partialInv_left T.resp_inj] at e
      cases e
      cases simAccept_replyOf _ _ _ hz ha
      rw [show o.1.2 = _ from e', if_pos rfl, delta_replyOf _ _ _ hz]
      exact congrArg some ((List.ofFn_const ..).trans ((congrArg (List.replicate · _) hm.symm).trans
        List.map_const'.symm))
  devs ck t lens l req st hs resp l' d st' hf := by
    obtain ⟨t', r, z, -, hm, -, -, -, rfl⟩ := of_start (start_may hL h0 hs)
    obtain ⟨_, hf⟩ := finish_may hf
    exact (finish_length hf).trans hm.symm
  once st resp o st' h resp' o' st'' h' := by
    obtain ⟨_, h⟩ := finish_may h
    cases finish_once _ _ _ _ h
    obtain ⟨_, h'⟩ := finish_may h'
    exact (Prod.mk.inj (Prod.mk.inj (may_pure h')).1).2

theorem sessionLaw_leak (hn : T.Lens) (exact) : (T.SL L).SessionLaw (T.XL L) exact H := by
  rintro sk pk ⟨s, hs, l, hk⟩ l₀ ck hv t lens l₁ req st h1 l₂ resp h2 l₃ d st' h3
  have w := honestLaws_leak (H := H) hL h0 hn
  obtain ⟨l', g⟩ := loads (T.plain_leak hL) hn hk
  cases may_eq hv g
  obtain ⟨resp', -, -, a, b⟩ := w.answer s hs l sk pk hk _ _ g t lens l₁ req st h1
  cases a _ h2
  cases b _ h3
  refine ⟨List.length_map _, fun a ha x => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
  rw [ite_self, w.names.full _ _ _ _ hv, ← w.consistent s hs l sk pk hk]; rfl

theorem echoLaw_leak (hn : T.Lens) : (T.SL L).EchoLaw (T.XL L) (T.EL L) H := by
  rintro sk pk ⟨s, hs, l, hk⟩ l₀ ck hv t lens l₁ req st h1 resp h2 req' e
  obtain ⟨l', g⟩ := loads (T.plain_leak hL) hn hk
  cases may_eq hv g
  obtain ⟨resp', r, a, -⟩ :=
    (honestLaws_leak (H := H) hL h0 hn).answer s hs l sk pk hk _ _ g t lens l₁ req st h1
  cases may_eq h2 r
  exact a req' e

end Setting
end Sylvanite.Final
