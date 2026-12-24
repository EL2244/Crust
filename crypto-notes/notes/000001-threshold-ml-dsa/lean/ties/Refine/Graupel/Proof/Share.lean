import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Shares
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Pick
import Refine.Graupel.Proof.Abandon
import Refine.Graupel.Proof.Gated
import Refine.Graupel.Proof.Replies
import Refine.Graupel.Proof.OpenCoin
/-! # W2: a party recovers w, picks the challenge and shares v -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)
namespace Share
attribute [local irreducible] tableScan Noise.value centre roundGrid pickChallenge
/-- The party's share of v in the model. -/
def share (S : Finset Party) (view : Digest) (a : Attempt) (k : Kept C.E × Pick) : ValueShare :=
  value (answers C.O C.F C.p.keys) 0 (shareValue C.p S view a k)
theorem share_eq (S : Finset Party) (view : Digest) (a : Attempt) (k : Kept C.E × Pick) : share C S view a k =
    let ct := C.E.ctValue C.p.table k.1.block a.position k.2.2
    let x : Context := ⟨view, a, C.F.hash (.ciphertext ct)⟩
    ((smudge C.E .flood (2 ^ 8 * P4) (coefficients (phaseShare C.p S ct) 0)
      (C.F.prf (C.p.keys C.p.id) (.coins C.p.id k.1.string .valueNoise x) 0) : ℤ) : ValueShare) + C.pad S .value x := by
  simp only [share, shareValue, C.law.alike.value, value_bind, value_hash, value_map]
  rfl
theorem val_cast {a b : ℕ} (h : a = b) (z : ℤ) : (z : ZMod a).val = (z : ZMod b).val := by subst h; rfl
theorem v_share_spec (x : party.Signer) (view : Str 64#usize) (y : party.Live) (out : alloc.vec.Vec U8) (t : Task)
    (a : Attempt) (k : Kept C.E × Pick) (hx : C.HoldsSigner x t k.1.string) (hy : C.HoldsLive y a k) (ho : out.length ≤ 2 ^ 20) :
    @party.Signer.v_share C.X _ x C.table view y out ⦃ m =>
      bytes m.val = bytes out.val ++ pack (2 ^ 8 * P4) [(share C t.signers (dig view) a k).val] ⦄ := by
  obtain ⟨hn, -, -, -, hct, hsrc⟩ := hy
  rw [share_eq]
  generalize hc : C.E.ctValue C.p.table k.1.block a.position k.2.2 = ct at *
  have hat : AtContext view y.number (some y.source) ⟨dig view, a, C.F.hash (.ciphertext ct)⟩ := ⟨rfl, hn, hsrc⟩
  have := usize_big
  unfold party.Signer.v_share
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
  step with phase_spec C x.share y.statistic t.signers ct ⟨hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1⟩ ⟨fun _ => hct.1, hct.2⟩ as ⟨z, hz⟩
  step with Ring.fractions_spec C.ring _ 1#usize (phaseShare C.p t.signers ct) (by decide) (by rw [vec_deref_val]; exact hz) as ⟨f, hf⟩
  step with Sampler.bytes_spec as ⟨n, en⟩
  step with coins_spec C x (Array.make 1#usize [118#u8]).to_slice _ _ _ n t _ .valueNoise _ hx (by decide +kernel) hat (by rw [coinBytes_length, en]) as ⟨coins, hcoins⟩
  step as ⟨noise, hnoise⟩
  step as ⟨m, hm⟩
  generalize hu : C.F.prf (C.p.keys C.p.id) (.coins C.p.id k.1.string .valueNoise ⟨dig view, a, C.F.hash (.ciphertext ct)⟩) = u at *
  step with round_noisily_spec coins.val.deref noise f.val.deref m .flood u 1 le_rfl (by norm_num) hnoise (Or.inl hm)
    (by rw [Slice.length, vec_deref_val]; exact hf.1) (by rw [vec_deref_val, hcoins, en]; rfl) as ⟨v, hv⟩
  generalize hz0 : ((smudge C.E .flood (2 ^ 8 * P4) (coefficients (phaseShare C.p t.signers ct) 0) (u 0) : ℤ) : ValueShare) = z0
  have ev : nats v.val.val = [z0.val] := by
    rw [hv, vals, List.ofFn_succ, List.ofFn_zero, List.take_succ_cons, List.take_zero, val_cast hm, ← hz0, smudge,
      C.law.scaled .flood _ _ (Or.inl rfl), hm, vec_deref_val]
    exact congrArg (fun n => [((roundGrid Noise.flood.bits (centre Noise.flood.bits (2 ^ 8 * P4) n) (Noise.flood.value (u 0)) : ℤ) :
      ValueShare).val]) (hf.2 0 (by norm_num))
  have lv : v.val.slice.length = 1 := (Rust.nats_length v.val.val).symm.trans (congrArg List.length ev)
  step as ⟨m2, hm2⟩
  step with pads_add_spec C x.pads hash.label.PAD_V view y.number (some y.source) v.val.slice m2 t.signers .value _ z0
    hx.2.2.2.2.2.2.2.2.2.1 hx.2.1 (by unfold hash.label.PAD_V; decide +kernel) hat hm2 (by rw [lv]; exact ev) as ⟨w, hw⟩
  rw [lv] at hw
  step as ⟨m3, hm3⟩
  have ew : nats (alloc.vec.Vec.deref ⟨w⟩).val = [(z0 + C.pad t.signers .value ⟨dig view, a, C.F.hash (.ciphertext ct)⟩).val] := by
    rw [vec_deref_val]; exact hw
  have lw : (alloc.vec.Vec.deref ⟨w⟩).length = 1 := by simpa using congrArg List.length ew
  refine spec_mono (write_spec out _ m3 (by rw [hm3]; decide +kernel) (fun b hb => ?_) (by rw [lw]; omega)) fun r hr => ?_
  · have := List.mem_map_of_mem (f := (·.val)) hb
    rw [show List.map _ _ = _ from ew, List.mem_singleton] at this
    rw [this, hm3]
    exact ZMod.val_lt _
  · rw [hr, hm3, ew]

section
variable (t : Task) (rid : Digest) (μ : Bytes) (bodies : Bodies) (taken : ByAttempt (Kept C.E)) (o : Attempt → ByParty Opener)
/-- All openers of attempt a open their commitments. -/
def Opens (a : Attempt) : Prop := ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit rid a j v)).1
/-- The low 14 bits of the words y are the rounded w of attempt a. -/
def Rounds (y : List U16) (a : Attempt) : Prop := (nats y).map (· % 2 ^ 14) = vals (openedW C.O t rid bodies o a)
/-- The pick for attempt a. -/
def pickAt (a : Attempt) : Option Pick := value (answers C.O C.F C.p.keys) 0 (pickChallenge C.p.table.A μ (openedW C.O t rid bodies o a))
/-- The attempts that go on. -/
def live (a : Attempt) : Option (Kept C.E × Pick) :=
  (taken a).bind fun k => if Opens C rid bodies o a then (pickAt C t rid μ bodies o a).map (k, ·) else none
end

theorem step_openers (hs : s.secrets = C.p) {t rid view μ bodies taken t' view' bodies' kept}
    (h : s.run r = .opened t rid view μ bodies taken) (hb : s.batch rid = some (.ready t' view' bodies' kept))
    (hx : Shaped t bodies) (ht : ∀ a, ∀ v ∈ taken a, t.Has a) (o : Attempt → ByParty Opener)
    (ho : ∀ a, On (fun j => j ∈ t.signers ∧ (taken a).isSome) (o a)) :
    C.step s r (.openers o) = if (∀ a, ∀ v ∈ taken a, o a C.p.id = some v.opener) ∧ ∀ a ∈ support taken, Opens C rid bodies o a then
      (.valueShares fun a => (live C t rid μ bodies taken o a).map (share C t.signers (C.F.hash (.openers view o)) a),
        s.put r (.told t rid (C.F.hash (.openers view o)) (live C t rid μ bodies taken o)))
      else (.dropped, (s.put r .idle).store rid .dropped) := by
  have alive : s.Alive rid := ⟨_, _, _, _, hb⟩
  simp only [Setting.step, _root_.Graupel.step, h, hs, alive, not_true_eq_false, if_false, value_ite, value_pure, value_bind,
    value_hash, value_map]
  have opened (a v) (e : taken a = some v) : value (answers C.O C.F C.p.keys) 0
      (openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (bodies a).2 (o a)) =
      if Opens C rid bodies o a then some fun j => (o a j).map fun v => (C.O (.wCommit rid a j v)).2 else none := by
    rw [value_openAll _ _ _ _ _ _ _ _ (fun j => by simpa [ht a v e] using (hx a).1 j) fun j => by simpa [e] using ho a j]
    exact if_congr Iff.rfl rfl rfl
  have sum (a v) (e : taken a = some v) : ∑ j ∈ t.signers, ((o a j).map fun v => (C.O (.wCommit rid a j v)).2).getD 0 =
      ∑ j ∈ t.signers, (C.O (.wCommit rid a j ((o a j).getD 0))).2 := sum_congr rfl fun j hj => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((ho a j).2 ⟨hj, by simp [e]⟩)
    rw [hw]; rfl
  generalize hc : value (answers C.O C.F C.p.keys) 0 (forEach taken _) = c
  have ec (a) : c a = (taken a).map fun _ => if Opens C rid bodies o a then some (pickAt C t rid μ bodies o a) else none := by
    rw [← hc, value_forEach]
    cases e : taken a with
    | none => simp only [e, Option.map_none]
    | some v =>
      simp only [e, Option.map_some, value_bind, opened a v e]
      split_ifs
      · simp only [value_map, sum a v e]; rfl
      · rfl
  have el : (fun a => do
      let k ← taken a
      let y ← (c a).join.join
      pure (k, y)) = live C t rid μ bodies taken o := by
    funext a
    rw [ec, live]
    cases taken a with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some]
      split_ifs
      · cases pickAt C t rid μ bodies o a <;> rfl
      · rfl
  rw [el, value_forEach]
  by_cases h1 : ∀ a, ∀ v ∈ taken a, o a C.p.id = some v.opener
  · rw [if_neg (not_not.2 fun a => ⟨ho a, h1 a⟩)]
    by_cases h2 : ∀ a ∈ support taken, Opens C rid bodies o a
    · rw [if_neg, if_pos ⟨h1, h2⟩]
      · rfl
      · rintro ⟨a, ha⟩
        rw [ec, Option.map_eq_some_iff] at ha
        obtain ⟨v, hv, ha⟩ := ha
        rw [if_pos (h2 a (by simp [support, hv]))] at ha
        cases ha
    · rw [if_pos, if_neg fun h => h2 h.2]
      obtain ⟨a, ha⟩ := not_forall.1 h2
      obtain ⟨ha, hn⟩ := Classical.not_imp.1 ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ha).2
      exact ⟨a, by rw [ec, hv, Option.map_some, if_neg hn]⟩
  · rw [if_pos fun h => h1 fun a => (h a).2, if_neg fun h => h1 h.1]

theorem good {A : Mat} {μ : Bytes} {w : Rounded} {j : Fin 16} (h : chosen C.O A μ w = some j) :
    GoodChallenge (sampleInBall (C.O (.H (take 48 (C.O (.H (rankedPoints A μ w j))))))) := by
  simpa using List.find?_some h
theorem take_length (o : Out) : (take 48 o).length = 48 := by rw [take, List.length_take, List.length_ofFn]; rfl
/-- The opening of one attempt. -/
theorem open_one_spec (w : party.WOpened C.Eng C.Blk C.Att) (n : Usize) (x : Slice U8)
    {string t view' bodies kept} {taken : ByAttempt (Kept C.E)} (o : Attempt → ByParty Opener) (a : Attempt)
    (hB : C.HoldsBatch w.batch string t view' bodies kept) (hl : bytes w.attempts.val = attemptBytes (support taken))
    (ho : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ support taken) (o a)) (hx : bytes x.val = byParty o)
    (ha : a ∈ support taken) (ht : t.Has a) (hn : n.val = place (support taken) a) :
    @party.WOpened.open_one C.X _ _ _ C.I w x n ⦃ out =>
      if Opens C (dig w.batch.id) bodies o a then ∃ y, out = .Ok y ∧ Rounds C t (dig w.batch.id) bodies o y.val a
      else out = .Err .BadOpening ⦄ := by
  have hlen : w.attempts.val.length = #(support taken) := by rw [← bytes_length, hl, attemptBytes_length]
  have hn' : n.val < w.attempts.val.length := by rw [hn, hlen]; exact place_lt ha
  obtain ⟨a', ha', e1, e2⟩ := listed_at hl hn'
  obtain rfl : a' = a := Option.some.inj ((sort_place ha').symm.trans (by rw [e1, hn]; exact sort_place ha))
  obtain ⟨hsg, -, -, hsh, -, -, -, hpl, hpub⟩ := hB
  obtain ⟨p, hp, hp'⟩ := hpub a' ht
  unfold party.WOpened.open_one
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ej : j.val = a'.val := by rw [← e2, ← hi, hj]; scalar_tac
  have : j.val < w.batch.public.val.length := by rw [ej, hpl]; exact ht
  step as ⟨p', hp''⟩
  obtain rfl : p' = p := by rw [hp'']; exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ej]; exact hp)
  step with prepared_open_w_spec C p' w.batch.signer.task w.batch.id x w.attempts.len n t bodies (support taken) o a' hp' hsg.1
    hsh ht ha ho hx (by simp [hlen]) hn as ⟨out, hout⟩
  by_cases c : Opens C (dig w.batch.id) bodies o a'
  · rw [if_pos (show ∀ j, ∀ v ∈ o a' j, _ from c)] at hout
    rw [if_pos c]; exact hout
  · rw [if_neg (show ¬ ∀ j, ∀ v ∈ o a' j, _ from c)] at hout
    rw [if_neg c]; exact hout

/-- The opening of all attempts, which comes before any share. -/
theorem open_all_spec (w : party.WOpened C.Eng C.Blk C.Att) (x : Slice U8)
    {string t view' bodies kept} {taken : ByAttempt (Kept C.E)} (o : Attempt → ByParty Opener)
    (hB : C.HoldsBatch w.batch string t view' bodies kept) (hl : bytes w.attempts.val = attemptBytes (support taken))
    (ho : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ support taken) (o a)) (hx : bytes x.val = byParty o)
    (ht : ∀ a ∈ support taken, t.Has a) :
    @party.WOpened.open_all C.X _ _ _ C.I w x ⦃ out =>
      if ∀ a ∈ support taken, Opens C (dig w.batch.id) bodies o a then
        ∃ l, out = .Ok l ∧ ∀ a ∈ support taken,
          ∃ y ∈ l.val[place (support taken) a]?, Rounds C t (dig w.batch.id) bodies o y.val a
      else out = .Err .BadOpening ⦄ := by
  have hlen : w.attempts.val.length = #(support taken) := by rw [← bytes_length, hl, attemptBytes_length]
  have hI : #(support taken) ≤ 56 := by simpa using (support taken).card_le_univ
  have main : @party.WOpened.open_all_loop C.X _ _ _ C.I ⟨0#usize, w.attempts.len⟩ w.batch w.mu w.view w.openers w.attempts x
      (alloc.vec.Vec.with_capacity _ w.attempts.len) true ⦃ z =>
        (z.2 ↔ ∀ a ∈ support taken, Opens C (dig w.batch.id) bodies o a) ∧ (z.2 → ∀ a ∈ support taken,
          ∃ y ∈ z.1.val[place (support taken) a]?, Rounds C t (dig w.batch.id) bodies o y.val a) ⦄ := by
    unfold party.WOpened.open_all_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U16) × Bool) => z.1.val.length ≤ k ∧
      (z.2 ↔ ∀ a ∈ support taken, place (support taken) a < k → Opens C (dig w.batch.id) bodies o a) ∧
      (z.2 → z.1.val.length = k ∧ ∀ a ∈ support taken, place (support taken) a < k →
        ∃ y ∈ z.1.val[place (support taken) a]?, Rounds C t (dig w.batch.id) bodies o y.val a)) _ _ _ _ (by simp)
      ⟨Nat.le_refl _, by simp, fun _ => ⟨rfl, by simp⟩⟩ ?_ ?_
    · rintro k it it' ⟨l, b⟩ hk en ⟨ll, hb, hv⟩
      simp only at ll hb hv
      have hk' : k.val < #(support taken) := by rw [← hlen]; scalar_tac
      obtain ⟨a, ha, hp⟩ := exists_place hk'
      have := usize_big
      have same (a') (h' : a' ∈ support taken) (e : place (support taken) a' = k.val) : a' = a :=
        Option.some.inj ((sort_place h').symm.trans (by rw [e, ← hp]; exact sort_place ha))
      have key : (∀ a' ∈ support taken, place (support taken) a' < k.val + 1 → Opens C (dig w.batch.id) bodies o a') ↔
          b = true ∧ Opens C (dig w.batch.id) bodies o a := by
        rw [hb]
        refine ⟨fun h => ⟨fun a' h' h'' => h a' h' (by omega), h a ha (by omega)⟩, fun h a' h' h'' => ?_⟩
        rcases (show place (support taken) a' < k.val ∨ place (support taken) a' = k.val by omega) with e | e
        · exact h.1 a' h' e
        · rw [same a' h' e]; exact h.2
      simp only [party.WOpened.open_all_loop.body, en, bind_tc_ok]
      step with open_one_spec C w k x o a hB hl ho hx ha (ht a ha) hp.symm as ⟨res, hres⟩
      by_cases c : Opens C (dig w.batch.id) bodies o a
      · rw [if_pos c] at hres
        obtain ⟨y, rfl, hy⟩ := hres
        have hop : (if b = true then core.result.Result.is_ok (T := alloc.vec.Vec U16) (E := Abort) (.Ok y) else .ok false) =
            .ok b := by cases b <;> simp [core.result.Result.is_ok]
        simp only [hop, bind_tc_ok]
        step as ⟨l', hl'⟩
        refine ⟨_, rfl, by simp [hl']; omega, by rw [key]; simp [c], fun h => ?_⟩
        obtain ⟨e, hv⟩ := hv h
        refine ⟨by simp [hl', e], fun a' h' h'' => ?_⟩
        rcases (show place (support taken) a' < k.val ∨ place (support taken) a' = k.val by omega) with f | f
        · obtain ⟨y', g1, g2⟩ := hv a' h' f
          exact ⟨y', by rw [hl', List.getElem?_append_left (by omega)]; exact g1, g2⟩
        · exact ⟨y, by rw [hl', f, ← e]; simp, same a' h' f ▸ hy⟩
      · rw [if_neg c] at hres
        subst hres
        have hop : (if b = true then core.result.Result.is_ok (T := alloc.vec.Vec U16) (E := Abort) (.Err .BadOpening)
            else .ok false) = .ok false := by cases b <;> simp [core.result.Result.is_ok]
        simp only [hop, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, Nat.le_succ_of_le ll, by rw [key]; simp [c], nofun⟩
    · rintro it it' ⟨l, b⟩ en ⟨-, hb, hv⟩
      simp only [party.WOpened.open_all_loop.body, en, bind_tc_ok]
      have e : w.attempts.len.val = #(support taken) := by rw [← hlen]; simp
      exact (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun h a ha => h a ha (e ▸ place_lt ha), fun h a ha _ => h a ha⟩,
        fun h a ha => (hv h).2 a ha (e ▸ place_lt ha)⟩
  unfold party.WOpened.open_all
  step with main as ⟨l, b, g1, g2⟩
  split
  · rename_i hb
    exact (spec_ok _).2 (by rw [if_pos (g1.1 hb)]; exact ⟨_, rfl, g2 hb⟩)
  · rename_i hb
    exact (spec_ok _).2 (by rw [if_neg fun h => hb (g1.2 h)])

/-- One attempt of W2, on its rounded w. -/
theorem attempt_spec (w : party.WOpened C.Eng C.Blk C.Att) (view : Str 64#usize) (n : Usize) (y : Slice U16) (m : alloc.vec.Vec U8)
    {string t view' bodies kept} {taken : ByAttempt (Kept C.E)} (o : Attempt → ByParty Opener) (a : Attempt) (v : Kept C.E)
    (hB : C.HoldsBatch w.batch string t view' bodies kept) (hl : bytes w.attempts.val = attemptBytes (support taken))
    (c : Opens C (dig w.batch.id) bodies o a) (hy : Rounds C t (dig w.batch.id) bodies o y.val a) (hv : taken a = some v)
    (ht : t.Has a) (hown : C.HoldsOwn w.batch.own.val string a v) (hn : n.val = place (support taken) a)
    (hm : m.length ≤ 2 ^ 20) : @party.WOpened.attempt C.X _ _ _ C.I w C.table view n y m ⦃ z =>
      match live C t (dig w.batch.id) (bytes w.mu.val) bodies taken o a with
      | some k => (∃ l, z.1 = some l ∧ C.HoldsLive l a k) ∧
          bytes z.2.val = bytes m.val ++ pack (2 ^ 8 * P4) [(share C t.signers (dig view) a k).val]
      | none => z.1 = none ∧ z.2 = m ⦄ := by
  have ha : a ∈ support taken := by simp [support, hv]
  have hlen : w.attempts.val.length = #(support taken) := by rw [← bytes_length, hl, attemptBytes_length]
  have hn' : n.val < w.attempts.val.length := by rw [hn, hlen]; exact place_lt ha
  obtain ⟨a', ha', e1, e2⟩ := listed_at hl hn'
  obtain rfl : a' = a := Option.some.inj ((sort_place ha').symm.trans (by rw [e1, hn]; exact sort_place ha))
  obtain ⟨hsg, hoff, -, -, hol, -⟩ := hB
  obtain ⟨ow, how, -, -, hpart, hstr⟩ := hown
  unfold party.WOpened.attempt
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ej : j.val = a'.val := by rw [← e2, ← hi, hj]; scalar_tac
  rw [live, hv, Option.bind_some, if_pos c, pickAt, value_pickChallenge]
  step with pick_spec C w.batch.offsets w.mu y _ hoff hy as ⟨pk, hpk⟩
  cases e : chosen C.O C.p.table.A (bytes w.mu.val) (openedW C.O t (dig w.batch.id) bodies o a') with
  | none =>
    rw [e] at hpk
    cases pk with
    | none =>
      simp only [Option.map_none, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
    | some _ => exact hpk.elim
  | some i =>
    rw [e] at hpk
    cases pk with
    | none => exact hpk.elim
    | some pk =>
      obtain ⟨-, -, hct, hc⟩ := hpk
      have hg := good C e
      rw [hct] at hc
      have : j.val < w.batch.own.val.length := by rw [ej, hol]; exact ht
      simp only [Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      have h48 := take_length (C.O (.H (rankedPoints C.p.table.A (bytes w.mu.val) (openedW C.O t (dig w.batch.id) bodies o a') i)))
      generalize take 48 (C.O (.H (rankedPoints C.p.table.A (bytes w.mu.val) (openedW C.O t (dig w.batch.id) bodies o a') i))) = c48 at *
      step as ⟨o1, ho1⟩
      obtain rfl : o1 = ow := by rw [ho1]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ej]; exact how)
      step with autocorrelation_spec pk.c _ hc (sampleInBall_small _) as ⟨ac, hac⟩
      step with C.law.statistic _ _ _ pk.c ac _ hpart hg hc hac as ⟨ct, hct'⟩
      step with ciphertext_hash_spec C ct _ hct' as ⟨src, hsrc⟩
      have hlive : C.HoldsLive ⟨j, pk, ct, src⟩ a' (v, fix 48 c48, sampleInBall (C.O (.H c48))) := by
        unfold Setting.HoldsLive
        dsimp only
        exact ⟨ej, hct.trans (ofFn_fix 48 _ h48).symm, hc, hg, hct', hsrc⟩
      step with v_share_spec C w.batch.signer view _ m t a' _ (hstr ▸ hsg) hlive hm as ⟨m', hm'⟩
      exact ⟨⟨_, rfl, hlive⟩, hm'⟩

theorem loop_spec (st : party.WOpened C.Eng C.Blk C.Att) (view : Str 64#usize) (x : alloc.vec.Vec (alloc.vec.Vec U16))
    {string t view' bodies kept} {taken : ByAttempt (Kept C.E)} (o : Attempt → ByParty Opener)
    (hB : C.HoldsBatch st.batch string t view' bodies kept) (hl : bytes st.attempts.val = attemptBytes (support taken))
    (ho : ∀ a ∈ support taken, Opens C (dig st.batch.id) bodies o a)
    (hx : ∀ a ∈ support taken, ∃ y ∈ x.val[place (support taken) a]?, Rounds C t (dig st.batch.id) bodies o y.val a)
    (ht : ∀ a, ∀ v ∈ taken a, t.Has a ∧ kept a = none ∧ C.HoldsOwn st.batch.own.val string a v)
    (hc : C.Cleared st.batch.own.val t kept fun a => (taken a).isSome) :
    let L := live C t (dig st.batch.id) (bytes st.mu.val) bodies taken o
    @party.WOpened.share_statistic_loop C.X _ _ _ C.I ⟨0#usize, st.attempts.len⟩ st C.table x view (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) ⦃ y => C.HoldsBatch y.1.batch string t view' bodies kept ∧ y.1.batch.id = st.batch.id ∧
        (∀ a, ∀ k ∈ L a, C.HoldsOwn y.1.batch.own.val string a k.1) ∧
        List.Forall₂ (fun l (v : Attempt × Kept C.E × Pick) => C.HoldsLive l v.1 v.2) y.2.1.val (entries fun a => (L a).map (a, ·)) ∧
        bytes y.2.2.val = (entries fun a => (L a).map (share C t.signers (dig view) a)).flatMap
          (fun v => pack (2 ^ 8 * P4) [v.val]) ∧
        C.Cleared y.1.batch.own.val t kept fun a => (L a).isSome ⦄ := by
  intro L
  have hlen : st.attempts.val.length = #(support taken) := by rw [← bytes_length, hl, attemptBytes_length]
  have hI : #(support taken) ≤ 56 := by simpa using (support taken).card_le_univ
  have hL (a) (k) (h : k ∈ L a) : taken a = some k.1 := by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hv
  have hnone (a) (h : a ∉ support taken) : L a = none := Option.eq_none_iff_forall_not_mem.2 fun k hk => h (by simp [support, hL a k hk])
  unfold party.WOpened.share_statistic_loop
  refine index_loop _ (fun k (y : party.WOpened C.Eng C.Blk C.Att × alloc.vec.Vec party.Live × alloc.vec.Vec U8) =>
    y.1.attempts = st.attempts ∧ y.1.mu = st.mu ∧ y.1.batch.id = st.batch.id ∧
    C.HoldsBatch y.1.batch string t view' bodies kept ∧
    (∀ a, ∀ v ∈ taken a, k ≤ place (support taken) a ∨ (L a).isSome → C.HoldsOwn y.1.batch.own.val string a v) ∧
    List.Forall₂ (fun l (v : Attempt × Kept C.E × Pick) => C.HoldsLive l v.1 v.2) y.2.1.val
      (((support taken).sort.take k).filterMap fun a => (L a).map (a, ·)) ∧
    bytes y.2.2.val = (((support taken).sort.take k).filterMap fun a => (L a).map (share C t.signers (dig view) a)).flatMap
      (fun v => pack (2 ^ 8 * P4) [v.val]) ∧ y.2.1.length ≤ k ∧ y.2.2.length ≤ 6 * k ∧
    C.Cleared y.1.batch.own.val t kept fun a => a ∈ support taken ∧ k ≤ place (support taken) a ∨ (L a).isSome) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, hB, fun a v hv _ => (ht a v hv).2.2, by simp, by simp, by simp, by simp,
      hc.mono fun a h => .inl ⟨by simpa [support] using h, by simp⟩⟩ ?_ ?_
  · rintro k it it' ⟨w, l, m⟩ hk en ⟨e1, e2, e3, hw, hown, hlive, hm, ll, lm, hcl⟩
    simp only at e1 e2 e3 hw hown hlive hm ll lm hcl
    have hk' : k.val < #(support taken) := by rw [← hlen]; scalar_tac
    obtain ⟨a, ha, hp⟩ := exists_place hk'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ha).2
    have := usize_big
    simp only [party.WOpened.share_statistic_loop.body, en, bind_tc_ok]
    obtain ⟨y, hy, hr⟩ := hx a ha
    rw [hp] at hy
    obtain ⟨hky, ey⟩ := List.getElem?_eq_some_iff.1 hy
    step as ⟨y', hy'⟩
    obtain rfl : y' = y := hy'.trans ey
    have hatt := attempt_spec C w view k y'.deref m o a v hw (e1 ▸ hl) (e3 ▸ ho a ha) (by rw [vec_deref_val, e3]; exact hr) hv
      (ht a v hv).1 (hown a v hv (Or.inl hp.ge)) hp.symm (by omega)
    rw [e3, e2] at hatt
    step with hatt as ⟨res, m', h2⟩
    have hsucc := sort_take_succ ha
    rw [hp] at hsucc
    change match L a with | some k => _ | none => _ at h2
    cases e : L a with
    | some y =>
      rw [e] at h2
      obtain ⟨⟨z, rfl, hz⟩, h2⟩ := h2
      step as ⟨l', hl'⟩
      refine ⟨_, rfl, e1, e2, e3, hw, fun a' v' h' h'' => hown a' v' h' (h''.imp_left fun _ => by omega), ?_, ?_, by simp [hl']; omega, ?_,
        hcl.mono fun a' h => h.elim (fun h => (later_or ha h.1 hp h.2).imp (⟨h.1, ·⟩) fun f => by simp [f, e]) .inr⟩
      · rw [hsucc, List.filterMap_append, hl']
        exact List.rel_append hlive (by simp [e, hz])
      · rw [hsucc, List.filterMap_append, List.flatMap_append, ← hm, h2]; simp [e]
      · have := congrArg List.length h2
        rw [List.length_append, pack_length, bytes_length, bytes_length, show Nat.size (2 ^ 8 * P4 - 1) = 47 by decide +kernel] at this
        simp only [List.length_singleton] at this
        show m'.val.length ≤ _
        scalar_tac
    | none =>
      rw [e] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hwipe : party.WOpened.wipe C.I w k ⦃ w' => w'.attempts = st.attempts ∧ w'.mu = st.mu ∧ w'.batch.id = st.batch.id ∧
          C.HoldsBatch w'.batch string t view' bodies kept ∧ (∀ a, ∀ v ∈ taken a,
            k.val + 1 ≤ place (support taken) a ∨ (L a).isSome → C.HoldsOwn w'.batch.own.val string a v) ∧
          C.Cleared w'.batch.own.val t kept fun a => a ∈ support taken ∧ k.val + 1 ≤ place (support taken) a ∨ (L a).isSome ⦄ := by
        have hk'' : k.val < w.attempts.val.length := by rw [e1, hlen]; exact hk'
        obtain ⟨a', ha', f1, f2⟩ := listed_at (e1 ▸ hl) hk''
        obtain rfl : a' = a := Option.some.inj ((sort_place ha').symm.trans (by rw [f1, ← hp]; exact sort_place ha))
        unfold party.WOpened.wipe
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        step with wipe_holds C w.batch j a' hw (by scalar_tac) (ht a' v hv).1 (ht a' v hv).2.1 as ⟨b, g1, g2, _, g3, ow, g4, g5, g9⟩
        refine ⟨e1, e2, g2.trans e3, g1, fun a v' h' h'' => (hown a v' h' (h''.imp_left fun _ => by omega)).frame (g3 _ fun f => ?_),
          hcl.wipe g3 ⟨ow, g4, g5, g9⟩ fun a h => h.elim (fun h => (later_or ha h.1 hp h.2).imp_left fun g => .inl ⟨h.1, g⟩)
            fun h => .inl (.inr h)⟩
        obtain rfl : a = a' := Fin.ext f
        rcases h'' with h'' | h''
        · omega
        · simp [e] at h''
      rw [← List.append_nil (List.filterMap _ _)] at hlive hm
      have f1 : [a].filterMap (fun a => (L a).map (a, ·)) = [] := by simp [e]
      have f2 : [a].filterMap (fun a => (L a).map (share C t.signers (dig view) a)) = [] := by simp [e]
      rw [← f1, ← List.filterMap_append, ← hsucc] at hlive
      rw [← f2, ← List.filterMap_append, ← hsucc] at hm
      step with hwipe as ⟨w', g1, g2, g3, g4, g5, g6⟩
      exact ⟨_, rfl, g1, g2, g3, g4, g5, hlive, hm, Nat.le_succ_of_le ll, lm.trans (by omega), g6⟩
  · rintro it it' ⟨w, l, m⟩ en ⟨e1, e2, e3, hw, hown, hlive, hm, ll, lm, hcl⟩
    simp only [party.WOpened.share_statistic_loop.body, en, bind_tc_ok]
    have e : st.attempts.len.val = #(support taken) := by rw [← hlen]; simp
    rw [e, Coord.take_all] at hlive hm
    refine (spec_ok _).2 ⟨_, rfl, hw, e3, fun a k hk => hown a _ (hL a k hk) (Or.inr (by simp [show L a = some k from hk])), ?_, ?_,
      hcl.mono fun a h => h.resolve_left fun g => absurd (place_lt g.1) (not_lt.2 (e ▸ g.2))⟩
    · rwa [entries_eq_sort (S := support taken) fun a h => by rw [hnone a h]; rfl]
    · rwa [entries_eq_sort (S := support taken) fun a h => by rw [hnone a h]; rfl]
end Share
open Share

theorem sharesStatistic (hs : s.secrets = C.p) : C.SharesStatistic s r := by
  intro st x t rid view μ bodies taken hrun hst
  rw [hrun] at hst
  unfold Setting.Requested at hst
  split at hst
  swap
  · exact hst.elim
  rename_i t' view' bodies' kept e1 hb
  cases e1
  obtain ⟨rfl, rfl, string, hB, rfl, rfl, rfl, hne, hl, hop, ht, hclr⟩ := hst
  have hsg := hB.1
  have hI : #(support taken) ≤ 56 := by simpa using (support taken).card_le_univ
  have hol : st.openers.val.deref.length = 48 * #(support taken) := by
    rw [Slice.length, vec_deref_val, ← bytes_length, hop, row_length, List.length_map, entries_length (on_support taken)]
  have hcl := check_list_own C st.batch.signer x st.openers.val.deref _ string _ hsg hol (by omega)
  unfold party.WOpened.share_statistic
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine ⟨fun o ho hx => ?_, fun hx => ?_⟩
  · have ho' (a) : On (fun j => j ∈ t'.signers ∧ a ∈ support taken) (o a) := fun j => by simpa [support] using ho a j
    have hxl : x.length = 48 * #(support taken) * #t'.signers := by rw [Slice.length, ← bytes_length, hx, byParty_length ho']
    have key : (x.val.drop (48 * #(support taken) * place t'.signers C.p.id)).take (48 * #(support taken)) =
        st.openers.val.deref.val ↔ ∀ a, ∀ v ∈ taken a, o a C.p.id = some v.opener := by
      have on : On (· ∈ support taken) fun a => (taken a).map (·.opener) := fun a => by simp [support]
      rw [← bytes_inj, bytes_take, bytes_drop, hx, byParty_party ho' hsg.2.1, vec_deref_val, hop, ← entries_map]
      refine ⟨fun e a v hv => ?_, fun e => congrArg (fun L => row (entries L)) (funext fun a => ?_)⟩
      · have := congrFun (entries_inj (on_party ho' hsg.2.1) on (row_inj (by norm_num) e)) a
        rw [this, show taken a = some v from hv]; rfl
      · cases hv : taken a with
        | some v => exact e a v hv
        | none => exact Option.not_isSome_iff_eq_none.1 fun h => by simpa [hv] using ((ho a _).1 h).2
    rw [step_openers C s r hs hrun hb hB.2.2.2.1 (fun a v hv => (ht a v hv).1) o ho]
    step as ⟨c, hc⟩
    rw [if_pos hsg.2.2.2.2.2.2.1.symm] at hc
    simp only [hc, Coord.branch_ok, bind_tc_ok]
    step with hcl as ⟨c', hc'⟩
    rw [if_neg (not_not.2 hxl)] at hc'
    by_cases e : ∀ a, ∀ v ∈ taken a, o a C.p.id = some v.opener
    · rw [if_pos (key.2 e)] at hc'
      simp only [hc', Coord.branch_ok, bind_tc_ok]
      step with open_all_spec C st x o hB hl ho' hx fun a ha =>
        (Option.isSome_iff_exists.1 (mem_filter.1 ha).2).elim fun v hv => (ht a v hv).1 as ⟨all, hall⟩
      by_cases hb' : ∀ a ∈ support taken, Opens C (dig st.batch.id) bodies' o a
      · rw [if_pos hb'] at hall
        obtain ⟨all, rfl, hall⟩ := hall
        simp only [Coord.branch_ok, bind_tc_ok]
        step with hash_view_openers_spec C st.view st.attempts.deref st.batch.signer.task.signers.deref x (support taken)
          t'.signers o hne hsg.1.nonempty ho' (by rw [vec_deref_val]; exact hl) (by rw [vec_deref_val]; exact hsg.1.2.1) hx
          as ⟨view, hview⟩
        have hloop := loop_spec C st view all o hB hl hb' hall ht hclr
        step with hloop as ⟨w, l, m, g1, g2, g3, g4, g5, g7⟩
        rw [← hview, if_pos ⟨e, hb'⟩]
        refine ⟨congrArg some g5.symm, ?_⟩
        simp only [State.put, Function.update_self, hb, Setting.Told]
        refine ⟨trivial, string, g1, congrArg dig g2, trivial, g4, fun a k hk => ?_, g7⟩
        obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 hk
        exact ⟨(ht a v hv).1, (ht a v hv).2.1, g3 a k hk⟩
      · rw [if_neg hb'] at hall
        simp only [hall, Coord.branch_err, Coord.residual_err, bind_tc_ok]
        rw [if_neg fun h => hb' h.2]
        exact (spec_ok _).2 ⟨rfl, (if_pos e).symm⟩
    · rw [if_neg (mt key.1 e)] at hc'
      simp only [hc', Coord.branch_err, Coord.residual_err, bind_tc_ok]
      rw [if_neg fun h => e h.1]
      exact (spec_ok _).2 ⟨rfl, (if_neg e).symm⟩
  · step as ⟨c, hc⟩
    rw [if_pos hsg.2.2.2.2.2.2.1.symm] at hc
    simp only [hc, Coord.branch_ok, bind_tc_ok]
    step with hcl as ⟨c', hc'⟩
    rw [if_pos hx] at hc'
    simp only [hc', Coord.branch_err, Coord.residual_err, bind_tc_ok, spec_ok]
end Refine.Graupel
