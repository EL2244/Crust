import Sylvanite.Proof.Impl.ReduceVictimDefs
/-! The functions of victim.rs. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Victim
open Final Cost Scheme Trie Table Layer

theorem bs_deref (v : V) : bs v.deref = bv v := congrArg bytesV (dval v)

@[step] theorem byte_spec (x : U8) : victim.byte x ⦃ r => bv r = [x.bv] ⦄ := by
  unfold victim.byte; step; simp_all [bytesV]

theorem copies_spec (m : RMsg) (x : Slice U8) (n : Usize) (h : m.length + n.val ≤ Usize.max) :
    victim.copies m x n ⦃ r => ofMsg r = ofMsg m ++ List.replicate n.val (bs x) ⦄ := by
  unfold victim.copies victim.copies_loop
  apply loop.spec_decr_nat (fun p : RMsg × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.length = m.length + p.2.val ∧
      ofMsg p.1 = ofMsg m ++ List.replicate p.2.val (bs x))
  · rintro ⟨v, i⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold victim.copies_loop.body
    split
    · step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, by simp_all; omega, ?_, by scalar_tac⟩
      simp only [ofMsg] at h2 ⊢
      simp [hz, h2, hj, List.replicate_succ', hy]
      rfl
    · have : i.val = n.val := by scalar_tac
      simp [h2, this]
  · simp

/-- The machine is ready and returns `r`. -/
def Ret (P : victim.Held → Prop) (r : Reply) (o : victim.VictimPhase × act.Act) : Prop :=
  ∃ s m, o = (.Ready s, .Return m) ∧ ofMsg m = r.enc ∧ P s

theorem nothing_spec (s) : victim.nothing s ⦃ o => Ret (· = s) {} o ⦄ := by
  unfold victim.nothing; step as ⟨m, hm⟩; exact ⟨_, _, rfl, hm, rfl⟩

theorem refused_spec (s : victim.Held) (l : V) (l' : List ℕ) (hl : bv l = l'.map (BitVec.ofNat 8))
    (h : s.loads.val < 2 ^ 127) : victim.refused s l ⦃ o => Ret (fun t => ∃ i : U128,
      i.val = s.loads.val + 1 ∧ t = { s with loads := i }) { leak := l' } o ⦄ := by
  unfold victim.refused
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  exact ⟨_, _, rfl, by rw [hm, reply_enc, ← hl]; rfl, i, hi, rfl⟩

theorem unstarted_spec (s : victim.Held) (l : V) (l' : List ℕ) (hl : bv l = l'.map (BitVec.ofNat 8))
    (h : s.starts.val < 2 ^ 127) : victim.unstarted s l ⦃ o => Ret (fun t => ∃ i : U128,
      i.val = s.starts.val + 1 ∧ t = { s with starts := i }) { leak := l' } o ⦄ := by
  unfold victim.unstarted
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  exact ⟨_, _, rfl, by rw [hm, reply_enc, ← hl]; rfl, i, hi, rfl⟩

theorem member_spec (t : trie.Trie Bool) (k : Slice U8) :
    books.member t k ⦃ b => b = (lookB t (bs k)).isSome ⦄ := by
  unfold books.member
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem shared_spec (b : Slice U8) : victim.shared b ⦃ r => r = pub (bs b) ⦄ := by
  unfold victim.shared pub two
  step with not_coins_spec as ⟨x, hx⟩
  have hl : (bs b).length = b.val.length := by simp [bytesV]
  rw [← show x = Impl.notCoins (bs b) by rw [hx]; simp [Layer.notCoins, Impl.notCoins]]
  cases x
  · simp
  simp only [if_true]
  split
  · split
    · step as ⟨y, hy⟩
      have : ((bs b).getD 4 0).toNat = y.val := by
        rw [hy, List.getD_eq_getElem _ _ (by scalar_tac)]; simp [bytesV]
      have e : 8 ≤ b.val.length := by scalar_tac
      have e' : b.val.length < 2 ^ 31 := by scalar_tac
      rw [this]
      simp [hl, e, UScalar.eq_equiv, show b.val.length < 2147483648 from e']
    · have e : ¬ b.val.length < 2 ^ 31 := by scalar_tac
      simp [hl]; omega
  · have e : ¬ 8 ≤ b.val.length := by scalar_tac
    simp [hl, e]

theorem clone_eq (v : V) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  clone_vec_eq _ (fun _ => rfl) v

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ENNReal} (K : ClientCode cx S L X E ε)

theorem loaded_spec (s : victim.Held) (k : Option keygen.Key) (ck : Option S.CK) (hk : Option.Rel K.Key k ck)
    (ho : Ok s.keys ∧ Ok s.valid) (h : s.loads.val < 2 ^ 127) :
    victim.loaded cx s k ⦃ o => Ret (fun t => t.pw = s.pw ∧ t.sessions = s.sessions ∧ t.starts = s.starts ∧
      t.loads.val = s.loads.val + 1 ∧ Ok t.keys ∧ Ok t.valid ∧
      (∀ y, lookB t.keys y = if y = num s.loads.val then k.or (lookB s.keys y) else lookB s.keys y) ∧
      ∀ y, (lookB t.valid y).isSome ↔ ((lookB s.valid y).isSome ∨ ck.map S.cref = some y))
      { leak := [0], a := ck.map S.cref } o ⦄ := by
  unfold victim.loaded
  cases hk with
  | none =>
    step as ⟨v, hv⟩
    refine WP.spec_mono (refused_spec s v [0] hv h) ?_
    rintro _ ⟨_, m, rfl, hm, i, hi, rfl⟩
    exact ⟨_, _, rfl, hm, rfl, rfl, rfl, hi, ho.1, ho.2, by simp, by simp⟩
  | some hk =>
    step with K.reference _ _ hk as ⟨r, hr, _⟩
    simp only [clone_eq, bind_tc_ok]
    step with setB _ _ _ ho.2 as ⟨t, t1, t2⟩
    step as ⟨n, hn⟩
    step with setB _ _ _ ho.1 as ⟨u, u1, u2⟩
    step as ⟨i, hi⟩
    step as ⟨z, hz⟩
    step as ⟨m, hm⟩
    refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, hi, u1, t1, fun y => ?_, fun y => ?_⟩
    · rw [hm, reply_enc]; simp [Layer.str, ← hr, show bytesV z.val = _ from hz]
    · rw [u2, show bytesV n.val = _ from hn]; simp
    · rw [t2]; simp only [Option.map_some, Option.some.injEq, ← hr]
      split
      · rename_i e; simp [e]
      · rename_i e; exact ⟨.inl, fun h => h.resolve_right fun x => e x.symm⟩

theorem pair_of {m : RMsg} {i t : Bytes} (h : ofMsg m = [i, t]) :
    ∃ a b, m.val = [a, b] ∧ bv a = i ∧ bv b = t := by
  rcases hm : m.val with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [ofMsg, hm] at h
  exact ⟨a, b, rfl, h.1, h.2⟩

theorem one_of {m : RMsg} {i : Bytes} (h : ofMsg m = [i]) : ∃ a, m.val = [a] ∧ bv a = i := by
  rcases hm : m.val with _ | ⟨a, _ | _⟩ <;> simp [ofMsg, hm] at h
  exact ⟨a, rfl, h⟩

theorem status_spec (s : victim.Held) (j : Slice U8) : victim.status s j ⦃ x =>
    x.val = (lookB s.sessions (bs j)).elim 0 fun o => if o.isSome then 2 else 1 ⦄ := by
  unfold victim.status
  step with getB as ⟨o, ho⟩
  rw [← ho]; rcases o with _ | _ | _ <;> simp

theorem on_password_spec (op : U8) (m : RMsg) (x : Slice U8) {i t} (hm : ofMsg m = [i, t])
    (hn : cx.s.n_main.val ≤ 1024) : victim.on_password cx op m x ⦃ r => ofMsg r =
      if op = 12#u8 then [[6], i, t, bs x] else if op = 13#u8 then
        [8] :: i :: t :: [0] :: List.replicate cx.s.n_main.val (bs x)
      else [9] :: i :: t :: List.replicate cx.s.n_main.val (bs x) ⦄ := by
  have hl : m.val.length = 2 := by simpa [ofMsg] using congrArg List.length hm
  have ln : ∀ {r : RMsg} {l}, ofMsg r = l → r.length = l.length := fun e => by simp [← e, ofMsg]
  unfold victim.on_password
  split_ifs
  · step as ⟨v, hv⟩
    refine WP.spec_mono (copies_spec _ _ _ (by rw [ln hv]; simp [hm]; scalar_tac)) fun r hr => ?_
    simp [hr, hv, hm]
  · step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    have := ln hv
    simp only [hm] at this
    step as ⟨w, hw⟩
    have e : ofMsg w = [[8], i, t, [0]] := by
      have : ofMsg w = ofMsg v ++ [bv z] := by simp [ofMsg, hw]
      simp [this, hv, hm, hz]
    refine WP.spec_mono (copies_spec _ _ _ (by rw [ln e]; simp; scalar_tac)) fun r hr => ?_
    simp [hr, e]
  · step as ⟨v, hv⟩
    refine WP.spec_mono (copies_spec _ _ _ (by rw [ln hv]; simp [hm]; scalar_tac)) fun r hr => ?_
    simp [hr, hv, hm]

theorem inputs_spec (pw : Option V) (hn : cx.s.n_main.val ≤ 1024) : victim.inputs cx pw ⦃ r =>
    r.val.map (·.val.length) = List.replicate cx.s.n_main.val ((pw.map bv).elim 0 List.length) ⦄ := by
  have k : ∀ {r : RMsg} {n b}, ofMsg r = List.replicate n b →
      r.val.map (·.val.length) = List.replicate n b.length := fun e => by
    have := congrArg (List.map List.length) e
    simpa [ofMsg, bytesV, Function.comp_def] using this
  unfold victim.inputs
  cases pw with
  | none =>
    step as ⟨s, hs⟩
    refine WP.spec_mono (copies_spec _ _ _ (by simp; scalar_tac)) fun r hr => ?_
    rw [k (by simpa [ofMsg] using hr)]; simp [hs, bytesV]
  | some x =>
    refine WP.spec_mono (copies_spec _ _ _ (by simp; scalar_tac)) fun r hr => ?_
    rw [k (by simpa [ofMsg] using hr)]; simp [bytesV]

/-- The state after a load. -/
def Loaded (S : Scheme Bytes (fun _ => Block) ℕ) (s : victim.Held) (k : Option keygen.Key) (ck : Option S.CK)
    (t : victim.Held) : Prop :=
  t.pw = s.pw ∧ t.sessions = s.sessions ∧ t.starts = s.starts ∧
    t.loads.val = s.loads.val + 1 ∧ Ok t.keys ∧ Ok t.valid ∧
    (∀ y, lookB t.keys y = if y = num s.loads.val then k.or (lookB s.keys y) else lookB s.keys y) ∧
    ∀ y, (lookB t.valid y).isSome ↔ ((lookB s.valid y).isSome ∨ ck.map S.cref = some y)

/-- The state after session `j` is set to `d` and the count to `n`. -/
def Stored (s : victim.Held) (j : Bytes) (d : Option dummy.Dummy) (n : ℕ) (t : victim.Held) : Prop :=
  t.pw = s.pw ∧ t.keys = s.keys ∧ t.loads = s.loads ∧ t.valid = s.valid ∧ t.starts.val = n ∧
    Ok t.sessions ∧ ∀ y, lookB t.sessions y = if y = j then some d else lookB s.sessions y

def Bumped (s t : victim.Held) : Prop := ∃ i : U128, i.val = s.starts.val + 1 ∧ t = { s with starts := i }

variable (O : Bytes → Block) (s : victim.Held) (m : RMsg)

theorem ready_srv (op : U8) (h : op.val ≤ 10) (hm : m.val.length < 2 ^ 31) :
    @victim.ready (Hasher.oracle O) cx s op m ⦃ o => ∃ a, o = (.Passing s, .Ask a) ∧ ofMsg a = [op.bv] :: ofMsg m ⦄ := by
  unfold victim.ready
  rw [if_pos (by scalar_tac)]
  step as ⟨v, hv⟩
  exact ⟨_, rfl, by simpa using hv⟩

theorem ready_set {x} (hm : ofMsg m = [x]) : @victim.ready (Hasher.oracle O) cx s 11#u8 m ⦃ o =>
    Ret (fun t => ∃ v, bv v = x ∧ t = { s with pw := s.pw.or (some v) }) {} o ⦄ := by
  obtain ⟨a, e, rfl⟩ := one_of hm
  unfold victim.ready victim.enrol
  rw [if_neg (by decide), if_pos rfl]
  rcases hp : s.pw with _ | p
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    step as ⟨v, hv⟩
    simp only [clone_eq, bind_tc_ok]
    refine WP.spec_mono (nothing_spec _) ?_
    rintro _ ⟨_, r, rfl, hr, rfl⟩
    exact ⟨_, _, rfl, hr, a, rfl, by simp [hv, e]⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    refine WP.spec_mono (nothing_spec _) ?_
    rintro _ ⟨_, r, rfl, hr, rfl⟩
    exact ⟨_, _, rfl, hr, a, rfl, by rw [Option.some_or, ← hp]⟩

theorem ready_uses (op : U8) (h : 12 ≤ op.val ∧ op.val ≤ 14) {i t} (hm : ofMsg m = [i, t])
    (hn : cx.s.n_main.val ≤ 1024) : @victim.ready (Hasher.oracle O) cx s op m ⦃ o => s.pw.elim (Ret (· = s) {} o) fun x =>
      ∃ a, o = (.Passing s, .Ask a) ∧ ofMsg a =
        if op = 12#u8 then [[6], i, t, bv x] else if op = 13#u8 then
          [8] :: i :: t :: [0] :: List.replicate cx.s.n_main.val (bv x)
        else [9] :: i :: t :: List.replicate cx.s.n_main.val (bv x) ⦄ := by
  unfold victim.ready victim.uses
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]
  rcases s.pw with _ | x
  · exact nothing_spec s
  · step with on_password_spec op m _ hm hn as ⟨a, ha⟩
    exact ⟨a, rfl, by rwa [bs_deref] at ha⟩

theorem ready_full {pk ref} (hm : ofMsg m = pk :: Option.toList ref) (ho : Ok s.keys ∧ Ok s.valid)
    (h : s.loads.val < 2 ^ 127) : @victim.ready (Hasher.oracle O) cx s 15#u8 m ⦃ o => ∃ k ck,
      (S.validate pk ref).eval O = PMF.pure (0, ck) ∧ Option.Rel K.Key k ck ∧
      Ret (Loaded S s k ck) { leak := [0], a := ck.map S.cref } o ⦄ := by
  unfold victim.ready
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have : @victim.full (Hasher.oracle O) cx m ⦃ k => ∃ ck, (S.validate pk ref).eval O = PMF.pure (0, ck) ∧
      Option.Rel K.Key k ck ⦄ := by
    unfold victim.full
    cases ref with
    | none =>
      obtain ⟨a, e, rfl⟩ := one_of hm
      dsimp only
      rw [if_pos (by scalar_tac)]
      step as ⟨v, hv⟩
      obtain rfl : v = a := by simp [hv, e]
      exact bs_deref v ▸ K.load O _
    | some r =>
      obtain ⟨a, b, e, rfl, rfl⟩ := pair_of hm
      dsimp only
      rw [if_neg (by scalar_tac)]
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      obtain rfl : v = a := by simp [hv, e]
      obtain rfl : w = b := by simp [hw, e]
      exact bs_deref v ▸ bs_deref w ▸ K.vet O _ _
  step with this as ⟨ck, k, h1, h2⟩
  exact WP.spec_mono (loaded_spec K s k ck h2 ho h) fun o x => ⟨k, ck, h1, h2, x⟩

theorem ready_short {sh ref} (hm : ofMsg m = [sh, ref]) (ho : Ok s.keys ∧ Ok s.valid)
    (h : s.loads.val < 2 ^ 127) : @victim.ready (Hasher.oracle O) cx s 16#u8 m ⦃ o =>
      if (lookB s.valid ref).isSome then ∃ k ck,
        (S.stored sh ref).eval O = PMF.pure (0, ck) ∧ Option.Rel K.Key k ck ∧
        Ret (Loaded S s k ck) { leak := [0], a := ck.map S.cref } o
      else Ret (Loaded S s none none) {} o ⦄ := by
  obtain ⟨a, b, e, rfl, rfl⟩ := pair_of hm
  unfold victim.ready victim.short
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  step as ⟨v, hv⟩
  obtain rfl : v = b := by simp [hv, e]
  step with member_spec as ⟨x, hx⟩
  rw [bs_deref] at hx
  rw [← hx]
  cases x
  · refine WP.spec_mono (refused_spec s _ [] rfl h) ?_
    rintro _ ⟨_, r, rfl, hr, i, hi, rfl⟩
    exact ⟨_, _, rfl, hr, rfl, rfl, rfl, hi, ho.1, ho.2, by simp, by simp⟩
  · simp only [if_true]
    step as ⟨w, hw⟩
    obtain rfl : w = a := by simp [hw, e]
    step with K.stored O as ⟨ck, k, h1, h2⟩
    rw [bs_deref, bs_deref] at h1
    exact WP.spec_mono (loaded_spec K s k ck h2 ho h) fun o x => ⟨k, ck, h1, h2, x⟩

theorem ready_start_none {i t} (hm : ofMsg m = [i, t]) (h : s.starts.val < 2 ^ 127)
    (hk : lookB s.keys i = none) : @victim.ready (Hasher.oracle O) cx s 17#u8 m ⦃ o => Ret (Bumped s) {} o ⦄ := by
  obtain ⟨a, b, e, rfl, rfl⟩ := pair_of hm
  unfold victim.ready victim.start victim.prepared
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]
  simp only [bind_assoc_eq]
  step as ⟨v, hv⟩
  obtain rfl : v = a := by simp [hv, e]
  step with getB as ⟨o, ho⟩
  obtain rfl : o = none := (show o = lookB s.keys (bv v) from bs_deref v ▸ ho).trans hk
  simp only [bind_tc_ok]; exact unstarted_spec s _ [] rfl h

theorem ready_start {i t} (hm : ofMsg m = [i, t]) (h : s.starts.val < 2 ^ 127) {k ck}
    (hl : lookB s.keys i = some k) (hk : K.Key k ck) :
    @victim.ready (Hasher.oracle O) cx s 17#u8 m ⦃ o =>
      let start := (X.start ck t (List.replicate S.nOut ((s.pw.map bv).elim 0 List.length))).eval O
      (start = PMF.pure (0, none) ∧ Ret (Bumped s) { leak := [0] } o) ∨
        ∃ tw x, K.Tw tw t x ∧ start = triesLaw (K.att O ck t x) 32 ∧
          o = (.Trying s m tw 0#u32, .Draw 0#usize true) ⦄ := by
  obtain ⟨a, b, e, rfl, rfl⟩ := pair_of hm
  unfold victim.ready victim.start victim.prepared
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]
  simp only [bind_assoc_eq]
  step as ⟨v, hv⟩
  obtain rfl : v = a := by simp [hv, e]
  step with getB as ⟨o, ho⟩
  obtain rfl : o = some k := (show o = lookB s.keys (bv v) from bs_deref v ▸ ho).trans hl
  simp only [bind_assoc_eq]
  step as ⟨w, hw⟩
  obtain rfl : w = b := by simp [hw, e]
  step with inputs_spec s.pw (K.nOut.1 ▸ K.nOut.2) as ⟨x, hx⟩
  step with K.prepare O k ck w.deref x.deref 0#usize hk (Nat.zero_le _) as ⟨r, hr⟩
  have hr' := hr
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, dval, bs_deref, hx,
    ← K.nOut.1] at hr'
  rcases r with _ | tw
  · step as ⟨z, hz⟩
    exact WP.spec_mono (unstarted_spec s z [0] hz h) fun o y => .inl ⟨hr', y⟩
  · obtain ⟨y, h1, -, h2⟩ := hr'
    simp only [WP.spec_ok]
    exact .inr ⟨tw, y, h1, h2, rfl⟩

theorem trying_spec {i t} (hm : ofMsg m = [i, t]) (h : s.starts.val < 2 ^ 127) (hs : Ok s.sessions)
    (tw) (a : U32) (ha : a.val < 32) {Φ : Option (V × dummy.Dummy) → Prop}
    (h0 : lookB s.keys i = none → Φ none) (hb : ∀ k info, lookB s.keys i = some k → bs info = t →
      @dummy.blind (Hasher.oracle O) cx k info tw ⦃ r => Φ r ⦄) :
    @victim.trying (Hasher.oracle O) cx s m tw a ⦃ o => ∃ r, Φ r ∧ match r with
      | some x => Ret (Stored s (num s.starts.val) (some x.2) (s.starts.val + 1))
          { leak := [a.val + 1], a := some (bv x.1) } o
      | none => if a.val + 1 < 32 then ∃ b : U32, b.val = a.val + 1 ∧
          o = (.Trying s m tw b, .Draw 0#usize true) else Ret (Bumped s) { leak := [32] } o ⦄ := by
  obtain ⟨x, y, e, rfl, rfl⟩ := pair_of hm
  have : @victim.attempt (Hasher.oracle O) cx s m tw ⦃ r => Φ r ⦄ := by
    unfold victim.attempt
    step as ⟨v, hv⟩
    obtain rfl : v = x := by simp [hv, e]
    step with getB as ⟨o, ho⟩
    replace ho : o = lookB s.keys (bv v) := bs_deref v ▸ ho
    rcases o with _ | k
    · simpa using h0 ho.symm
    step as ⟨w, hw⟩
    obtain rfl : w = y := by simp [hw, e]
    exact hb k _ ho.symm (bs_deref _)
  have cast : ∀ b : U32, b.val ≤ 32 → U8.bv (UScalar.cast .U8 b) = BitVec.ofNat 8 b.val := fun b hb => by
    apply BitVec.eq_of_toNat_eq; simp [UScalar.cast_val_eq]
  unfold victim.trying
  step with this as ⟨r, hr⟩
  rcases r with _ | ⟨req, d⟩
  · step as ⟨b, hb⟩
    simp only [bind_tc_ok, params.MAX_BLIND_ATTEMPTS]
    split
    · simp only [WP.spec_ok]
      exact ⟨none, hr, by rw [if_pos (by scalar_tac)]; exact ⟨b, hb, rfl⟩⟩
    · step as ⟨c, hc⟩
      step as ⟨z, hz⟩
      have hb' : b.val = 32 := by scalar_tac
      refine WP.spec_mono (unstarted_spec s z [32] (by rw [hz, hc, cast b hb'.le, hb']; rfl) h)
        fun o y => ⟨none, hr, by rw [if_neg (by scalar_tac)]; exact y⟩
  · step as ⟨n, hn⟩
    step with setB _ _ _ hs as ⟨u, u1, u2⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨z, hz⟩
    step as ⟨r, hr'⟩
    refine ⟨_, hr, _, _, rfl, ?_, rfl, rfl, rfl, rfl, hj, u1, fun y => ?_⟩
    · rw [hr', reply_enc]
      rw [hc, cast b (by omega), hb] at hz
      simp [Layer.str, show bytesV z.val = _ from hz]
    · rw [u2, show bytesV n.val = _ from hn]

theorem ready_finish {j r} (hm : ofMsg m = [j, r]) {Φ : alloc.vec.Vec U32 → Prop} (hp : @dummy.pick (Hasher.oracle O) cx ⦃ x => Φ x ⦄) :
    @victim.ready (Hasher.oracle O) cx s 18#u8 m ⦃ o => match lookB s.sessions j with
      | none => Ret (· = s) {} o
      | some none => Ret (· = s) { leak := [0] } o
      | some (some _) => ∃ x, Φ x ∧ o = (.Picked s m x, .Draw 0#usize true) ⦄ := by
  obtain ⟨a, b, e, rfl, rfl⟩ := pair_of hm
  unfold victim.ready victim.finish
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]
  step as ⟨v, hv⟩
  obtain rfl : v = a := by simp [hv, e]
  step with status_spec as ⟨x, hx⟩
  replace hx : x.val = (lookB s.sessions (bv v)).elim 0 fun o => if o.isSome then 2 else 1 := bs_deref v ▸ hx
  rcases hl : lookB s.sessions (bv v) with _ | _ | d <;> simp only [hl, Option.elim, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, if_true, if_false] at hx
  · obtain rfl : x = 0#u8 := UScalar.eq_of_val_eq hx
    exact nothing_spec s
  · obtain rfl : x = 1#u8 := UScalar.eq_of_val_eq hx
    rw [if_neg (by decide), if_pos rfl]
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    exact ⟨_, _, rfl, by rw [hy, reply_enc]; simp [Layer.str, show bytesV z.val = _ from hz], rfl⟩
  · obtain rfl : x = 2#u8 := UScalar.eq_of_val_eq hx
    rw [if_neg (by decide), if_neg (by decide)]
    step with hp as ⟨y, hy⟩
    exact ⟨y, hy, rfl⟩

theorem picked_spec {j r} (hm : ofMsg m = [j, r]) (hs : Ok s.sessions) (src) {Φ : Bool → Prop}
    (h0 : (lookB s.sessions j).join = none → Φ false)
    (hb : ∀ d resp, lookB s.sessions j = some (some d) → bs resp = r →
      @dummy.accepts (Hasher.oracle O) cx d src resp ⦃ b => Φ b ⦄) :
    @victim.picked (Hasher.oracle O) cx s m src ⦃ o => ∃ b, Φ b ∧ Ret (Stored s j none s.starts.val)
      { leak := [0], outs := if b then some [] else none } o ⦄ := by
  obtain ⟨x, y, e, rfl, rfl⟩ := pair_of hm
  have : @victim.verdict (Hasher.oracle O) cx s m src ⦃ b => Φ b ⦄ := by
    unfold victim.verdict
    step as ⟨v, hv⟩
    obtain rfl : v = x := by simp [hv, e]
    step with getB as ⟨o, ho⟩
    replace ho : o = lookB s.sessions (bv v) := bs_deref v ▸ ho
    rcases o with _ | _ | d
    · simpa using h0 (by rw [← ho]; rfl)
    · simpa using h0 (by rw [← ho]; rfl)
    step as ⟨w, hw⟩
    obtain rfl : w = y := by simp [hw, e]
    exact hb d _ ho.symm (bs_deref _)
  unfold victim.picked
  step with this as ⟨b, hb'⟩
  step as ⟨v, hv⟩
  obtain rfl : v = x := by simp [hv, e]
  simp only [clone_eq, bind_tc_ok]
  step with setB _ _ _ hs as ⟨u, u1, u2⟩
  step as ⟨z, hz⟩
  step as ⟨r, hr⟩
  have hr' : ofMsg r = [[0], [0, 0, 0, 0], [], []] := by
    rw [hr]; simp [Layer.str, show bytesV z.val = _ from hz, flag]
  cases b
  · simp only [Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨_, hb', _, _, rfl, hr', rfl, rfl, rfl, rfl, rfl, u1, u2⟩
  · simp only [if_true]
    step as ⟨a, ha⟩
    have hl : r.val.length = 4 := by simpa [ofMsg] using congrArg List.length hr'
    step with with_outs_spec r a hr' (by rw [hl, show a.val.length = 0 by rw [ha]; simp]; exact (by decide : 4 ≤ 2 ^ 32 - 1).trans Usize.cMax_bound_concrete.1) as ⟨w, hw⟩
    exact ⟨_, hb', _, _, rfl, by rw [hw]; simp [ha]; rfl, rfl, rfl, rfl, rfl, rfl, u1, u2⟩

theorem ready_end : @victim.ready (Hasher.oracle O) cx s 255#u8 m ⦃ o => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = [] ⦄ := by
  unfold victim.ready
  iterate 7 rw [if_neg (by decide)]
  simp only [WP.spec_ok]
  exact ⟨_, rfl, rfl⟩

end Sylvanite.Impl.Victim
