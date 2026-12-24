import Refine.GyreHelpedBatch.Witness.HashedWon
import Refine.GyreHelpedBatch.Proof.Play.All
/-! # Requests to the crate's parties, and signers that take and answer -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg KeyDone DrawsKey Off relayKey Fix)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok calm_off cooked nothing tables_support)
variable {c : Scene} {key : Keys c} {g : (z : Point) → z.V} {ω : Table c.p lock} {st st' : State c} {r : Run c.p} {pk : Rho × Vec 6 Fq}

/-- A request to the crate, and whether it was answered. -/
def code (a : Ask c) (h : ∀ mv, a ≠ .model mv := by nofun) : Query c := .inl ⟨a, fun mv e => absurd e (h mv)⟩
def answered : (q : Query c) → q.Reply → Prop
  | .inl ⟨.start .., _⟩, v => v.isSome
  | .inl ⟨.enrol .., _⟩, v => v = true
  | .inl ⟨.model _, _⟩, _ | .inr _, _ => True
  | .inl ⟨.round .., _⟩, v | .inl ⟨.handOff .., _⟩, v | .inl ⟨.nonce .., _⟩, v | .inl ⟨.take .., _⟩, v | .inl ⟨.round1 .., _⟩, v
  | .inl ⟨.round2 .., _⟩, v | .inl ⟨.round3 .., _⟩, v => v.isOk
/-- The requests in turn, and whether all were answered. -/
def asks : List (Query c) → Asks c Prop
  | [] => pure True
  | q :: l => do let v ← call (R := Query.Reply) q; let p ← asks l; pure (answered q v ∧ p)
variable (key g ω) in
/-- Requests of the kind `K`, all answered, lead from `st` to a state that meets `B`. -/
def Reaches (K : Query c → Prop) (st : State c) (B : State c → Prop) : Prop :=
  ∃ l P st', (∀ q ∈ l, K q) ∧ (asks l).serve (host key g ω) st = pure (P, st') ∧ P ∧ B st'
variable {K : Query c → Prop} {A B : State c → Prop}
theorem Reaches.here (h : B st) : Reaches key g ω K st B := ⟨[], True, st, nofun, rfl, trivial, h⟩
theorem Reaches.cons {q v} (k : K q) (e : host key g ω q st = pure (v, st')) (a : answered q v) (h : Reaches key g ω K st' B) :
    Reaches key g ω K st B := by
  obtain ⟨l, P, s, h1, h2, h3, h4⟩ := h
  refine ⟨q :: l, answered q v ∧ P, s, List.forall_mem_cons.2 ⟨k, h1⟩, ?_, ⟨a, h3⟩, h4⟩
  rw [asks, serve_bind', serve_call, e, pure_bind, serve_bind', h2, pure_bind, serve_ret]
theorem Reaches.trans (h : Reaches key g ω K st A) (h' : ∀ s, A s → Reaches key g ω K s B) : Reaches key g ω K st B := by
  obtain ⟨l, P, s, h1, h2, h3, h4⟩ := h
  obtain ⟨l', P', s', h1', h2', h3', h4'⟩ := h' s h4
  have e (l : List (Query c)) : asks (l ++ l') = asks l >>= fun p => (p ∧ ·) <$> asks l' := by
    induction l with
    | nil => simp [asks]
    | cons q l ih => simp only [List.cons_append, asks, ih, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, and_assoc]
  refine ⟨l ++ l', P ∧ P', s', List.forall_mem_append.2 ⟨h1, h1'⟩, ?_, ⟨h3, h3'⟩, h4'⟩
  rw [e, serve_bind', h2, pure_bind, map_eq_pure_bind, serve_bind', h2', pure_bind, serve_ret]
theorem Reaches.each {n : ℕ} (I : ℕ → State c → Prop) (h : ∀ j : Fin n, ∀ s, I j s → Reaches key g ω K s (I (j + 1))) (h0 : I 0 st) :
    Reaches key g ω K st (I n) := by
  have (m) (hm : m ≤ n) : Reaches key g ω K st (I m) := by
    induction m with
    | zero => exact .here h0
    | succ m ih => exact (ih (by omega)).trans (h ⟨m, hm⟩)
  exact this n le_rfl
theorem perform_ok {a h v note y x} (e : @act c key (calls (oraclesOf g)) ω st.record h a st.code = ok (y, x)) :
    perform key g ω a h v st note = (y.getD v, note (y.getD v) x { st with code := x }) := by
  rw [perform, some?_ok e]
/-- A relayed key generation, and then such requests. -/
theorem can_reach {k} (hk : DrawsKey ((Play.Witness.own c).lanes ω 1 r (.inr ()) 1) k) (h : ∀ s E, KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k E s →
    Reaches key g ω K { first with record := s } B) : ∃ l y, (∀ q ∈ l, K q) ∧ Can y (sample (tables c.p lock) >>= fun ω =>
      aside Oracle.law ((relay c r >>= fun _ => asks l).serve (host key g ω) first)) ∧ y.1 ∧ B y.2 := by
  obtain ⟨⟨E, s⟩, ⟨done, e⟩, -, can⟩ := can_aside (β := Prop × State c) calm_ok (key_made (key := key) (g := g) r hk)
  obtain ⟨l, P, s', h1, h2, h3, h4⟩ := h _ _ done
  refine ⟨l, (P, s'), h1, Can.bind (.sample (tables_support ω)) ?_, h3, h4⟩
  have := can (fun y => (asks l).serve (host key g ω) y.2) (P, s') (by dsimp only at e ⊢; rw [e]; exact h2)
  exact (serve_bind' (host key g ω) (relay c r) (fun _ => asks l) first).symm ▸ this

/-! ## One signer -/
variable (g r pk) in
/-- The crate's signer of holder `i` stands for `s`. -/
def Has (st : State c) (i : Fin c.N) (s : Signer (c.setting r pk)) : Prop :=
  ∃ pub y, st.code.signers i r = some (pub, y) ∧ IsPublic pub (c.setting r pk) ∧ IsSigner (oraclesOf g) y s
/-- The state after a call of signer `i`: the record, the flags, the helpers and the other signers stay. -/
structure Beside (i : Fin c.N) (st st' : State c) : Prop where
  record : st'.record = st.record
  flags : (st'.failed ↔ st.failed) ∧ (st'.void ↔ st.void)
  procs : st'.code.procs = st.code.procs
  others : ∀ j ≠ i, st'.code.signers j = st.code.signers j
  counts : st'.helpers ≤ st.helpers + 1 ∧ st'.nonces ≤ st.nonces + 1
  logs : st.taken ⊆ st'.taken ∧ st.answered ⊆ st'.answered
variable [Wide] {i : Fin c.N} {s : Signer (c.setting r pk)}
theorem enrols (hi : i ∉ c.Cs) (no : st.code.signers i r = none) {share} (hk : holderKey GyreHelped.expand slots ω st.record i r = some (share, pk))
    (hp : ∃ pub, IsPublic pub (c.setting r pk)) (few : st.helpers < 2 ^ 255) : ∃ st' s, host key g ω (code (.enrol i r)) st = pure (true, st') ∧
      Beside i st st' ∧ Has g r pk st' i s ∧ s.key.me = i ∧ s.key.helper = (fun a => ofFn (key r (.inr i) (.inl a))) ∧ s.nonces = [] ∧ s.held = [] ∧ s.issued = 0 := by
  obtain ⟨pub, e, hp'⟩ := some?_exists hp
  obtain ⟨σ, eσ⟩ := (columns (c.setting r pk) 0).2.2 ⟨i, 0, 0, ω.key r i, fun a => ofFn (key r (.inr i) (.inr a)),
    fun a => ofFn (key r (.inr i) (.inl a))⟩ share
  obtain ⟨sk, h1, y, hy⟩ := some?_exists (R := fun sk => ∃ y : HolderKey (c.setting r pk), IsHolderKey sk y ∧ y.me = i ∧ y.share = share ∧
      y.K = ω.key r i ∧ y.holder = (fun a => ofFn (key r (.inr i) (.inr a))) ∧ y.helper = fun a => ofFn (key r (.inr i) (.inl a))) (by
    obtain ⟨sk, hsk⟩ := exists_holderKey (P := c.setting r pk) ⟨i, share.1, σ, ω.key r i, fun a => ofFn (key r (.inr i) (.inr a)),
      fun a => ofFn (key r (.inr i) (.inl a))⟩ (fun _ => List.length_ofFn) fun _ => List.length_ofFn
    exact ⟨sk, _, hsk, rfl, eσ, rfl, rfl, rfl⟩)
  obtain ⟨w, run, hw⟩ := WP.spec_imp_exists (((@signs _ (oraclesOf g).ext _ _ pub (plays_ext _) hp').1 sk y hy.1).1)
  have e1 : @act c key (calls (oraclesOf g)) ω st.record .plain (.enrol i r) st.code =
      ok (none, { st.code with signers := update st.code.signers i (update (st.code.signers i) r (some (pub, w))) }) := by
    simp only [act, hk, need, bind_tc_ok, Std.uncurry, e, h1, run]
  unfold code
  rw [host, if_neg (by simp only [hi, no, hk, not_le.2 few]; simp), perform_ok e1]
  refine ⟨_, _, rfl,
    ⟨rfl, ⟨.rfl, by simp⟩, rfl, fun j hj => update_of_ne hj _ _, ⟨by dsimp only; split_ifs <;> omega, Nat.le_succ _⟩, List.Subset.refl _, List.Subset.refl _⟩,
    ⟨pub, w, by simp, hp', hw⟩, hy.2.1, hy.2.2.2.2.2, rfl, rfl, rfl⟩
theorem draws (h : Has g r pk st i s) (h1 : s.nonces = []) (h2 : s.issued = 0) (few : st.nonces < 2 ^ 255) : ∃ st' v seed,
    host key g ω (code (.nonce i r)) st = pure (.ok v, st') ∧ Beside i st st' ∧ Has g r pk st' i (s.nonce (oraclesOf g) seed).2 := by
  obtain ⟨pub, y, e, hp, hy⟩ := h
  have l : y.nonces.val.length = s.nonces.length := by simpa using congrArg List.length hy.nonces
  have n := hy.issued
  obtain ⟨v, y', run, -, hw⟩ := @nonce_runs _ (oraclesOf g).ext _ _ pub y s (plays_ext _) hp hy
    (arr 32#usize (c.seed (.inr st.nonces))) (by simp [h1, GyreHelped.Small]) (by rw [h2]; norm_num)
  have e1 : @act c key (calls (oraclesOf g)) ω st.record (.nonce ([], []) st.nonces) (.nonce i r) st.code =
      ok (some (.ok (bytes v.val)), { st.code with signers := update st.code.signers i (update (st.code.signers i) r (some (pub, y'))) }) := by
    simp only [act, e]; erw [run]; simp [sent]
  unfold code
  rw [host, e, ofParty, if_neg (not_not.2 trivial), if_pos ⟨by simp [GyreHelped.Small, l, h1], by rw [n, h2]; norm_num, few⟩, perform_ok e1]
  refine ⟨_, _, _, rfl,
    ⟨rfl, ⟨.rfl, .rfl⟩, rfl, fun j hj => update_of_ne hj _ _, ⟨Nat.le_succ _, le_rfl⟩, List.Subset.refl _, List.Subset.refl _⟩, pub, y', by simp, hp, hw⟩
omit [Wide] in
theorem stored_eq {P : Setting} {x : sign.Attempt} {a : Attempt P} (h : IsShare x.share a) : stored x = (a.id, a.S.map Fin.val) := by
  obtain ⟨⟨l, u, v⟩, S, d, sh⟩ := a
  obtain ⟨⟨h1, h2, h3⟩, h4, -⟩ := h
  dsimp only at h1 h2 h3 h4
  rw [stored, h2, h3, h4, Rust.fixed, h1, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]
  exact congrArg (fun y => ((y, u, v), _)) (List.ofFn_injective (ofFn_fix _ _ List.length_ofFn))
theorem takes (h : Has g r pk st i s) (h1 : s.held = []) {b : Bytes} (hb : GyreHelped.Small b) {n} (ok' : (s.take (oraclesOf g) b).1 = .ok n) : ∃ st' v,
    host key g ω (code (.take i r b)) st = pure (.ok v, st') ∧ Beside i st st' ∧ Has g r pk st' i (s.take (oraclesOf g) b).2 ∧
      ∀ a ∈ (s.take (oraclesOf g) b).2.held, (r, a.1.id, a.1.S.map Fin.val) ∈ st'.taken := by
  obtain ⟨pub, y, e, hp, hy⟩ := h
  have l := hy.held.length_eq
  obtain ⟨u, e2, rfl, sm⟩ := slice?_small hb
  obtain ⟨⟨v, y'⟩, run, gives, hw⟩ := WP.spec_imp_exists ((((@signs _ (oraclesOf g).ext _ _ pub (plays_ext _) hp).2 y s hy).2.2.2 u sm).1
    (by simp [h1, GyreHelped.Small]))
  rw [ok'] at gives
  obtain ⟨m, rfl⟩ : ∃ m, v = .Ok m := by cases v with | Ok m => exact ⟨m, rfl⟩ | Err _ => exact gives.elim
  have e1 : @act c key (calls (oraclesOf g)) ω st.record .plain (.take i r (bytes u.val)) st.code =
      ok (some (.ok (le 8 m.val)), { st.code with signers := update st.code.signers i (update (st.code.signers i) r (some (pub, y'))) }) := by
    simp only [act, e, e2, need, bind_tc_ok]; erw [run]; simp [sent]
  unfold code
  rw [host, e, ofParty, if_neg (not_not.2 hb), if_pos (by simp [GyreHelped.Small, l, h1]), perform_ok e1]
  refine ⟨_, _, rfl,
    ⟨rfl, ⟨.rfl, .rfl⟩, rfl, fun j hj => update_of_ne hj _ _, ⟨Nat.le_succ _, Nat.le_succ _⟩, List.subset_append_left _ _, List.Subset.refl _⟩,
    ⟨pub, y', by simp, hp, hw⟩, fun a ha => List.mem_append_right _ ?_⟩
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem ha
  have l' := hw.held.length_eq
  have at' := ((List.forall₂_iff_get.1 hw.held).2 j (by omega) lt).share
  simp only [update_self, Option.elim_some, List.mem_map]
  exact ⟨_, List.get_mem _ ⟨j, by omega⟩, congrArg (r, ·) (stored_eq at')⟩
theorem answers (h : Has g r pk st i s) {msg : Bytes} (hm : msg.length < 2 ^ 31) {n a} (at' : s.held[s.place n]? = some (a, .held)) : ∃ st' v,
    host key g ω (code (.round1 i r msg (request1 (n, msg)))) st = pure (.ok v, st') ∧ Beside i st st' ∧ (i, r, n, msg) ∈ st'.answered := by
  obtain ⟨pub, y, e, hp, hy⟩ := h
  have s1 : GyreHelped.Small msg ∧ GyreHelped.Small (request1 (n, msg)) := by
    simp only [GyreHelped.Small, request1, List.length_append, Name.bytes_length, le_length]; omega
  obtain ⟨u, e2, eu, sm⟩ := slice?_small s1.2
  obtain ⟨m, e3, em, -⟩ := slice?_small s1.1
  have rd := read_enc (enc := request1) (x := (n, msg)) fun _ => request1_inj
  obtain ⟨⟨v, y'⟩, run, gives, -⟩ := WP.spec_imp_exists ((((@signs _ (oraclesOf g).ext _ _ pub (plays_ext _) hp).2 y s hy).2.2.2 u sm).2.1 m)
  simp only [eu, em, Signer.round1, rd, ne_eq, not_true, if_false, at'] at gives
  obtain ⟨o, rfl⟩ : ∃ o, v = .Ok o := by cases v with | Ok m => exact ⟨m, rfl⟩ | Err _ => exact gives.elim
  have e1 : @act c key (calls (oraclesOf g)) ω st.record .plain (.round1 i r msg (request1 (n, msg))) st.code =
      ok (some (.ok (bytes o.val)), { st.code with signers := update st.code.signers i (update (st.code.signers i) r (some (pub, y'))) }) := by
    simp only [act, e, e2, e3, need, bind_tc_ok]; erw [run]; simp [sent]
  unfold code
  rw [host, e, ofParty, if_neg (not_not.2 s1), if_pos trivial, perform_ok e1]
  simp only [Option.getD_some, rd]
  refine ⟨_, _, rfl,
    ⟨rfl, ⟨.rfl, .rfl⟩, rfl, fun j hj => update_of_ne hj _ _, ⟨Nat.le_succ _, Nat.le_succ _⟩, List.Subset.refl _, List.subset_cons_self _ _⟩,
    List.mem_cons_self⟩

/-! ## A request for group 0, the first `T` holders and all helpers -/
omit [Wide]
def upTo (n : ℕ) : List Fq := (List.range n).map Nat.cast
theorem upTo_facts {n : ℕ} (h : n ≤ 1024) : (upTo n).length = n ∧ (upTo n).Nodup ∧ (∀ x ∈ upTo n, x.val < n) ∧ (upTo n).map ZMod.val = List.range n := by
  have v {a : ℕ} (ha : a < n) : (a : Fq).val = a := ZMod.val_cast_of_lt ((ha.trans_le h).trans (by decide))
  refine ⟨by simp [upTo], List.nodup_range.map_on fun a ha b hb e => ?_, fun x hx => ?_, ?_⟩
  · rw [← v (List.mem_range.1 ha), e, v (List.mem_range.1 hb)]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [v (List.mem_range.1 ha)]; exact List.mem_range.1 ha
  · rw [upTo, List.map_map]; exact (List.map_congr_left fun a ha => v (List.mem_range.1 ha)).trans (List.map_id _)
def wanted (ν : ℕ → Bytes) : GyreHelped.Request := ⟨[0], upTo c.T, (List.range c.T).map ν, c.l, upTo c.M⟩
theorem wanted_facts {ν : ℕ → Bytes} (hν : ∀ p, (ν p).length = 64) : (wanted (c := c) ν).Fits ∧ (wanted (c := c) ν).Rules (c.setting r pk) ∧
    ((wanted (c := c) ν).S (c.setting r pk)).map Fin.val = List.range c.T ∧ ((wanted (c := c) ν).A (c.setting r pk)).map Fin.val = List.range c.M ∧
    (wanted (c := c) ν).bytes.length < 2 ^ 20 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2⟩, -⟩ := c.valid
  obtain ⟨s1, s2, s3, s4⟩ := upTo_facts (n := c.T) (by omega)
  obtain ⟨m1, m2, m3, m4⟩ := upTo_facts (n := c.M) (by omega)
  have rules : (wanted (c := c) ν).Rules (c.setting r pk) := ⟨by simp [wanted], by simp [wanted], s1, s2, fun j hj => (s3 j hj).trans_le a2,
    by simp [wanted, s1], rfl, m2, m3, by show c.h + c.k - 1 + c.h + c.l - 1 < (upTo c.M).length; omega,
    by show c.M + c.h < 2 * (upTo c.M).length; omega⟩
  refine ⟨⟨by simp [wanted], by simp [wanted, s1]; omega, by simp [wanted, m1]; omega, by simp [wanted]; omega, by simp [wanted, s1],
    fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact hν p⟩, rules, rules.facts.1.trans s4, rules.facts.2.1.trans m4, ?_⟩
  have : (((List.range c.T).map ν).map List.length).sum = c.T * 64 := by
    rw [List.map_map, List.map_congr_left (f := List.length ∘ ν) (g := fun _ => 64) fun p _ => hν p]; simp
  simp only [GyreHelped.Request.bytes, wanted, List.length_append, wire_length, le_length, s1, m1, List.length_flatten, this, List.length_singleton]
  omega
variable (key g r pk) in
/-- The message of a take for holder `i`, with the MACs that the keys and the function give. -/
def offered (ν : ℕ → Bytes) (rid : Bytes) (lane : Fin 1 → Fin c.k → Lane) (i : Fin c.N) : Bytes :=
  (wanted (c := c) ν).bytes ++ rid ++ shownBytes lane ++ xorAll (((wanted (c := c) ν).A (c.setting r pk)).map fun a =>
    GyreHelped.mac (oraclesOf g) (ofFn (key r (.inr i) (.inl a))) a i (labelOf (oraclesOf g) (c.setting r pk) rid (wanted (c := c) ν) (shownBytes lane)))
theorem offered_taken {ν : ℕ → Bytes} (hν : ∀ p, (ν p).length = 64) {rid : Bytes} (hr : rid.length = 64) (lane : Fin 1 → Fin c.k → Lane)
    (hT : i.val < c.T) (me : s.key.me = i) (hk : s.key.helper = fun a => ofFn (key r (.inr i) (.inl a))) (hn : s.nonces = [ν i]) :
    GyreHelped.Small (offered key g r pk ν rid lane i) ∧ ∃ l, accept (oraclesOf g) s.key s.nonces (offered key g r pk ν rid lane i) = (.ok l, []) ∧
      (∀ a ∈ l, a.S = (wanted (c := c) ν).S (c.setting r pk)) ∧ ∀ x : Fin c.k, (lane 0 x).1 = false → ∃ a ∈ l,
        a.id = (labelOf (oraclesOf g) (c.setting r pk) rid (wanted (c := c) ν) (shownBytes lane), .ofNat _ 0, .ofNat _ x.val) := by
  obtain ⟨fits, rules, hS, -, len⟩ := wanted_facts (c := c) (r := r) (pk := pk) hν
  have hk' : c.k ≤ 128 := by have := c.valid.2.1; have := c.valid.2.2.1.2; omega
  have l32 : (xorAll (((wanted (c := c) ν).A (c.setting r pk)).map fun a => GyreHelped.mac (oraclesOf g) (ofFn (key r (.inr i) (.inl a))) a i
      (labelOf (oraclesOf g) (c.setting r pk) rid (wanted (c := c) ν) (shownBytes lane)))).length = 32 :=
    take_fold_len _ rfl fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact List.length_ofFn
  have ls := Hand.shownBytes_length lane
  refine ⟨by simp only [GyreHelped.Small, offered, List.length_append, l32, ls, hr]; omega, ?_⟩
  have lt : i.val < ((wanted (c := c) ν).S (c.setting r pk)).length := by rw [rules.facts.2.2.1]; exact hT
  have at' : ((wanted (c := c) ν).S (c.setting r pk))[i.val] = i := Fin.ext (by
    have := List.getElem_of_eq hS (i := i.val) (by simpa using lt)
    rwa [List.getElem_map, List.getElem_range] at this)
  have mem : i ∈ (wanted (c := c) ν).S (c.setting r pk) := at' ▸ List.getElem_mem lt
  have ix : ((wanted (c := c) ν).S (c.setting r pk)).idxOf i = i := by
    conv_lhs => rw [← at']
    exact List.Nodup.idxOf_getElem rules.facts.2.2.2.2.1 _ _
  have rd := read_enc (enc := takeBytes (c.setting r pk).k) (x := ⟨(wanted (c := c) ν, rid, shownBytes lane, _), fits, hr, ls, l32⟩) fun _ e => Hand.takeBytes_inj _ e
  unfold accept
  rw [show read (takeBytes (c.setting r pk).k) (offered key g r pk ν rid lane i) = _ from rd]
  dsimp only
  rw [if_neg (not_not.2 ⟨rules, me ▸ mem⟩), show read (shownBytes (g := (wanted (c := c) ν).groups.length) (k := (c.setting r pk).k)) (shownBytes lane) = some lane from
    read_enc fun _ e => Hand.shownBytes_injective e]
  dsimp only
  have nn : (wanted (c := c) ν).nonces.getD (((wanted (c := c) ν).S (c.setting r pk)).idxOf s.key.me) [] = ν i := by
    rw [me]; erw [ix]; simp [wanted, List.getD_eq_getElem?_getD, hT]
  rw [nn, hn, if_neg (by simp), if_neg (by rw [me, hk]; exact fun n => n rfl), List.erase_cons_head]
  refine ⟨_, rfl, fun a ha => ?_, fun x hx => ⟨_, List.mem_flatMap.2 ⟨⟨0, Nat.one_pos⟩, List.mem_finRange _,
    List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_finRange _, show (!(lane 0 x).1) = true by rw [hx]; rfl⟩, rfl⟩⟩, by simp [wanted]⟩⟩
  obtain ⟨_, -, h⟩ := List.mem_flatMap.1 ha
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
  rfl
end Refine.GyreHelpedBatch.Play.Hashed.Witness
