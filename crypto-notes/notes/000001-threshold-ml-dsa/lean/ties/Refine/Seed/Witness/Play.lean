import Refine.Seed.Witness.PlayRead

/-! # The session's game can be played to a final root and a tested seed

The adversary deliverer hands each process the delivery of the code's last replies for eight rounds. Then it corrupts
party 1, reads the table from its memory, makes the table final with the signatures in the last replies, and tests a
seed. It gets there on each draw on which no call fails, no two inputs of the digests meet and no keys are shared. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Play

open Aeneas Aeneas.Std varve Classical Finset Common Refine.Seed.Session Refine.Seed.Session.Proof
open Refine.Seed.SessionTop
open Refine.Seed.SessionTop.Proof.Cells (qz ez Good Back back good_post outcome_post)
open Refine.Seed.SessionTop.Proof.Wrap (ev ev_bind ev_call ev_pure Plain law_ev)
attribute [local irreducible] rising

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} (ρ : F → Pr)

/-- Numbers as bytes, or no bytes if they do not fit in memory. -/
def slice (l : List ℕ) : Slice U8 :=
  if h : (Rust.unbytes (l.map (Fin.ofNat 256))).length ≤ Usize.max then .from _ h else .from [] (Nat.zero_le _)
/-- The bytes of a reply, or none after an abort. -/
def clean (o : Option (List ℕ ⊕ Abort)) : List ℕ := (o.bind Sum.getLeft?).getD []
variable (st) in
/-- The delivery of the replies bs to j. It is empty unless they are at most n strings of bytes. -/
def delivery (bs : List (List ℕ)) (j : F) : Slice U8 :=
  slice (Log.delivered (if (∀ b ∈ bs, ∀ v ∈ b, v < 256) ∧ bs.length ≤ st.n.val then bs else []) j.val)
/-- Each party of the list gets the delivery of the replies bs. -/
def turn (bs : List (List ℕ)) : List F → Adversary st G (List (List ℕ))
  | [] => pure []
  | j :: l => do
    let o ← call (R := CCall.Reply) (CCall.round (ρ j) (delivery st bs j))
    let r ← turn bs l
    pure (clean o :: r)
def turns : ℕ → Adversary st G (List (List ℕ))
  | 0 => pure []
  | k + 1 => turns k >>= fun bs => turn ρ bs (parties st)
variable (st) in
/-- The signatures of parties 1 to T, which follow a head of 50 bytes in their replies. -/
def proofOf (bs : List (List ℕ)) : List ℕ :=
  (List.range st.t.val).flatMap fun k => (k + 1) :: ((bs.getD k []).drop 58).take 3309
/-- The output is the answer to the test, if each party gave a last reply. -/
def finish (u : ViewN) (bs : List (List ℕ)) : Adversary st G (Option Key) := do
  let _ ← call (R := CCall.Reply) (CCall.kem (.game (.corrupt ((model st).party () 1))) : CCall st G)
  let m ← call (R := CCall.Reply) (CCall.kem (.game (.memory (ρ 1))) : CCall st G)
  match m.join.bind fun m => m.table.map (m.joins, ·) with
  | none => pure none
  | some (J, t) =>
    let _ ← call (R := CCall.Reply) (CCall.fix t (slice (proofOf st bs)) : CCall st G)
    let s ← call (R := CCall.Reply) (CCall.kem (.game (.testSeed ((), J) u)) : CCall st G)
    pure (if bs.length = st.n.val ∧ ∀ b ∈ bs, b ≠ [] then s.join else none)
def deliverer (u : ViewN) : Adversary st G (Option Key) := turns ρ 8 >>= finish ρ u
/-- Each party gave a last reply and the test of the seed was answered; a table is final with at most f parties corrupt,
it is the table of each party's state, and each member of the code stands at the step Show. -/
def Reached (a : Option Key) (y : CDraws st G) (W : World y) : Prop :=
  a.isSome ∧ ∃ t, (t, true) ∈ W.ghost.σ.fixed ∧
    ∀ j ∈ party st, (W.ghost.σ.mem (ρ j)).table = some t ∧ ∃ r ∈ W.code (ρ j), r.last = some .Show

/-! ## On one draw -/

variable (y : CDraws st G) (real : Bool)
def host (c : CCall st G) (cs : List (CCall st G)) : c.Reply × List (CCall st G) := ((worldOf y cs).reply real c, c :: cs)
/-- The parties in A have made k + 1 rounds, and the others k. -/
structure Mid (k : ℕ) (A : F → Prop) (W : World y) : Prop where
  mem : ∀ j ∈ party st, W.ghost.σ.mem (ρ j) = state ρ y (if A j then k + 1 else k) j
  book : W.ghost.σ.book = {}
  spent : W.ghost.spent = ∅
  good : ∀ j ∈ party st, Good G (W.ghost.σ.mem (ρ j))
  record : (∃ j ∈ party st, (W.ghost.σ.mem (ρ j)).passed) → (W.ghost.σ.record ((), joined ρ y)).isSome
  code : ∀ j ∈ party st, k ≠ 0 ∨ A j → (W.code (ρ j)).isSome
  back : ∀ j ∈ party st, A j → Back (keysOf G y.2.1) y.1.2 y.2.2 y.1.1 (ρ j) (state ρ y (k + 1) j) (post ρ y k j) ∧
    ∀ v ∈ reply ρ y k j, v < 256
/-- bs holds the replies of round k, which read back. -/
def Last (k : ℕ) (bs : List (List ℕ)) : Prop := (∀ b ∈ bs, ∀ v ∈ b, v < 256) ∧ bs.length ≤ st.n.val ∧ (k ≠ 0 →
  bs = (parties st).map (reply ρ y (k - 1)) ∧ ∀ j ∈ party st,
    Back (keysOf G y.2.1) y.1.2 y.2.2 y.1.1 (ρ j) (state ρ y (k - 1 + 1) j) (post ρ y (k - 1) j) ∧
      ∀ v ∈ reply ρ y (k - 1) j, v < 256)

variable {ρ y real}
theorem met_step {c cs} (h : (worldOf y cs).ghost.met) : (worldOf y (c :: cs)).ghost.met := by
  by_cases e : ∃ π b, c = .round π b
  · obtain ⟨π, b, rfl⟩ := e
    show (moved _ _ _ _ _ _).met
    unfold moved
    dsimp only
    split
    · exact h
    all_goals exact .inl h
  · exact (SessionTop.Proof.Machine.step_other _ c fun π b k => e ⟨π, b, k⟩).2.2.2 h
open _root_.Seed.Session.Real in
theorem kem_step {k : Call (frame st G) Dig} (h : ¬ KCall.Bare (.game k)) (cs) : (worldOf y (.kem (.game k) :: cs)).ghost.σ =
    step (y.1.2.to _) (worldOf y cs).ghost.σ _root_.Seed.Session.Frame.Safe (k.to _) := congrArg Ghost.σ (if_neg h)
open _root_.Seed.Session.Real in
theorem kem_reply {k : KCall (frame st G) Dig} (h : ¬ k.Bare) (W : World y) :
    W.reply real (.kem k) = some (answerAt (secured y.1.1) real y.1.2 W.ghost.σ k) := if_neg h
open _root_.Seed.Session.Real _root_.Seed.Session.Frame in
theorem test_reply (σ : _root_.Seed.Session.Real.State (secured y.1.1) Dig) (r u) {D} (hD : σ.record r = some D)
    (h : (r, u) ∈ (Book.step Safe σ.book (.testSeed r u)).seedTests) :
    (answerAt (secured y.1.1) real y.1.2 σ (.game (.testSeed r u))).isSome := by
  show (Option.bind (σ.record r) _).isSome
  rw [hD]
  exact (congrArg Option.isSome (if_pos h)).trans rfl
theorem met_ev {α : Type} (p : Adversary st G α) : ∀ cs, (worldOf y cs).ghost.met →
    (worldOf y (ev (host y real) p cs).2).ghost.met := by
  induction p with
  | ret => exact fun _ h => h
  | draw _ _ ih => exact fun cs h => ih _ cs h
  | ask _ _ ih => exact fun cs h => ih _ _ (met_step h)

omit [Fintype Pr] in
theorem nats_slice {l : List ℕ} (hb : ∀ v ∈ l, v < 256) (hl : l.length ≤ Usize.max) : Rust.nats (slice l).val = l := by
  rw [slice, dif_pos (by simpa using hl), Slice.from_val, Rust.nats, Rust.unbytes, List.map_map, List.map_map]
  exact (List.map_congr_left (g := id) fun a ha => Nat.mod_eq_of_lt (hb a ha)).trans (List.map_id _)
omit [Fintype Pr] in
/-- A delivery of at most 128 replies fits in memory and has an entry for a reply at most. -/
theorem delivered_fits {bs : List (List ℕ)} (hb : ∀ b ∈ bs, ∀ v ∈ b, v < 256) (hl : bs.length ≤ 128) (big : 2 ^ 63 ≤ Usize.max)
    (r : ℕ) : Rust.nats (slice (Log.delivered bs r)).val = Log.delivered bs r ∧
      ((Log.entriesFrom (Log.delivered bs r) 0).getD []).length ≤ bs.length := by
  obtain ⟨hd, es, he, hes⟩ := Log.Proof.delivered_framed (r := r) (by omega : 128 < 256) hl hb rfl
  have len : (Log.passed bs r).length ≤ bs.length := (List.length_filterMap_le ..).trans List.length_zipIdx.le
  have short := ((Log.Proof.entries_mean _ (Log.passed bs r) hd).1 (by rw [he, Option.map_some, hes])).2
  refine ⟨nats_slice hd ?_, by rw [he, Option.getD_some, ← List.length_map, hes]; exact len⟩
  rw [Log.delivered, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2 ^ 34) fun x hx => ?_).trans (by rw [List.length_map, smul_eq_mul]; omega)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨-, a, b, c⟩ := short e he
  simp only [Log.itemBytes, Log.frame, Log.Short, List.length_cons, List.length_append, List.length_nil] at a b c ⊢
  omega

variable (ok : Ok st G) (hρ : ∀ j ∈ party st, G.point (ρ j) = j) (hS : Sound G) (hL : Lucky ρ y)
  (ap : SessionTop.Apart st G (keysOf G y.2.1))
include ok hρ hS hL ap

theorem one {k : ℕ} (hk : k < 8) {A : F → Prop} {j : F} (hj : j ∈ party st) (hA : ¬ A j) {bs cs} (hb : Last ρ y k bs)
    (h : Mid ρ y k A (worldOf y cs))
    (nm : ¬ (worldOf y (.round (ρ j) (delivery st bs j) :: cs)).ghost.met) :
    clean ((worldOf y cs).reply real (.round (ρ j) (delivery st bs j))) = reply ρ y k j ∧
      Mid ρ y k (fun i => A i ∨ i = j) (worldOf y (.round (ρ j) (delivery st bs j) :: cs)) := by
  have hn := ok.2.1.2.1
  have ed : Rust.nats (delivery st bs j).val = Log.delivered bs j.val := by
    rw [delivery, if_pos ⟨hb.1, hb.2.1⟩]; exact (delivered_fits hb.1 (hb.2.1.trans hn) ok.1 j.val).1
  generalize delivery st bs j = d at ed nm ⊢
  have mem := h.mem j hj
  rw [if_neg hA] at mem
  have out : outcome (keysOf G y.2.1) y.1.2 y.2.2 (ρ j) (worldOf y cs).ghost (Rust.nats d.val) =
      .post (state ρ y (k + 1) j) (post ρ y k j) := outcome_at ok hρ hL hk hj mem h.book h.spent fun k0 => by
    obtain ⟨e, bk⟩ := hb.2.2 k0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    rw [ed, e]
    exact gets ok hρ hS hL (by omega) hj (fun i hi => (bk i hi).1) fun i hi => (bk i hi).2
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((hL.2 j hj).2 k hk)
  have rep : (worldOf y cs).reply real (.round (ρ j) d) = some (.inl (reply ρ y k j)) := by
    rw [(SessionTop.Proof.code_is_machine Pr st G ok y cs ap).1 real _ nm]
    unfold machine answer asked
    simp only [out]
    show some (sealed _ _ _ _ _ _ (signature ρ y k j)) = _
    rw [reply, hs]; rfl
  have opn : Open (ρ j) (worldOf y cs) d := by unfold Open; rw [out]; simp
  obtain ⟨o, ho, eo⟩ : ∃ o ∈ run (ρ j) (worldOf y cs) d, Log.outcome octets o.1 = .inl (reply ρ y k j) :=
    Option.map_eq_some_iff.1 ((if_pos opn).symm.trans rep)
  have bytes : ∀ v ∈ reply ρ y k j, v < 256 := by
    rcases o with ⟨v | _, r⟩
    · rw [← Sum.inl.inj eo]; exact SessionTop.Proof.Cells.nats_byte _
    · cases eo
  have gd := good_post ok.2.1 (SessionTop.Proof.Cells.nats_byte _) (h.good j hj) out
  have gh : (worldOf y (.round (ρ j) d :: cs)).ghost =
      moved (keysOf G y.2.1) y.1.2 y.2.2 (worldOf y cs).ghost (fun _ _ => True) (.round (ρ j) d) := rfl
  unfold moved at gh
  simp only [out] at gh
  have cd : (worldOf y (.round (ρ j) d :: cs)).code = Function.update (worldOf y cs).code (ρ j) (some o.2) := by
    refine (if_pos opn).trans ?_
    exact congrArg (fun x => Function.update (worldOf y cs).code (ρ j) (Option.map (·.2) x <|> (worldOf y cs).code (ρ j)))
      (show run (ρ j) (worldOf y cs) d = some o from ho)
  obtain ⟨jk, ms, hms, rd⟩ := outcome_post out
  have nm' : ¬ Meets (keysOf G y.2.1) y.1.2 y.2.2 (ρ j) (worldOf y cs).ghost (Rust.nats d.val) := fun c => nm (gh ▸ Or.inr c)
  obtain ⟨parts, bk⟩ := back (T := y.2.2) ok rfl ap gd jk rd
  replace bk := bk fun l a ha c => nm' (Or.inr ⟨ms, hms, Or.inl ⟨a, (parts l a ha).2, c, Or.inr (Or.inl ⟨_, _, l, out, ha⟩)⟩⟩)
  have ne : ∀ i ∈ party st, i ≠ j → ρ i ≠ ρ j := fun i hi c e => c (by rw [← hρ i hi, e, hρ j hj])
  have up : ∀ i ∈ party st, (worldOf y (.round (ρ j) d :: cs)).ghost.σ.mem (ρ i) =
      if i = j then state ρ y (k + 1) j else (worldOf y cs).ghost.σ.mem (ρ i) := fun i hi => by
    rw [gh]
    dsimp only
    split_ifs with c
    · subst c; exact Function.update_self ..
    · exact Function.update_of_ne (ne i hi c) ..
  refine ⟨by rw [rep]; rfl,
    fun i hi => ?_, by rw [gh]; exact h.book, by rw [gh]; exact h.spent, fun i hi => ?_, fun ⟨i, hi, p⟩ => ?_,
    fun i hi c => ?_, fun i hi c => ?_⟩
  · rw [up i hi]
    by_cases c : i = j
    · rw [if_pos c, if_pos (.inr c), c]
    · rw [if_neg c, h.mem i hi]; simp only [c, or_false]
  · rw [up i hi]
    split_ifs
    · exact gd
    · exact h.good i hi
  · rw [gh]
    dsimp only
    split_ifs with c
    · rfl
    rw [up i hi] at p
    split_ifs at p with e
    · have k2 : 2 ≤ k + 1 := by
        by_contra q
        obtain rfl : k = 0 := by omega
        cases p
      exact Option.isSome_iff_ne_none.2 fun q => c ⟨p, by rw [Honest.joins_at, if_neg (by omega), joins_eq], q⟩
    · exact h.record ⟨i, hi, p⟩
  · rw [cd]
    by_cases e : i = j
    · subst e; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (ne i hi e)]; exact h.code i hi (c.imp_right (·.resolve_right e))
  · rcases c with c | rfl
    · exact h.back i hi c
    · exact ⟨bk, bytes⟩

theorem turn_ev {k : ℕ} (hk : k < 8) {bs} (hb : Last ρ y k bs) : ∀ (l : List F), l.Nodup → ∀ (A : F → Prop) cs,
    (∀ j ∈ l, j ∈ party st ∧ ¬ A j) → Mid ρ y k A (worldOf y cs) →
    ¬ (worldOf y (ev (host y real) (turn ρ bs l) cs).2).ghost.met →
    (ev (host y real) (turn ρ bs l) cs).1 = l.map (reply ρ y k) ∧
      Mid ρ y k (fun i => A i ∨ i ∈ l) (worldOf y (ev (host y real) (turn ρ bs l) cs).2)
  | [], _, A, cs, _, h, _ => ⟨rfl, by
    show Mid ρ y k _ (worldOf y cs)
    simpa only [List.not_mem_nil, or_false] using h⟩
  | j :: l, nd, A, cs, hl, h, nm => by
    rw [turn, ev_bind, ev_call, ev_bind, ev_pure] at nm ⊢
    dsimp only [host] at nm ⊢
    obtain ⟨a, b⟩ := one (real := real) ok hρ hS hL ap hk (hl j (by simp)).1 (hl j (by simp)).2 hb h fun c => nm (met_ev _ _ c)
    obtain ⟨c, d⟩ := turn_ev hk hb l (List.nodup_cons.1 nd).2 (fun i => A i ∨ i = j) _ (fun i hi => ⟨(hl i (by simp [hi])).1, not_or.2
      ⟨(hl i (by simp [hi])).2, fun e => (List.nodup_cons.1 nd).1 (e ▸ hi)⟩⟩) b nm
    exact ⟨by rw [a]; exact congrArg _ c, by simpa only [List.mem_cons, or_assoc] using d⟩

theorem turns_ev : ∀ k ≤ 8, ¬ (worldOf y (ev (host y real) (turns ρ k) []).2).ghost.met →
    Last ρ y k (ev (host y real) (turns ρ k) []).1 ∧ Mid ρ y k (fun _ => False) (worldOf y (ev (host y real) (turns ρ k) []).2)
  | 0, _, _ => ⟨⟨nofun, Nat.zero_le _, fun c => absurd rfl c⟩, fun _ _ => by rw [if_neg id]; rfl, rfl, rfl,
      fun _ _ => ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, nofun, nofun, nofun⟩, nofun, by simp, nofun⟩
  | k + 1, hk, nm => by
    have hn := ok.2.1.2.1
    rw [turns, ev_bind] at nm ⊢
    obtain ⟨a, b⟩ := turns_ev k (by omega) fun c => nm (met_ev _ _ c)
    obtain ⟨c, d⟩ := turn_ev ok hρ hS hL ap (by omega) a (parties st) (parties_rises hn).nodup _ _
      (fun j hj => ⟨(mem_parties hn).1 hj, id⟩) b nm
    have all : ∀ j ∈ party st, False ∨ j ∈ parties st := fun j hj => .inr ((mem_parties hn).2 hj)
    refine ⟨⟨fun v hv => ?_, by rw [c, List.length_map, parties_length], fun _ => ⟨c, fun j hj => d.back j hj (all j hj)⟩⟩,
      fun j hj => ?_, d.book, d.spent, d.good, d.record, fun j hj _ => d.code j hj (.inr (all j hj)), nofun⟩
    · rw [c] at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      exact (d.back j ((mem_parties hn).1 hj) (.inr hj)).2
    · rw [d.mem j hj, if_pos (all j hj), if_neg id]

omit ok hρ hS hL ap in
theorem drop_chunks {f : ℕ → List ℕ} {c t k : ℕ} (h : ∀ i < t, (f i).length = c) (hk : k < t) :
    ∃ r, ((List.range t).flatMap f).drop (c * k) = f k ++ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + m + 1 = k + 1 + m by omega, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append,
    List.append_assoc, List.drop_left' (by
      rw [flatMap_const _ _ c fun i hi => h i (by have := List.mem_range.1 hi; omega), List.length_range]),
    List.flatMap_singleton]
  exact ⟨_, rfl⟩

omit ap in
/-- The last replies hold a proof of the root. -/
theorem proves {bs} (hb : Last ρ y 8 bs) : Proof st G (keysOf G y.2.1) y.2.2
    (y.1.2.hash (.root (Honest.final (qz y.1.2 y.1.1) (envs ρ y)))) (slice (proofOf st bs)) := by
  have hn := ok.2.1.2.1
  have ht : st.t.val ≤ st.n.val := (sizes ok.2.1).1 ▸ (sizes ok.2.1).2.1
  generalize hδ : y.1.2.hash (.root (Honest.final (qz y.1.2 y.1.1) (envs ρ y))) = δ
  have sig : ∀ k < st.t.val, (((bs.getD k []).drop 58).take 3309).length = 3309 ∧
      Log.signedBy (testing G y.2.2).toCalls (lastingRing (st := st) (keysOf G y.2.1)) (k + 1) Log.context
        (Log.bytesOf (Log.idOf (testing G y.2.2).toCalls (dig st.sid) (k + 1) 10 (Log.bytesOf δ) []))
        (((bs.getD k []).drop 58).take 3309) := fun k hk => by
    have ev : ((k + 1 : ℕ) : F).val = k + 1 := val_cast (by omega)
    have hj : ((k + 1 : ℕ) : F) ∈ party st := (mem_committee hn).2 (by omega)
    generalize ((k + 1 : ℕ) : F) = j at ev hj
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((hL.2 j hj).2 7 (by omega))
    obtain ⟨a, b⟩ := lasting_pass ok hρ hS hj (.inr rfl) (H := testing G y.2.2) rfl s hs
    have eh : head ρ y 7 j = [10, 0] ++ Log.bytesOf δ := hδ ▸ rfl
    have e : ((bs.getD k []).drop 58).take 3309 = s := by
      rw [(hb.2.2 (by omega)).1, List.getD_eq_getElem?_getD, List.getElem?_map, show k = j.val - 1 by omega,
        Params.parties_getElem? ok.2.1 ((mem_parties hn).2 hj), Option.map_some, Option.getD_some, reply, hs, eh,
        show pieces ρ y (8 - 1) j = [] from rfl, Log.replyOf, List.flatMap_nil, List.append_nil, Option.getD_some,
        show Log.frame s = _ ++ s from rfl, ← List.append_assoc, List.drop_left' (by simp [Log.frame, bytesOf_length]),
        List.take_of_length_le a.le]
    have ei : signed ρ y 7 j = Log.idOf (testing G y.2.2).toCalls (dig st.sid) (k + 1) 10 (Log.bytesOf δ) [] := by
      rw [signed, eh, hρ j hj, ev, Log.idOf, Nat.mod_eq_of_lt (by omega)]
      unfold calls reading
      dsimp only
      unfold postIn
      dsimp only
      rw [if_neg fun c => absurd (show (10 : ℕ) = 2 from c.2) (by decide),
        if_neg fun c => absurd (show (10 : ℕ) = 5 from c.2) (by decide)]
      rfl
    rw [e, ← ei, ← ev]
    exact ⟨a, b⟩
  have len : ∀ k < st.t.val, ((k + 1) :: ((bs.getD k []).drop 58).take 3309).length = 3310 := fun k hk => by
    rw [List.length_cons, (sig k hk).1]
  have all : (proofOf st bs).length = st.t.val * 3310 := by
    rw [proofOf, flatMap_const _ _ 3310 fun i hi => len i (List.mem_range.1 hi), List.length_range, Nat.mul_comm]
  have first : ∀ k < st.t.val, (proofOf st bs).getD (3310 * k) 0 = k + 1 ∧
      ((proofOf st bs).drop (3310 * k + 1)).take 3309 = ((bs.getD k []).drop 58).take 3309 := fun k hk => by
    obtain ⟨r, hr⟩ := drop_chunks len hk
    replace hr : (proofOf st bs).drop (3310 * k) = _ := hr
    refine ⟨by rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (3310 * k), ← List.getElem?_drop, hr]; rfl, ?_⟩
    rw [← List.drop_drop, hr]
    exact List.take_left' (sig k hk).1
  rw [Proof, nats_slice (fun v hv => ?_) (by have := ok.1; omega)]
  · refine ⟨all, ?_, fun k hk => by rw [(first k hk).1, (first k hk).2]; exact (sig k hk).2⟩
    show List.IsChain _ (0 :: (List.range st.t.val).map _)
    rw [List.map_congr_left fun k hk => (first k (List.mem_range.1 hk)).1, ← List.range_succ_eq_map]
    exact List.pairwise_lt_range.isChain
  · obtain ⟨k, hk, hv⟩ := List.mem_flatMap.1 hv
    rcases List.mem_cons.1 hv with rfl | hv
    · have := List.mem_range.1 hk; omega
    · have hv := List.mem_of_mem_drop (List.mem_of_mem_take hv)
      rw [List.getD_eq_getElem?_getD] at hv
      rcases e : bs[k]? with _ | b <;> rw [e] at hv
      · cases hv
      · exact hb.1 b (List.mem_of_getElem? e) v hv

open _root_.Seed.Session.Frame in
theorem finish_ev (u : ViewN) {bs cs} (hb : Last ρ y 8 bs) (h : Mid ρ y 8 (fun _ => False) (worldOf y cs))
    (nm : ¬ (worldOf y cs).ghost.met) :
    Reached ρ (ev (host y real) (finish ρ u bs) cs).1 y (worldOf y (ev (host y real) (finish ρ u bs) cs).2) := by
  have hs := ok.2.1
  have hn := hs.2.1
  obtain ⟨-, n4, f1, -⟩ := setup_sizes hs
  have v1 : (1 : F).val = 1 := rfl
  have p1 : (1 : F) ∈ party st := (mem_committee hn).2 (by have := hs.1; omega)
  have inj : ∀ j ∈ party st, (model st).party () j = (model st).party () 1 → j = 1 := fun j hj e => by
    have := (mem_committee hn).1 hj
    have e : j.val % 256 = 1 % 256 := congrArg Fin.val e
    exact ZMod.val_injective 3329 (by omega)
  have mem : ∀ j ∈ party st, (worldOf y cs).ghost.σ.mem (ρ j) = state ρ y 8 j := fun j hj => by rw [h.mem j hj, if_neg id]
  set c1 : CCall st G := .kem (.game (.corrupt ((model st).party () 1)))
  set c2 : CCall st G := .kem (.game (.memory (ρ 1)))
  set t := Honest.final (qz y.1.2 y.1.1) (envs ρ y)
  set c3 : CCall st G := .fix t (slice (proofOf st bs))
  set c4 : CCall st G := .kem (.game (.testSeed ((), joined ρ y) u))
  set b : (secured y.1.1).Book := Book.move {} (.corrupt ((model st).party () 1)) with hb1
  have s1 : (worldOf y (c1 :: cs)).ghost.σ = { (worldOf y cs).ghost.σ with book := b } := by
    rw [kem_step id]
    show ({ (worldOf y cs).ghost.σ with book := Book.step Safe (worldOf y cs).ghost.σ.book _ } : _root_.Seed.Session.Real.State _ _) = _
    rw [h.book, Book.step, if_pos ⟨by simp [Book.move], by simp [Book.move]⟩]
  have s2 : (worldOf y (c2 :: c1 :: cs)).ghost.σ = (worldOf y (c1 :: cs)).ghost.σ := kem_step id _
  have exposed : ∀ π, π ∈ b.exposed ↔ (model st).party () (G.point π) = (model st).party () 1 := fun π => by
    simp only [hb1, Book.move, empty_union, compl_empty, mem_filter, mem_univ, true_and]; rfl
  have r2 : (worldOf y (c1 :: cs)).reply real c2 = some (some (state ρ y 8 1)) := by
    rw [kem_reply id]
    show some (if ρ 1 ∈ (worldOf y (c1 :: cs)).ghost.σ.book.exposed then
      some ((worldOf y (c1 :: cs)).ghost.σ.mem (ρ 1)) else none) = _
    rw [s1, if_pos ((exposed _).2 (by rw [hρ 1 p1])), ← mem 1 p1]
  have few : ∀ X : Finset F, (∀ j ∈ X, j = 1) → #X ≤ 1 := fun X hX => card_le_one.2 fun a ha c hc => (hX a ha).trans (hX c hc).symm
  have corrupt : ∀ a, a ∈ b.corrupt ↔ a = (model st).party () 1 := fun a => by simp [hb1, Book.move]
  have s3 : (worldOf y (c3 :: c2 :: c1 :: cs)).ghost.σ =
      { (worldOf y cs).ghost.σ with book := b, fixed := (t, true) :: (worldOf y cs).ghost.σ.fixed } := by
    refine (if_pos (((SessionTop.Proof.code_is_machine Pr st G ok y cs ap).2.2 _ _).trans
      (congrArg some (decide_eq_true (proves ok hρ hS hL hb))))).trans ?_
    show ({ (worldOf y (c2 :: c1 :: cs)).ghost.σ with fixed := (t, decide (#{j ∈ (model st).committee () |
      (model st).party () j ∈ (worldOf y (c2 :: c1 :: cs)).ghost.σ.book.corrupt} ≤ st.f.val)) ::
        (worldOf y (c2 :: c1 :: cs)).ghost.σ.fixed } : _root_.Seed.Session.Real.State _ _) = _
    rw [s2, s1, decide_eq_true ((few _ fun j hj => inj j (mem_filter.1 hj).1 ((corrupt _).1 (mem_filter.1 hj).2)).trans (by omega))]
  have out : ∀ j ∈ (secured y.1.1).exposedIn b.exposed ((), joined ρ y), j = 1 := fun j hj => by
    obtain ⟨hj, x, hx, k⟩ := (@mem_filter _ _ (_) _ _).1 hj
    by_contra c
    refine k ⟨ρ j, fun e => c (inj j hj (hρ j hj ▸ (exposed _).1 e)), rfl, hρ j hj, ?_⟩
    exact (Option.some.inj ((if_pos hj).symm.trans hx)).symm
  have b4 : Book.step Safe b (.testSeed ((), joined ρ y) u) = b.move (.testSeed ((), joined ρ y) u) := by
    refine if_pos ⟨fun x hx => ?_, by simp [hb1, Book.move]⟩
    obtain rfl : x = (((), joined ρ y), u) := by simpa [hb1, Book.move] using hx
    refine ⟨(few _ out).trans (show 1 ≤ st.f.val by omega), (few _ fun j hj => ?_).trans_lt (show 1 < st.t.val by
      have := hs.1; have := hs.2.2.1; have := hs.2.2.2.1; omega)⟩
    obtain ⟨hj, e | e | e⟩ := (@mem_filter _ _ (_) _ _).1 hj
    · exact inj j hj ((corrupt _).1 e)
    · exact out j e
    · cases e
  have r4 : ((worldOf y (c3 :: c2 :: c1 :: cs)).reply real c4).join.isSome := by
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (h.record ⟨1, p1, by rw [mem 1 p1]; rfl⟩)
    rw [kem_reply id]
    rw [s3]
    exact test_reply _ _ u hD (b4 ▸ @mem_insert_self _ (_) _ _)
  have e : ev (host y real) (finish ρ u bs) cs =
      (if bs.length = st.n.val ∧ ∀ b ∈ bs, b ≠ [] then ((worldOf y (c3 :: c2 :: c1 :: cs)).reply real c4).join else none,
        c4 :: c3 :: c2 :: c1 :: cs) := by
    rw [finish, ev_bind, ev_call, ev_bind, ev_call]
    dsimp only [host]
    rw [r2, show ((some (some (state ρ y 8 1))).join.bind fun m => m.table.map (m.joins, ·)) = some (joined ρ y, t) from
      congrArg (fun J => some (J, t)) joins_eq]
    rfl
  rw [e, if_pos (by
    rw [(hb.2.2 (by omega)).1]
    refine ⟨by rw [List.length_map, parties_length], fun b h => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    exact List.cons_ne_nil _ _)]
  refine ⟨r4, t, ?_, fun j hj => ⟨?_, ?_⟩⟩
  · rw [kem_step id]
    show (t, true) ∈ (worldOf y (c3 :: c2 :: c1 :: cs)).ghost.σ.fixed
    rw [s3]; exact List.mem_cons_self
  · rw [kem_step id]
    show ((worldOf y (c3 :: c2 :: c1 :: cs)).ghost.σ.mem (ρ j)).table = _
    rw [s3]
    exact congrArg (·.table) (mem j hj)
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.code j hj (.inl (by omega)))
    refine ⟨r, hr, ?_⟩
    have k := ((SessionTop.Proof.code_is_machine Pr st G ok y cs ap).2.1 nm (ρ j) (by rw [h.spent]; simp) r hr).2.1
    rw [mem j hj] at k
    rcases e : r.last with _ | s <;> rw [e] at k
    · cases k
    · cases s <;> first | rfl | cases k

/-- On each draw on which no call fails, no keys are shared and no inputs of the digests meet, the run gets through. -/
theorem reaches (u : ViewN) (nm : ¬ (worldOf y (ev (host y real) (deliverer ρ u) []).2).ghost.met) :
    Reached ρ (ev (host y real) (deliverer ρ u) []).1 y (worldOf y (ev (host y real) (deliverer ρ u) []).2) := by
  rw [deliverer, ev_bind] at nm ⊢
  have n8 := fun c => nm (met_ev _ _ c)
  obtain ⟨a, b⟩ := turns_ev ok hρ hS hL ap 8 le_rfl n8
  exact finish_ev ok hρ hS hL ap u a b n8

/-! ## The chance -/

omit hρ hS hL ap
open SessionTop.Proof (calls_mono calls_bind calls_pure calls_call) in
theorem counted (u : ViewN) : Counted (deliverer (st := st) (G := G) ρ u) (8 * st.n.val + 4) (8 * st.n.val) st.n.val := by
  have all : ∀ (o : CCall st G → Bool) (w v : ℕ), (∀ π bs j, (o (.round π (delivery st bs j))).toNat ≤ w) →
      (∀ c, (∀ π b, c ≠ .round π b) → (o c).toNat ≤ v) → (deliverer ρ u).Calls o (8 * (st.n.val * w) + 4 * v) := fun o w v h h' => by
    have t : ∀ bs (l : List F), (turn (G := G) ρ bs l).Calls o (l.length * w) := fun bs l => by
      induction l with
      | nil => trivial
      | cons j l ih =>
        exact calls_mono (calls_bind (calls_call _ (h ..)) fun _ => calls_bind ih fun _ => calls_pure _ 0)
          (by rw [List.length_cons, Nat.succ_mul]; omega)
    have ts : ∀ k, (turns (G := G) ρ k).Calls o (k * (st.n.val * w)) := fun k => by
      induction k with
      | zero => trivial
      | succ k ih => exact calls_mono (calls_bind ih fun bs => t bs _) (by rw [parties_length, Nat.succ_mul])
    refine calls_bind (ts 8) fun bs => calls_mono (calls_bind (calls_call _ (h' _ nofun)) fun _ =>
      calls_bind (calls_call _ (h' _ nofun)) (n := v + (v + 0)) fun m => ?_) (by omega)
    dsimp only
    split
    · trivial
    · exact calls_bind (calls_call _ (h' _ nofun)) fun _ => calls_bind (calls_call _ (h' _ nofun)) fun _ => calls_pure _ 0
  have hn := ok.2.1.2.1
  have short : ∀ bs j, ¬ st.n.val < ((Log.entriesFrom (Rust.nats (delivery st bs j).val) 0).getD []).length := fun bs j => by
    unfold delivery
    split_ifs with c
    · obtain ⟨a, b⟩ := delivered_fits c.1 (c.2.trans hn) ok.1 j.val
      rw [a]; exact not_lt.2 (b.trans c.2)
    · obtain ⟨a, b⟩ := delivered_fits (bs := []) nofun (Nat.zero_le _) ok.1 j.val
      rw [a]; exact not_lt.2 (b.trans (Nat.zero_le _))
  exact ⟨by simpa using all _ 1 1 (fun _ _ _ => le_rfl) fun _ _ => le_rfl,
    calls_mono (all _ 1 0 (fun _ _ _ => le_rfl) fun c h => by cases c <;> first | rfl | exact absurd rfl (h _ _)) (by omega),
    calls_mono (all _ 0 0 (fun _ bs j => (congrArg Bool.toNat (decide_eq_false (short bs j))).le)
      fun c h => by cases c <;> first | rfl | exact absurd rfl (h _ _)) (by omega)⟩

omit ok in
theorem plain (u : ViewN) : Plain (deliverer (st := st) (G := G) ρ u) := by
  have t : ∀ bs (l : List F), Plain (turn (st := st) (G := G) ρ bs l) := fun bs l => by
    induction l with
    | nil => trivial
    | cons j l ih => exact (Plain.call _).bind fun _ => ih.bind fun _ => trivial
  have ts : ∀ k, Plain (turns (st := st) (G := G) ρ k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ih.bind fun _ => t _ _
  refine (ts 8).bind fun bs => (Plain.call _).bind fun _ => (Plain.call _).bind fun m => ?_
  dsimp only
  split
  · trivial
  · exact (Plain.call _).bind fun _ => (Plain.call _).bind fun _ => trivial

omit ok in
theorem play_ev {α : Type} {𝒜 : Adversary st G α} (h : Plain 𝒜) (E : α → (y : CDraws st G) → World y → Prop) :
    cPlay real 𝒜 E = cPlay real 𝒜 fun _ y _ => E (ev (host y real) 𝒜 []).1 y (worldOf y (ev (host y real) 𝒜 []).2) := by
  have l : ∀ y : CDraws st G, lawWith (fun c cs => PMF.pure ((worldOf y cs).reply real c, c :: cs)) 𝒜 [] =
      PMF.pure (ev (host y real) 𝒜 []) := fun y => law_ev (host y real) h []
  simp only [cPlay, _root_.Seed.chance, l, PMF.pure_map]

include hρ hS in
open _root_.Seed.Tree _root_.Seed.Session.Real in
/-- The adversary that delivers all replies gets to a final root and a tested seed, but for the chance that a call fails
and the term of Tied. -/
theorem session_reaches (real : Bool) (u : ViewN) :
    1 - cPlay real (deliverer (st := st) (G := G) ρ u) (fun _ y _ => ¬ Lucky ρ y) -
      (Fintype.card Pr ^ 2 * (sig G false).meets (sig G false) + rare st.n.val (8 * st.n.val + 4) (8 * st.n.val) st.n.val) ≤
      cPlay real (deliverer (st := st) (G := G) ρ u) (Reached ρ) := by
  have T := SessionTop.Proof.tied Pr _ st G ok real _ _ _ _ (counted (ρ := ρ) ok u)
  have N := play_ev (real := real) (plain (st := st) (G := G) (ρ := ρ) u) fun a y W => ¬ Reached ρ a y W
  rw [play_ev (plain u)] at T
  set rep := fun (y : CDraws st G) cs c => (worldOf y cs).reply real c
  have play : ∀ E : Option Key → (y : CDraws st G) → World y → Prop, cPlay real (deliverer ρ u) E =
      (prob rep (deliverer ρ u) fun a y cs => E a y (worldOf y cs)).toReal := fun E => chance_list _ _ _
  simp only [play] at T N ⊢
  rw [toReal_not] at N
  have := (ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono rep (deliverer ρ u) (E' := fun _ y _ => ¬ Lucky ρ y ∨
    ((worldOf y (ev (host y real) (deliverer ρ u) []).2).ghost.met ∨ ¬ SessionTop.Apart st G (keysOf G y.2.1)))
      fun a y cs (h : ¬ Reached ρ _ y _) => by
        by_contra n
        simp only [not_or, not_not] at n
        exact h (reaches ok hρ hS n.1 n.2.2 u n.2.1))).trans (toReal_or ..)
  linarith

end Refine.Seed.Witness.Play
