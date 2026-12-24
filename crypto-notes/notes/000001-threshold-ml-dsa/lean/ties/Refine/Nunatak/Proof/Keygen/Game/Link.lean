import Refine.Nunatak.Proof.Keygen.Game.Defs
import Refine.Nunatak.Proof.Keygen.Game.Open
/-! # The links of the model's byte game, on a fixed table, in the crate's terms -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)
open Engine.Keygen.Wire (LCall linkHost addPad place wrap unwrap travel arrive pairUp)

/-! ## The code -/

theorem due_cases {ρ : Roles} {r i j k} (e : Engine.Keygen.Wire.due ρ r i j = some k) : i ≠ j ∧
    (r = 2 ∧ (i ≠ ρ 2 ∧ j ≠ ρ 2 ∧ k = .digests ∨ i = ρ 0 ∧ j = ρ 2 ∧ k = .dealt ∨ i = ρ 1 ∧ j = ρ 2 ∧ k = .signer) ∨
    r = 3 ∧ (i = ρ 2 ∧ j = ρ 0 ∧ k = .digestsFinal ∨ i = ρ 2 ∧ j = ρ 1 ∧ k = .signerFinal ∨ i ≠ ρ 2 ∧ j = ρ 2 ∧ k = .final) ∨
    r = 4 ∧ i ≠ ρ 2 ∧ j ≠ ρ 2 ∧ k = .final ∨ r = 5 ∧ i ≠ ρ 0 ∧ k = .rho ∨ r = 6 ∧ i = ρ 0 ∧ k = .rhoT (decide (i = j + 1)) ∨
    r = 7 ∧ i ≠ ρ 0 ∧ k = .t (decide (i = j + 1)) ∨ r = 8 ∧ k = .echo) := by
  obtain ⟨a, rfl⟩ := ρ.surjective i
  obtain ⟨b, rfl⟩ := ρ.surjective j
  simp only [Engine.Keygen.Wire.due, Equiv.symm_apply_apply] at e
  split at e
  · exact nomatch e
  rename_i n
  refine ⟨n, ?_⟩
  have n : a ≠ b := fun z => n (z ▸ rfl)
  simp only [ne_eq, ρ.injective.eq_iff]
  split at e <;> (try split_ifs at e) <;> (try obtain rfl := Option.some.inj e) <;> simp_all <;> (rename Role => b'; revert b'; rename Role => a'; revert a'; decide)
theorem coded : Coded := by
  refine ⟨⟨str64_injective, str64_length⟩, fun ρ r i j => ?_, fun ρ r i j b ⟨d, fit⟩ => ?_⟩
  · unfold bodyLength openedT
    simp only [levelsLength_zero, levelsLength_one, padLength]
    split
    · omega
    · have := i.isLt
      split <;> (try split_ifs) <;> omega
  · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart ρ
    obtain ⟨n, ⟨rfl, ⟨x, y, k⟩ | ⟨rfl, rfl, k⟩ | ⟨rfl, rfl, k⟩⟩ | ⟨rfl, ⟨rfl, rfl, k⟩ | ⟨rfl, rfl, k⟩ | ⟨x, rfl, k⟩⟩ |
      ⟨rfl, x, y, k⟩ | ⟨rfl, x, k⟩ | ⟨rfl, rfl, k⟩ | ⟨rfl, x, k⟩ | ⟨rfl, k⟩⟩ := due_cases d <;>
      cases b <;> simp only [Body.kind, reduceCtorEq, Kind.rhoT.injEq, Kind.t.injEq] at k <;>
      refine ⟨by simp [bodyBytes_length, Body.kind, bodyLength, openedT, *] <;> split <;> rfl, ?_⟩
    · exact readBody_digests y _
    · exact readBody_dealt _ (trimmed_iff.2 (BodyFits.dealt fit))
    · exact readBody_signer _ _ (trimmed_iff.2 (BodyFits.signer fit))
    · exact readBody_digestsFinal _ _
    · exact readBody_signerFinal _ _ (trimmed_iff (p := 2).2 (BodyFits.signerFinal fit)) _
    · exact readBody_final₃ x _
    · exact readBody_final₄ _
    · exact readBody_rho _
    · exact readBody_rhoT _ k
    · exact readBody_t k
    · exact readBody_echo _ _

variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] {h : Coded} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field}
  {c : Party}
theorem answer_via (R : Run field (kem B) (Rec Yb)) (i : Party) (x : PCall field (kem B)) (tb) :
    (answer (X := Empty) (RX := fun e => e.elim) F c .real R i x tb).via (tabled T) = pure (ans T F (R.coins i) x, tb) := by
  cases x with
  | oracle z => exact (via_map ..).trans (congrArg _ (via_call ..))
  | keypair j => rfl
  | encaps j ek => simp only [answer, Mode.real, ite_self]; rfl
  | decaps j ct => simp only [answer, Mode.real, ite_self]; rfl
  | derive p ss s => simp only [answer, Mode.real, pairRec]; split <;> rfl
  | seed p k s => simp only [answer, Mode.real, valsRec]; split <;> rfl
theorem serve_answer {α : Type} (R : Run field (kem B) (Rec Yb)) (i : Party) {p : Prog (PCall field (kem B)) PCall.Reply (Option α)}
    (h : NoDraw p) (tb) : (p.serve (answer (X := Empty) (RX := fun e => e.elim) F c .real R i) tb).via (tabled T) =
      pure (answered (ans T F (R.coins i)) p, tb) := by
  induction p generalizing tb with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, via_bind, answer_via, pure_bind]
    exact ih _ (h _) tb

/-! ## Tags, pads and heads -/

variable (T F) in
/-- The answers to party i on its link with j, for the message of round r that w sends. -/
def linkAns (R : Run field (kem B) (Rec Yb)) (i : Party) (r : ℕ) (j w : Party) : (x : LCall field) → x.Reply padLength
  | .tag y => linkMac B ((F ((R.party i).keys (third i j)) (.inr (R.party i).sid)).1.2.1 (place r w)) y
  | .pad x => (F ((R.party i).keys (third i j)) (.inr x)).1.2.2 (place r w)
  | .heads b => ev (ans T F (R.coins i)) (headsFrom ((R.party i).keep r j b) r j)
variable {R : Run field (kem B) (Rec Yb)} {i j w : Party} {r : ℕ}
theorem host_via (x : LCall field) (tb) : (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i r j w x tb).via
    (tabled T) = pure (linkAns T F R i r j w x, tb) := by
  cases x with
  | tag y => simp only [linkHost, ite_self, Engine.Keygen.Wire.linkAt, Mode.real, valsRec]; split <;> rfl
  | pad y => simp only [linkHost, ite_self, Engine.Keygen.Wire.linkAt, Mode.real, valsRec]; split <;> rfl
  | heads b => exact (serve_answer R i (noDraw_headsFrom _ _ _) tb).trans (by rw [headsFrom_eq]; rfl)
theorem call_via {α : Type} (x : LCall field) (k : x.Reply padLength → Engine.Keygen.Wire.LProg field padLength α) (tb) :
    ((call (R := LCall.Reply padLength) x >>= k).serve
      (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i r j w) tb).via (tabled T) =
    ((k (linkAns T F R i r j w x)).serve
      (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i r j w) tb).via (tabled T) := by
  rw [serve_seq, serve_call, via_bind, host_via, pure_bind]
omit [Fintype Yb] [Nonempty Yb] in
theorem tag_eq (E : Expands B F) (l : r ≤ 8) {a b : Party} (e : third a b = third i j) (y : Bytes) :
    List.ofFn (linkAns T F R i r j a (.tag y)) = tagOn B (R.party i) r a b y := by
  have p : (Fin.ofNat 9 r).val = r := Nat.mod_eq_of_lt (by omega)
  simp only [linkAns, place, ((E.1 _ _).2 _ _).1, linkMac, tagOn, e, p]
  rw [str32_read32' (by simp [oneUse, Mldsa.read])]
omit [Fintype Yb] [Nonempty Yb] in
theorem pad_eq (E : Expands B F) (l : r ≤ 8) {a b : Party} (e : third a b = third i j) {t x : Bytes} (lt : t.length = 32)
    (lx : x.length ≤ padLength) : addPad x (linkAns T F R i r j a (.pad (padName B (R.party i).sid t))) =
      padded B (R.party i) r a b t x := by
  have p : (Fin.ofNat 9 r).val = r := Nat.mod_eq_of_lt (by omega)
  refine List.ext_getElem (by rw [addPad, List.length_zipWith, List.length_ofFn, padded, List.length_mapIdx, Nat.min_eq_left lx]) fun n _ _ => ?_
  simp only [addPad, padded, linkAns, place, List.getElem_zipWith, List.getElem_ofFn, List.getElem_mapIdx, ((E.1 _ _).2 _ _).2, e, p,
    padName]
  rw [str64_read64' (E.2 _ (by simp [lt]))]
theorem heads_eq (hd : Heads) (b) : (code h).heads hd = headBytes B (.body hd b) := by
  simp only [Engine.Keygen.Wire.Code.heads, headBytes, code, chainBytes, List.ofFn_eq_map, List.flatMap_map]
  rfl
theorem third_comm (a b : Party) : third a b = third b a := by revert a b; decide

/-! ## Receiving and sending -/

variable (T F) in
def unwrapAt (R : Run field (kem B) (Rec Yb)) (i j : Party) (x : Bytes) : Option (Msg field (kem B)) :=
  let (st, r) := (R.party i, (R.party i).stage - 1)
  if x.length = bodyLength st.roles r j i + 32 then (readBody st.roles r j i (plainIn B st r j x)).bind fun b =>
    (ev (ans T F (R.coins i)) (headsFrom (st.keep r j b) r j)).bind fun hd =>
      if x.drop (x.length - 32) = tagOn B st r j i (headBytes B (.body hd b) ++ plainIn B st r j x) then some (.body hd b) else none
  else none
variable (T F) in
def arriveAt (R : Run field (kem B) (Rec Yb)) (i j : Party) (o : Option Bytes) : Option (Option (Msg field (kem B))) :=
  o.elim (some none) fun x => (unwrapAt T F R i j x).map some
theorem arrive_via (E : Expands B F) (me : (R.party i).me = i) (l : (R.party i).stage ≤ 9) (o : Option Bytes) (tb) :
    ((arrive (κ := kem B) (code h) (padName B) (R.party i).roles (R.party i).sid ((R.party i).stage - 1) j i o).serve
      (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i ((R.party i).stage - 1) j j) tb).via
      (tabled T) = pure (arriveAt T F R i j o, tb) := by
  cases o with
  | none => rfl
  | some x =>
    have l : (R.party i).stage - 1 ≤ 8 := by omega
    suffices e : ((unwrap (κ := kem B) (code h) (padName B) (R.party i).roles (R.party i).sid ((R.party i).stage - 1) j i x).serve
        (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i ((R.party i).stage - 1) j j) tb).via
        (tabled T) = pure (unwrapAt T F R i j x, tb) by
      rw [arrive, serve_map, via_map, e]; rfl
    unfold unwrap unwrapAt
    have e₁ : (code h).len = bodyLength := rfl
    have e₂ : (code h).dec = readBody := rfl
    dsimp only
    rw [e₁, e₂]
    split <;> rename_i n
    swap; rfl
    have m : x.length - 32 = bodyLength (R.party i).roles ((R.party i).stage - 1) j i := by omega
    rw [call_via, pad_eq E l (b := i) (third_comm ..) (by rw [List.length_drop]; omega) ((List.length_take_le ..).trans (h.fits ..)), plainIn, me, m]
    cases readBody (R.party i).roles ((R.party i).stage - 1) j i _ with
    | none => rfl
    | some b =>
      dsimp only
      rw [call_via, Option.bind_some]
      cases e : ev (ans T F (R.coins i)) (headsFrom ((R.party i).keep ((R.party i).stage - 1) j b) ((R.party i).stage - 1) j) with
      | none => rw [show linkAns T F R i _ j j (.heads b) = none from e]; rfl
      | some hd =>
        rw [show linkAns T F R i _ j j (.heads b) = some hd from e]
        dsimp only
        rw [call_via, tag_eq E l (b := i) (third_comm ..), heads_eq (B := B) hd b, Option.bind_some]
        simp only [eq_comm (a := tagOn _ _ _ _ _ _)]
        rfl
theorem receive_eq (E : Expands B F) (me : (R.party i).me = i) (l : (R.party i).stage ≤ 9) (bad honest xs) :
    (Engine.Keygen.Wire.receive (X := Empty) (RX := fun e => e.elim) (code h) (padName B) (linkMac B) F c .real .byRecord R i
      bad honest xs).via (tabled T) = pure (if (R.party i).stage ≤ 2 then some (inboxOf c R i bad honest) else
        (arriveAt T F R i c (xs c)).bind fun a => (arriveAt T F R i (third i c) (xs (third i c))).map fun b => pairUp c i a b, R) := by
  unfold Engine.Keygen.Wire.receive
  dsimp only
  split
  · rfl
  · rw [via_bind, arrive_via E me l, pure_bind, via_bind, arrive_via E me l, pure_bind]
    rfl
/-- A message as it travels. -/
def travelled (st : State B) (s : ℕ) (j : Party) : Msg field (kem B) → Msg field (kem B) ⊕ Bytes
  | .body hd b => .inr (wire B st s j (.body hd b))
  | m => .inl m
theorem travel_via (E : Expands B F) (me : (R.party i).me = i) {o : Option (Msg field (kem B))} (l : r ≤ 8 ∨ o = none) (tb) :
    ((travel (code h) (padName B) (R.party i).sid o).serve
      (linkHost (X := Empty) (RX := fun e => e.elim) (linkMac B) F c .real .byRecord R i r j i) tb).via (tabled T) =
      pure (o.map (travelled (R.party i) r j), tb) := by
  rcases o with _ | _ | _ | ⟨hd, b⟩
  iterate 3 rfl
  have l := l.resolve_right nofun
  rw [travel, serve_map, via_map, wrap, call_via, call_via, tag_eq E l (b := j) rfl, show (code h).enc = bodyBytes from rfl,
    pad_eq E l (b := j) rfl (tagOn_length ..) (bodyBytes_small b).2.le, heads_eq (B := B) hd b]
  simp only [Option.map_some, travelled, wire, me]
  rfl
theorem send_eq (E : Expands B F) (me : (R.party i).me = i) (z : i ≠ c) {s : ℕ} {out : Outbox field (kem B)}
    (l : s ≤ 8 ∨ out = fun _ => none) (own : out i = none) :
    (Engine.Keygen.Wire.send (X := Empty) (RX := fun e => e.elim) (code h) (padName B) (linkMac B) F c .real .byRecord R i s out).via
      (tabled T) = pure (fun j => (out j).map (travelled (R.party i) s j), R) := by
  unfold Engine.Keygen.Wire.send
  dsimp only
  rw [via_bind, travel_via E me (l.imp_right fun e => by rw [e]), pure_bind, via_bind, travel_via E me (l.imp_right fun e => by rw [e]),
    pure_bind]
  refine congrArg (fun f => (pure (f, R) : world.Prog _)) (funext fun j => ?_)
  unfold pairUp
  split <;> rename_i x
  · rw [x]
  · split <;> rename_i y
    · rw [y]
    · rw [(honest_cases z x).resolve_right y, own]; rfl

end Refine.Nunatak.Keygen.Game
