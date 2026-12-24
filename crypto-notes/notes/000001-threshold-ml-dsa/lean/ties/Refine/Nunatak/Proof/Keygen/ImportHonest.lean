import Refine.Nunatak.Proof.Keygen.ImportHonestLink
import Refine.Nunatak.Proof.Keygen.Honest
/-! # An honest import ends with shares of the dealt key -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest.Import
open Classical Function Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
  Nunatak.Engine.Keygen
open Session (near third_facts)

variable (H : Hashes) (own : Party → Bytes) (K : Dealing) (fresh : Party → Str32)
def sidOf : Str64 := read64 (H.sha (ascii "nunatak/keygen" ++ [0] ++
  (List.finRange 3).flatMap (fun j => helloBytes H (helloOf H own fresh j)) ++
  (List.finRange 3).flatMap (fun j => ctsBytes H (ctsOf H own j))))
def keyOf (p : Party) : Str32 := (record H (secretOf H own p) (sidOf H own fresh)).pair
/-- A state that holds the run's name and all pair keys. -/
def whole : State H := { (PState.init 0 (.refl _) 0 : State H) with sid := sidOf H own fresh, keys := keyOf H own fresh }
def part (j : Party) : Vec 6 Fq := tOf (expandA K.rho) (K.piece j)
def hashOf (j : Party) : Fin 32 → Fin 256 := H.mac
  (str32 ((record H (keyOf H own fresh (j + 1)) (sidOf H own fresh)).opening (PState.openIdx j 1))) (label "open") (packQ (part K j))
def body : ℕ → Party → Party → Body field
  | 2, i, j => .t (if i = j + 1 then .inl (part K j) else .inr (read32 (.ofFn (hashOf H own K fresh j))))
  | _, i, j => .echo (echoOf K (whole H own fresh) i j) (sealOf K (whole H own fresh) j)
def sent : ℕ → Party → Outbox field (kem H)
  | 0, p => toAll H (.hello (helloOf H own fresh p)) p
  | 1, p => toAll H (.cts (ctsOf H own p)) p
  | r + 2, p => fun j => if j = p then none else some (.body (none, none) (body H own K fresh (r + 2) p j))
def plain (r : ℕ) (p i : Party) : Bytes := (sent H own K fresh r i p).elim [] (msgBytes H)
def keyed (s : ℕ) (p : Party) : State H := { state₂ H own (.refl _) fresh p with
  stage := s, sid := sidOf H own fresh, keys := fun j => if j = p then 0 else keyOf H own fresh j }
def state : ℕ → Party → State H
  | 0, p => .init p (.refl _) (fresh p)
  | 1, p => state₁ H own (.refl _) fresh p
  | 2, p => state₂ H own (.refl _) fresh p
  | 3, p => keyed H own fresh 3 p
  | 4, p => keyed H own fresh 4 p
  | _, p => { keyed H own fresh 5 p with
      kept := some ⟨update K.piece p 0, K.key⟩
      got := fun _ j => some (.echo (read64 (plain H own K fresh 3 p j)) (read64 ((plain H own K fresh 3 p j).drop 64))) }
def wire (r : ℕ) (i j : Party) : Bytes := (sent H own K fresh r i j).elim [] fun m => if r < 2 then msgBytes H m else
  let tag := tagOn H (whole H own fresh) r i j (msgBytes H m)
  padded H (whole H own fresh) r i j tag (msgBytes H m) ++ tag
variable {H own K fresh} {r s : ℕ} {p i j : Party}
theorem sent_self (r p) : sent H own K fresh r p p = none := by
  match r with
  | 0 | 1 | r + 2 => simp [sent, toAll]
theorem keyed_link (d : i ≠ j) (e : p = i ∨ p = j) (n : ℕ) :
    tagOn H (keyed H own fresh s p) n i j = tagOn H (whole H own fresh) n i j ∧
      padded H (keyed H own fresh s p) n i j = padded H (whole H own fresh) n i j := by
  have k : (keyed H own fresh s p).keys (third i j) = (whole H own fresh).keys (third i j) :=
    if_neg (by rcases e with rfl | rfl; exacts [(third_facts _ _ d).1, (third_facts _ _ d).2])
  exact ⟨funext fun _ => by rw [tagOn, tagOn, k]; rfl, funext₂ fun _ _ => by rw [padded, padded, k]; rfl⟩
theorem keyed_echo (d : i ≠ j) (e : p = i ∨ p = j) : echoOf K (keyed H own fresh s p) i j = echoOf K (whole H own fresh) i j := by
  have k : (keyed H own fresh s p).keys (third i j) = (whole H own fresh).keys (third i j) :=
    if_neg (by rcases e with rfl | rfl; exacts [(third_facts _ _ d).1, (third_facts _ _ d).2])
  rw [echoOf, echoOf, k]; rfl
theorem keyed_seal (d : j ≠ p) : sealOf K (keyed H own fresh s p) j = sealOf K (whole H own fresh) j := by
  have k : (keyed H own fresh s p).keys j = (whole H own fresh).keys j := if_neg d
  rw [sealOf, sealOf, k]; rfl
theorem body_length (hr : r ≤ 1) (d : j ≠ i) :
    (bodyBytes (body H own K fresh (r + 2) i j)).length + 32 = importLength (r + 2) i j := by
  match r, hr with
  | 0, _ =>
    show _ = if i = j then 0 else openedT i j + 32
    simp only [body, bodyBytes, openedT, if_neg d.symm]
    split <;> simp [tBytes]
  | 1, _ =>
    show _ = if i = j then 0 else 160
    simp [body, bodyBytes, d.symm]
theorem wire_length (hr : r ≤ 3) (i j) : (wire H own K fresh r i j).length = importLength r i j := by
  unfold wire
  by_cases d : j = i
  · subst d; simp [sent_self, importLength]
  match r, hr with
  | 0, _ => simp [sent, toAll, d, msgBytes, importLength, Ne.symm d, hello_length, mul_comm]
  | 1, _ =>
    have : (ctsOf H own i).length = i.val := by rcases three_cases i with rfl | rfl | rfl <;> rfl
    simp [sent, toAll, d, msgBytes, importLength, Ne.symm d, this, mul_comm]
  | r + 2, hr =>
    rw [← body_length (H := H) (own := own) (K := K) (fresh := fresh) (by omega) d]
    simp [sent, d, msgBytes, padded, tagOn]
theorem state_me (r p) : (state H own K fresh r p).me = p := by unfold state; split <;> rfl
theorem state_stage (hr : r ≤ 4) (p) : (state H own K fresh r p).stage = r := by interval_cases r <;> rfl
theorem state_sealed (hr : r ≤ 3) :
    sealed H (state H own K fresh (r + 1) p) r (sent H own K fresh r p) = replyOf (wire H own K fresh) r p := by
  unfold Keygen.sealed replyOf
  rw [state_me]
  split
  · rename_i x; simp only [wire, x, if_true]
  · rename_i x
    have k : state H own K fresh (r + 1) p = keyed H own fresh (r + 1) p := by
      obtain rfl | rfl : r = 2 ∨ r = 3 := by omega
      all_goals rfl
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    refine congrArg (List.flatMap · _) (funext fun j => ?_)
    by_cases d : p = j
    · subst d; simp [wire, sent_self]
    · simp only [wire, x, if_false, k, (keyed_link d (.inl rfl) _).1, (keyed_link d (.inl rfl) _).2, sent, if_neg (Ne.symm d),
        Option.elim, headBytes, List.nil_append]
theorem state_opened (hr : r ≤ 3) : openWith H (fun _ _ _ => []) importLength (state H own K fresh (r + 1) p)
    (inputOf (wire H own K fresh) (r + 1) p) = .ok (plain H own K fresh r p) := by
  have := openWith_wire (H := H) (st := state H own K fresh (r + 1) p) (pre := fun _ _ _ => [])
    (wire_length (H := H) (own := own) (K := K) (fresh := fresh) hr) (by omega) (state_stage (by omega) p)
    (plain H own K fresh r p) fun i => by
      rw [state_me]
      by_cases two : r < 2
      · simp only [two, true_or, if_true, wire, plain]
      by_cases d : p = i
      · subst d; simp [wire, plain, sent_self, importLength]
      have k : state H own K fresh (r + 1) p = keyed H own fresh (r + 1) p := by
        obtain rfl | rfl : r = 2 ∨ r = 3 := by omega
        all_goals rfl
      obtain ⟨r, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
      have := body_length (H := H) (own := own) (K := K) (fresh := fresh) (r := r) (by omega) d
      rw [if_neg (by omega), k]
      simp only [wire, plain, sent, if_neg d, Option.elim, if_neg two, (keyed_link (Ne.symm d) (.inr rfl) _).1,
        (keyed_link (Ne.symm d) (.inr rfl) _).2, List.nil_append]
  rwa [state_me] at this
theorem step₁ (takes : ∀ i, ¬ KeyRefused H (own p) i p (helloBytes H (helloOf H own fresh i))) :
    importStep H (own p) K (state H own K fresh 1 p) (plain H own K fresh 0 p) =
      .ok (sent H own K fresh 1 p, state H own K fresh 2 p) := by
  have e : inbox H (own p) (state₁ H own (.refl _) fresh p) (plain H own K fresh 0 p) =
      fromAll H (.hello <| helloOf H own fresh ·) p := by
    funext i
    show (if i = p then none else if KeyRefused H (own p) i p _ then _ else _) = _
    unfold fromAll
    split
    · rfl
    · rename_i d
      simp only [plain, sent, toAll, if_neg (Ne.symm d), Option.elim, msgBytes, if_neg (takes i)]
      exact congrArg (some ∘ Msg.hello) (read_hello (helloOf H own fresh i) (n := 2 - i.val) (hello_length i))
  show (run H (own p) ((state₁ H own (.refl _) fresh p).round₁ (inbox H (own p) (state₁ H own (.refl _) fresh p) _))).elim _ _ = _
  rw [e, round₁_eq]; rfl
theorem at_two {o : Bytes} {st : State H} {parts : Party → Bytes} {cs : Party → Cts (kem H)} {sid keys} (h : st.stage = 2)
    (ec : ∀ j, (if j = st.me then (st.heard₁ j).getD [] else blocksAt (parts j) 0 j.val) = cs j)
    (es : read64 (H.sha (ascii "nunatak/keygen" ++ [0] ++ (List.finRange 3).flatMap
      (fun j => helloBytes H ((st.heard₀ j).getD default)) ++ (List.finRange 3).flatMap (ctsBytes H <| cs ·))) = sid)
    (ek : ∀ k, (if k = st.me then 0 else (record H ((run H o (st.shared (some <| cs ·) (third st.me k))).getD 0) sid).pair) = keys k) :
    importStep H o K st parts = .ok (fun j => if j = st.me then none else some (.body (none, none) (.t ((run H o
      (PState.tOpening { st with stage := 3, sid := sid, keys := keys } K.ext (expandA K.rho) j)).getD (.inr 0)))),
      { st with stage := 3, sid := sid, keys := keys }) := by
  obtain rfl := funext ec
  subst es
  obtain rfl := funext ek
  unfold importStep
  simp only [h]
theorem at_three {o : Bytes} {st : State H} {parts : Party → Bytes} {v} (h : st.stage = 3)
    (t : parts (st.me + 2) = .ofFn (H.mac (str32 ((record H (st.keys (st.me + 1)) st.sid).opening (PState.openIdx st.me 1)))
      (label "open") (parts (st.me + 1)))) (u : unpackQ (6 * 256) (parts (st.me + 1)) 0 = some v)
    (w : v + tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) = K.t) :
    importStep H o K st parts = .ok (fun j => if j = st.me then none else
      some (.body (none, none) (.echo (echoOf K st st.me j) (sealOf K st j))), { st with stage := 4 }) := by
  unfold importStep
  simp only [h, u, w, ← t, ne_eq, not_true_eq_false, if_false]
theorem step₂ (A : Agree H own) : importStep H (own p) K (state H own K fresh 2 p) (plain H own K fresh 1 p) =
    .ok (sent H own K fresh 2 p, state H own K fresh 3 p) := by
  rw [at_two (cs := ctsOf H own) (sid := sidOf H own fresh) (keys := fun j => if j = p then 0 else keyOf H own fresh j) rfl
    (fun j => ?_) (by simp only [sidOf, state, state₂, Option.getD_some]) fun j => ?_]
  · refine congrArg (fun x => Except.ok (x, state H own K fresh 3 p)) (funext fun j => ?_)
    refine ite_congr rfl (fun _ => rfl) fun d => ?_
    show some (Msg.body _ (.t ((run H (own p) (PState.tOpening (keyed H own fresh 3 p) K.ext _ j)).getD _))) =
      some (Msg.body _ (.t _))
    congr 3
    unfold PState.tOpening
    show (run H (own p) (pure (part K j) >>= fun y => if p = j + 1 then _ else _)).getD _ = _
    rw [run_bind, run_pure, Option.bind_some]
    split
    · rfl
    · rename_i n
      have k : (keyed H own fresh 3 p).keys (j + 1) = keyOf H own fresh (j + 1) := if_neg (Ne.symm n)
      simp only [run_bind, run_valuesAt, Option.bind_some, run_map, run_ask, Option.map_some, Option.getD_some, k]
      rfl
  · show (if j = p then _ else _) = _
    by_cases d : j = p
    · subst d; simp [state, state₂]
    · refine (if_neg d).trans ?_
      simp only [plain, sent, toAll, if_neg (Ne.symm d), Option.elim, msgBytes]
      exact read_cts (ctsOf H own j) (by rcases three_cases j with rfl | rfl | rfl <;> rfl)
  · refine ite_congr rfl (fun _ => rfl) fun d => ?_
    have t : third p (third p j) = j := (by decide : ∀ p j : Party, third p (third p j) = j) p j
    have := shared_eq (.refl _) fresh A p (third p j) (third_facts p j (Ne.symm d)).1
    rw [t] at this
    erw [this]; rfl
theorem plain_late (d : i ≠ p) : plain H own K fresh (r + 2) p i = bodyBytes (body H own K fresh (r + 2) i p) := by
  simp only [plain, sent, if_neg d.symm, Option.elim, msgBytes]
theorem step₃ (sum : tOf (expandA K.rho) (∑ p, K.piece p) = K.t) :
    importStep H (own p) K (state H own K fresh 3 p) (plain H own K fresh 2 p) =
      .ok (sent H own K fresh 3 p, state H own K fresh 4 p) := by
  obtain ⟨n₁, n₂, n₃⟩ := near p
  have v : plain H own K fresh 2 p (p + 1) = packQ (part K p) := by rw [plain_late n₁]; simp [body, bodyBytes, tBytes]
  have t : plain H own K fresh 2 p (p + 2) = .ofFn (hashOf H own K fresh p) := by
    rw [plain_late n₂]
    simp only [body, bodyBytes, if_neg n₃, tBytes]
    exact str32_read32' (by simp)
  have k : (keyed H own fresh 3 p).keys (p + 1) = keyOf H own fresh (p + 1) := if_neg n₁
  have u : unpackQ (6 * 256) (packQ (part K p)) 0 = some (part K p) := by
    simpa using unpackQ_packQ₀ (part K p) [] (by decide)
  have whole : part K p + part K (p + 1) + part K (p + 2) = K.t := by
    rw [← sum, Fin.sum_univ_three, ← tOf_sum]
    unfold part
    rcases three_cases p with rfl | rfl | rfl
    · rfl
    · show tOf _ (K.piece 1) + tOf _ (K.piece 2) + tOf _ (K.piece 0) = _; abel
    · show tOf _ (K.piece 2) + tOf _ (K.piece 0) + tOf _ (K.piece 1) = _; abel
  rw [at_three (st := state H own K fresh 3 p) (v := part K p) rfl (t.trans (by rw [state_me, v]; erw [k]; rfl))
    (by rw [state_me, v, u]) whole]
  refine congrArg (fun x => Except.ok (x, state H own K fresh 4 p)) (funext fun j => ?_)
  refine ite_congr rfl (fun _ => rfl) fun d => ?_
  show some (Msg.body _ (.echo (echoOf K (keyed H own fresh 3 p) p j) (sealOf K (keyed H own fresh 3 p) j))) = _
  rw [keyed_echo (Ne.symm d) (.inl rfl), keyed_seal d]; rfl
theorem step₄ : importStep H (own p) K (state H own K fresh 4 p) (plain H own K fresh 3 p) =
    .ok (fun _ => none, state H own K fresh 5 p) := by
  obtain ⟨n₁, n₂, -⟩ := near p
  have b (j : Party) (d : j ≠ p) : plain H own K fresh 3 p j =
      str64 (echoOf K (whole H own fresh) j p) ++ str64 (sealOf K (whole H own fresh) p) := plain_late (r := 1) d
  show (if ∃ j ≠ p, read64 (plain H own K fresh 3 p j) ≠ echoOf K (keyed H own fresh 4 p) j p then _
    else if (plain H own K fresh 3 p (p + 1)).drop 64 ≠ (plain H own K fresh 3 p (p + 2)).drop 64 then _ else _) = _
  rw [if_neg (by rintro ⟨j, d, x⟩; exact x (by rw [b j d, read64_str64, keyed_echo d (.inr rfl)])),
    if_neg (not_not.2 (by rw [b _ n₁, b _ n₂, List.drop_left' (str64_length _), List.drop_left' (str64_length _)]))]
  rfl
theorem ok_bind {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl
theorem course (A : Agree H own) (takes : ∀ p i, ¬ KeyRefused H (own p) i p (helloBytes H (helloOf H own fresh i)))
    (sum : tOf (expandA K.rho) (∑ p, K.piece p) = K.t) :
    ImportCourse H own K (state H own K fresh) (inputOf (wire H own K fresh)) (replyOf (wire H own K fresh)) := by
  refine ⟨fun _ => state_stage, fun r hr p => ?_, fun r hr => relayWith_wire (wire_length (by omega)) hr
    (fun i => by simp [importLength]) fun two i j d => ?_⟩
  · unfold importNext
    match r, hr with
    | 0, _ =>
      refine ⟨sent H own K fresh 0 p, ?_, fun _ => state_sealed (by omega)⟩
      show (run H (own p) (PState.init p (.refl _) (fresh p)).round₀).elim _ _ = _
      rw [round₀_eq]; rfl
    | 1, _ => exact ⟨_, by rw [state_opened (by omega)]; exact ok_bind.trans <| step₁ (takes p), fun _ => state_sealed (by omega)⟩
    | 2, _ => exact ⟨_, by rw [state_opened (by omega)]; exact ok_bind.trans <| step₂ A, fun _ => state_sealed (by omega)⟩
    | 3, _ => exact ⟨_, by rw [state_opened (by omega)]; exact ok_bind.trans <| step₃ sum, fun _ => state_sealed (by omega)⟩
    | 4, _ => exact ⟨_, by rw [state_opened (by omega)]; exact ok_bind.trans <| step₄, fun x => absurd x (by omega)⟩
  · match r, two with
    | 0, _ | 1, _ => simp [wire, sent, toAll, d.symm, (near i).1]
/-- **An honest import ends.** -/
theorem importCompletes [nunatak.Ext] (R : Runs H) (C : Imports H) : ImportCompletes H := by
  intro own x K fresh sum hx kem
  obtain ⟨y, e, hy⟩ := import_run C (course (fresh := fresh) (agree R kem) (takes R kem fresh) sum) 4 le_rfl x
    (fun _ => alloc.vec.Vec.new U8) fun p => ⟨hx p, rfl⟩
  rw [show List.replicate 3 (alloc.vec.Vec.new U8) = List.ofFn fun _ : Party => alloc.vec.Vec.new U8 from rfl, e]
  refine (WP.spec_ok _).2 ⟨y, keyOf H own fresh, rfl, fun p => ?_⟩
  obtain ⟨sh, kept, share⟩ := hy p
  obtain rfl : ⟨update K.piece p 0, K.key⟩ = sh := Option.some.inj kept
  exact ⟨_, rfl, fun j d => if_neg d, share⟩
/-- **The dealing sums to the key.** -/
theorem splits (H : Hashes) : Splits H := by
  intro sk seed keys K h
  unfold splitFor splitOf at h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h
  · cases h
    have (a b c : ModPair) : ∑ p : Party, (![a, b, c - a - b] : Party → ModPair) p = c := by
      rw [Fin.sum_univ_three]
      show a + b + (c - a - b) = c
      abel
    exact ⟨this .., by rw [this]; rfl⟩
  · cases h

end Refine.Nunatak.Keygen.Honest.Import
