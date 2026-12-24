import Refine.Nunatak.Proof.Keygen.Receive
import Refine.Nunatak.Proof.Keygen.Bodies
/-! # Rounds 0 and 1 and the pair keys of the model's party, on the answers -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)

open Mldsa (read)

variable {H : Hashes} {own : Bytes} {x : nunatak.keygen.Keygen} {st : State H}
variable (H own) in
/-- What key generation and an import both hold in their first rounds. -/
structure Early (x : nunatak.keygen.Keygen) (st : State H) : Prop where
  party : x.party.val = st.me
  seed : bytes x.own.val = own
  nonce : bytes x.nonce.val = str32 st.fresh
  hello : ∀ j : Party, st.stage = 1 ∧ j = st.me ∨ st.stage = 2 →
    ∃ h ∈ st.heard₀ j, h.2.length = 2 - j.val ∧ bytes ((x.heard.val[0]!).val[j.val]!).val = helloBytes H h
  cts : st.stage = 2 → ∃ c ∈ st.heard₁ st.me, c.length = st.me.val ∧ bytes ((x.heard.val[1]!).val[st.me.val]!).val = ctsBytes H c
  secrets : st.stage = 2 → ∀ j < st.me,
    Is H own (st.shared (fun _ => none) j) fun k => bytes (x.keys.val[(third st.me j).val]!).val = str32 k
  unused : bytes (x.keys.val[st.me.val]!).val = List.replicate 32 0
theorem Holds.early (h : Holds H own x st) : Early H own x st :=
  ⟨h.place.1, h.seeds.1, h.seeds.2, h.hello, h.cts, h.secrets, h.unused⟩
/-- The byte of the job in the run's name. -/
def JobByte (job : Job) (b : Fin 256) : Prop :=
  job = .Import ∧ b = 0 ∨ ∃ roles ρ, job = .Generate roles ∧ IsRoles roles ρ ∧ b = .ofNat 256 (3 * ρ 0 + ρ 1)
def ctsOf (st : State H) (P : Party → Bytes) (j : Party) : Cts (kem H) :=
  if j = st.me then (st.heard₁ j).getD [] else blocksAt (P j) 0 j.val
def sidOf (st : State H) (P : Party → Bytes) (b : Fin 256) : Str64 := read64 (H.sha (ascii "nunatak/keygen" ++ [b] ++
  (List.finRange 3).flatMap (fun j => helloBytes H ((st.heard₀ j).getD default)) ++ (List.finRange 3).flatMap (ctsBytes H <| ctsOf st P ·)))
variable (own) in
def keysOf (st : State H) (P : Party → Bytes) (sid : Str64) (p : Party) : Str32 :=
  if p = st.me then 0 else (record H ((run H own (st.shared (some <| ctsOf st P ·) (third st.me p))).getD 0) sid).pair
variable (own) in
/-- The state of round 2 once it has the run's name and the pair keys. -/
def keyedState (st : State H) (P : Party → Bytes) : State H :=
  let sid := sidOf st P (.ofNat 256 (3 * st.roles 0 + st.roles 1))
  { st with stage := 3, heard₁ := fun j => some (ctsOf st P j), sid := sid, keys := keysOf own st P sid }
/-- The rest of round 2. -/
def dealing (st : State H) : Program H (Outbox field (kem H) × State H) :=
  if st.role = 0 then do
    let xA ← st.digits 0
    let xB ← st.digits 1
    let o₁ ← st.dealtOne
    let o₂ := dealtTwo xA xB o₁
    let (lv, g) ← st.prove 0 (u₀ xA) (negDealt o₁) (v₀ xB) (negDealt o₂) 0 (.inl o₂)
    pure (← st.sendWith 2 [(st.roles 1, .digests g), (st.roles 2, .dealt o₂ lv)], st)
  else if st.role = 1 then do
    let o₁ ← st.dealtOne
    let xC ← st.digits 2
    let sA ← st.seedPiece 0
    let d₁ := dOf o₁ xC sA
    let δ₁ ← st.held 0 o₁
    let (lv, g) ← st.prove 1 (uOf o₁) (negPiece sA) (vOf xC) (negPiece d₁) δ₁ (.inr d₁)
    pure (← st.sendWith 2 [(st.roles 0, .digests g), (st.roles 2, .signer δ₁ d₁ lv)], st)
  else pure (fun _ => none, st)
theorem run_mapM {α β : Type} (f : α → Program H β) (g : α → β) (l : List α) (h : ∀ a ∈ l, run H own (f a) = some (g a)) :
    run H own (l.mapM f) = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [run_mapM_cons, h a (by simp), ih fun b m => h b (by simp [m])]; rfl
theorem others_mem (j : Party) : j ∈ st.others ↔ j ≠ st.me := by simp [PState.others]
variable (H own) in
def eksOf (me : Party) : List (kem H).EK := ((List.finRange 3).filter (me < ·)).map fun j => ((kem H).keygen (coinsOf H own j)).1
theorem eksOf_length (me : Party) : (eksOf H own me).length = 2 - me.val := by
  rw [eksOf, List.length_map]; revert me; decide
theorem run_round₀ : run H own st.round₀ = some (fun j => if j = st.me then none else some (.hello (st.fresh, eksOf H own st.me)),
    { st with stage := 1, heard₀ := Function.update st.heard₀ st.me (some (st.fresh, eksOf H own st.me)) }) := by
  unfold PState.round₀
  rw [run_bind, run_mapM _ (fun j => ((kem H).keygen (coinsOf H own j)).1) _ fun _ _ => rfl]
  rfl
def helloOf (st : State H) (P : Party → Bytes) (j : Party) : Hello (kem H) :=
  if j = st.me then (st.heard₀ j).getD default else (read32 (P j), blocksAt (P j) 32 (2 - j.val))
def ekOf (me : Party) (P : Party → Bytes) (j : Party) : Fin 1568 → Fin 256 := fix 1568 ((P j).drop (32 + 1568 * (me.val - j.val - 1)))
variable (H own) in
def sentCts (me : Party) (P : Party → Bytes) : Cts (kem H) :=
  ((List.finRange 3).filter (· < me)).map fun j => ((kem H).encaps (ekOf me P j) (coinsOf H own j)).1
theorem sentCts_length (me : Party) (P) : (sentCts H own me P).length = me.val := by
  rw [sentCts, List.length_map]; revert me; decide
theorem ekFor_helloOf (P : Party → Bytes) {j : Party} (l : j < st.me) :
    PState.ekFor (helloOf st P j) st.me j = some (ekOf st.me P j) := by
  have := st.me.isLt
  have : j.val < st.me.val := l
  rw [helloOf, if_neg l.ne, PState.ekFor]
  exact blocksAt_get _ _ (by omega)
theorem run_round₁ (E : Early H own x st) (one : st.stage = 1) (P : Party → Bytes) :
    run H own (st.round₁ (inbox H own st P)) = if ∃ j, KeyRefused H own j st.me (P j) then none else
      some (fun j => if j = st.me then none else some (.cts (sentCts H own st.me P)),
        { st with stage := 2, heard₀ := fun j => some (helloOf st P j),
                  heard₁ := Function.update st.heard₁ st.me (some (sentCts H own st.me P)) }) := by
  have box (j) (ne : j ≠ st.me) : inbox H own st P j = if KeyRefused H own j st.me (P j) then some (.cts [])
      else some (.hello (read32 (P j), blocksAt (P j) 32 (2 - j.val))) := by simp only [inbox, ne, one, if_false]
  obtain ⟨h, eh, lh, -⟩ := E.hello st.me (.inl ⟨one, rfl⟩)
  unfold PState.round₁ PState.expect
  rw [run_bind, run_need, if_pos fun j ne => by rw [box j ne, others_mem]; split <;> simp [ne]]
  simp -zeta only [Option.bind]
  extract_lets hs
  rw [run_bind, run_need]
  by_cases bad : ∃ j, KeyRefused H own j st.me (P j)
  · obtain ⟨j, r⟩ := id bad
    rw [if_pos bad, if_neg fun a => ?_]
    · rfl
    obtain ⟨_, a, -⟩ := a j
    simp only [hs, r.1.ne, if_false, box j r.1.ne, r, if_true] at a
    cases a
  · have e : hs = fun j => some (helloOf st P j) := by
      funext j
      by_cases m : j = st.me
      · simp only [hs, helloOf, m, if_true]; rw [eh]; rfl
      · have : ¬ KeyRefused H own j st.me (P j) := fun r => bad ⟨j, r⟩
        simp only [hs, helloOf, m, if_false, box j m, this]
    clear_value hs
    subst e
    have len (j) : (helloOf st P j).2.length = 2 - j.val := by
      unfold helloOf
      split
      · rename_i e; rw [e, eh]; exact lh
      · exact blocksAt_length ..
    rw [if_neg bad, if_pos fun j => ⟨_, rfl, len j⟩]
    refine (run_bind _ _).trans ?_
    rw [run_mapM _ (fun j => ((kem H).encaps (ekOf st.me P j) (coinsOf H own j)).1) _ fun j m => by
      simp only [ekFor_helloOf P (show j < st.me by simpa using m)]; rfl]
    rfl
theorem ctsOf_ne (P : Party → Bytes) {j : Party} (ne : j ≠ st.me) : ctsOf st P j = blocksAt (P j) 0 j.val := if_neg ne
theorem ctsOf_me (P : Party → Bytes) {c} (e : st.heard₁ st.me = some c) : ctsOf st P st.me = c := by
  unfold ctsOf; exact (if_pos rfl).trans (by rw [e]; rfl)
theorem third_third {i j : Party} : third i (third i j) = j := by revert i j; decide
theorem shared_some (E : Early H own x st) (two : st.stage = 2) (P : Party → Bytes) {j : Party} (ne : j ≠ st.me) :
    run H own (st.shared (some <| ctsOf st P ·) j) = if st.me < j then
      some ((kem H).decaps ((kem H).keygen (coinsOf H own j)).2 (fix 1568 ((P j).drop (1568 * st.me.val))))
      else run H own (st.shared (fun _ => none) j) := by
  unfold PState.shared
  split
  · rename_i l
    have : (ctsOf st P j)[st.me.val]? = some (fix 1568 ((P j).drop (0 + 1568 * st.me.val))) := by
      rw [ctsOf_ne P ne]; exact blocksAt_get _ _ l
    simp only [Option.bind, this, Nat.zero_add]
    rfl
  · rfl
theorem shared_isSome (E : Early H own x st) (two : st.stage = 2) (P : Party → Bytes) {j : Party} (ne : j ≠ st.me) :
    ∃ k, run H own (st.shared (some <| ctsOf st P ·) j) = some k := by
  rw [shared_some E two P ne]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨k, e, -⟩ := E.secrets two j (lt_of_le_of_ne (not_lt.1 ‹_›) ne)
    exact ⟨k, e⟩
theorem run_round₂ (E : Early H own x st) (two : st.stage = 2) (P : Party → Bytes) :
    run H own (st.round₂ (inbox H own st P)) = run H own (dealing (keyedState own st P)) := by
  have box (j) (ne : j ≠ st.me) : inbox H own st P j = some (.cts (blocksAt (P j) 0 j.val)) := by
    simp only [inbox, ne, two, if_false]
  obtain ⟨c, ec, lc, -⟩ := E.cts two
  have n₁ : st.me + 1 ≠ st.me := by generalize st.me = p; revert p; decide
  have n₂ : st.me + 2 ≠ st.me := by generalize st.me = p; revert p; decide
  obtain ⟨k₁, e₁⟩ := shared_isSome E two P n₁
  obtain ⟨k₂, e₂⟩ := shared_isSome E two P n₂
  have keys (sid) : (fun p => if p = third st.me (st.me + 1) then (record H k₁ sid).pair
      else if p = third st.me (st.me + 2) then (record H k₂ sid).pair else 0) = keysOf own st P sid := by
    funext p
    unfold keysOf
    have : ∀ m p : Party, p = m ∧ p ≠ third m (m + 1) ∧ p ≠ third m (m + 2) ∨ p ≠ m ∧ (p = third m (m + 1) ∨
      p ≠ third m (m + 1) ∧ p = third m (m + 2)) := by decide
    rcases this st.me p with ⟨a, b, c⟩ | ⟨a, b | ⟨b, c⟩⟩
    · rw [if_neg b, if_neg c, if_pos a]
    · rw [if_pos b, if_neg a, b, third_third, e₁]; rfl
    · rw [if_neg b, if_pos c, if_neg a, c, third_third, e₂]; rfl
  unfold PState.round₂ PState.expect
  rw [run_bind, run_need, if_pos fun j ne => by rw [box j ne, others_mem]; simp [ne]]
  simp -zeta only [Option.bind]
  extract_lets +onlyGivenNames cs
  have e : cs = fun j => some (ctsOf st P j) := by
    funext j
    by_cases m : j = st.me
    · simp only [cs, m, if_true, ctsOf_me P ec]; exact ec
    · simp only [cs, ctsOf_ne P m, m, if_false, box j m]
  clear_value cs
  subst e
  have len (j) : (ctsOf st P j).length = j.val := by
    by_cases m : j = st.me
    · rw [m, ctsOf_me P ec]; exact lc
    · rw [ctsOf_ne P m]; exact blocksAt_length ..
  rw [run_bind, run_need, if_pos fun j => ⟨_, rfl, len j⟩, Option.bind, run_bind, e₁, Option.bind, run_bind, e₂, Option.bind,
    run_bind, run_ask, Option.bind, run_bind, run_kem, Option.bind, run_bind, run_kem, Option.bind]
  simp only [answers, keys]
  rfl

end Refine.Nunatak.Keygen
