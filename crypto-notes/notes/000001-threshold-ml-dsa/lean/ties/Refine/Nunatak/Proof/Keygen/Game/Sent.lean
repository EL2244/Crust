import Refine.Nunatak.Proof.Keygen.Game.Open
import Refine.Nunatak.Proof.Keygen.Game.Ans
import Refine.Nunatak.Proof.Keygen.Game.Returns
/-! # The parts of a reply, and the links under each party's hashes -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

section Parts
variable {H : Hashes} {own : Bytes} {st st' : State H} {box out : Outbox field (kem H)} {j : Party}
variable (e : run H own (st.step noExt expandA box) = some (out, st')) (l : st.stage ≤ 8)
include e l
/-- In rounds 0 and 1 the reply is the broadcast, and it reads back. -/
theorem sealed_early (lo : st.stage < 2) (z : j ≠ st.me) : ∃ m, out j = some m ∧ sealed H st' st.stage out = msgBytes H m ∧
    (msgBytes H m).length = messageLength st.roles st.stage st.me j ∧ m = (if st.stage = 0 then
      .hello (read32 (msgBytes H m), blocksAt (msgBytes H m) 32 (2 - st.me.val)) else .cts (blocksAt (msgBytes H m) 0 st.me.val)) := by
  have S := stepped (A := answers H own) expandA e
  have ⟨m, x⟩ : ∃ m, out j = some m := by
    unfold PState.step at e
    obtain k | k : st.stage = 0 ∨ st.stage = 1 := by omega
    all_goals rw [k] at e
    · obtain ⟨h, -, x⟩ := ReadBack.round₀_post _ e
      exact ⟨_, (congrFun x j).trans (if_neg z)⟩
    · obtain ⟨h, -, x⟩ := ReadBack.round₁_post _ _ e
      exact ⟨_, (congrFun x j).trans (if_neg z)⟩
  obtain ⟨n, back⟩ := (reads H own st box _ e l j z).2 m x
  refine ⟨m, x, by rw [sealed, if_pos lo, S.same.1, ← S.own.2.2 lo j z, x]; rfl, by rwa [messageLength, if_neg (by omega)], ?_⟩
  rcases m with g | g | ⟨hd, b⟩
  · rw [if_pos back.1]; exact congrArg Msg.hello back.2.symm
  · rw [if_neg (by have := back.1; omega)]; exact congrArg Msg.cts back.2.symm
  · exact absurd back.1 (by omega)
/-- From round 2 on each message is a body. -/
theorem sent_body (two : 2 ≤ st.stage) {m} (x : out j = some m) : ∃ hd b, m = .body hd b := by
  have z : j ≠ st.me := fun k => by rw [k, (stepped (A := answers H own) expandA e).own.1] at x; cases x
  have back := ((reads H own st box _ e l j z).2 m x).2
  rcases m with g | g | ⟨hd, b⟩
  exacts [absurd back.1 (by omega), absurd back.1 (by omega), ⟨hd, b, rfl⟩]
omit l in
/-- The key that a party sends a higher one in round 0 is its public key for that party. -/
theorem hello_key (s : st.stage = 0) (up : st.me < j) {h} (x : out j = some (.hello h))
    (len : (H.publicKey (.ofFn (coinsOf H own j).1)).length = 1568) :
    ((helloBytes H h).drop (32 + 1568 * (j.val - st.me.val - 1))).take 1568 = H.publicKey (.ofFn (coinsOf H own j).1) := by
  unfold PState.step at e
  rw [s] at e
  obtain ⟨ks, k, e⟩ := bind_some (show run H own st.round₀ = _ from e)
  have m (l : List Party) : run H own (l.mapM fun j => Engine.Keygen.kem (.keypair j)) =
      some (l.map fun j => fix 1568 (H.publicKey (.ofFn (coinsOf H own j).1))) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (run_mapM_cons _ a l).trans (by rw [ih]; rfl)
  cases e
  simp only [up.ne', if_false] at x
  cases x
  cases (m _).symm.trans k
  have n := (by decide : ∀ i j : Party, i < j → j.val - i.val - 1 < ((List.finRange 3).filter (i < ·)).length ∧
      ((List.finRange 3).filter (i < ·))[j.val - i.val - 1]? = some j) _ _ up
  rw [helloBytes, ← List.drop_drop, List.drop_left' (str32_length _), ← List.append_nil (List.flatMap _ _),
    flatMap_block _ _ 1568 (fun _ => List.length_ofFn) [] _ (by simpa using n.1), List.take_left' List.length_ofFn,
    List.getElem_map, (List.getElem?_eq_some_iff.1 n.2).2, ofFn_fix_take len.ge, ← len, List.take_length]
end Parts

variable {B : Hashes} {C : Outside B} {T : Tables B} {cs : Party → (kem B).Coins} {n : Str32} {st : State B} {r : ℕ} {i j : Party}
theorem tag_links (x) : tagOn (hashes T cs C n) st r i j x = tagOn B st r i j x :=
  congrFun (congrFun (congrFun (congrFun (congrFun (C.links T n cs).1 st) r) i) j) x
theorem pad_links {tag : Bytes} (l : tag.length = 32) (x) : padded (hashes T cs C n) st r i j tag x = padded B st r i j tag x :=
  (C.links T n cs).2 st r i j tag x l
theorem wire_links (hd b) : wire (hashes T cs C n) st r j (.body hd b) = wire B st r j (.body hd b) := by
  unfold wire
  rw [tag_links, pad_links (tagOn_length ..)]
  rfl
theorem plain_links {w : Bytes} (l : 32 ≤ w.length) : plainIn (hashes T cs C n) st r j w = plainIn B st r j w :=
  pad_links (by rw [List.length_drop]; omega) _
theorem key_length (C : Outside B) (P : Points B T) (f : Fin 64 → Fin 256) : (B.publicKey (.ofFn f)).length = 1568 := by
  letI := C.X T 0 fun _ => (0, 0)
  obtain ⟨v, -, a, b⟩ := WP.spec_imp_exists ((C.runs T 0 (fun _ => (0, 0)) P).publicKey (arr 64#usize f))
  have e : bytes (arr 64#usize f).val = .ofFn f := bytes_arr 64#usize f
  rw [← e]
  exact (congrArg List.length a.symm).trans (by simpa [bytes] using b)
theorem coins_length (C : Outside B) (P : Points B T) (f : Fin 32 → Fin 256) (x : Bytes) :
    (B.coins (.ofFn f) (x.take 1568)).length = 32 := by
  letI := C.X T 0 fun _ => (0, 0)
  obtain ⟨z, -, e⟩ := slice_of_length (x := x.take 1568) (by rw [List.length_take]; omega)
  obtain ⟨v, -, a⟩ := WP.spec_imp_exists ((C.runs T 0 (fun _ => (0, 0)) P).coins (arr 32#usize f) z)
  rw [← e, ← show bytes (arr 32#usize f).val = .ofFn f from bytes_arr 32#usize f]
  exact (congrArg List.length a.symm).trans (by simp [bytes])

end Refine.Nunatak.Keygen.Game
