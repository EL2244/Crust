import Refine.Nilas.Witness.HostMoves
import ShortLived.Proof.Ledger
/-! # The model's steps pass on the requests of the honest run -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting} {g : Y.Table} {a : Rho × Mat}

/-! ## The model's steps pass -/
section Steps
variable (hT : Y.T = 2) {p i : ℕ} {u u₁ u₂ : Seed} (hi : i = 1 ∧ u = u₁ ∨ i = 2 ∧ u = u₂) {L : Nilas.Committee Bytes}
  {s : Common.Pair}
include hT hi
theorem open_passes (hn : L.n = 2) {salt sum} : let ds := [(g (.share (g (.list L)) 1 u₁)).1, (g (.share (g (.list L)) 2 u₂)).1]
    let kid := g (.key (g (.list L)) [1, 2] ds salt ⟨0, 0, []⟩)
    eval g (Nilas.open Y.P [1, 2] ds salt sum ⟨0, 0, []⟩ (run g p i L s u none none (fun _ => none) 0 0)) =
      some (.ok u, run g p i L s u (some ⟨[1, 2], ds, salt, sum, ⟨0, 0, []⟩, kid, g (.turn kid)⟩) none (fun _ => none) 0 0) := by
  intro ds kid
  rw [Nilas.open, if_neg (by simp), if_neg (not_not.2 ⟨⟨hT.symm, by simp, by simp [hn], by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩,
    hT.symm⟩), if_neg (not_not.2 (by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)), if_neg (by simp)]
  rfl
omit hi in
theorem finish_passes {o : Nilas.Opened} (hS : o.S = [1, 2]) (hd : o.ds = [(g (.share (g (.list L)) 1 u₁)).1, (g (.share (g (.list L)) 2 u₂)).1]) :
    ∃ msg key, eval g (Nilas.finish Y.P a [u₁, u₂] (run g p i L s u (some o) none (fun _ => none) 0 0)) =
      some (.ok msg, run g p i L s u (some o) (some key) (fun _ => none) 0 0) := by
  simp only [Nilas.finish, hS, hd]
  rw [if_neg (by exact fun c => c hT.symm), eval_bind, eval_mapM g _ _ (fun x => g (.share (g (.list L)) x.1 x.2)) fun _ _ => rfl,
    Option.bind_some, if_neg (by exact fun c => c rfl)]
  exact ⟨_, _, rfl⟩
variable {o : Nilas.Opened} (hS : o.S = [1, 2]) {key : Vec 6 Fq} {v : Seed} {n : Common.Pair} {salt : Nilas.Salt}
include hS
theorem reveal_passes (cap : 0 < Y.P.cap) {sum} : let ds := [(g (.nonce o.kid 1 u₁)).1, (g (.nonce o.kid 2 u₂)).1]
    let c := (g (.nonce o.kid i u)).1
    ∃ mu r, eval g (Nilas.reveal Y.P a 0 salt ds sum [] [] (run g p i L s v (some o) (some key)
        (update (fun _ => none) 0 (some ⟨n, u, c, none⟩)) 1 0)) = some (.ok u, run g p i L s v (some o) (some key)
        (update (update (fun _ => none) 0 (some ⟨n, u, c, none⟩)) 0 (some ⟨n, u, c, some ⟨mu, salt, ds, sum, r⟩⟩)) 1 1) := by
  intro ds c
  simp only [Nilas.reveal, update_self, Nilas.Run.place, hS]
  rw [if_neg (by exact fun c => c hT.symm), if_neg (by exact fun c => c ⟨trivial, by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩),
    if_neg (by exact Nat.not_le.2 cap),
    if_neg (by simp)]
  exact ⟨_, _, rfl⟩
omit hi in
theorem answer_passes (hB : 2402 ≤ Y.P.B) (f : ℕ → Option (Nilas.Nonce Y.P.b)) (c mu sum r) : ∃ z z' e,
    eval g (Nilas.answer Y.P a 0 [u₁, u₂] (run g p i L s v (some o) (some key) (update f 0 (some ⟨n, u, c,
      some ⟨mu, salt, [(g (.nonce o.kid 1 u₁)).1, (g (.nonce o.kid 2 u₂)).1], sum, r⟩⟩)) 1 1)) =
      some (.ok z, z') ∧ z'.p = p ∧ z'.spent = [e] := by
  simp only [Nilas.answer, update_self, hS]
  rw [if_neg (by exact fun c => c hT.symm), if_neg (by exact fun c => c Nat.one_pos), eval_bind,
    eval_mapM g _ _ (fun x => g (.nonce o.kid x.1 x.2)) fun _ _ => rfl, Option.bind_some, if_neg (by exact fun c => c rfl)]
  have ball : ∀ w, ∃ ct o, eval g (challengeOf Nilas.hashH mu w) = some (ct, sampleInBall o) := fun _ => ⟨_, _, rfl⟩
  generalize ShortLived.steered _ _ _ = w
  obtain ⟨ct, o', e⟩ := ball w
  rw [eval_bind, e, Option.bind_some]
  have room : ∀ (o : Out) j, 0 + ShortLived.worst * (1 - 0 - 1) + ShortLived.charge (sampleInBall o) j ≤ Y.row.B * 2 ^ 32 :=
    fun o j => by
      have := (ShortLived.chargeBounds o j).2.trans (Nat.mul_le_mul_right (2 ^ 32) hB)
      generalize ShortLived.charge _ j = u, ShortLived.worst = w at this ⊢
      simpa using this
  rw [if_neg (not_not.2 (room o')), eval_pure]
  exact ⟨_, _, _, rfl, rfl, rfl⟩
end Steps

/-! ## The requests -/
theorem bytes_slice {x : Bytes} (h : x.length ≤ 2 ^ 30) : bytes (slice x).val = x := by
  have := Witness.max_ge
  rw [slice, deref_val, Witness.vecOf_bytes (by omega)]
theorem short_slice {x : Bytes} (h : x.length ≤ 2 ^ 30) : Short (slice x) := by
  have := Witness.max_ge
  rw [Short, ← bytes_length, bytes_slice h]; omega
theorem two_openings (u v : Seed) : openingsOf 2 (bytes (slice (List.ofFn u ++ List.ofFn v)).val) = some [u, v] := by
  rw [bytes_slice (by simp only [List.length_append, List.length_ofFn]; omega)]
  simpa using Witness.openings_flat [u, v]
theorem opening_facts (ds : List Dig) (hd : ds.length = 2) (sum : Vec 6 Fq) :
    let x := slice (Nilas.Terms.bytes ⟨0, 0, []⟩ ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++ bodyBytes sum))))
    Short x ∧ termsOf (bytes x.val) = some (terms Witness.plainTerms, 17) ∧
      openOf 2 ((bytes x.val).drop 17) = some ([1, 2], ds, 0, sum) := by
  rw [← Witness.terms_plain]
  intro x
  have len : ((terms Witness.plainTerms).bytes ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++
      bodyBytes sum)))).length ≤ 2 ^ 30 := by
    simp only [List.length_append, Witness.plain_bytes, List.length_replicate, Witness.joined_length, List.length_ofFn,
      Witness.body_length, byteList, List.length_map, List.length_cons, List.length_nil, hd]; omega
  refine ⟨short_slice len, (congrArg termsOf (bytes_slice len)).trans (Witness.termsOf_plain _), ?_⟩
  rw [bytes_slice len, List.drop_left' (by rw [Witness.plain_bytes, List.length_replicate]), Witness.openOf_request ds hd]
theorem slice_nil : bytes (slice []).val = [] := bytes_slice (Nat.zero_le _)
theorem message_facts {b : ℕ} (hb : b ≤ 16) (ds : List Dig) (hd : ds.length = 2) (sum : Pad b) :
    revealOf 2 b (bytes (slice (List.ofFn (0 : Nilas.Salt) ++ joined ds ++ padBytes sum ++ [0])).val) =
      some (0, ds, sum, bytes (slice []).val, bytes (slice []).val) := by
  rw [bytes_slice (by
    simp only [List.length_append, Witness.joined_length, List.length_ofFn, Witness.pad_length, List.length_cons,
      List.length_nil, hd]; omega), slice_nil, ← Witness.revealOf_request ds hd 0 sum [] [] (Nat.zero_le _),
    List.append_nil, List.append_nil]
  rfl
/-- The list of two keys. -/
theorem list_facts {z z' : Bytes} (hz : z.length = 2592) (hz' : z'.length = 2592) (ne : z ≠ z') :
    let x := bytes (slice (encodeList 87 ⟨2, 2, 0, [z, z']⟩)).val
    ListGood x ∧ listOf x = (⟨2, 2, 0, [z, z']⟩, 87) := by
  obtain ⟨l, wf, e⟩ := Witness.listOf_encode (L := ⟨2, 2, 0, [z, z']⟩) (.inr rfl) ⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
  rw [bytes_slice (l.trans_le (by decide : 11 + 2 * 2592 ≤ 2 ^ 30))]
  exact ⟨⟨wf, by rw [e]; simpa using ne⟩, e⟩

end Refine.Nilas.Code
