import Gyre.Erasure.Witness.Bytes
/-! # The steps of the toy world, and the inputs of their digests -/
noncomputable section
namespace Gyre.Erasure.Witness
open Common Classical Polynomial Gyre.Party
variable {w : Bool} {lab : Fin 256} {h : History} {ab : Share → Committee → Task → Bytes → Prop}

def K (j : ℕ) : Bytes := rep 2592 (byte j)
@[simp] theorem K_inj' {i j} : K i = K j ↔ byte i = byte j := K_inj
def me (j : ℕ) : Identity := ⟨K j, [], [], []⟩
@[simp] theorem me_vk (j) : (me j).vk = K j := rfl
/-- Party `j` stores its share of the root, gives to the record `lab`, takes a share in it, or erases on its proof. -/
def made' (j : ℕ) : Event := .made (K j) (share 9 1 j 1) (recd 1)
def gave' (lab : Fin 256) (j : ℕ) : Event := .gave (K j) (share 9 1 j 1) (task lab) (D (sid lab)) (D 0) 0
def took' (lab : Fin 256) (j : ℕ) : Event := .took (me j) (task lab) j (D (byte j)) (body lab) (share (sid lab) lab j (val lab))
def erased' (s : Share) (c : Option Committee) (lab : Fin 256) : Event := .erased (K s.party) s c (task lab) (proof lab)
theorem three {j} (hj : j ∈ [1, 2, 3]) : j = 1 ∨ j = 2 ∨ j = 3 := by simpa using hj
theorem key_eq {l o p j} (hj : j ∈ [1, 2, 3]) : key (record l o p 0) j = K j := by rcases three hj with rfl | rfl | rfl <;> simp [K] <;> rfl
theorem link_eq {l o p b j} (hj : j ∈ [1, 2, 3]) : (record l o p b).linkKey j = rep 1568 (byte j) := by
  rcases three hj with rfl | rfl | rfl <;> simp <;> rfl
theorem honest_K {j} (hj : j ∈ [1, 2, 3]) : honest (K j) := by rcases three hj with rfl | rfl | rfl <;> simp [K] <;> decide
theorem stranger {l o p j} (hj : j ∈ [1, 2, 3]) : ¬ honest (key (record l o p 100) j) := by
  rcases three hj with rfl | rfl | rfl <;> simp
theorem kemKey_eq (a) : (toy w).kemKey ((toy w).linkKemSeed (D a)) = rep 1568 a := by
  show rep 1568 ((D a).getD 0 0) = _; rw [rep_getD (by norm_num)]
theorem dig_given (x head d) : (toy w).digest 22 (given (toy w) (task x) head d) = D x := by
  rw [dig_head (by decide), given, task_name, List.append_assoc, head_rep (by norm_num)]

theorem made_ok {j} (hj : j ∈ [1, 2, 3]) : Allowed (toy w) honest ab h (made' j) :=
  ⟨honest_K hj, record_valid, record_sized, (zeros_eq 64).symm, record_name.symm⟩
theorem gave_ok {j} (hj : j ∈ [1, 2, 3]) (p : (table lab).1 = 9 ∧ (table lab).2.1 = 1) (held : Stored h (K j) (share 9 1 j 1)) :
    Allowed (toy w) honest ab h (gave' lab j) := by
  refine ⟨honest_K hj, held, task_valid, task_sized, rfl, by simp, by simp, hj, ?_, ?_, ?_, rfl⟩
  · show key (recd (table lab).2.1) j = _; rw [p.2]; exact key_eq hj
  · show some _ = some _; rw [p.1]; rfl
  · show D 1 = (recd (table lab).2.1).name _; rw [p.2, recd, record_name]
/-- The givers are strangers, or have given. -/
def Given (h : History) (lab : Fin 256) : Prop := (table (table lab).2.1).2.2 = 100 ∨
  (table lab).2.1 = 1 ∧ ∀ j ∈ [1, 2, 3], gave' lab j ∈ h
theorem gaveBefore {b size l} (g : Given h lab) (hp : parties b 128 [1, 2, 3] = some l) (sub : ∀ j ∈ l, j ∈ [1, 2, 3]) :
    GaveBefore (toy w) honest h (task lab) b size := by
  intro l' hl k hk i vk hon _
  obtain rfl : l = l' := Option.some.inj (hp.symm.trans hl)
  have hj : l.getD k 0 ∈ [1, 2, 3] := sub _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
  rcases g with g | ⟨g, all⟩
  · exact absurd hon (by show ¬ honest (key (recd _) _); rw [recd, g]; exact stranger hj)
  · have : vk = K (l.getD k 0) := by show key (recd _) _ = _; rw [g]; exact key_eq hj
    exact ⟨_, _, _, _, _, by rw [this]; exact all _ hj, by rw [dig_given, dig_given]⟩
theorem gifts_eq {j} (hj : j ∈ [1, 2, 3]) (p : (table lab).2.2 = 0) : gifts (toy w) (me j) (task lab) j (D (byte j)) none (body lab) =
    .ok [(1, vec (val lab)), (2, vec (val lab)), (3, vec (val lab))] := by
  have hk : (recd lab).keys.getD (j - 1) [] = (me j).vk := by show key (recd lab) j = _; rw [recd, p]; exact key_eq hj
  have hl : (toy w).kemKey ((toy w).linkKemSeed (D (byte j))) = (recd lab).linkKey j := by rw [kemKey_eq, recd, link_eq hj]
  have hp : parties (body lab) 128 (task lab).who.all = some [1, 2, 3] := body_parties
  have len : (body lab).length = 129 + 3 * (1 + (64 * 3 + sigBytes + kemBytes + packedLen 1280)) := by
    simp only [body, List.length_append, rep_length, packet_length, List.length_cons, List.length_nil]; norm_num [sigBytes, kemBytes, packedLen]
  have size : 64 * 3 + sigBytes + kemBytes + packedLen 1280 = 10067 := by norm_num [sigBytes, kemBytes, packedLen]
  have u (k) (hk : k < 3) (g) := unwrap_eq (w := w) (lab := lab) hk hj (D (byte j)) g
  have ht : (task lab).target = some (recd lab) := rfl
  have hs : (task lab).sharing = some ⟨0, 0, D (table lab).1⟩ := rfl
  have hn : (recd lab).keys.length = 3 := rfl
  simp only [gifts, ht, hs, hp, hn, List.length_cons, List.length_nil]
  rw [if_neg (not_not.2 ⟨task_valid, hj, hk, trivial, hl⟩), if_neg (not_not.2 len), size]
  simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add, Nat.reduceAdd]
  rw [u 0 (by norm_num), u 1 (by norm_num), u 2 (by norm_num)]; rfl
theorem through_vec (v) : (fun i : Fin (5 * 256) => (through [1, 2] [vec v, vec v, vec v] 0 1280).getD i 0) = fun _ => (v.val : Fq) := by
  funext i
  have hi : i.val < 1280 := i.isLt
  rw [through, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have w1 : Party.weight [1, 2] 0 1 = 2 := by simp [Party.weight]; norm_num
  have w2 : Party.weight [1, 2] 0 2 = -1 := by simp [Party.weight]; norm_num
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w1, w2, vec_getD _ hi]; ring
theorem took_ok {j} (hj : j ∈ [1, 2, 3]) (p : (table lab).2.2 = 0) (g : Given h lab) : Allowed (toy w) honest ab h (took' lab j) := by
  refine ⟨honest_K hj, task_sized, ⟨[], ?_⟩, gaveBefore g body_parties fun _ e => e⟩
  rw [Receives, gifts_eq hj p]
  refine ⟨some _, ⟨fun g e => ?_, fun g sub many _ _ _ => congrArg some (sub.eq_of_length_le many).symm⟩, ?_⟩
  · cases e
    refine ⟨.refl _, le_rfl, fun _ => C ((val lab).val : Fq), fun c hc => ⟨by simp, fun a ha => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [vec_getD _ hc, eval_C]
  · show Except.ok _ = Except.ok (Prod.mk (Share.mk (made _ ((body lab).take 64) _ 0 0) ((recd lab).name _) j false
      (fun i : Fin (5 * 256) => (through [1, 2] [vec _, vec _, vec _] 0 1280).getD i 0) _) [])
    rw [through_vec, body, head64, made_eq, recd, record_name]; rfl
theorem moved : Moved (toy w) (task lab) (proof lab) := by
  refine ⟨_, rfl, _, rfl, _, proof_parties, task_valid, rfl, ?_, fun _ _ => trivial, fun _ _ => trivial⟩
  simp only [proof, List.length_append, rep_length, sealed_length, List.length_cons, List.length_nil, recd, record_len]; norm_num [sigBytes]
/-- The newcomers are strangers, or have taken shares with a receipt of the same digest. -/
def Taken (w : Bool) (h : History) (lab : Fin 256) : Prop := (table lab).2.2 = 100 ∨ (table lab).2.2 = 0 ∧
  ∃ l', (∀ j ∈ [1, 2, 3], took' l' j ∈ h) ∧ sid l' = sid lab ∧ (l' = lab ∨ w = true)
theorem dig_receipt (a b) : (toy w).digest 25 (D a ++ D b) = if w then D a else rep 32 a ++ rep 32 b := by
  show dig w 25 _ = _
  have e0 := head_rep (n := 64) (by norm_num) a (D b)
  have e1 : (D a ++ D b).getD 64 0 = b := by rw [getD_right (j := 0) (by simp), rep_getD (by norm_num)]
  cases w <;> simp only [dig, e0, e1] <;> simp
theorem erased_ok {s c} (hj : s.party ∈ [1, 2, 3]) (held : Holds h (K s.party) s) (sz : ∀ c' ∈ c, Sized c')
    (rule : c.elim (MayErase (toy w) s (task lab) (proof lab)) (ab s · (task lab) (proof lab))) (g : Given h lab) (t : Taken w h lab) :
    Allowed (toy w) honest ab h (erased' s c lab) := by
  refine ⟨honest_K hj, held, task_sized, sz, rule, gaveBefore g proof_parties (by simp), ?_⟩
  rintro c' ⟨⟩ old ⟨⟩ j hj' i m hon -
  rcases t with t | ⟨t, l', all, e, same⟩
  · exact absurd hon (by rw [recd, t]; exact stranger hj')
  · refine ⟨_, _, _, _, _, _, all j hj', by rw [recd, t]; exact (key_eq hj').symm, ?_⟩
    rintro _ ⟨⟩
    show (toy w).digest 25 (D (sid l') ++ _) = (toy w).digest 25 ((made _ ((proof lab).take 64) _ 0 0).name ++ _)
    rw [proof, head64, made_eq, recd, recd, record_name, record_name, dig_receipt, dig_receipt, e]
    rcases same with rfl | rfl <;> rfl
theorem mayErase {j} (p : (table lab).1 = 9 ∧ (table lab).2.1 = 1) : MayErase (toy w) (share 9 1 j 1) (task lab) (proof lab) :=
  ⟨moved, by show D 1 = (recd _).name _; rw [p.2, recd, record_name], by rintro _ ⟨⟩; show D 9 = D _; rw [p.1]⟩
end Gyre.Erasure.Witness
