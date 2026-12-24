import Gyre.Party.Bridge.Proof.DeliverStartSign
import Gyre.Party.Bridge.Proof.DeliverClaimsMoves
/-! # The first message: the translator reads the batch as the code does -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Use)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {wl : Drawn.Wallet p}

theorem Gives.pure' {a a' : α} (e : a = a') : Gives gt gp z H E sign (Pure.pure a) w a' w := e ▸ .pure a
theorem Gives.objectionsT (c : Committee) (within b i) : Gives gt gp z H E sign (objectionsT κ wd c within b i) w
    (objections (seen κ gt gp) c within b i) w := by
  refine (Gives.mapM fun r _ => Gives.dig _ _).bind ?_
  unfold objections
  dsimp only
  generalize (List.range ((b.length - i) / (2 + sigBytes))).map (fun k => cut b (i + k * (2 + sigBytes)) (2 + sigBytes)) = l
  refine Gives.pure' (if_congr ?_ rfl rfl)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.forall_mem_iff_forall_getElem]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [List.getD_eq_getElem l _ hk, List.getD_eq_getElem (l.map _) _ (by simpa using hk), List.getElem_map]
  rfl
theorem Gives.taskNameT {x : Task} (h : x.target = none) : Gives gt gp z H E sign (taskNameT κ wd x) w (x.name (seen κ gt gp)) w := by
  have a : Gives gt gp z H E sign (x.sharing.elim (Pure.pure []) fun s => (s.name ++ ·) <$> keyNameT κ wd s.rho s.t) w
      (x.sharing.elim [] fun s => s.name ++ keyName (seen κ gt gp) s.rho s.t) w := by
    cases x.sharing; exacts [.pure _, (Gives.dig _ _).map _]
  refine a.bind (Gives.bind ((Gives.dig _ _).bind (Gives.dig _ _)) ?_)
  rw [Task.name, h, Option.elim_none, List.append_nil]
  exact Gives.dig _ _
theorem Gives.batchT {x : Task} (h : x.target = none) (b) : Gives gt gp z H E sign (batchT κ wd x b) w (batchOf (seen κ gt gp) x b) w := by
  unfold Bridge.batchT batchOf
  rcases parties b 0 x.who.all with _ | listed
  · exact .pure _
  refine (Gives.objectionsT ..).bind ?_
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases objections _ x.who listed b _ with _ | objs
  · exact .pure _
  refine (Gives.taskNameT h).bind ((Gives.mapM fun r _ => Gives.dig _ _).bind ?_)
  simp only [Option.bind_some]
  have e : ∀ (P : ℕ → Bytes → Prop) (f : ℕ → Bytes), (∀ k < listed.length, P k (((List.range listed.length).map f).getD k [])) ↔
      ∀ k < listed.length, P k (f k) := fun P f => forall₂_congr fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  split_ifs with q q' q'
  · exact (Gives.dig _ _).bind (.pure _)
  · exact absurd ⟨q.1, q.2.1, (e (fun k d => _ ∧ Committee.sig κ x.who _ _ d _) _).1 q.2.2⟩ q'
  · exact absurd ⟨q'.1, q'.2.1, (e (fun k d => _ ∧ Committee.sig κ x.who _ _ d _) _).2 q'.2.2⟩ q
  · exact .pure _
theorem cut_full {b : Bytes} {i n : ℕ} (h : i + n ≤ b.length) : (cut b i n).length = n := by simp [cut]; omega
theorem cut_of_take {b : Bytes} {i n k : ℕ} (h : i + n ≤ k) : cut (b.take k) i n = cut b i n := by
  simp only [cut, List.drop_take, List.take_take]; congr 1; omega
theorem take_of_cut (b : Bytes) (i : ℕ) {n k : ℕ} (h : k ≤ n) : (cut b i n).take k = cut b i k := by simp [cut, List.take_take, h]
/-- The records of objections that pass. -/
theorem records_some {O c within b i objs} (h : objections O c within b i = some objs) :
    i + objs.length * (2 + sigBytes) ≤ b.length ∧ (objs.map fun a => 256 * a.1 + a.2).Pairwise (· < ·) ∧ ∀ k (hk : k < objs.length),
      let r := cut b (i + k * (2 + sigBytes)) (2 + sigBytes)
      objs[k] = ((r.getD 0 0).val, (r.getD 1 0).val) ∧ objs[k].1 ≠ objs[k].2 ∧ objs[k].1 ∈ within ∧ objs[k].2 ∈ within ∧
        c.signed O objs[k].1 "gyre/objection" (objectionText O c objs[k].1 objs[k].2) (r.drop 2) := by
  unfold objections at h
  dsimp only at h
  obtain ⟨⟨h₁, -, h₃, h₄⟩, e⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj e
  refine ⟨?_, by rw [List.map_map]; exact h₃, fun k hk => ?_⟩
  · have := Nat.div_mul_le_self (b.length - i) (2 + sigBytes)
    simp only [List.length_map, List.length_range]; omega
  · simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨trivial, h₄ _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)⟩
/-- What a first message that names a batch holds. -/
theorem batchOf_some {O : Oracles} {x : Task} {b B} (h : batchOf O x b = some B) :
    let m := B.listed.length; let size := helloHead + sigBytes; let hello (k : ℕ) := cut b (1 + m + k * size) size
    parties b 0 x.who.all = some B.listed ∧ objections O x.who B.listed b (1 + m * (1 + size)) = some B.objections ∧ x.who.T ≤ m ∧
    m ≤ x.who.T + x.who.f ∧ (∀ k < m, O.validKey (cut (hello k) 64 kemBytes) ∧ x.who.signed O (B.listed.getD k 0) "gyre/hello"
      (helloText O (x.name O) (B.listed.getD k 0) ((hello k).take helloHead)) ((hello k).drop helloHead)) ∧
    B.sid = O.digest 13 (x.name O ++ b.take (1 + m) ++ heads b (1 + m) m helloHead size ++
      heads b (1 + m * (1 + size)) B.objections.length 2 (2 + sigBytes)) ∧
    B.spare = (List.range m).map (fun k => cut (hello k) 64 kemBytes) ∧ B.f = x.who.f ∧ B.len = x.rows m + 16 := by
  unfold batchOf at h
  obtain ⟨listed, h₁, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨objs, h₂, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, e⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj e
  exact ⟨h₁, h₂, q.1, q.2.1, q.2.2, rfl, rfl, rfl, rfl⟩

/-! ## The same list with typed values -/
theorem num_eq (j : Party p) : num j = Party.num j := rfl
theorem signed_look (G : Ground gt gp z v c c₀ w.b) (j : Party p) (u : Use) (e : Digest) (σ : Bytes)
    (h : c.signed (seen κ gt gp) (num j) (useText u) (digestBytes e) σ) : look z w.b (.verify j (enc (u, e)) σ) := (G.verify ..).2 h.2
theorem evC_signedBy (b : Book p.N (prims κ)) (i u) (x : Node p (prims κ)) (σ : Bytes) :
    evC gt z b (Gyre.Keyed.Typed.signedBy enc i u x (some σ)) = look z b (.verify i (enc (u, gt (.hash x))) σ) := rfl
variable {x : Task} {b : Bytes} {B : Batch}
/-- The signatures on hellos and on objections in a first message. -/
def helloSigs (κ : Fixed) (B : Batch) (b : Bytes) : Gyre.Keyed.Sigs p (prims κ) := fun l => if num l ∈ B.listed then some (show (prims κ).sig.Sig from
  (cut b (1 + B.listed.length + B.listed.idxOf (num l) * (helloHead + sigBytes)) (helloHead + sigBytes)).drop helloHead) else none
def objectionSigs (κ : Fixed) (B : Batch) (b : Bytes) : Party p → Gyre.Keyed.Sigs p (prims κ) := fun l i =>
  if (num l, num i) ∈ B.objections then some (show (prims κ).sig.Sig from (cut b (1 + B.listed.length * (1 + (helloHead + sigBytes)) +
    B.objections.idxOf (num l, num i) * (2 + sigBytes)) (2 + sigBytes)).drop 2) else none
def objectionSet (κ : Fixed) (B : Batch) (b : Bytes) : Finset (Party p × Party p) := {y | (objectionSigs κ B b y.1 y.2).isSome}
theorem mem_objectionSet {l i : Party p} : (l, i) ∈ objectionSet κ B b ↔ (num l, num i) ∈ B.objections := by
  simp only [objectionSet, objectionSigs, mem_filter, mem_univ, true_and]
  split_ifs with q
  exacts [iff_of_true rfl q, iff_of_false (by simp) q]
theorem hellos_isSome {l : Party p} : (hellosOf κ B b l).isSome ↔ num l ∈ B.listed := by
  unfold hellosOf; dsimp only; split_ifs with q <;> simp [q]
section Listed
variable (hN : c.keys.length = p.N) (hc : x.who = c) (h : batchOf (seen κ gt gp) x b = some B)
include hN hc h
theorem listed_rising : B.listed = Party.rising {l : Party p | (hellosOf κ B b l).isSome} := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some (batchOf_some h).1
  refine (rising_setOf (p := p) rise fun a ha => by have := (mem a ha).2.2; rwa [hc, Committee.all, hN] at this).symm.trans ?_
  congr 1; ext l; simp only [mem_filter, mem_univ, true_and, hellos_isSome, Party.setOf]; rfl
omit hN hc in
/-- The hello of a listed party. -/
theorem hello_at {l : Party p} (hl : num l ∈ B.listed) :
    let r := cut b (1 + B.listed.length + B.listed.idxOf (num l) * (helloHead + sigBytes)) (helloHead + sigBytes)
    ∃ d e, hellosOf κ B b l = some (d, e) ∧ r.take helloHead = digestBytes d ++ (show Bytes from e) ∧ e = cut r 64 kemBytes ∧
      (show Bytes from e).length = kemBytes := by
  intro r
  have hk := List.idxOf_lt_length_iff.2 hl
  have long := (records_some (batchOf_some h).2.1).1
  have len : 1 + B.listed.length + B.listed.idxOf (num l) * (helloHead + sigBytes) + (helloHead + sigBytes) ≤ b.length := by
    have := Nat.mul_le_mul_right (helloHead + sigBytes) (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    rw [Nat.mul_add, Nat.mul_one] at long
    omega
  have e₁ : r.take helloHead = cut b (1 + B.listed.length + B.listed.idxOf (num l) * (helloHead + sigBytes)) helloHead := take_of_cut _ _ (by omega)
  have l₁ : (r.take helloHead).length = helloHead := by rw [e₁]; exact cut_full (by omega)
  refine ⟨_, _, if_pos hl, ?_, ?_, ?_⟩
  · rw [← e₁, digestBytes_digestOf (by rw [List.length_take, l₁]; decide)]
    show _ = _ ++ List.take _ _
    rw [List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop, l₁]; decide), List.take_append_drop]
  · rw [← e₁]; exact cut_of_take (by decide)
  · rw [← e₁]; exact cut_full (by rw [l₁]; decide)
theorem roll_listed : (roll (hellosOf (p := p) κ B b)).map num = B.listed :=
  ((listed_rising hN hc h).trans (by
    have := rising_listed (Gyre.Keyed.Typed.listed (hellosOf (p := p) κ B b))
    simp only [listed, Gyre.Keyed.Typed.listed, Option.isSome_map] at this
    exact this)).symm
theorem objection_party {a : ℕ × ℕ} (ha : a ∈ B.objections) : ∃ l i : Party p, a = (num l, num i) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨-, -, q₁, q₂, -⟩ := (records_some (batchOf_some h).2.1).2.2 k hk
  rw [← roll_listed hN hc h] at q₁ q₂
  obtain ⟨l, -, e₁⟩ := List.mem_map.1 q₁
  obtain ⟨i, -, e₂⟩ := List.mem_map.1 q₂
  exact ⟨l, i, Prod.ext e₁.symm e₂.symm⟩
variable (ok : p.Ok) {task : Digest} (ht : x.name (seen κ gt gp) = digestBytes task)
include ok ht
theorem vetted_true (G : Ground gt gp z v c c₀ w.b) :
    evC gt z w.b (Gyre.Keyed.Typed.vetted enc c₀ task (hellosOf κ B b) (helloSigs κ B b) (objectionSigs κ B b)) := by
  have N : p.N < 256 := by have := ok.1; omega
  simp only [Gyre.Keyed.Typed.vetted, evC_bind, evC_each, evC_pure]
  refine ⟨fun l => ?_, fun l i => ?_⟩
  · by_cases hl : num l ∈ B.listed
    · obtain ⟨d, e, q₁, q₂, -, q₄⟩ := hello_at h hl
      have hk := List.idxOf_lt_length_iff.2 hl
      have s := ((batchOf_some h).2.2.2.2.1 _ hk).2
      have text : ∀ e : Bytes, e.length = kemBytes → (seen κ gt gp).digest 12 (digestBytes task ++ byte (num l) :: (digestBytes d ++ e)) =
          digestBytes (gt (.hash (.hello task l d e))) := fun e q => seen_digest N
        (congrArg (fun u => some (Label.digest, byte 12 :: u)) (List.append_assoc ..)) q (by simp [q, kemBytes])
      rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf, q₂, ht, hc, helloText] at s
      erw [text e q₄] at s
      rw [q₁, helloSigs, if_pos hl]
      exact signed_look G l .hello _ _ s
    · rw [show hellosOf κ B b l = none from if_neg hl]; trivial
  · by_cases ho : (num l, num i) ∈ B.objections
    · have hk := List.idxOf_lt_length_iff.2 ho
      obtain ⟨-, q₁, q₂, q₃, s⟩ := (records_some (batchOf_some h).2.1).2.2 _ hk
      rw [List.getElem_idxOf] at q₁ q₂ q₃ s
      obtain ⟨k₁, k₂, k₃, k₄, -⟩ := G.keys l
      obtain ⟨k₅, -, k₆, -⟩ := G.keys i
      rw [hc, objectionText, show (num l, num i).2 - 1 = i.val from rfl, seen_digest N (x := .objection (c₀.keys l).2 (c₀.keys i).1)
        (by simp only [raw, k₂, k₅, List.cons_append]) ⟨k₂ ▸ k₄, k₅ ▸ k₆⟩ (by simp only [List.length_append, k₄, k₆, kemBytes]; norm_num)] at s
      rw [objectionSigs, if_pos ho]
      exact ⟨signed_look G l .objection _ _ s, fun e => q₁ (congrArg num e), hellos_isSome.2 q₂, hellos_isSome.2 q₃⟩
    · rw [show objectionSigs κ B b l i = none from if_neg ho]; trivial
theorem sid_eq (hb : b.length < 2 ^ 62) : B.sid = digestBytes (gt (.hash (.list task (hellosOf κ B b) (objectionSet κ B b)))) := by
  have N : p.N < 256 := by have := ok.1; omega
  obtain ⟨h₁, h₂, -, -, -, e, -⟩ := batchOf_some h
  obtain ⟨o₁, o₂, o₃⟩ := records_some h₂
  have r := roll_listed hN hc h
  have len : (roll (hellosOf (p := p) κ B b)).length = B.listed.length := by rw [← r, List.length_map]
  have a₁ : b.take (1 + B.listed.length) = byte (roll (hellosOf (p := p) κ B b)).length :: (roll (hellosOf (p := p) κ B b)).map (byte ∘ num) := by
    rw [len, ← List.map_map, r]; exact (parties_some h₁).1
  have a₂ : heads b (1 + B.listed.length) B.listed.length helloHead (helloHead + sigBytes) = ((roll (hellosOf (p := p) κ B b)).map fun i =>
      (hellosOf κ B b i).elim [] fun m => digestBytes m.1 ++ (show Bytes from m.2)).flatten := by
    rw [heads, List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by simp [len]) fun k k₁ k₂ => ?_)
    simp only [List.getElem_map, List.getElem_range]
    have hk : k < B.listed.length := by simpa using k₁
    have e : num (roll (hellosOf (p := p) κ B b))[k] = B.listed[k] := by simp only [← r, List.getElem_map]
    obtain ⟨d, e', q₁, q₂, -⟩ := hello_at h (e ▸ List.getElem_mem hk)
    rw [q₁, Option.elim_some, ← q₂, take_of_cut _ _ (by omega), e, List.Nodup.idxOf_getElem ((parties_some h₁).2.2.2.1.imp ne_of_lt)]
  have a₃ : heads b (1 + B.listed.length * (1 + (helloHead + sigBytes))) B.objections.length 2 (2 + sigBytes) =
      ((((objectionSet (p := p) κ B b).image fun y => 256 * num y.1 + num y.2).sort (· ≤ ·)).map fun c => [byte (c / 256), byte (c % 256)]).flatten := by
    rw [show ((objectionSet (p := p) κ B b).image fun y => 256 * num y.1 + num y.2).sort (· ≤ ·) = B.objections.map fun a => 256 * a.1 + a.2 from
      eq_of_rises (sortedLT_sort _).pairwise o₂ fun n => by
        simp only [mem_sort, mem_image, List.mem_map]
        refine ⟨fun ⟨y, hy, e⟩ => ⟨_, mem_objectionSet.1 hy, e⟩, fun ⟨a, ha, e⟩ => ?_⟩
        obtain ⟨l, i, rfl⟩ := objection_party hN hc h ha
        exact ⟨(l, i), mem_objectionSet.2 ha, e⟩, heads, List.flatMap_def, List.map_map]
    refine congrArg _ (List.ext_getElem (by simp) fun k k₁ k₂ => ?_)
    have hk : k < B.objections.length := by simpa using k₁
    have long : 1 + B.listed.length * (1 + (helloHead + sigBytes)) + k * (2 + sigBytes) + (2 + sigBytes) ≤ b.length := by
      have := Nat.mul_le_mul_right (2 + sigBytes) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; omega
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, (o₃ k hk).1]
    rw [← take_of_cut _ _ (show 2 ≤ 2 + sigBytes by omega)]
    generalize hr : cut b _ (2 + sigBytes) = r
    have := hr ▸ cut_full long
    rcases r with _ | ⟨a, _ | ⟨a', r⟩⟩ <;> simp only [List.length_cons, List.length_nil] at this
    · omega
    · omega
    · have := a'.isLt
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons, List.take_zero]
      rw [show (256 * a.val + a'.val) / 256 = a.val by omega, show (256 * a.val + a'.val) % 256 = a'.val by omega, byte_val, byte_val]
  have heads_le : ∀ i n k s, (heads b i n k s).length ≤ n * k := fun i n k s => by
    rw [heads, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ k fun y hy => ?_).trans (by simp)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    simp [cut]
  rw [e, ht]
  refine seen_digest N (by simp only [raw, a₁, a₂, a₃, List.append_assoc, List.cons_append]) ⟨fun i m hm => ?_, fun y hy => ?_⟩ ?_
  · obtain ⟨d, e', q₁, -, -, q₄⟩ := hello_at h (hellos_isSome.1 (Option.isSome_of_mem hm))
    cases q₁.symm.trans hm; exact q₄
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_objectionSet.1 hy)
    obtain ⟨-, -, q₂, q₃, -⟩ := o₃ k hk
    rw [e] at q₂ q₃
    exact ⟨hellos_isSome.2 q₂, hellos_isSome.2 q₃⟩
  · have b₁ := heads_le (1 + B.listed.length) B.listed.length helloHead (helloHead + sigBytes)
    have b₂ := heads_le (1 + B.listed.length * (1 + (helloHead + sigBytes))) B.objections.length 2 (2 + sigBytes)
    have b₃ := (parties_some h₁).2.2.1
    simp only [List.length_append, length_digestBytes, List.length_take, helloHead, sigBytes] at *
    omega
end Listed
end Gyre.Party.Bridge
