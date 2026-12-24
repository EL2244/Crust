import Refine.Serac.Proof.Honest.First.Open
/-! # Answer releases the sum of the responses -/
noncomputable section
namespace Refine.Serac.Proof.Honest.One
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Terms.Proof (tab tab_self tab_congr zeros_eq shift_eq shift_tab range_get zip_range rep rep_run)
open Refine.NunatakCores (Pads Ident deg slotE)
open Refine.NunatakCores.Proof.Honest (cancel sum_listed mem_listed mapM_map sum_upTo sign_K fold_residues many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.Serac.Terms.Proof (neg_K atKit_get range_self)
/-- Residue k of the first n of a stream. -/
def maskAt (t : Tape) (n k : ℕ) : Fq := (((manyBelowQ t n 0).getD default).1[k]! : ℕ)

theorem write_p (t : ℕ) (P Q Q') : sixesBytes (tab (t, t) P Q).p = (tab (t, 0) P Q').write := by simp [Both.write, tab]
theorem write_k (t : ℕ) (P P' Q) : (tab (t, t) P Q).k.flatMap kBytes = (tab (0, t) P' Q).write := by simp [Both.write, tab, sixesBytes, pack, le]
theorem wrapped_twice (vw l ξ) (b : Bytes) : wrapped vw l ξ (wrapped vw l ξ b) = b := by
  have e : (wrapped vw l ξ b).length = b.length := Lengths.xor_length ..
  have r : ∀ t n, (read t 0 n).length = n := fun _ _ => List.length_ofFn
  refine Rel.bitsOf_inj ((Lengths.xor_length ..).trans e) ?_
  rw [wrapped, e, Rel.bitsOf_xor (by rw [e, r]), wrapped, Rel.bitsOf_xor (by rw [r]), add_assoc,
    show ∀ y : ℕ → ZMod 2, y + y = 0 from fun y => funext fun i => CharTwo.add_self_eq_zero (y i), add_zero]
theorem fold_masks (s : ℕ → Tape) (σ : ℕ → ℤ) {n : ℕ} : ∀ {L : List ℕ} {x y : List Fq}, x.length = n →
    L.foldlM (fun z l => (padQ (s l) (σ l) z).run' 0) x = some y →
    y.length = n ∧ ∀ k < n, y[k]! = x[k]! + (L.map fun l => (σ l : Fq) * maskAt (s l) n k).sum
  | [], _, _, hx, e => by cases e; simp [hx]
  | l :: L, x, _, hx, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
    rw [Rel.padQ_run, hx] at ew
    obtain ⟨⟨π, m⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ew
    have lπ : (π, m).1.length = n := many_len eπ
    obtain ⟨a, b⟩ := fold_masks s σ (n := n) (by rw [List.length_zipWith, hx, lπ, min_self]) e
    refine ⟨a, fun k hk => ?_⟩
    rw [b k hk, getElem!_zipWith _ _ _ k (by omega) (by omega), List.map_cons, List.sum_cons, maskAt, eπ, add_assoc]
    rfl

section
variable (sh : key.Share) (layer : List Bytes) (κ : items.Kit) (vw : Bytes) (S : ℕ)
/-- The term toward signer number i before its pads. -/
def toward (e : Twin) (hand : Both) (ξ : Twin) (i : ℕ) : Twin :=
  let L := weights sh (everyone sh.group.profile)
  let L' := weights sh S
  twin κ.factors.val[i]! * (e.1 * inSix L'.1 + (twin κ.screens).1 * inSix L.1, e.2 * L'.2 + (twin κ.screens).2 * L.2) -
    (hand.p[1 + i]!, hand.k[63 + i]!) + if (listed S)[i]! = sh.me.val then ξ else 0
def answerPad (l : ℕ) : Both := let t := (listed S).length
  pads (t, t) (pairTape sh layer vw "serac/answer-p" l) (pairTape sh layer vw "serac/answer-k" l)
theorem answer_parts {kit reply e z m} (hS : κ.signers.val = S) (hz : z.length = 1280)
    (em : answerMessage sh layer κ kit vw reply ⟨[e.1], [e.2]⟩ z = some m) :
    let vw' := second vw reply; let P := padsOf sh layer S vw'; let t := (listed S).length
    ∃ ξ hand lock y, hands sh layer S kit.1 (.kit kit.2) = some hand ∧ lockOf vw' sh.me.val ξ = some lock ∧ lock.length = 1280 ∧ y.length = 1280 ∧
      (∀ k < 1280, y[k]! = lock[k]! + z[k]! + (P.others.map fun l => (P.sign l : Fq) * maskAt (pairTape sh layer vw' "serac/answer-mask" l) 1280 k).sum) ∧
      m = (tab (t, 0) (fun i => (toward sh κ S e hand ξ i).1 + (P.others.map fun l => (P.sign l : Six) * (answerPad sh layer vw' S l).p[i]!).sum) 0).write ++
        wrapped vw' sh.me.val ξ.1 (tab (0, t) 0 fun i => (toward sh κ S e hand ξ i).2 + (P.others.map fun l => (answerPad sh layer vw' S l).k[i]!).sum).write ++
        qBytes y := by
  intro vw' P t
  unfold answerMessage at em
  rw [hS] at em
  obtain ⟨ξ₁, -, em⟩ := Option.bind_eq_some_iff.1 em
  obtain ⟨hand, eh, em⟩ := Option.bind_eq_some_iff.1 em
  obtain ⟨x, ex, em⟩ := Option.bind_eq_some_iff.1 em
  obtain ⟨lock, el, em⟩ := Option.bind_eq_some_iff.1 em
  obtain ⟨y, ey, em⟩ := Option.bind_eq_some_iff.1 em
  generalize hξ : (ξ₁, kOf (read (keyTapes sh (second vw reply)).2 0 32)) = ξ at ex el
  have ll : lock.length = 1280 := (Lengths.padded_length el).trans List.length_replicate
  obtain ⟨ly, vy⟩ := fold_masks _ _ (n := 1280) (by rw [List.length_zipWith, ll, hz, min_self]) ey
  refine ⟨ξ, hand, lock, y, eh, el, ll, ly, fun k hk => by rw [vy k hk, getElem!_zipWith _ _ _ k (by omega) (by omega)], ?_⟩
  have : x = tab (t, t) (fun i => (toward sh κ S e hand ξ i).1 + (P.others.map fun l => P.sign l • (answerPad sh layer vw' S l).p[i]!).sum)
      fun i => (toward sh κ S e hand ξ i).2 + (P.others.map fun l => (answerPad sh layer vw' S l).k[i]!).sum := by
    have e (g : Twin → Six) (g' : Twin → K) (F : ℕ → ℕ → Twin) : (⟨((listed S).mapIdx F).map g, ((listed S).mapIdx F).map g'⟩ : Both) =
        tab (t, t) (fun i => g (F i (listed S)[i]!)) fun i => g' (F i (listed S)[i]!) := by
      have one {β : Type} (g : Twin → β) : ((listed S).mapIdx F).map g = (List.range t).map fun i => g (F i (listed S)[i]!) :=
        List.ext_getElem (by simp [t]) fun i h _ => by
          have h' : i < (listed S).length := by simpa using h
          rw [List.getElem_map, List.getElem_mapIdx, List.getElem_map, List.getElem_range, getElem!_pos (listed S) i h']
      rw [one, one]; rfl
    rw [e] at ex
    exact fold_some _ _ _ _ ex
  have em : sixesBytes x.p ++ wrapped vw' sh.me.val ξ₁ (x.k.flatMap kBytes) ++ qBytes y = m := Option.some.inj em
  rw [← em, this, show ξ₁ = ξ.1 from congrArg Prod.fst hξ, write_p (Q' := 0), write_k (P' := 0)]
  simp only [zsmul_eq_mul]
end

variable {g : key.Group} {S : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding} {v : Values}
/-- On the reply (-a, a'), the sum toward signer number n is its own keys. -/
theorem toward_sum (t : Team g S sh layer) (k : g.profile.kind = .First) (hs : Shared g S sh h v (everyone g.profile))
    (sc : Screened g h v) {pool : Bytes} {i : ℕ} {Y : Both} (hY : Summed g S layer pool (.kit i) (fun j => atKit (sh j) (h j).β (h j).κ) Y)
    (hand : ℕ → Both) (eh : ∀ j ∈ members S, hands (sh j) (layer j) S pool (.kit i) = some (hand j)) (ξ : ℕ → Twin) {n : ℕ} (hn : n < T g.profile) :
    (Y.p[1 + n]!, Y.k[63 + n]!) + ∑ j ∈ members S, toward (sh j) (h j).κ S (-v.screens.1, v.screens.2) (hand j) (ξ j) n = ξ (listed S)[n]! := by
  have sub := signer_mem t.row t.signers
  have s := t.row.sizes
  have f1 := t.row.first k
  have two : f g.profile + f g.profile < (members (everyone g.profile)).card := by rw [card_all t.row]; omega
  have one : f g.profile < (members S).card := by rw [t.signers.1]; omega
  have lt : everyone g.profile < 2 ^ N g.profile := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  have sa := rebuildSix ((sc.2.2 n hn).1.mul sc.2.1.1) two
  have sb := rebuildK t.row lt ((sc.2.2 n hn).2.mul sc.2.1.2) two
  have sc1 := rebuildSix ((sc.2.2 n hn).1.mono le_rfl sub) one
  have sc2 := rebuildK t.row t.signers.2 ((sc.2.2 n hn).2.mono le_rfl sub) one
  rw [sum_all t.row t.signers] at sa sb
  rw [show slotE g.profile.cores 0 = 0 from rfl] at sb sc2
  have mem : (listed S)[n]! ∈ members S := listed_get (by rw [t.signers.length]; exact hn)
  have at' : ∀ j ∈ helpers g.profile S, ((atKit (sh j) (h j).β (h j).κ).p[1 + n]!, (atKit (sh j) (h j).β (h j).κ).k[63 + n]!) =
      twin (h j).κ.factors.val[n]! * twin (h j).κ.screens := fun j hj => (atKit_get _).2 n (by
    rw [(hs.kit j (helper_mem hj t.row)).2.2.1.factors.1, tagging, if_pos k]; exact hn)
  let F (j : ℕ) : Twin := twin (h j).κ.factors.val[n]!
  let A (j : ℕ) : Twin := twin (h j).κ.screens
  let H (j : ℕ) : Twin := (handsP g S layer (1 + T g.profile, 63 + T g.profile) pool (.kit i) j (1 + n),
    handsK g S layer (1 + T g.profile, 63 + T g.profile) pool (.kit i) j (63 + n))
  have e : ∀ j ∈ members S, toward (sh j) (h j).κ S (-v.screens.1, v.screens.2) (hand j) (ξ j) n =
      F j * (-v.screens.1 * inSix (weight pointP 0 S j) + (A j).1 * allP g j,
        v.screens.2 * weight (pointE (deg g.profile.cores)) 0 S j + (A j).2 * allK g j) - H j + if (listed S)[n]! = j then ξ j else 0 := fun j hj => by
    rw [toward, hands_at t hj (eh j hj), Lot.sizes, tab_p (show 1 + n < 1 + T g.profile by omega), tab_k (show 63 + n < 63 + T g.profile by omega)]
    simp only [weights, t.group hj, t.me hj]
    rfl
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos mem, ← add_assoc, add_eq_right, hY, Lot.sizes,
    tab_p (show 1 + n < 1 + T g.profile by omega), tab_k (show 63 + n < 63 + T g.profile by omega), sum_listed, sum_listed,
    List.map_congr_left fun j hj => congrArg (·.1 * allP g j) (at' j hj), List.map_congr_left fun j hj => congrArg (·.2 * allK g j) (at' j hj)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_sub, Prod.fst_mul, Prod.fst_zero, Finset.sum_sub_distrib, H, mul_add, Finset.sum_add_distrib]
    have a : ∑ j ∈ members S, (F j).1 * (-v.screens.1 * inSix (weight pointP 0 S j)) = -v.screens.1 * (v.factors n).1 := by
      rw [← sc1, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [F]; ring
    have b : ∑ j ∈ members S, (F j).1 * ((A j).1 * allP g j) + ((helpers g.profile S).map fun j => (F j).1 * (A j).1 * allP g j).sum =
        (v.factors n).1 * v.screens.1 := by
      refine (congrArg₂ (· + ·) ?_ ?_).trans sa
      · exact Finset.sum_congr rfl fun j _ => by simp only [F, A, allP]; ring
      · exact congrArg List.sum (List.map_congr_left fun j _ => by simp only [F, A, allP]; ring)
    simp only [F, A] at a b ⊢
    linear_combination a + b
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_sub, Prod.snd_mul, Prod.snd_zero, Finset.sum_sub_distrib, H, mul_add, Finset.sum_add_distrib]
    have a : ∑ j ∈ members S, (F j).2 * (v.screens.2 * weight (pointE (deg g.profile.cores)) 0 S j) = v.screens.2 * (v.factors n).2 := by
      rw [← sc2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [F]; ring
    have b : ∑ j ∈ members S, (F j).2 * ((A j).2 * allK g j) + ((helpers g.profile S).map fun j => (F j).2 * (A j).2 * allK g j).sum =
        (v.factors n).2 * v.screens.2 := by
      refine (congrArg₂ (· + ·) ?_ ?_).trans sb
      · exact Finset.sum_congr rfl fun j _ => by simp only [F, A, allK]; ring
      · exact congrArg List.sum (List.map_congr_left fun j _ => by simp only [F, A, allK]; ring)
    have c := CharTwo.add_self_eq_zero (R := K) (v.screens.2 * (v.factors n).2)
    simp only [F, A] at a b ⊢
    linear_combination a + b + c

theorem answers (t : Team g S sh layer) (k : g.profile.kind = .First) (hs : Shared g S sh h v (everyone g.profile))
    (sc : Screened g h v) {pool : Bytes} {i : ℕ} {Y : Both} (hY : Summed g S layer pool (.kit i) (fun j => atKit (sh j) (h j).β (h j).κ) Y)
    (vw c reply) (m : ℕ → Bytes) (hm : ∀ j ∈ members S, answerMessage (sh j) (layer j) (h j).κ (pool, i) vw reply
      ⟨[-v.screens.1], [v.screens.2]⟩ (response (sh j) S c (h j).a) = some (m j)) :
    answered vw reply S Y ((listed S).map m) = some (.ok (responded S h v c)) := by
  have sub := signer_mem t.row t.signers
  have len := t.signers.length
  have parts := fun j (hj : j ∈ members S) => answer_parts (sh j) (layer j) (h j).κ vw S (e := (-v.screens.1, v.screens.2))
    (hs.kit j (sub hj)).2.2.2.1 (by rw [Rel.response_length, (hs.fit j hj).1.y.1]) (hm j hj)
  choose! ξ hand lock y eh el ll ly vy em using parts
  set vw' := second vw reply
  set n := (listed S).length
  have pair := paired t vw'
  have pad : ∀ j ∈ members S, ∀ l ∈ members S, answerPad (sh j) (layer j) vw' S l = answerPad (sh l) (layer l) vw' S j := fun j hj l hl => by
    rw [answerPad, answerPad, pairTape_symm t vw' _ hj hl, pairTape_symm t vw' "serac/answer-k" hj hl]
  let P (j : ℕ) := padsOf (sh j) (layer j) S vw'
  let W (j a : ℕ) := toward (sh j) (h j).κ S (-v.screens.1, v.screens.2) (hand j) (ξ j) a
  let A (j a : ℕ) : Six := (W j a).1 + ((P j).others.map fun l => ((P j).sign l : Six) * (answerPad (sh j) (layer j) vw' S l).p[a]!).sum
  let B (j a : ℕ) : K := (W j a).2 + ((P j).others.map fun l => (answerPad (sh j) (layer j) vw' S l).k[a]!).sum
  have em' : ∀ j ∈ members S, m j = (tab (n, 0) (A j) 0).write ++ wrapped vw' j (ξ j).1 (tab (0, n) 0 (B j)).write ++ qBytes (y j) :=
    fun j hj => by have := em j hj; rwa [t.me hj] at this
  have sum := fun a (ha : a < n) => toward_sum t k hs sc hY hand eh ξ (n := a) (by omega)
  have sumA : ∀ a < n, Y.p[1 + a]! + ((listed S).map (A · a)).sum = (ξ (listed S)[a]!).1 := fun a ha => by
    have c := cancel pair (R := Six) (fun j l => (answerPad (sh j) (layer j) vw' S l).p[a]!) fun j hj l hl => by rw [pad j hj l hl]
    rw [sum_listed, Finset.sum_add_distrib, c, add_zero, ← sum a ha, Prod.fst_add, Prod.fst_sum]
  have sumB : ∀ a < n, Y.k[63 + a]! + ((listed S).map (B · a)).sum = (ξ (listed S)[a]!).2 := fun a ha => by
    have c := cancel pair (R := K) (fun j l => (answerPad (sh j) (layer j) vw' S l).k[a]!) fun j hj l hl => by rw [pad j hj l hl]
    simp only [sign_K, one_mul] at c
    rw [sum_listed, Finset.sum_add_distrib, c, add_zero, ← sum a ha, Prod.snd_add, Prod.snd_sum]
  have l1 (j) : (tab (n, 0) (A j) 0).write.length = bothBytes (n, 0) := write_length
  have l2 (j) : (wrapped vw' j (ξ j).1 (tab (0, n) 0 (B j)).write).length = 32 * n := by
    rw [wrapped, Lengths.xor_length, write_length]; simp [bothBytes]
  have Yp : Y.p.length = 1 + n := by rw [hY, len]; simp [tab, Lot.sizes]
  have Yk : Y.k.length = 63 + n := by rw [hY, len]; simp [tab, Lot.sizes]
  have y1 : (⟨Y.p.drop 1, []⟩ : Both) = tab (n, 0) (fun a => Y.p[1 + a]!) 0 := by
    rw [tab_self ⟨Y.p.drop 1, []⟩ (n := (n, 0)) (by simp [Yp]) rfl]
    exact tab_congr (fun a _ => by simp [List.getElem!_eq_getElem?_getD, add_comm]) fun a ha => absurd ha (Nat.not_lt_zero _)
  have y2 : (⟨[], Y.k.drop 63⟩ : Both) = tab (0, n) 0 fun a => Y.k[63 + a]! := by
    rw [tab_self ⟨[], Y.k.drop 63⟩ (n := (0, n)) rfl (by simp [Yk])]
    exact tab_congr (fun a ha => absurd ha (Nat.not_lt_zero _)) fun a _ => by simp [List.getElem!_eq_getElem?_getD]
  have keys : Both.sum ⟨Y.p.drop 1, []⟩ (n, 0) (((listed S).map m).map (·.take (bothBytes (n, 0)))) =
      some (tab (n, 0) (fun a => (ξ (listed S)[a]!).1) 0) := by
    rw [y1, List.map_map, sum_tab _ _ A (fun _ => 0) fun j hj => by
      rw [Function.comp_apply, em' j (mem_listed.1 hj), List.append_assoc, List.take_left' (l1 j)]]
    exact congrArg some (tab_congr sumA fun a ha => absurd ha (Nat.not_lt_zero _))
  have fits : ∀ x ∈ (listed S).map m, x.length = answerBytes n := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [em' j (mem_listed.1 hj), List.length_append, List.length_append, l1, l2, Rel.qBytes_len, ly j (mem_listed.1 hj)]
    simp [answerBytes, bothBytes]
  have unwrap : (((listed S).map m).mapIdx fun j x => wrapped vw' (listed S)[j]! (tab (n, 0) (fun a => (ξ (listed S)[a]!).1) 0).p[j]!
      ((x.drop (bothBytes (n, 0))).take (32 * n))) = (listed S).map fun j => (tab (0, n) 0 (B j)).write := by
    refine List.ext_getElem (by simp) fun a h1 _ => ?_
    have ha : a < n := by simpa using h1
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_map, tab_p (n := (n, 0)) ha, getElem!_pos (listed S) a ha,
      em' _ (mem_listed.1 (List.getElem_mem ha)), List.append_assoc, List.drop_left' (l1 _), List.take_left' (l2 _), wrapped_twice]
  have twins : Both.sum ⟨[], Y.k.drop 63⟩ (0, n) ((listed S).map fun j => (tab (0, n) 0 (B j)).write) =
      some (tab (0, n) 0 fun a => (ξ (listed S)[a]!).2) := by
    rw [y2, sum_tab _ _ (fun _ => 0) B fun _ _ => rfl]
    exact congrArg some (tab_congr (fun a ha => absurd ha (Nat.not_lt_zero _)) sumB)
  have locks : (listed S).zipIdx.mapM (fun x => lockOf vw' x.1 ((tab (n, 0) (fun a => (ξ (listed S)[a]!).1) 0).p[x.2]!,
      (tab (0, n) 0 fun a => (ξ (listed S)[a]!).2).k[x.2]!)) = some ((listed S).zipIdx.map fun x => lock x.1) := by
    refine mapM_map _ _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    have ha' : a < n := by simpa using ha
    have hj := mem_listed.1 (List.getElem_mem ha')
    rw [List.getElem_zipIdx, zero_add, tab_p (n := (n, 0)) ha', tab_k (n := (0, n)) ha', getElem!_pos (listed S) a ha', ← el _ hj, t.me hj]
  have sent : ((listed S).map m).mapM (fun x => unpackQ 1280 (x.drop (bothBytes (n, 0) + 32 * n))) =
      some ((listed S).map fun j => (y j).map ZMod.val) := by
    rw [List.mapM_map]
    exact mapM_map _ _ fun j hj => by
      rw [Function.comp_apply, em' j (mem_listed.1 hj), List.drop_left' (by rw [List.length_append, l1, l2]), Rel.qBytes_unpack (ly j (mem_listed.1 hj))]
  unfold answered
  dsimp only
  rw [keys, Option.filter_some, if_pos (decide_eq_true fits)]
  dsimp only
  rw [unwrap, twins, Option.bind_eq_bind, Option.bind_some, locks, Option.bind_eq_bind, Option.bind_some, sent, Option.map_some, ← hs.responses t c]
  refine congrArg (some ∘ Except.ok) (List.map_congr_left fun a ha => ?_)
  have ha := List.mem_range.1 ha
  have c := cancel pair (R := Fq) (fun j l => maskAt (pairTape (sh j) (layer j) vw' "serac/answer-mask" l) 1280 a) fun j hj l hl => by
    rw [pairTape_symm t vw' _ hj hl]
  rw [show ((listed S).zipIdx.map fun x => lock x.1) = (listed S).map lock from List.ext_getElem (by simp) fun _ _ _ => by simp,
    List.map_map, List.map_map, sum_listed, sum_listed]
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun j hj => show (((((y j).map ZMod.val)[a]! : ℕ)) : Fq) = _ by
      rw [Terms.Proof.map_get _ _ (by rw [ly j hj]; exact ha), ZMod.natCast_zmod_val, vy j hj a ha],
    Finset.sum_add_distrib, c, Finset.sum_add_distrib]
  ring

end Refine.Serac.Proof.Honest.One
