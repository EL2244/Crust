import Refine.RimeOpen.Witness.Steps
import Refine.RimeOpen.Witness.Whole
/-! # In the game on random tables, honest parties make a key and run a session with a chance above zero

The functions are toys with A = 0, so the signature at the end needs no response. -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Reach
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Finset
open Common hiding fixed
open Rime.Tie.Witness (outside outside_computes)
open Rime.Tie.OpenTie.Witness
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt floorOn
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

theorem small (b : Bytes) (h : b.length < 2 ^ 24) : ∃ s : Slice U8, bytes s.val = b :=
  (slice_ok b (by have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
                  omega)).imp fun _ e => e.2
theorem reply_small (hℓ : ℓ ∈ lines) {i k} {y : Reply (G φ κ)} (h : Fits i k y) : (replyBytes i y).length < 2 ^ 24 := by
  have n := (line_bounds ℓ hℓ).2.2
  have few (l : List (Fin ℓ.n)) (P) : ((List.finRange ℓ.n).filter P).length ≤ 5 := (List.length_filter_le ..).trans (by simpa using n)
  have six (j : Party (G φ κ)) : (dealtBy j).length ≤ 6 := (dealtBy_le j).trans (held_le_six n j)
  rw [reply_flatten, List.length_flatten, reply_lengths h]
  refine ((List.sum_le_card_nsmul _ 40000 fun x hx => ?_).trans (Nat.mul_le_mul_right _ (show _ ≤ 10 from ?_))).trans_lt (by norm_num)
  · obtain hx | hx := List.mem_append.1 hx <;> obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    · have : (above j).length ≤ 5 := few [] _
      have := six j
      simp only [listedLen, entryLen, sigLen, idsLen]; split_ifs <;> omega
    · have := (sent_le j i).trans (six j)
      simp only [parcelLen]; omega
  · have : (below i).length ≤ 5 := few [] _
    rw [replyLens, List.length_append, List.length_map, List.length_map, parties, List.length_finRange]
    split <;> simp only [List.length_nil] <;> change ℓ.n + _ ≤ _ <;> omega
theorem mapM_congr {M : Type → Type 1} [Monad M] [LawfulMonad M] {α β : Type} {f g : α → M β} : ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => by simp
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_congr l fun b e => h b (.tail _ e)]
/-- Round 3 reads the private messages of the parties below i alone. -/
theorem third_congr (p seed i z a b c d e₁ rho sid u mine e) {x x' : Party (G φ κ) → Parcel (G φ κ)} (h : ∀ j ∈ below i, x j = x' j) :
    roundZ (T := T φ κ) p seed i z (.three a b c d e₁ rho sid u mine) (.three e x) =
      roundZ p seed i z (.three a b c d e₁ rho sid u mine) (.three e x') := by
  have : (∀ j ∈ below i, (x j).2.length = (sent j i).length) = ∀ j ∈ below i, (x' j).2.length = (sent j i).length :=
    propext (forall₂_congr fun j hj => by rw [h j hj])
  simp only [roundZ, this]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (· >>= _) (mapM_congr _ fun j hj => ?_))))
  rw [h j hj]
theorem combine_weight {A t w ct c z s} (h : combine A t w ct c z = some s) : weight s.h ≤ 55 := by
  unfold combine at h
  generalize Vector.ofFn _ = r at h
  dsimp only at h
  split at h
  · rename_i c; cases h; exact c.2.2
  · cases h
set_option maxRecDepth 20000 in
theorem point_of (O : Oracles φ κ) (g : Group (G φ κ)) (w1 z s) (x : Pick) (hx : pickOf (hashAt O) (muAt O g [] []) w1 = x)
    (hs : combine g.A g.key w1 x.ctilde x.c z = some s) :
    ∃ sig, value (oracle O) () (pointOf stockHash g.pk (format [] []) sig) = some x.point := by
  have mu : take 64 (hashAt O (take 64 (hashAt O g.pk.encode) ++ format [] [])) = muAt O g [] [] := by rw [muAt]
  generalize muAt O g [] [] = m at hx mu
  have e0 : x.point = m ++ w1Encode w1 := by rw [← hx, pickOf]
  have e1 : x.ctilde = take 48 (hashAt O (m ++ w1Encode w1)) := by rw [← hx, pickOf]
  have e2 : x.c = sampleInBall (hashAt O x.ctilde) := by rw [e1, ← hx, pickOf]
  clear hx
  have c3 := combine_weight hs
  simp only [combine, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨⟨h1, h2, -⟩, es⟩ := hs
  have c1 : s.ct.length = 48 := by rw [← es]; show x.ctilde.length = 48; rw [e1, take, List.length_take, List.length_ofFn]; rfl
  have c2 (i) : -524288 < centred s.z i ∧ centred s.z i ≤ 524288 := by
    rw [show s.z = z by rw [← es]]
    have := (Finset.le_sup (f := fun i => (centred z i).natAbs) (Finset.mem_univ i)).trans_lt h1
    omega
  obtain ⟨sig, hsig⟩ := (Shared.Games.Strong.format_holds s).2 ⟨c1, c2, c3⟩
  subst es
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h2
  refine ⟨sig, ?_⟩
  simp only [pointOf, hsig, Option.elim_some, verify, recompute, digest, value_bind, value_pure,
    show ∀ y, value (oracle O) () (stockHash y) = hashAt O y from fun _ => rfl, Fin.getElem_fin, Vector.getElem_ofFn, ← e2, mu]
  have w := funext h2
  rw [if_pos ⟨h1, e1.trans (congrArg (fun w => take 48 (hashAt O (m ++ w1Encode w))) w.symm)⟩, e0]
  exact congrArg (fun w => some (m ++ w1Encode w)) w
theorem ends_true (O : Oracles φ κ) {S p g y sig x r} {m : Outer.State ℓ (φ.world κ)} (h1 : m.description = some p)
    (h2 : run O () (check (T := T φ κ) p y) = some g) (h3 : value (oracle O) () (pointOf stockHash g.pk (format [] []) sig) = some x)
    (h4 : (∀ z ∈ r.tail, z.isSome) ∧ ∀ j, some (certBytes (y.certifications j)) ∈ r) {ct k} (j) (hj : j ∈ S.1)
    (h5 : ∀ j ∈ S.1, (g.gid, j, .bind S ct (format [] [])) ∈ m.log ∧ ∃ pts, (g.gid, j, .answer ct pts) ∈ m.log ∧ (k, x) ∈ pts) :
    value (oracle O) () (ends S ⟨y, [], [], sig, sig⟩ r m) = true := by
  have seen {l z} (h : (g.gid, l, z) ∈ m.log) : (l, z) ∈ Rime.under (G := G φ κ) m.log g.gid :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, decide_eq_true rfl⟩, rfl⟩
  unfold run at h2
  simp only [ends, h1, Option.elim_some, value_bind, h2, h3]
  obtain ⟨-, pts, a, b⟩ := h5 j hj
  exact (value_pure ..).trans (decide_eq_true ⟨h4.1, h4.2, fun j hj => ⟨ct, seen (h5 j hj).1⟩, x, rfl,
    S, ct, k, fun j hj _ => seen (h5 j hj).1, j, hj, pts, seen a, b⟩)

variable {a b : Place → ℤ} {r x : ℤ} {h w v : ℕ} (toy : Toy ℓ a b r x h w v)
/-- The first live attempt has a pick with a signature, and Sign gives its point away. -/
theorem first_point {g : Group (G (fns ℓ) (caps toy))} (hA : g.A = 0) (hI : g.img = 0) : ∃ x sig, value (oracle (oracles toy)) ()
    (pointOf stockHash g.pk (format [] []) sig) = some x ∧ ∀ (m : Fin ℓ.K) (p : Fin ℓ.K → Option Pick),
      p m = steerAt (hashAt (oracles toy)) g.A g.key ℓ.hidden (muAt (oracles toy) g [] []) (fun _ => (w : Fq)) →
        ((live ℓ.K 0 m).val, x) ∈ points (ℓ := ℓ) 0 p := by
  have key : g.key = 0 := sum_eq_zero fun C _ => congrFun hI C
  obtain ⟨j, e⟩ := steered toy g.A g.key (muAt (oracles toy) g [] []) fun _ => (w : Fq)
  generalize hx : pickOf (hashAt (oracles toy)) (muAt (oracles toy) g [] []) ((cells g.A ℓ.hidden fun _ => (w : Fq)).w1 j) = y at e
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (combines toy j y.ctilde y.c 0 0 (by decide))
  obtain ⟨sig, hsig⟩ := point_of (oracles toy) g _ _ s y hx (by rw [key, hA]; exact hs)
  refine ⟨_, sig, hsig, fun m p hp => List.mem_filterMap.2 ⟨m, List.mem_finRange m, ?_⟩⟩
  rw [hp, e, Option.bind_some, if_neg]
  rw [← hx]
  generalize (cells g.A ℓ.hidden fun _ => (w : Fq)).w1 j = w1
  have l : (muAt (oracles toy) g [] [] ++ w1Encode w1).length ≠ 104 := by
    rw [List.length_append, w1Encode_form, bitPack_length, muAt, take, List.length_take, List.length_ofFn]; decide
  generalize muAt (oracles toy) g [] [] = mu at l
  rw [pickOf, hashAt, oracles]; dsimp only
  rw [if_neg l]; decide +kernel
/-- The same, where each seed gives a key, on Reveal requests that leave room and with no request for two signers. -/
def Roomy (ℓ : Line) : Prop := ∃ (φ : Fns) (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext), (∀ x, φ.made x) ∧ κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∀ S, ∃ f calls, calls.map kind = ([("name", 1), ("start", ℓ.n), ("deliver", 4 * ℓ.n),
    ("recover", ℓ.n), ("offer", ℓ.t), ("commit", ℓ.t), ("reveal", ℓ.t), ("sign", ℓ.t)].flatMap fun x => .replicate x.2 x.1) ∧
    (Measurable (signs code S f calls) ∧ 0 < ∫⁻ g, signs code S f calls g ∂MeasureTheory.Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ∧
    ∀ y ∈ calls, match y with | .reveal _ b .. => Room b.length | .pair .. => False | _ => True
include toy in
theorem roomy (R : Refines) (I : Identifies) : Roomy ℓ := by
  have hℓ := toy.mem
  obtain ⟨t2, tn, n5⟩ := line_bounds ℓ hℓ
  let O := oracles toy; let p := description toy; let y := record toy 0; let g := group toy 0
  refine ⟨fns ℓ, caps toy, fun t => outside (fns ℓ) t.oracles, fun _ => rfl, rfl, fun t => outside_computes .., fun S => ?_⟩
  have hA : g.A = 0 := matrix_zero toy _
  have hI : g.img = 0 := publics_img toy 0
  choose s hr hi hz using Witness.recovers toy 0
  let k (j : Fin ℓ.n) : Token ℓ ((fns ℓ).world (caps toy)) := ⟨0, handleAt O g (s j) 0, 0, S⟩
  let u (j : Fin ℓ.n) := valuesAt O g (s j) (k j)
  let ask : Asked ℓ := ⟨0, fun j => if j ∈ S.1 then (u j).cm else 0, fun m => ∑ j ∈ S.1, padded toy g (s j) (k j) (live ℓ.K 0 m), [], []⟩
  let sd : (Fin ℓ.n → Seed) × (Fin ℓ.n → B 4627) := (fun j => if j ∈ S.1 then (u j).sd else 0, 0)
  let c := named O g S ask
  let x₃ (i j : Fin ℓ.n) : Parcel (G (fns ℓ) (caps toy)) := if j ∈ below (G := G (fns ℓ) (caps toy)) i then parcel toy 0 j i else ((0 : B 1568), [])
  have f₁ (i) : Fits i 1 (.one (e₁ toy 0)) := ⟨rfl, shaped₁ toy 0⟩
  have f₂ (i) : Fits i 2 (.two fun j => (e₂ toy 0 j, 0)) := rfl
  have f₃ (i) : Fits i 3 (.three (e₃ toy 0) (x₃ i)) := ⟨rfl, shaped₃ toy 0, fun j hj => by simp only [x₃, if_pos hj]; exact Witness.parcel_length toy 0 j i⟩
  have f₄ (i) : Fits i 4 (.four (e₄ toy 0)) := ⟨rfl, shaped₄ toy 0⟩
  choose b₁ h₁ using fun i => small _ (reply_small hℓ (f₁ i))
  choose b₂ h₂ using fun i => small _ (reply_small hℓ (f₂ i))
  choose b₃ h₃ using fun i => small _ (reply_small hℓ (f₃ i))
  choose b₄ h₄ using fun i => small _ (reply_small hℓ (f₄ i))
  obtain ⟨d, hd⟩ := small (recordBytes p y) (by
    obtain ⟨z, e, ⟨l, -⟩, -⟩ := (isRecord toy 0).parts
    have := publicLen_le (φ := fns ℓ) (κ := caps toy) hℓ
    have := Nat.mul_le_mul (Nat.add_le_add_right (boxLen_le hℓ) 4627) n5
    rw [e, List.length_append, l]
    simp [headBytes, paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]
    omega)
  have card : (listOf S.1).length = ℓ.t := (listOf_length _).trans S.2
  choose b₅ h₅ using fun j => small (commitRequestBytes (k j).u 0 S) (by simp [commitRequestBytes, le16])
  have n₆ (j) : (revealRequestBytes (k j).u 0 S ask.cms ask.padded [] []).length < 2 ^ 24 := (by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 192 ((by decide : ∀ ℓ ∈ lines, bits ℓ.t ≤ 25) ℓ hℓ)) toy.few.2
    simp only [revealRequestBytes, members_eq, row_length, card, wraps_len_t, List.length_append, List.length_cons, List.length_nil, length_B]
    omega)
  choose b₆ h₆ using fun j => small _ (n₆ j)
  have r₆ (j) : Room (b₆ j).length := by
    have := n₆ j
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    rw [← h₆, Rust.bytes_length] at this
    show (b₆ j).val.length + _ ≤ _
    omega
  choose b₇ h₇ using fun j => small (signRequestBytes (k j).u S j sd.1 sd.2) (by
    have : (S.1.erase j).card ≤ ℓ.t := (card_erase_le ..).trans S.2.le
    simp only [signRequestBytes, row_length, card, listOf_length, List.length_append, length_B]
    omega)
  obtain ⟨nil, hnil⟩ := small [] (by decide)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ℓ.n ≤ 16 by omega))
  let no : U16 := ⟨.ofNatLT _ lt⟩
  obtain ⟨pt, sig, hsig, hpt⟩ := first_point toy hA hI
  let all := List.finRange ℓ.n; let l := listOf S.1
  refine ⟨⟨y, [], [], sig, sig⟩, [.name p] ++ all.map .start ++ all.map (fun j => .deliver j (b₁ j)) ++ all.map (fun j => .deliver j (b₂ j)) ++
    all.map (fun j => .deliver j (b₃ j)) ++ all.map (fun j => .deliver j (b₄ j)) ++ all.map (.recover · d) ++ l.map (fun j => .offer j) ++
    l.map (fun j => .commit j (b₅ j)) ++ l.map (fun j => .reveal j (b₆ j) no nil nil) ++ l.map (fun j => .sign j (b₇ j)), ?_,
    above_zero _ _ _ R I hℓ _ (fun t => outside_computes ..) (fun _ => rfl) O seedOf (0, 0) ?_, ?_⟩
  rotate_left 2
  · simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ ((((((((((rfl | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) |
      ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) <;> try trivial
    exact r₆ j
  · simp only [List.map_append, List.map_map, comp_def, kind, List.map_const', all, l, card, List.length_finRange, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, show 4 * ℓ.n = ℓ.n + (ℓ.n + (ℓ.n + ℓ.n)) by omega, ← List.replicate_append_replicate]
    rfl
  have vk : keysAt O seedOf = fun j => some (p.keys j) := funext fun j => by
    rw [keysAt, if_pos (show j ∉ (caps toy).C from notMem_empty _)]; exact congrArg some (lists toy j).2.symm
  rw [vk]
  generalize hk : (fun j => some (p.keys j) : Outer.Keys ℓ ((fns ℓ).world (caps toy))) = ks
  simp only [List.foldl_append]
  obtain ⟨w₀, e₀, a₀, q₀⟩ : ∃ w₀, [Call.name p].foldl (next O (0, 0) ks) ([], Front.start, start ks seedOf) = w₀ ∧ Base p seedOf w₀ ∧
      w₀.2.1.runs = [] ∧ w₀.2.2.runs = [] ∧ w₀.2.1.processes = [] ∧ w₀.2.2.processes = [] := by
    refine ⟨([none], { Front.start with description := p }, { start ks seedOf with description := p }), ?_, ⟨rfl, rfl, rfl, nofun, nofun⟩, rfl, rfl, rfl, rfl⟩
    subst hk
    simp only [List.foldl_cons, List.foldl_nil, next, front, under_map, at_name]
    rw [if_pos ⟨rfl, names toy, fun _ _ => trivial⟩, if_pos ⟨trivial, names toy, fun _ _ => trivial⟩]; rfl
  rw [e₀]
  obtain ⟨a₁, q₁, q₂, q₃, q₄⟩ := starts O (0, 0) ks rfl (a := r₁ toy 0) (fun i => run_round1 ..) all w₀ a₀
  rw [q₀.1] at q₁; rw [q₀.2.1] at q₂
  obtain ⟨a₂, s₂⟩ := rounds O (0, 0) ks b₁ (fun j => ⟨⟨f₁ j, (h₁ j).symm⟩, nofun⟩) (step₁ toy 0) ⟨a₁, q₃.trans q₀.2.2.1, q₄.trans q₀.2.2.2⟩
    fun j => ⟨by rw [q₁]; simp [all], by rw [q₂]; simp [all]⟩
  obtain ⟨a₃, s₃⟩ := rounds O (0, 0) ks b₂ (fun j => ⟨⟨f₂ j, (h₂ j).symm⟩, nofun⟩) (step₂ toy 0) a₂ fun j => (s₂ j).1
  obtain ⟨a₄, s₄⟩ := rounds O (0, 0) ks b₃ (fun j => ⟨⟨f₃ j, (h₃ j).symm⟩, fun _ _ e i n => by cases e; exact if_neg n⟩)
    (fun j => (congrArg _ (third_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun i hi => if_pos hi)).trans (step₃ toy 0 j)) a₃ fun j => (s₃ j).1
  obtain ⟨a₅, s₅⟩ := rounds O (0, 0) ks b₄ (fun j => ⟨⟨f₄ j, (h₄ j).symm⟩, nofun⟩) (step₄ toy 0) a₄ fun j => (s₄ j).1
  obtain ⟨a₆, sub, p₁, p₂⟩ := recovers O (0, 0) ks rfl d (hd ▸ isRecord toy 0) hr all _ a₅.1
  rw [a₅.2.1] at p₁; rw [a₅.2.2] at p₂
  have nd : l.Nodup := listOf_nodup _
  have mem {j} (hj : j ∈ l) : j ∈ S.1 := (mem_listOf ..).1 hj
  obtain ⟨a₇, o₇⟩ := sessions O (0, 0) ks (must := all.map fun j => some (certBytes (y.certifications j))) l nd (fun j => .offer j) (fun _ _ _ => True)
    (fun j v _ => v.2.2.offered (k j).u = some (k j).f) (fun _ _ _ _ e => e) (fun _ _ _ _ e => e) (fun j _ w hw _ => do_offer O (0, 0) ks hw j)
    ⟨a₆, fun _ e => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 e; exact sub (s₅ j).2, fun j => by rw [p₁]; simp [all], fun j => by rw [p₂]; simp [all, g]⟩
    fun _ _ => trivial
  obtain ⟨a₈, o₈⟩ := sessions O (0, 0) ks l nd (fun j => .commit j (b₅ j)) (fun j v _ => v.2.2.offered (k j).u = some (k j).f)
    (fun j v _ => v.1 (k j).u = some S ∧ v.2.2.committed (k j).u = some (k j))
    (fun _ _ _ _ e => e) (fun _ _ _ _ e => e) (fun j hj w hw e => do_commit O (0, 0) ks hw j (b₅ j) hℓ (hi j) (k := k j) (mem hj) (h₅ j) e
      ⟨fun m => by rw [Witness.drawn]; rfl, by obtain ⟨_, e, -⟩ := blurred toy (s j) (k j); rw [e]; rfl⟩) a₇ o₇
  let bound (j : Fin ℓ.n) (log : Outer.Log ℓ ((fns ℓ).world (caps toy))) := (g.gid, j, Note.bind S c.ct (format [] [])) ∈ log
  obtain ⟨a₉, o₉⟩ := sessions O (0, 0) ks l nd (fun j => .reveal j (b₆ j) no nil nil) (fun j v _ => v.1 (k j).u = some S ∧ v.2.2.committed (k j).u = some (k j))
    (fun j v log => (v.2.1 (k j).u = some S ∧ v.2.2.revealed (k j).u = some (k j, c)) ∧ bound j log)
    (fun _ _ _ _ e => e) (fun _ _ _ _ e => ⟨e.1, List.mem_append_right _ e.2⟩) (fun j hj w hw e => by
      obtain ⟨x, v, n, e1, e2, e3, e4⟩ := do_reveal O (0, 0) ks hw j (b₆ j) hℓ (k := k j) (y := ask) (u := no) ⟨⟨by show 0 < 256; decide, h₆ j⟩, fun _ n => if_neg n⟩
        ⟨rfl, hnil, hnil⟩ e (by rw [hi]; exact if_pos (mem hj)) fun _ _ _ _ => rfl
      exact ⟨x, v, n, e1, ⟨e2, e3⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, e4, by rw [hi]⟩)⟩) a₈ o₈
  have cm (j) (hj : j ∈ S.1) : hs O (.cm g.gid j S (sd.1 j)) = ((u j).cm, (u j).pad) := by
    have e1 := val_cm O g (s j) (k j); have e2 := val_pad O g (s j) (k j)
    rw [hi] at e1 e2
    rw [show sd.1 j = (u j).sd from if_pos hj]; exact Prod.ext e1.symm e2.symm
  have op : Opens O g S c sd.1 := fun j hj => by rw [cm j hj]; exact (if_pos hj).symm
  have vs (j) : (g.vs j).isSome := by
    obtain ⟨-, _, e⟩ := listed_iff.1 ((isRecord toy 0).1 j).1
    exact Option.isSome_iff_exists.2 ⟨_, e⟩
  let m₀ : Fin ℓ.K := ⟨0, toy.few.1⟩
  have mu : c.mu = muAt O g [] [] := by
    simp only [c, named, digest, value_bind, value_pure, muAt, show ∀ y, value (oracle O) () (stockHash y) = hashAt O y from fun _ => rfl, ask]
  obtain ⟨a₁₀, o₁₀⟩ := sessions O (0, 0) ks l nd (fun j => .sign j (b₇ j))
    (fun j v log => (v.2.1 (k j).u = some S ∧ v.2.2.revealed (k j).u = some (k j, c)) ∧ bound j log)
    (fun j _ log => bound j log ∧ ∃ pts, (g.gid, j, Note.answer c.ct pts) ∈ log ∧ ((live ℓ.K 0 m₀).val, pt) ∈ pts)
    (fun _ _ _ _ e => ⟨e.1, List.mem_append_right _ e.2⟩) (fun _ _ _ _ ⟨e, z, e1, e2⟩ => ⟨List.mem_append_right _ e, z, List.mem_append_right _ e1, e2⟩)
    (fun j hj w hw e => by
      obtain ⟨x, v, e1⟩ := do_sign O (0, 0) ks hw j (b₇ j) (hi j) (k := k j) (y := sd) ⟨h₇ j, fun _ n => if_neg n, fun _ _ => rfl⟩ e.1
        (Witness.signs toy hA hI (s j) (k j) (hz j) c rfl sd.1 sd.2 op vs)
      let pk := value (oracle O) () (picks g stockHash c (∑ i ∈ S.1, (hs O (.cm g.gid i S (sd.1 i))).2))
      have gv : given O g j S c sd = [.answer c.ct (points 0 pk)] :=
        if_pos ⟨op, fun i _ => (Option.isSome_iff_exists.1 (vs i)).imp fun _ e => ⟨e, rfl⟩⟩
      refine ⟨x, v, _, e1, List.mem_append_right _ e.2, points 0 pk, List.mem_append_left _ (List.mem_map.2
        ⟨.answer c.ct (points 0 pk), gv ▸ .head _, by rw [hi]⟩), hpt m₀ pk ?_⟩
      simp only [pk, picks, value_each, value_steer]
      rw [sum_congr rfl fun i hi => congrArg Prod.snd (cm i hi), Finset.sum_apply, ← opened toy hA S s k (live ℓ.K 0 m₀)]
      exact congrArg₂ (fun m z => steerAt (hashAt O) g.A g.key ℓ.hidden m (dec ℓ.t z)) mu rfl) a₉ o₉
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < S.1.card by rw [S.2]; show 0 < ℓ.t; omega)
  exact ends_true O a₁₀.base.model (Witness.checks toy 0) hsig ⟨a₁₀.base.all, fun j => a₁₀.has (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)⟩ j hj
    fun j hj => o₁₀ j ((mem_listOf ..).2 hj)
theorem everywhere (R : Refines) (I : Identifies) : ∀ ℓ ∈ lines, Reaches ℓ := fun _ hℓ =>
  let ⟨φ, κ, code, _, a, b, c⟩ := roomy (Witness.toy hℓ) R I
  ⟨φ, κ, code, a, b, fun S => let ⟨f, calls, d, e, _⟩ := c S; ⟨f, calls, d, e⟩⟩
end Rime.Tie.OpenTie.Code.Reach
