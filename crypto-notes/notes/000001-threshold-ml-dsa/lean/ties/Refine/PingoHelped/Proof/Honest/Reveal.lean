import Refine.PingoHelped.Proof.Honest.Base
import Refine.PingoHelped.Proof.Honest.Covers
import Refine.Pingo.Proof.Plays.Chunks
/-! # Reveal passes -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

open Bk (each each_filter revealed_eq)
namespace Ho
theorem on_block {f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)} {x tr m b body z} (hb : b < 2 ^ 16) (hl : b < x.blocks.length)
    (h : Ends (f x tr m b x.blocks[b]!) body z) :
    blocking f (two b ++ body) (.ready x tr m) = some (.ok z.1, .ready { x with blocks := x.blocks.set b z.2 } tr m) := by
  obtain ⟨t, h⟩ := h
  have e : number ((two b ++ body).take 2) = b := by rw [List.take_left' (two_length b), two, number_le, Nat.mod_eq_of_lt (by omega)]
  simp only [Refine.Pingo.blocking, e]
  rw [if_neg (by simp [two_length]; omega), if_neg (by omega), List.drop_left' (two_length b), h]; rfl
theorem message_then {β : Type} {f : Bytes → P β} {mu v} (a : Bool) (l : mu.length = 64) (h : Ends (f mu) [] v) :
    Ends (Signer.message a (if a then some mu else none) >>= f) (if a then [] else mu) v := by
  obtain ⟨t, h⟩ := h
  have : (Signer.message a (if a then some mu else none) (if a then [] else mu)).run = some (.ok (mu, [])) := by
    cases a
    · have := Eats.take l []
      rw [List.append_nil] at this
      simp only [Signer.message, Bool.false_eq_true, if_false]
      rw [run_bind, this]; rfl
    · rfl
  exact ⟨t, by rw [run_bind, this]; exact h⟩
theorem eats_word {V : ℕ} (h : V < 2 ^ 64) : Eats (number <$> take 8) (le 8 V) V := by
  have := (Eats.take (le_length 8 V)).last (f := number)
  rwa [number_le, Nat.mod_eq_of_lt (by omega), bind_pure_comp] at this
theorem sum_bits (l : List ℕ) (h : l.Nodup) (i : ℕ) : ((l.map (2 ^ ·)).sum).testBit i ↔ i ∈ l := by
  rw [← List.sum_toFinset _ h, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_twoPowSum, List.mem_toFinset]
/-- Rising parties are the members of their word. -/
theorem members_sum (l : List ℕ) (h : l.Pairwise (· < ·)) (b : ∀ i ∈ l, i < 64) : members (number (le 8 (l.map (2 ^ ·)).sum)) = l := by
  have nd : l.Nodup := h.imp ne_of_lt
  have small : (l.map (2 ^ ·)).sum < 2 ^ 64 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [Bool.eq_false_iff]; exact fun e => by have := b i ((sum_bits l nd i).1 e); omega
  rw [number_le, Nat.mod_eq_of_lt (by omega)]
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => by omega) (List.pairwise_lt_range.filter _) h
    ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).2 fun i => ?_)
  simp only [List.mem_filter, List.mem_range, sum_bits l nd]
  exact ⟨fun x => x.2, fun x => ⟨b i x, x⟩⟩
theorem chunk_map {ι : Type} (l : List ι) (f : ι → Bytes) (h : ∀ i, (f i).length = 32) (a : ℕ) (ha : a < l.length) :
    ((l.flatMap f).drop (32 * a)).take 32 = f l[a] := by
  rw [List.flatMap_def, Pl.chunk 32 _ (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact h i) a (by simpa using ha), List.getElem_map]
theorem keeps_eq (h : Γ.row.f + 1 ≤ Γ.row.active) : ((finRange Γ.row.active).filter fun a => Keeps a) = (finRange _).take (Γ.row.f + 1) := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => absurd x (lt_asymm y)) ((List.pairwise_lt_finRange _).filter _)
    ((List.pairwise_lt_finRange _).sublist (List.take_sublist ..)) ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).sublist (List.take_sublist ..))).2 fun a => ?_)
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_take_iff_getElem, List.getElem_finRange, List.length_finRange]
  rw [decide_eq_true_iff, Keeps]
  exact ⟨fun x => ⟨a.val, by have := a.2; omega, rfl⟩, fun ⟨i, hi, e⟩ => by have : i = a.val := congrArg Fin.val e; omega⟩
theorem find_place (K : Signer Γ) (p : Place Γ) : ((finRange _).find? fun q => K.S q = K.S p) = some p := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (show ((finRange _).find? fun q => K.S q = K.S p).isSome from List.find?_isSome.2 ⟨p, List.mem_finRange p, by simp⟩)
  rw [e, K.S.injective (show K.S q = K.S p by simpa using List.find?_some e)]
end Ho
open Ho

theorem revealsPass : RevealsPass := by
  intro Γ C D X V ctx msg s q x m leaves tries sd K b hr hb lc lp e rise hx idle act
  have F := Ho.facts hr
  unfold Signer.asks at e
  split at e
  swap
  · cases e
  rename_i mu em
  split at e
  swap
  · cases e
  rename_i ok
  obtain ⟨⟨pid, blk⟩, adm⟩ := ok
  have lm : mu.length = 64 := by unfold muOf at em; split at em <;> cases em; exact List.length_ofFn
  have low (i) (h : V.testBit i) : i < Γ.row.N := by
    have := adm.1 i h
    split at this
    exacts [this, by obtain ⟨p, rfl⟩ := (mem_signers i).1 this; exact (K.S p).2]
  have small : V < 2 ^ 64 := Nat.lt_pow_two_of_testBit _ fun i hi => by rw [Bool.eq_false_iff]; exact fun e => by have := low i e; omega
  cases e
  set ct := content D.tr b mu V X.cms (sumName D.pid b X.padded) with hct
  let gates (p : Place Γ) := ((finRange _).filter fun a => Keeps a).flatMap fun a => (C.at p).gate (K.seat b a) ct p (K.seat b a)
  let sent (a : Slot Γ) := covers ct (K.party (K.seat b a)) (·.val) ((C.at (K.seat b a)).opener ct mu)
    ((finRange _).filter fun i => Keeps a ∧ K.Waits b V i) (sd a)
  let r (p : Place Γ) := ((C.at p).slot b).elim (gates p) sent
  let y (p : Place Γ) : Block := ((C.at p).slot b).elim (.approved ct) fun a => .bound (leaves a) (tries a) ct mu X.cms X.padded
  have ra (a) : r (K.seat b a) = sent a := by simp only [r, K, slot_seat C hr, Option.elim]
  refine ⟨r, y, fun p => ?_, fun p h => by simp only [y, slot_idle C b p h, Option.elim], fun a => by simp only [y, K, slot_seat C hr, Option.elim], ?_⟩
  · have run : Ends ((C.at p).reveal (x p) D.tr b (V.testBit (K.party p)) (if V.testBit (K.party p) then some mu else none) (x p).blocks[b]!)
        (le 8 V ++ (X.cms ++ ((if K.Active b p then X.padded else sumName D.pid b X.padded) ++ if V.testBit (K.party p) then [] else mu))) (r p, y p) := by
      unfold Signer.reveal
      refine (eats_word small).then ((Eats.need ⟨adm, rfl⟩).then0 ((Eats.take lc).then ?_))
      by_cases h : K.Active b p
      · obtain ⟨a, rfl⟩ : ∃ a, K.seat b a = p := h
        have h : K.Active b (K.seat b a) := ⟨a, rfl⟩
        erw [(act a).2, if_pos h]
        refine (Eats.take lp).then (message_then _ lm ((Eats.orElse (slot_seat C hr b a)).then0 ((Eats.need rfl).then0 ?_)))
        erw [(hx _).1, ra a]
        simp only [y, K, slot_seat C hr, Option.elim]
        exact .pure _ _
      · rw [idle p h, if_neg h]
        refine (Eats.take (by simp [sumName, digest, Mldsa.read])).then (message_then _ lm ?_)
        simp only [r, y, slot_idle C b p h, Option.elim]
        exact .pure _ _
    have go := on_block (f := fun y tr _ b => (C.at p).reveal y tr b (V.testBit (K.party p)) (if V.testBit (K.party p) then some mu else none))
      (m := m p) (blk.trans hb) ((hx p).2 ▸ blk) run
    rw [ofFn_get]
    simp only [List.append_assoc]
    by_cases v : V.testBit (K.party p)
    · simp only [v, if_true] at go ⊢
      rw [Signer.approve, if_pos ⟨rfl, rfl, rfl⟩]
      exact em ▸ go
    · simp only [v, if_false, Bool.false_eq_true] at go ⊢
      exact go
  · have at_ (i : Party Γ) := ofFn_get (β := Bytes) (fun i : Party Γ => match (finRange _).find? fun p => C.K.S p = i with
      | some p => r p
      | none => if V.testBit i then C.outside mu b i else []) i
    have seat (a) : (C.gathered r ⟨X, V, mu, ct, [], none, .replicate 64 0⟩)[K.party (K.seat b a)]! = sent a := by
      erw [at_ (K.S (K.seat b a)), find_place]; exact ra a
    have par (a : Slot Γ) : (K.parties b)[a.val]! = K.party (K.seat b a) := ofFn_get _ a
    have keys (i : Party Γ) (w : K.Waits b V i) : let z := (C.gathered r ⟨X, V, mu, ct, [], none, .replicate 64 0⟩)[i.val]!
        z.length = 32 * (Γ.row.f + 1) ∧ ∀ a : Slot Γ, a.val < Γ.row.f + 1 → (z.drop (32 * a)).take 32 = (C.at (K.seat b a)).opener ct mu i := by
      intro z
      have ez : z = _ := at_ i
      have op (j) : (C.at j).opener ct mu i = match (finRange _).find? fun p => C.K.S p = i with
        | some p => (C.at j).gate p ct p j
        | none => approvalKey (C.key (K.party j) i) K.kid mu i (K.party j) := rfl
      simp only [op]
      rcases ef : (finRange _).find? fun p => C.K.S p = i with _ | p <;> rw [ef] at ez <;> dsimp only at ez ⊢
      · have out : i.val ∉ K.signers := fun h => by
          obtain ⟨p, e⟩ := (mem_signers _).1 h
          exact List.find?_eq_none.1 ef p (List.mem_finRange p) (decide_eq_true (Fin.ext e))
        have v : V.testBit i := w.1.resolve_right out
        have up := rise ⟨i, v, out⟩
        have lp : (K.parties b).length = Γ.row.active := List.length_ofFn
        rw [if_pos v, Crew.outside, Signer.keepers, members_sum _ (up.sublist (List.take_sublist ..)) fun j hj => by
          obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_take hj)
          exact (K.S _).2.trans_le (by omega)] at ez
        refine ⟨by rw [ez, List.length_flatMap]; simp [approvalKey, Mldsa.read, lp, Nat.min_eq_left F.1, mul_comm], fun a ha => ?_⟩
        rw [ez, chunk_map _ _ (fun _ => by simp [approvalKey, Mldsa.read]) a (by rw [List.length_take, lp]; omega), List.getElem_take,
          ← getElem!_pos (K.parties b) a.val (by rw [lp]; exact a.2), par, C.symm]
      · have e : C.K.S p = i := by simpa using List.find?_some ef
        have h : ¬ K.Active b p := fun ⟨a, ea⟩ => w.2 ⟨a, (congrArg K.S (show K.seat b a = p from ea)).trans e⟩
        simp only [r, slot_idle C b p h, Option.elim, gates, keeps_eq F.1] at ez
        refine ⟨by rw [ez, List.length_flatMap]; simp [Pingo.Signer.gate, Mldsa.read, Nat.min_eq_left F.1, mul_comm], fun a ha => ?_⟩
        rw [ez, chunk_map _ _ (fun _ => by simp [Pingo.Signer.gate, Mldsa.read]) a (by simp; omega), List.getElem_take, List.getElem_finRange]
        exact congrArg (read · 0 32) (ofPair C _ _ p (K.seat b a))
    rw [revealed_eq, Q.get_bind, Q.must_bind, if_pos ⟨pid, blk⟩, Q.must_bind, if_pos (by simp [Crew.gathered]), Q.set_bind, Q.run_bind,
      read_all _ _ fun i hi => by obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hi; exact (congrArg List.length (seat a)).trans (covers_length _ _ _ _ _ (act a).1)]
    dsimp only
    rw [each_filter, Q.run_bind, cover_all K _ _ fun i hi => (keys i (of_decide_eq_true (List.mem_filter.1 hi).2)).1]
    dsimp only
    rw [Q.get_bind, Q.run_pure]
    dsimp only
    refine (fun (l : List Bytes) (e : l = ofFn sd) => show ((.ok (two b ++ l.flatten), ⟨X, V, mu, ct, l, none, .replicate 64 0⟩) : Except Abort Bytes × Asked) = _ by
      rw [e]) _ ?_
    refine List.ext_getElem (by simp [Signer.parties]) fun n h1 h2 => ?_
    obtain ⟨a, rfl⟩ : ∃ a : Slot Γ, a.val = n := ⟨⟨n, by simpa using h2⟩, rfl⟩
    simp only [List.nil_append, List.getElem_mapIdx, List.getElem_map, List.getElem_ofFn]
    rw [← getElem!_pos (K.parties b) a.val, par, seat]
    split
    · rename_i ha
      have k : Keeps a := by unfold Keeps; omega
      have : covers ct (K.party (K.seat b a)) (·.val) (fun i : Party Γ => (((C.gathered r ⟨X, V, mu, ct, [], none, .replicate 64 0⟩)[i.val]!).drop (32 * a)).take 32)
          ((finRange _).filter (K.Waits b V ·)) = covers ct (K.party (K.seat b a)) (·.val) ((C.at (K.seat b a)).opener ct mu) ((finRange _).filter (K.Waits b V ·)) :=
        funext fun z => List.foldl_ext _ _ _ fun z i hi =>
          congrArg (covered ct i.val _ · z) ((keys i (of_decide_eq_true (List.mem_filter.1 hi).2)).2 a ha)
      erw [this]
      simp only [sent, k, true_and]
      exact covers_two _ _ _ _ _ (act a).1
    · rename_i ha
      have k : ¬ Keeps a := by unfold Keeps; omega
      simp [sent, k, covers]

end Refine.PingoHelped
