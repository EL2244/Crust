import Refine.MoulinUnaided.Spent.Statement
import Refine.MoulinUnaided.Proof.SignStart
import Refine.MoulinUnaided.Proof.GameOnline
/-! # No attempt leaves a batch twice -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Spent
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

theorem getD_cleared (ns : List ℕ) (l : List (Option Item)) (n : ℕ) :
    (ns.foldl (·.set · none) l).getD n none = if n ∈ ns then none else l.getD n none := by
  induction ns generalizing l with
  | nil => simp
  | cons a ns ih =>
    rw [List.foldl_cons, ih]
    by_cases h : n ∈ ns
    · simp [h]
    · by_cases e : a = n
      · subst e; by_cases k : a < l.length <;> simp [h, k, List.getD_eq_getElem?_getD]
      · simp [h, e, Ne.symm e, List.getD_eq_getElem?_getD]
theorem took_none (b : Batch) (a : Abort) : Took b b (.error a) [] := ⟨List.nodup_nil, nofun, fun _ => by simp, nofun⟩
theorem rising_nodup {y ns} (h : rising y = some ns) : ns.Nodup := by
  cases y with
  | nil => cases h
  | cons n l =>
    simp only [rising] at h
    split_ifs at h with k
    obtain rfl := Option.some.inj h
    exact List.pairwise_map.2 (k.2.imp fun h => Nat.ne_of_lt h)
theorem took_start (O : Calls) (b : Batch) (y m) : ∃ ns, Took b (b.start O y m).2 (b.start O y m).1 ns := by
  have spend (l) : ∃ ns, Took b (b.spend O l m).2 ((·, []) <$> (b.spend O l m).1) ns := by
    unfold Batch.spend
    split
    · exact ⟨[], took_none ..⟩
    · rename_i ns h
      split_ifs with k
      · exact ⟨ns, rising_nodup h, k.2, getD_cleared ns _, fun x hx => by obtain rfl := Except.ok.inj hx; exact ⟨k.1, rfl⟩⟩
      · exact ⟨[], took_none ..⟩
  unfold Batch.start
  split_ifs
  · split
    · split_ifs
      · rename_i l _ _ _
        obtain ⟨ns, t⟩ := spend l
        refine ⟨ns, t.1, t.2.1, t.2.2.1, fun x hx => ?_⟩
        replace t := t.2.2.2
        revert t hx
        rcases b.spend O l m with ⟨a | p, b'⟩ <;> intro hx t
        · cases hx
        · by_cases k : p.ch.place ∈ p.ch.parties.places .signers
          · replace hx : (Except.ok ({ p with ch := p.ch.sent }, p.ch.message O p.waiting) : Except Abort _) = Except.ok x := by
              rw [← hx]; show _ = check _ _ >>= _; rw [check, if_pos k]; rfl
            obtain rfl := Except.ok.inj hx
            exact t (p, []) rfl
          · replace hx : check _ _ >>= _ = _ := hx
            rw [check, if_neg k] at hx; cases hx
      · exact ⟨[], took_none ..⟩
    · exact ⟨[], took_none ..⟩
  · exact ⟨[], took_none ..⟩
theorem took_call (O : Calls) (b : Batch) (c) : ∃ ns, Took b (b.call O c).2 (b.call O c).1 ns := by
  cases c <;> simp only [Batch.call, Batch.sign, Batch.signKeyFile] <;> split_ifs <;>
    first | exact took_start .. | exact ⟨[], took_none ..⟩
theorem once : Once := fun O b cs => by
  have all (l) (h : Taken O b cs l) : l.flatten.Nodup ∧ ∀ n ∈ l.flatten, (b.left.getD n none).isSome := by
    induction h with
    | nil => simp
    | @cons b c cs ns l t _ ih =>
      have k (n) (hn : n ∈ l.flatten) : n ∉ ns ∧ (b.left.getD n none).isSome := by
        have := ih.2 n hn
        rw [t.2.2.1] at this
        split_ifs at this with e
        exacts [absurd this (by simp), ⟨e, this⟩]
      rw [List.flatten_cons]
      exact ⟨List.nodup_append.2 ⟨t.1, ih.1, fun a ha n hn e => (k n hn).1 (e ▸ ha)⟩,
        fun n hn => (List.mem_append.1 hn).elim (t.2.1 n) fun h => (k n h).2⟩
  have ex : ∃ l, Taken O b cs l := by
    clear all
    induction cs generalizing b with
    | nil => exact ⟨_, .nil _⟩
    | cons c cs ih => obtain ⟨ns, t⟩ := took_call O b c; obtain ⟨l, u⟩ := ih (b.call O c).2; exact ⟨_, .cons t u⟩
  obtain ⟨l, h⟩ := ex
  exact ⟨l, h, all⟩
theorem isSome_rel {α β : Type} {R : α → β → Prop} {l : List (Option α)} {l' : List (Option β)} (h : List.Forall₂ (Option.Rel R) l l') (n : ℕ) :
    (l.getD n none).isSome = (l'.getD n none).isSome := by
  induction h generalizing n with
  | nil => rfl
  | cons r _ ih => cases n with
    | zero => cases r <;> rfl
    | succ n => exact ih n
theorem onceOnCode : OnceOnCode := fun wide H reads p b pb => by
  have left {c ns} {q : sign.Prepared} (t : Took b (b.call calls c).2 (b.call calls c).1 ns) (hq : PreparedIs q (b.call calls c).2) (n) :
      (q.attempts.val.getD n none).isSome ↔ (p.attempts.val.getD n none).isSome ∧ n ∉ ns := by
    rw [isSome_rel hq.attempts, isSome_rel pb.attempts, t.2.2.1 n]
    split_ifs with e <;> simp [e]
  have s := (signs wide).2.1 H reads p b pb
  refine ⟨fun k y m => WP.spec_mono (s.1 k y m) fun r hr => ?_, fun k y => WP.spec_mono (s.2.1 k y) fun r hr => ?_⟩
  · obtain ⟨ns, t⟩ := took_call calls b (.sign (bytes k.val) (bytes y.val) (bytes m.val))
    exact ⟨ns, t, hr.1, hr.2, left t hr.2⟩
  · obtain ⟨ns, t⟩ := took_call calls b (.keyFile (bytes k.bytes.val) (bytes y.val))
    exact ⟨ns, t, hr.1, hr.2, left t hr.2⟩
end Refine.MoulinUnaided.Wire.Spent
namespace Refine.MoulinUnaided
open Common Common.Threshold _root_.Moulin _root_.MoulinUnaided
theorem forges : Forges := fun σ msg ok => by
  obtain ⟨A, e⟩ := Feed.relay_onto (c := onCode σ Witness.caps) Prod.fst (fun _ _ => rfl) (Witness.forger msg)
  exact ⟨A, e, by rw [(sameGame σ _ {1} _ ok (.inl rfl)).1, e]; exact Witness.forges msg⟩
end Refine.MoulinUnaided
