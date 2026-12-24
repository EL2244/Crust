import Aggregate.Honest.Proof.Complete
import Aggregate.Trees.Proof.Outer
import Aggregate.Trees.Statement.Complete
open Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

/-! # Witnesses give accepted proofs in the tree -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader Aggregate.Hashed Aggregate.Hashed.OnVr Aggregate.Honest Aggregate.Tree.Rec
open Aggregate.Outer (keyCell bytesOf bytes_eq words_append)

theorem length_statement {F : Fixed} {x : Claim} {o} (ho : o ∈ circuitOf x.cls) (hs : o.2.1 = sizeOf (listSize x.shown))
    (hw : 184 ≤ x.words.length) : (x.statement F).length = length x.cls := by
  have : (selWords x.msg).length = 27 := by
    simp only [selWords, List.length_append, List.length_take, List.length_replicate, List.length_singleton]
    omega
  rw [length, Option.mem_def.1 ho, Option.elim_some, hs]
  simp only [Claim.statement, List.length_append, List.length_cons, List.length_nil, List.length_ofFn, List.length_map,
    List.length_range, saltOf, List.length_replicate, List.length_take, bitWords, this, Size.bound, Size.message]
  omega

theorem Proof.complete : Complete := by
  rintro F J ⟨com, shown, msg, bytes⟩ w hl ⟨e, hf, kd, hk, hW⟩
  obtain rfl : shown = com := e
  have : Nonempty (openProof F J).Pf := ⟨[]⟩
  let x : Claim := ⟨shown, shown, msg, bytes⟩
  let y (π : List Word) : Claim := ⟨shown, shown, msg, bytes ++ bytesOf π⟩
  change bytes.length = 2 + (listSize shown + 7) / 8 + 8 * 184 at hl
  have cls : ∀ π, (y π).cls = x.cls := fun π => List.getD_append _ _ _ _ (by omega)
  have depth : ∀ π, (y π).depth = x.depth := fun π => congrArg Fin.val (List.getD_append _ _ _ _ (by omega))
  have signers : ∀ π, (y π).signers = x.signers := fun π => filter_congr fun j hj => by
    have : j < 8 * ((listSize shown + 7) / 8) := mem_range.1 hj
    rw [show (y π).bytes.getD (2 + j / 8) 0 = x.bytes.getD (2 + j / 8) 0 from List.getD_append _ _ _ _ (by omega)]
  have words : ∀ π, (y π).words = x.words ++ π := fun π => by
    show wordsOf ((bytes ++ bytesOf π).drop _) = _
    rw [List.drop_append_of_le_length (by show 2 + (listSize shown + 7) / 8 ≤ _; omega),
      words_append 184 _ _ (by rw [List.length_drop]; show _ - (2 + (listSize shown + 7) / 8) = _; omega), bytes_eq,
      Built.Toy.words_enc]
    rfl
  have hw : x.words.length = 184 := by
    rw [Claim.words, wordsOf, List.length_map, chunks8_length _ _ rfl, List.length_drop]
    show (bytes.length - (2 + (listSize shown + 7) / 8) + 7) / 8 = 184
    omega
  have st : ∀ π, (y π).statement F = x.statement F := fun π => by
    simp only [Claim.statement, cls, depth, signers, words, List.take_left' hw, List.take_of_length_le hw.le]
    rfl
  have fits : ∀ π, (y π).Fits F J := fun π => by
    simp only [Claim.Fits, cls, depth, signers, words, st, List.length_append]
    obtain ⟨a, b, c, d, e, f, g, h, i⟩ := hf
    exact ⟨a, b, c, d, e, f, g, by omega, i⟩
  obtain ⟨o, ho, hs⟩ := hf.2.2.1
  have len : (x.statement F).length = length x.cls := length_statement ho hs hw.ge
  have hm := More.pin_mem (cs := More.pinned) (fun _ h => h) hk
  have small := More.all_small _ hm
  have hs : (x.statement F).length ≤ 2 ^ kd.sl := len ▸ length_fits _ _ hk
  have := Nat.pow_le_pow_right two_pos (More.costs_all _ hm).2
  choose p h1 h2 h3 h4 using fun u : Val => serves (More.all_pin _ hm) (More.all_class hm) (More.counts_all _ hm)
    (More.all_fit _ hm).1 (More.code_all _ hm) ⟨small.1, small.2.1, small.2.2.1, small.2.2.2.1⟩ (id := List.ofFn (cv u)) hs
    (by rw [List.length_ofFn]; dsimp only at this; omega) hW x.cls
  refine completes_of_plan (openProof F J) x (.ask (none, .keys shown) fun u => .ask (none, (x.core F u).name.2)
    fun v => p u (cv v)) _ _
    ⟨id, fun u => ⟨by (rintro (h | h) <;> cases h), fun v => h1 _ _ _ fun c hc => by rcases hc with h | h | h <;> cases h⟩⟩
    (fun u v => h3 _ _) ⟨by norm_num, fun u => ⟨by norm_num, fun v => h2 _ _⟩⟩
    (fun π => noDraw_within <| noDraw_keyed (check F J) cv (fun _ _ _ u => by
      beta_reduce
      split_ifs
      exacts [noDraw_map _ (noDraw_prog _), trivial]) _ _)
    fun D (π : List Word) ⟨u, hu, v, hv, hr⟩ => ends_within (S := (system F J).apart () _)
      ((h4 _ _ _ _ hr).1.trans (More.fits_most hk))
      ⟨u, hu, v, ?_, u, hu, ?_⟩
  · refine Eq.trans (congrArg (fun c => D (none, c)) ?_) hv
    show ((y π).core F u).name.2 = _
    unfold Claim.core
    rw [cls, st]
  obtain ⟨-, t, hp, he⟩ := h4 _ _ _ _ hr
  obtain ⟨ch, hc⟩ := Option.ne_none_iff_exists'.1 hp
  show Outer.Ends _ (Common.Prog.via _ (if cv u = cv u ∧ (y π).Fits F J then _ else _)) _
  rw [if_pos ⟨rfl, fits π⟩, ← eq_true (Option.some_ne_none ch)]
  refine ends_keyed _ (· ≠ none) ?_
  show (More.check F.Ms length ((y π).core F u) ((y π).words.drop 184)).Ends _ _
  unfold Claim.core More.check
  rw [cls, st, words, List.drop_left' hw]
  rw [if_pos ⟨len, rfl⟩, show Mod.Compiled.kindOf More.pinned x.cls = some kd from hk, Option.elim_some]
  exact Calls.ends_bind.2 ⟨_, he, hc⟩

end Aggregate.Tree
