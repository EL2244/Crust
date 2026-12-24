import Refine.Graupel.Statement.Matches
import Refine.Graupel.Proof.Value
import Refine.Graupel.Proof.Wire
import Refine.Graupel.Proof.Delivered
/-! # The coordinator's specification is the model's honest coordinator -/
noncomputable section
namespace Refine.Graupel.Match
open Classical Finset Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {O : (z : Oracle) → z.Ans} {t : Task} {g : Answers F T N}
set_option maxRecDepth 20000

theorem value_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → R' x) (s : Seed)
    (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) : value g s (p.via h) = value (fun x => value g s (h x)) s p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask x k ih => exact (value_bind g s (h x) _).trans (ih _)
theorem value_asks {α : Type} (hg : ∀ z, g (.oracle z) = O z) (p : Prog Oracle Oracle.Ans α) :
    value g 0 (asks F T N p) = value O 0 p := by
  rw [asks, value_via]; congr 1; exact funext hg
theorem value_run {α : Type} (K : Party → Key) (p : Code E α) :
    value O 0 (p.via (primitives F K)) = value (answers O F K) 0 p := by
  rw [value_via]; congr 1; funext x; cases x <;> rfl
theorem value_round (run : ℕ) (x : Command types ⊕ Input) (l : List Party) : value g 0 (Control.round F T N run x l) =
    fun j => if j ∈ l then (g (.step j run x)).map (·.1) else none := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Control.round, value_bind, value_call, value_pure, ih]
    funext j
    by_cases h : j = i
    · subst h; exact (Function.update_self ..).trans (if_pos List.mem_cons_self).symm
    · exact (Function.update_of_ne h ..).trans (if_congr (by simp [h]) rfl rfl)
theorem heard {run x f} (h : Says t g run x f) : value g 0 (Control.round F T N run x t.signers.toList) = listed t f := by
  rw [value_round]; funext j
  by_cases hj : j ∈ t.signers <;> simp only [listed, mem_toList, hj, if_true, if_false]
  exacts [h j hj, rfl]
theorem listed_map {β γ : Type} (f : Party → β) (k : Option β → γ) :
    (fun j => k (listed t f j)) = fun j => if j ∈ t.signers then k (some (f j)) else k none :=
  funext fun j => by unfold listed; split <;> rfl
theorem sum_listed {β M : Type} [AddCommMonoid M] (f : Party → β) (k : Option β → M) (h : k none = 0) :
    ∑ j, k (listed t f j) = ∑ j ∈ t.signers, k (some (f j)) := by
  rw [listed_map, h, sum_ite_mem, univ_inter]

theorem prepares {c o rid y} (hS : t.signers.Nonempty) (h1 : Says t g 0 (.inl (.other (.inl t))) fun j => .coinCommitment (c j))
    (h2 : Says t g 0 (.inr (.coinCommitments (listed t c))) fun j => .coinOpener (o j))
    (h3 : Says t g 0 (.inr (.coinOpeners (listed t o))) fun j => .commitments rid (y j)) :
    value g 0 (prepare F T N t) = (rid, collected t y) := by
  have e1 : (fun j => commitmentIn (listed t (fun j => Output.coinCommitment (c j)) j)) = listed t c := listed_map _ _
  have e2 : (fun j => openerIn (listed t (fun j => Output.coinOpener (o j)) j)) = listed t o := listed_map _ _
  simp only [prepare, value_bind, value_pure, heard h1, e1, heard h2, e2, heard h3]
  refine Prod.ext ?_ ?_
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hS.toList_ne_nil
    rcases e : t.signers.toList.head? with _ | i
    · rw [List.head?_eq_none_iff.1 e] at hj; cases hj
    · have : i ∈ t.signers := mem_toList.1 (List.mem_of_mem_head? e)
      simp [listed, this, batchIn]
  · funext a
    have s1 := sum_listed (t := t) (fun j => Output.commitments rid (y j)) (fun r => (((batchIn r).2 a).map (·.2)).getD 0) rfl
    have s2 := listed_map (t := t) (fun j => Output.commitments rid (y j)) fun r => ((batchIn r).2 a).map (·.1)
    have s3 (j) : ((y j a).map (·.2)).getD 0 = (y j a).elim 0 (·.2) := by cases y j a <;> rfl
    simp only [collected, s1, s2]
    simp only [batchIn, s3, Option.map_none]

theorem ranked (A : Mat) (w : Rounded) (j : Fin 16) : rankedOffset A w j = bestOffset A w j := rfl
theorem value_pick (K : Party → Key) (A : Mat) (μ : Bytes) (w : Rounded) :
    value (answers O F K) 0 (pickOffset A μ w) = (chosen O A μ w).map (picked O A μ w) := by
  simp only [pickOffset, value_bind, value_map, value_each, value_pure, value_shake, chosen, ranked]
  congr 1; funext j; unfold picked; congr 2; funext i
  have := i.2
  simp only [fix, take, List.getD_eq_getElem?_getD, List.getElem?_take, this, if_true, List.getElem?_ofFn]
  rw [dif_pos (by omega)]; rfl
theorem value_unmask (K : Party → Key) (view : Digest) (y : Party → ByAttempt Opener × ByParty Key) (j : Party) (a : Attempt) :
    value (answers O F K) 0 (unmask (listed t fun j => .openers view (y j).1 (y j).2) j a) = unmasked O t view y a j := by
  have e : (fun k => (openersIn (listed t (fun j => Output.openers view (y j).1 (y j).2) k)).2.2 j) =
      fun i => if i ∈ t.signers then (y i).2 j else none := listed_map _ fun r => (openersIn r).2.2 j
  unfold unmask unmasked entries
  rw [e]
  unfold listed
  by_cases hj : j ∈ t.signers
  · rw [if_pos hj, if_pos hj]; simp only [openersIn]
    cases (y j).1 a <;> rfl
  · rw [if_neg hj, if_neg hj]; rfl

attribute [local irreducible] chosen picked openedW in
theorem firsts (hg : ∀ z, g (.oracle z) = O z) {pk I msg rid x view} {y : Party → ByAttempt Opener × ByParty Key} {v}
    (h0 : value g 0 (prepare F T N t) = (rid, x)) (hx : Shaped t x) (hI : ∀ a ∈ I, t.Has a) (hy : ∀ j, On (· ∈ I) (y j).1)
    (h1 : Says t g 1 (.inl (.sign (request T N pk t rid I msg))) fun j => .openers view (y j).1 (y j).2)
    (ho : ∀ a j, ∀ r ∈ unmasked O t view y a j, (x a).2 j = some (O (.wCommit rid a j r)).1)
    (h2 : Says t g 1 (.inr (.openers (unmasked O t view y))) fun j => .valueShares (v j)) :
    let μ := take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))
    let live (a : Attempt) := if a ∈ I then let w := openedW O t rid x (unmasked O t view y) a
      (chosen O pk.A μ w).map (w, ·) else none
    value g 0 (firstRounds F T N pk t I msg) =
      ⟨rid, fun a => (live a).map fun p => (p.1, picked O pk.A μ p.1 p.2), fun a => (live a).map fun _ => returned t v a⟩ := by
  intro μ live
  have picks (a : Attempt) : value (answers O F fun _ => 0) 0 (if a ∈ I then
      openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (unmasked O t view y a) >>= fun
        | none => pure none
        | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
          Option.map (w, ·) <$> pickOffset pk.A μ w
      else pure none) = (live a).map fun p => (p.1, picked O pk.A μ p.1 p.2) := by
    by_cases ha : a ∈ I <;> simp only [live, ha, if_true, if_false]
    swap; · rfl
    have on : On (· ∈ t.signers) (unmasked O t view y a) := fun j => by
      by_cases hj : j ∈ t.signers <;> simp [unmasked, hj, (hy j a).2 ha]
    rw [value_bind, value_openAll O F _ _ _ _ _ _ (fun j => by simpa [hI a ha] using (hx a).1 j) on]
    erw [if_pos (ho a)]
    have : ∑ j ∈ t.signers, ((unmasked O t view y a j).map fun r => (O (.wCommit rid a j r)).2).getD 0 =
        ∑ j ∈ t.signers, (O (.wCommit rid a j ((unmasked O t view y a j).getD 0))).2 := sum_congr rfl fun j hj => by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ((on j).2 hj)
      rw [hr]; rfl
    simp only [value_map, value_pick, Option.map_map]
    rw [show (x a).1 - _ = openedW O t rid x (unmasked O t view y) a by
      unfold openedW; exact congrArg _ this]
    rfl
  have sums (a : Attempt) : ∑ j, (sharesIn (listed t (fun j => Output.valueShares (v j)) j) a).getD 0 =
      ∑ j ∈ t.signers, (v j a).getD 0 := sum_listed _ (fun r => (sharesIn r a).getD 0) rfl
  have req : value g 0 (requested F T N pk t I msg t.signers.toList) =
      ((rid, x), listed t fun j => .openers view (y j).1 (y j).2) := by
    rw [requested, value_bind, h0, value_map, heard h1]
  have op : value g 0 (asks F T N ((each 56 fun a => each 128 fun j => unmask (E := E)
      (listed t fun j => .openers view (y j).1 (y j).2) j a).via (primitives F fun _ => 0))) = unmasked O t view y := by
    simp only [value_asks hg, value_run, value_each, value_unmask]
  unfold firstRounds
  dsimp only
  rw [value_bind, req]
  dsimp only
  rw [value_bind, op, value_bind, value_asks hg, value_run, value_digest, value_bind, value_asks hg, value_run, value_each,
    value_bind, heard h2, value_pure]
  erw [funext picks]
  simp only [sums, Option.map_map]
  rfl

theorem decode_eq (j : Party) (L : LockShare) : Live.decodeString t.signers j L = readString t j L := by
  funext b
  have hb := b.2
  have key (v : ℕ) (hv : 32 ≤ ((255 + v) / v * v + 7) / 8) (f : ℕ → ℕ) :
      fix 32 (pack (2 ^ v) ((List.range ((255 + v) / v)).map f)) b =
        .ofNat _ ((∑ i ∈ range ((255 + v) / v), f i * 2 ^ (v * i)) / 256 ^ b.val) := by
    have digits (n : ℕ) : Nat.ofDigits (2 ^ v) ((List.range n).map f) = ∑ i ∈ range n, f i * 2 ^ (v * i) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, sum_range_succ]
                     simp [pow_mul, mul_comm]
    simp only [fix, pack, size_pow, digits, List.length_map, List.length_range, le, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (lt_of_lt_of_le hb hv), Option.map_some, Option.getD_some]
  unfold Live.decodeString readString symbolBits
  simp only [mul_comm (#{k ∈ t.signers | k < j})]
  split_ifs <;> exact (key _ (by norm_num) _).symm
theorem rot_single (g : ZMod 512) (r : Fin 5) (i : Fin (5 * 256)) :
    rot g (Pi.single (finProdFinEquiv (r, (0 : Fin 256))) (1 : Fq) : Vec 5 Fq) i =
      if i.divNat = r then (if g.val = i.modNat.val then 1 else if g.val = i.modNat.val + 256 then -1 else 0) else 0 := by
  unfold rot scale ringMul
  rw [sum_eq_single (0 : Fin 256) (fun e _ he => by rw [Pi.single_eq_of_ne (by simp [he]), mul_zero]) (by simp)]
  by_cases h : i.divNat = r
  · rw [if_pos h, h, Pi.single_eq_same, mul_one, if_pos (Fin.zero_le _), sub_zero]
    simp only [apply_ite (Int.cast (R := Fq)), Int.cast_one, Int.cast_neg, Int.cast_zero]
  · rw [Pi.single_eq_of_ne (by simp [h]), mul_zero, if_neg h]
theorem offset_eq (k : Fin 8192) (i : Fin (5 * 256)) : offset k i = (shift k i : Fq) := by
  have hk := k.2; have hi := i.2
  have e0 := rot_single (k.val : ZMod 512) 0 i
  have e1 := rot_single ((k.val / 512 : ℕ) : ZMod 512) 1 i
  rw [show finProdFinEquiv ((0 : Fin 5), (0 : Fin 256)) = (0 : Fin (5 * 256)) from Fin.ext rfl] at e0
  rw [show finProdFinEquiv ((1 : Fin 5), (0 : Fin 256)) = (256 : Fin (5 * 256)) from Fin.ext rfl] at e1
  rw [offset, Pi.add_apply, e0, e1, shift]
  simp only [ZMod.val_natCast, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat, Fin.val_zero, Fin.val_one,
    apply_ite (Int.cast (R := Fq)), Int.cast_one, Int.cast_neg, Int.cast_zero]
  generalize (1 : Fq) = one
  split_ifs <;> first | (exfalso; omega) | simp only [add_zero, zero_add]
theorem lasts (hg : ∀ z, g (.oracle z) = O z) {pk} {r : Live.Record} {y : Party → ByAttempt (LockShare × ResponseShare)}
    (h : Says t g 1 (.inr (.values r.values)) fun j => .responseShares (y j)) :
    value g 0 (lastRound F T N pk t r) = fun a => (r.picks a).map fun p => candidate pk p.2.2
      (roundedHigh (offsetPoint pk.A p.1 p.2.1)) (response O t r.rid a p.2.1 fun j => (y j a).getD 0) := by
  simp only [lastRound, value_bind, heard h, value_asks hg, value_each]
  funext a
  rcases r.picks a with _ | p
  · rfl
  have same : ∀ j ∈ t.signers, (responsesIn (listed t (fun j => Output.responseShares (y j)) j) a).getD 0 = (y j a).getD 0 :=
    fun j hj => by simp [listed, hj, responsesIn]
  simp only [Option.elim_some, value_map, combine, value_bind, value_each, value_ite, value_call, value_pure, Option.map_some,
    candidate]
  rw [show Live.decodeString t.signers = readString t from funext₂ decode_eq]
  rw [sum_congr rfl fun j hj => congrArg Prod.fst (same j hj), sum_congr rfl fun j hj => by rw [same j hj, if_pos hj]]
  have (u : Vec 5 Fq) : u + offset p.2.1 = fun i => u i + shift p.2.1 i := funext fun i => by rw [Pi.add_apply, offset_eq]
  rw [this]; unfold response; rfl
end Refine.Graupel.Match

namespace Refine.Graupel
theorem matching : Matches := ⟨fun _ _ _ _ _ _ _ hg => ⟨fun _ _ _ _ => Match.prepares,
  fun _ _ _ _ _ _ _ _ h0 hx hI hy h1 ho h2 => Match.firsts hg h0 hx hI hy h1 ho h2, fun _ _ _ => Match.lasts hg⟩, Match.delivered⟩
end Refine.Graupel
