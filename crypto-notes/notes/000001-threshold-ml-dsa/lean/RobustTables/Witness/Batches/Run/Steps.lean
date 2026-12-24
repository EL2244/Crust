import RobustTables.Statement.Batches.Translator
import RobustTools.Witness.BatchSteps
import RobustTools.Proof.WordsSpan
import SeedEngine.Proof.HonestEnd
import SeedEngine.Proof.HonestTools

/-! # An honest run of a batch on messages: the steps of the engine with tallies

No party is corrupt, the program has no dealer and no public test, and a function stands in place of the hashes. -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting RobustTools RobustTools.Extra
open RobustTools.Witness.Batch
open SeedEngine.Proof.Honest
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile}

theorem sure_ends {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {Q : α → Prop} (h : Sure g p Q) : ∀ a ∈ (fixed g p).support, Q a := by
  induction p with
  | ret a => intro b hb; rwa [(PMF.mem_support_pure_iff _ _).1 hb]
  | draw l k ih => intro a ha; obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (h b) a ha
  | ask x k ih => exact ih _ h

variable {g : Fn E} {m : E.Mem} {s : E.Held} {i : G.H} {n : ℕ} {u : Course G} {Q : E.Answer × E.Mem × E.Held → Prop}
/-- A reply that is read, in which the own lists stand and whose coins meet no node. -/
theorem sure_reply {e L a} (hu : m.runs i n = some u) (ph : u.phase = .live) (hL : s.runs i n = some L) {notes}
    (nt : (if u.view.len = 0 then E.notes e else u.notes) = notes) (note : (m.locks.noted (u.view.rid, true) i).map (·.2) = some (notes i))
    (hd : L.req.prog.dealers = ∅) (hm : X.read L.req.prog (L.view.len + 1) e = some a) (kept : L.req.prog.keep (L.view.len + 1) a = a)
    (own : ∀ x, L.req.prog.when x = L.view.len + 1 → L.req.prog.owner x = some i → a x = L.sent x) (test : ∀ r e, L.req.prog.test r e)
    (miss : ¬ Hits L.req.prog (L.view.len + 1) (L.req.prog.coins (L.view.len + 1) (g (.inl (.chain (L.view.len + 1) L.view.now e))).2))
    (h : let b : G.Dg × G.Coins × G.Tail := g (.inl (.chain (L.view.len + 1) L.view.now e))
      let v := L.view.snoc a (b.1, L.req.prog.coins (L.view.len + 1) b.2)
      if v.len < L.req.prog.last then
        let y := Live.message { L with view := v } (s.table L.req.prog) i E.entry 0
        Q (.round y none, m.put i n { u with view := v, rounds := u.rounds + 1, notes := notes },
          { s with runs := Setting.put s.runs i n (some { L with view := v, sent := y }) })
      else Sure g (commits' X hashOf' (parties X hashOf) m i n true { u with view := v, phase := .closing, notes := notes }
        { s with runs := Setting.put s.runs i n (some { L with view := v }) }) fun r => Q (.commit r.1, r.2)) :
    Sure g (host X (.inr (.reply i n e)) (m, s)) Q := by
  have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
  simp only [host, Extra.front, hu, Option.elim, ph, if_true, nt, note, ne_eq, not_true_eq_false, if_false, sure_bind]
  conv => enter [2]; simp only [parties, hL, Option.elim]
  simp only [sure_map, via_engine, hears, sure_bind, advance_eq hm kept own, sure_call, SeedEngine.Proof.Honest.tail, nl, false_and, if_false, hd, toList_empty, trees, ite_self, test,
    not_true, and_false, miss, or_self, sure_pure, speaks]
  dsimp only at h
  split_ifs at h with lt
  · rw [if_pos (by exact lt), SeedEngine.Witness.send_eq (by exact hd), SeedEngine.Witness.sending, if_pos (by exact lt)]
    simp only [ph] at h
    exact h
  · rw [if_neg (by exact lt)]
    exact sure_map.2 h

/-! ## Entries sum to zero -/
variable {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View} {a : G.Replies}
theorem words_zero (P : G.Program) (c) (r : G.Sets → Coeffs G.H (G.ring c).Λ) : ∑ j ∈ P.preparers, (G.ring c).pts.weight ((G.ring c).slot G.base) P.preparers j *
    word (E.tallies.slots c) P.preparers {()} r j = 0 :=
  (RobustTools.Proof.Word.isWord_word (E.tallies.slots c) (P := P.preparers) (σ := {()}) r).1 () (mem_singleton_self _)
theorem join_zero (P : G.Program) (W : G.H → G.World) (k : E.Marks) (c) (hc : c ∈ (frame (E := E) X false P v).rings) :
    ∑ j ∈ P.preparers, entryOf X false P v (W j) k j c = 0 := by
  simp only [entryOf, if_pos hc, Bool.false_eq_true, if_false, zero_add]
  exact words_zero ..
theorem check_zero (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits X) (nl : ¬ p.prog.Linked) (h : Along p hid v a) (e : v.len = p.prog.last) (k : E.Marks) (c)
    (hc : c ∈ (frame (E := E) X true p.prog v).rings) : ∑ j ∈ p.prog.preparers, entryOf X true p.prog v (world p hid ν v j) k j c = 0 := by
  have sh := hP.shape
  have hr := replies_last sh h e
  have zero (i : G.Tested) : ∑ s, p.prog.tested c none (vals p hid v.rid) v.seen i s = 0 :=
    true_tested ok hP e (vals_values fits _) (hid.mix p.known) rfl rfl fits.allowed (fun y hy hw => h.real y hy hw (e ▸ when_le sh y))
      (fun x hx => by rw [hr]; exact plain_true sh (follows_span sh h e) (.inr hx)) (fun l => absurd l nl) c i
  simp only [entryOf, if_pos hc, if_true, sum_add_distrib, words_zero, add_zero]
  rw [SeedEngine.Proof.Game.sum_blinded ok sh (spread ok fits ν v) (lasts fits ν v) (Set.subset_univ _) c v.seen _ (k.2 v.rid · c) fun _ _ _ _ => rfl]
  simp only [zero, mul_zero, sum_const_zero]

/-! ## Functions whose coins meet no node -/
/-- No coin that the program reads from the chain meets a node. -/
def Misses (P : G.Program) (g : Fn E) : Prop := ∀ r d e c, ¬ SeedEngine.Meets (G.ring c).node (P.coins r (g (.inl (.chain r d e))).2 c).2
theorem exists_misses {P : G.Program} (fair : P.Fair) (h : ∀ c, 16 ≤ residues (G.ring c).Λ) : ∃ g : Fn E, Misses P g := by
  have one (c) : ∃ z, ¬ SeedEngine.Meets (G.ring c).node z := by
    by_contra! all
    have : Finite (IsLocalRing.ResidueField (G.ring c).Λ) := .of_surjective _ IsLocalRing.residue_surjective
    have onto : Surjective fun k : Fin 15 => IsLocalRing.residue _ ((G.ring c).node k) := fun y => by
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨k, hk, no⟩ := all z
      exact ⟨⟨k, hk⟩, (not_not.1 (mt (SeedEngine.Proof.Check.isUnit_sub_iff _ _).2 no)).symm⟩
    have := (h c).trans (Nat.card_le_card_of_surjective _ onto)
    simp at this
  choose z hz using one
  have hit (r) : ∃ a, P.coins r a = fun c => (0, z c) := by
    have : (show G.Coins from fun c => (0, z c)) ∈ ((unif (G.Coins × G.Tail)).map (P.coins r)).support := by rw [fair.1 r]; exact PMF.mem_support_uniformOfFintype _
    exact ((PMF.mem_support_map_iff ..).1 this).imp fun _ => And.right
  choose a ha using hit
  exact ⟨fun
    | .inl (.chain r ..) => (Classical.arbitrary _, a r)
    | .inl (.name _) | .inr _ => Classical.arbitrary G.Dg
    | .inl (.coin ..) => (0, Classical.arbitrary _)
    | .inl (.link ..) => (Classical.arbitrary _, 0), fun r _ _ c => by rw [ha r]; exact hz c⟩

end RobustTables.Batch.Witness.Run
