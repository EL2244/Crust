import Refine.SeedEngine.Statement.HonestRun
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Honest.Sending
/-! # A target keeps to the table -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Keeps
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {j : ℕ} {m : Mem}

/-- All that y holds stands in t. -/
def In (y t : ℕ → Vec) : Prop := ∀ w, (y w).There → y w = t w
theorem In.update {y t : ℕ → Vec} (h : In y t) (w : ℕ) {v : Vec} (e : v.There → v = t w) : In (update y w v) t := fun u => by
  by_cases c : u = w
  · subst c; rw [update_self]; exact e
  · rw [update_of_ne c]; exact h u
theorem In.erase {y t : ℕ → Vec} (h : In y t) (w : ℕ) : In (Function.update y w .none) t := h.update w fun c => absurd rfl c
theorem In.put {y t : ℕ → Vec} (h : In y t) (o : Option Public) {v : Vec} (e : ∀ u ∈ o, t u.val = v) : In (put o v y) t := by
  cases o with
  | none => exact h
  | some u => exact h.update _ fun _ => (e u rfl).symm
theorem nothing (t : ℕ → Vec) : In (fun _ => .none) t := fun _ c => absurd rfl c

theorem ends_covers {α : Type} {a : Move α} (h : T.Covers j a.2.mem) : T.Covers j (Party.ends a).2.mem := by
  unfold Party.ends
  split
  · exact h
  · exact ⟨nothing _, nothing _, h.publics⟩

theorem linear_congr (n : Node) {x x' u u' : ℕ → Vec} (hx : ∀ a ∈ operands n.op, x a = x' a) (hu : ∀ p ∈ coefficients n.op, u p = u' p) :
    linear n x u = linear n x' u' := by
  unfold linear
  split <;> rename_i e
  · rename_i a b
    rw [e] at hx; rw [hx a.val (by simp [operands]), hx b.val (by simp [operands])]
  · rw [e] at hx; rw [hx _ (by simp [operands])]
  · rw [e] at hx hu; rw [hx _ (by simp [operands]), hu _ (by simp [coefficients])]
  · rw [e] at hx hu; rw [hx _ (by simp [operands]), hu _ (by simp [coefficients])]
  · rw [e] at hx
    exact List.foldl_ext _ _ _ fun sum a ha => by rw [hx _ (List.mem_map_of_mem ha)]
  · rw [e] at hx
    exact congrArg _ (List.flatMap_congr fun a ha => by rw [hx _ (List.mem_map_of_mem (f := fun a : Wire × Usize × Usize => a.1.val) ha)])
  · rw [e] at hx; rw [hx _ (by simp [operands])]
  · rw [e] at hx hu
    rw [hu _ (by simp [coefficients]), List.flatMap_congr fun a ha => by rw [hx _ (List.mem_map_of_mem ha)]]
  · rfl

theorem formed_covers (hp : OnFields P) (hj : j < P.terms.n.val) {w : ℕ} (hw : w < P.nodes.val.length) (h : T.Covers j m)
    (f : Formable P m w j) (t : T.Forms P j w) : T.Covers j (formed P m w j) := by
  by_cases c : ∃ U, (node P w).op = .OfSet U
  · obtain ⟨U, e⟩ := c
    have ok := (hp.nodesF w hw).2.2.2.2
    have t1 := t.1
    unfold Formable at f
    unfold formed at t1 ⊢
    simp only [e, update_self] at ok f t1 ⊢
    refine ⟨In.update h.points w fun _ => ?_, h.values, h.publics⟩
    rw [t1]
    by_cases d : (m.values w).There
    · rw [h.values w d]
    · have n := hp.n_le
      have : j ∈ members U.val := by
        by_contra s
        refine d (f ?_)
        have s : U.val.testBit j = false := by simpa [members, show j < 32 by omega] using s
        rw [Knows, ok.2.2, show 2 ^ P.terms.n.val - 1 - U.val = 2 ^ P.terms.n.val - (U.val + 1) by omega,
          Nat.testBit_two_pow_sub_succ ok.2.1]
        simp [hj, s]
      simp only [HonestDraw.phi_mem _ _ this, mul_zero]
  · have n : ∀ U, (node P w).op ≠ .OfSet U := fun U e => c ⟨U, e⟩
    have f' : (∀ a ∈ operands (node P w).op, (m.points a).There ∧ (Knows P w j → (m.values a).There)) ∧
        ∀ p ∈ coefficients (node P w).op, (m.publics p).There := by
      unfold Formable at f
      split at f
      · exact absurd ‹_› (n _)
      · exact f
    have e : ∀ x : Mem, formed P x w j = { x with
        points := update x.points w (linear (node P w) x.points x.publics)
        values := if Knows P w j then update x.values w (linear (node P w) x.values x.publics) else x.values } := fun x => by
      unfold formed
      dsimp only
      split
      · exact absurd ‹_› (n _)
      · rfl
    have t1 := t.1
    rw [e] at t1 ⊢
    simp only [update_self] at t1
    have pub := fun p hp => h.publics p (f'.2 p hp)
    refine ⟨In.update h.points w fun _ => ?_, ?_, h.publics⟩
    · rw [t1]; exact linear_congr _ (fun a ha => h.points a (f'.1 a ha).1) pub
    · dsimp only
      split
      · rename_i kn
        refine In.update h.values w fun _ => ?_
        rw [t.2 n]; exact linear_congr _ (fun a ha => h.values a ((f'.1 a ha).2 kn)) pub
      · exact h.values

theorem shows_covers {p : ℕ} {e : Vec × Vec} (F : OnFields P) (h : T.Covers j m) (t : T.Takes P j p e) : T.Covers j (Party.shows P p e m) := by
  obtain ⟨t1, t2, t3⟩ := t
  have first : ∀ m' : Mem, T.Covers j m' → T.Covers j (let s := step P p
      let m : Mem := { m' with publics := put s.voids e.2 m'.publics }
      if s.public = none then { m with handed := update m.handed p e.1 }
      else if s.ring = .Bit ∧ s.mask.isSome ∧ s.read = false then m else { m with publics := put s.public e.1 m.publics }) := fun m' h' => by
    have v := In.put h'.publics _ t3
    dsimp only
    split
    · exact ⟨h'.points, h'.values, v⟩
    · split
      · exact ⟨h'.points, h'.values, v⟩
      · exact ⟨h'.points, h'.values, v.put _ t2⟩
  unfold Party.shows
  simp only [F.also, List.foldl_nil]
  refine first _ ?_
  split
  · rename_i a o ea eo
    refine ⟨(In.erase h.points _).update _ fun c => ?_, In.erase h.values _, h.publics⟩
    rw [t1 a ea o eo, ← h.points a.val fun d => c (by rw [d]; rfl)]
  · exact h

theorem after_covers {x : Party} {reply : Bytes} (F : OnFields x.plan) (h : T.Covers j x.mem)
    (t : ∀ i < (places x.plan (x.done + 1)).length, ∀ e, x.openedAt reply i = some e → T.Takes x.plan j (places x.plan (x.done + 1))[i]! e) :
    T.Covers j (x.afterReply reply) := by
  unfold Party.afterReply
  refine List.foldlRecOn (motive := fun m => T.Covers j m) _ _ h fun m hm i hi => ?_
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (List.mem_takeWhile_imp (p := fun i => (x.openedAt reply i).isSome) hi)
  rw [he, Option.getD_some]
  exact shows_covers F hm (t i (List.mem_range.1 ((List.takeWhile_sublist _).subset hi)) e he)

theorem _root_.Refine.SeedEngine.Batch.Proof.keepsTable_holds : KeepsTable := by
  intro aes k x T hp hj h
  refine ⟨fun u me d => ⟨fun w c => ?_, fun w c => ?_, h.publics⟩, fun f => ?_, fun a hs hd e => ?_, fun reply a hs e t => ?_⟩
  · rcases (d x.mem w).1 with e | e
    · rw [e] at c ⊢; exact h.points w c
    · rw [e, me]
  · rcases (d x.mem w).2 with e | e
    · rw [e] at c ⊢; exact h.values w c
    · exact e
  · unfold Party.form
    refine List.foldlRecOn (motive := fun a : Mem × List ℕ => T.Covers x.me a.1) _ _ h fun a ha w hw => ?_
    split
    · exact formed_covers hp (hp.target_lt hj) (f w hw).1 ha ‹_› (f w hw).2
    · exact ha
  · obtain ⟨b, e1, rfl⟩ := halts_map.1 e
    refine ends_covers ?_
    unfold Party.message at e1
    split at e1
    · cases halts_pure.1 e1; exact h
    · simp only [pure_bind] at e1
      obtain ⟨c, e2, e3⟩ := halts_bind.1 e1
      obtain rfl := halts_pure.1 e3
      have : c.2.mem.points = x.mem.points ∧ c.2.mem.values = x.mem.values ∧ c.2.mem.publics = x.mem.publics := by
        rw [Party.sealedRound_plain hp.unguarded] at e2
        obtain ⟨_, _, _, e⟩ := Party.round_keeps e2
        rw [e]
        exact ⟨rfl, rfl, rfl⟩
      refine ⟨fun w => ?_, by rw [this.2.1]; exact h.values, by rw [this.2.2]; exact h.publics⟩
      dsimp only
      split
      · exact fun c => absurd rfl c
      · rw [this.1]; exact h.points w
  · obtain ⟨b, e1, rfl⟩ := halts_map.1 e
    refine ends_covers (show T.Covers x.me b.2.mem from ?_)
    rw [if_neg (by rw [hs]; simp)] at e1
    split at e1
    · rw [Party.takenTagged_plain hp.unguarded] at e1
      unfold Party.taken at e1
      dsimp only at e1
      split at e1
      · cases halts_pure.1 e1; exact h
      · split at e1
        · cases halts_pure.1 e1; exact after_covers hp h t
        · obtain ⟨link, -, e2⟩ := halts_bind.1 e1
          obtain ⟨c, -, e3⟩ := halts_bind.1 e2
          cases halts_pure.1 e3; exact after_covers hp h t
    · cases halts_pure.1 e1; exact h

end Refine.SeedEngine.Batch.Proof.Keeps
