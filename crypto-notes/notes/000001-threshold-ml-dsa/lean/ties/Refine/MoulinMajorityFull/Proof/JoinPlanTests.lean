import Refine.MoulinMajorityFull.Proof.JoinPlanCalm
import Refine.MoulinMajorityFull.Proof.JoinPlanSpec
import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} (X : Tables)

def Cuts (H : Here G) (c p : Bytes) (x : Cut G) : Prop := H.l.cut c p = some x ∧
  ∀ y, x.listed H.l.party = some y → ∀ L, EndsP X (H.entry H.l.last y.1) L (.ok y.2) L
variable {X} {H : Here G} {c p : Bytes} {x : Cut G}
theorem no_hash {q : Prog Query Query.Ans α} (hq : AllQ (fun | .fn (.g ..) => True | _ => False) q) (L : Line) (y : Bytes) :
    (.inr (.hash y) : Point) ∉ pointsAsked X q L := by
  induction hq with
  | ret a => exact List.not_mem_nil
  | draw p k _ ih => exact ih _
  | ask q k hq _ ih =>
    rcases q with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact hq.elim
    exact fun m => (List.mem_cons.1 m).elim nofun (ih _)
theorem entry_g (b : Message G) (f : MoulinMajority.Field G) : AllQ (fun | .fn (.g ..) => True | _ => False) (H.entry b f).run := by
  unfold Here.entry
  split
  all_goals first
    | exact allQ_prg_pure _
    | split
      · exact allQ_prg_map _ (allQ_prg_mapM _ _ fun ⟨_, _⟩ _ => allQ_prg_map _ (allQ_query _ trivial))
      · exact allQ_prg_map _ (allQ_prg_mapM _ _ fun j _ => allQ_prg_map _ (allQ_query _ trivial))
      · exact allQ_prg_pure _
theorem tests_cases (K : Kem) (bare : H.bare = false) (go : Broadcast G × (Party G → Vals) → Run G β) (L : Line) :
    (next X (Run.prog (Here.take K c p >>= go) H) L = .done (.error .fail) L ∧ ¬ Viewed X (Run.prog (Here.take K c p >>= go) H) L ∧
      ∀ x, ¬ Cuts X H c p x) ∨
    ∃ x, Cuts X H c p x ∧ next X (Run.prog (Here.take K c p >>= go) H) L =
      next X (Run.prog (headRest c H x (badOf X H.l H x) >>= fun y => Here.takeTail K y >>= go) H) L := by
  rw [take_eq, LawfulMonad.bind_assoc, lTests_bind]
  generalize hκ : (fun H x bad => headRest c H x bad >>= fun y => Here.takeTail K y >>= go : _ → _ → _ → Run G β) = κ
  have back (x bad) : κ H x bad = headRest c H x bad >>= fun y => Here.takeTail K y >>= go := by rw [← hκ]
  simp only [← back]
  have same : Same H.l H.l := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold lTests Viewed
  rw [next_run_bind_ok X (endsR_get (X := X) H L), pointsAsked_run_bind, (endsR_get (X := X) H L).1]
  dsimp only
  rw [bare, cutAt_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hx : H.l.cut c p with _ | x
  · exact .inl ⟨(endsR_lift_err (endsP_halt .fail L)).2, fun ⟨_, m⟩ => List.not_mem_nil m, fun _ u => by simp [Cuts, hx] at u⟩
  · rcases hy : x.listed H.l.party with _ | y <;> simp only [hy]
    · exact .inr ⟨x, ⟨hx, by simp [hy]⟩, next_run_bind_ok X (endsR_lift (spoiled_ends X H.l H x same L))⟩
    · obtain ⟨e, -, he⟩ := entry_gives (X := X) H H.l.last y.1
      by_cases hye : y.2 = e
      · refine .inr ⟨x, ⟨hx, fun z hz => ?_⟩, ?_⟩
        · obtain rfl := Option.some.inj (hz.symm.trans hy); exact hye ▸ he
        · rw [next_run_bind_ok X (endsR_lift (he L)), next_run_bind_ok X (endsR_lift (by
            have := endsP_need (X := X) (y.2 = e) .fail L; rwa [if_pos hye] at this))]
          exact next_run_bind_ok X (endsR_lift (spoiled_ends X H.l H x same L))
      · have no : EndsP X (need (y.2 = e)) L (.error .fail) L := by
          have := endsP_need (X := X) (y.2 = e) .fail L; rwa [if_neg hye] at this
        refine .inl ⟨?_, fun ⟨z, m⟩ => ?_, fun z u => ?_⟩
        · rw [next_run_bind_ok X (endsR_lift (he L))]; exact next_run_bind_err X (endsR_lift_err no)
        · rw [pointsAsked_run_bind, (endsR_lift (H := H) (he L)).1] at m
          dsimp only at m
          rw [pointsAsked_run_bind, (endsR_lift_err (H := H) no).1] at m
          have a : pointsAsked X (Run.prog (lift (need (y.2 = e)) : Run G Unit) H) L = [] := by
            unfold need; rw [if_neg hye]; rfl
          rw [a, run_lift] at m
          exact no_hash (allQ_map _ (entry_g _ _)) L _
            (by simpa [show pointsAsked X (Run.prog (get : Run G (Here G)) H) L = [] from rfl] using m)
        · obtain rfl := Option.some.inj (u.1.symm.trans hx)
          exact hye (Except.ok.inj (Next.done.inj ((u.2 y hy L).2.symm.trans (he L).2)).1)
theorem retag (hc : Cuts X H c p x) {w A B} (hf : H.l.fields = [.echo w A B]) :
    ∃ p' x', Cuts X H c p' x' ∧ x'.cs = x.cs ∧ badOf X H.l H x' = ∅ := by
  obtain ⟨hx, same⟩ := hc
  let S := Field.sources H.l.task H.l.party (.echo w A B)
  let τ (j : Party G) := (X.fn (.prf (H.keys j) (label "echo") (encode (H.l.tagged w j H.l.party (x.bytes j))))).read 0 32
  have cut : cutBy (S.map fun _ => (([] : Form), 32)) (S.map τ).flatten = some (S.map τ) := by
    have e : pieces ((S.map fun _ => (([] : Form), 32)).map fun x : Form × ℕ => x.1.size + x.2) (S.map τ).flatten = S.map τ := by
      refine Byte.pieces_flatten _ _ ?_
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun j _ => read_length ..
    unfold cutBy
    dsimp only
    rw [e]
    refine if_pos ⟨rfl, ?_⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun j _ => ⟨read_length .., rfl⟩
  refine ⟨(S.map τ).flatten, ⟨x.cs, (S.map (Field.echo w A B, ·)).zip (S.map τ)⟩, ⟨?_, same⟩, rfl, ?_⟩
  · unfold Link.cut at hx ⊢
    simp only [hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx ⊢
    obtain ⟨cb, hcb, pb, -, rfl⟩ := hx
    exact ⟨cb, hcb, _, by simpa [Field.piece, Field.pieceAt, Function.comp_def, S] using cut, by simp [S]⟩
  · rw [badOf, List.zip_map', List.filter_eq_nil_iff.2]
    · rfl
    · intro y m
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      simp only [tagFails, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      rfl
end Refine.MoulinMajorityFull.Send
