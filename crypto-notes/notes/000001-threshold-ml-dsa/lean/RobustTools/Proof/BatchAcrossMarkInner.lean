import RobustTools.Proof.BatchAcrossMarkCall
/-! Programs on the helper that touch no marked name commute with the marks. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {O : G.Dg → Prop} {V : Vault G} {Tp : Tape G}

/-- The call reads whether a marked name is spoiled. -/
def Touch (O : G.Dg → Prop) (V : Vault G) : Ext G → Prop
  | .inl (.inr c) => Judges O V.F c
  | .inr (.reveal rid ..) | .inr (.world rid _) => O rid
  | _ => False

theorem fair_mark (c : Ext G) (hc : ¬ Touch O V c) : Fair M (mark O V) c ↔ Fair M V c := by
  rcases c with (c | c) | c
  · exact Iff.rfl
  · cases c with
    | «show» rid S =>
      show (∀ B, (markF O V.F).records rid = some B → _) ↔ ∀ B, V.F.records rid = some B → _
      rw [markF_records]
      cases V.F.records rid <;> simp [markB]
    | judge i n o =>
      rcases o with _ | ⟨g, e, got, y⟩
      · exact Iff.rfl
      · refine forall_congr' fun rid => forall_congr' fun r => forall_congr' fun B => forall_congr' fun x => ?_
        refine imp_congr_right fun hs => ?_
        have : (mark O V).F.records rid = V.F.records rid := markF_free fun h => hc ⟨rid, r, hs, h⟩
        rw [this]; exact Iff.rfl
    | _ => exact Iff.rfl
  · cases c with
    | sides k => exact Iff.rfl
    | reveal rid S v z ask =>
      have : (mark O V).F.records rid = V.F.records rid := markF_free hc
      have o : (mark O V).opened rid = V.opened rid := if_neg hc
      simp only [Fair, this, o]; exact Iff.rfl
    | world rid test =>
      have : (mark O V).F.records rid = V.F.records rid := markF_free hc
      have o : (mark O V).opened rid = V.opened rid := if_neg hc
      simp only [Fair, this, o]; exact Iff.rfl

theorem vault₀_mark (hO : ∀ rid, O rid → (V.F.records rid).isSome) (c : Ext G) (hc : ¬ Touch O V c) :
    vault₀ X M true c (mark O V) = (fun r => (r.1, mark O r.2)) <$> vault₀ X M true c V := by
  have usr (c : G.User) : ((fun r : User.Ans G c × G.Func => (r.1, ({ mark O V with
      F := r.2
      pin := fun rid => ((mark O V).pin rid).or ((r.2.records rid).map fun B => (M B.req.prog).rest (r.2.streams B.req.prog rid)) } : Vault G))) <$>
        lift (user X c (mark O V).F)) = (fun r => (r.1, mark O r.2)) <$> ((fun r : User.Ans G c × G.Func => (r.1, ({ V with
      F := r.2
      pin := fun rid => (V.pin rid).or ((r.2.records rid).map fun B => (M B.req.prog).rest (r.2.streams B.req.prog rid)) } : Vault G))) <$>
        lift (user X c V.F)) := by
    rw [show (mark O V).F = markF O V.F from rfl, user_mark hO, lift_map, Functor.map_map, Functor.map_map]
    refine map_leaves (Ends.via (user_keeps c V.F) _) fun r k => Prod.ext rfl ?_
    simp only [mark_eq, markF_records, Option.map_map, k.hid]; rfl
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      simp only [vault₀]
      show (if i ∉ G.corrupt ∧ V.F.known.isSome then _ else _) = _
      split
      · rw [Functor.map_map]; rfl
      · rfl
    | _ => exact usr _
  · simp only [vault₀]
    rw [show (mark O V).F = markF O V.F from rfl, adversary_mark c hc, lift_map, Functor.map_map, Functor.map_map]
    refine map_leaves (Ends.via (adversary_keeps c V.F) _) fun r k => Prod.ext rfl ?_
    simp only [mark_eq, k.hid]
  · cases c with
    | sides k => simp only [vault₀, Functor.map_map]; rfl
    | reveal rid S v z ask =>
      have : (mark O V).F.records rid = V.F.records rid := markF_free hc
      simp only [vault₀, reveals, if_true, this, map_bind, map_pure]; rfl
    | world rid test =>
      have : (mark O V).F.records rid = V.F.records rid := markF_free hc
      simp only [vault₀, worlds, if_true, this, Functor.map_map]
      refine congrArg (· <$> _) (funext fun b => Prod.ext rfl ?_)
      simp only [mark_eq]
      congr 1
      funext n
      by_cases e : n = rid
      · subst e; simp only [update_self, markO, if_neg (show ¬ O n from hc)]
      · simp only [update_of_ne e, markO]

theorem inner_mark (hO : ∀ rid, O rid → (V.F.records rid).isSome) (c : Ext G) (hc : ¬ Touch O V c) :
    inner X M true c (mark O V, Tp) = (inner X M true c (V, Tp)).map fun r => (r.1, mark O r.2.1, r.2.2) := by
  rw [inner_eq, inner_eq, vault₀_mark hO c hc, lawWith_map, PMF.map_comp, PMF.map_comp, propext (fair_mark c hc)]; rfl

/-- The calls that may touch a marked name. -/
def touch (O : G.Dg → Prop) : Ext G → Bool
  | .inl (.inr (.judge _ _ (some _))) => true
  | .inr (.reveal rid ..) | .inr (.world rid _) => O rid
  | _ => false

theorem not_touch {c : Ext G} (h : touch O c = false) : ¬ Touch O V c := by
  rcases c with (c | c) | c
  · exact id
  · cases c with
    | judge i n o => cases o; exacts [id, nomatch h]
    | _ => exact id
  · cases c with
    | sides k => exact id
    | reveal => simpa [touch, Touch] using h
    | world => simpa [touch, Touch] using h

theorem filed_stays {s s' : Vault G × Tape G} (k : Stays X s s') (hO : ∀ rid, O rid → (s.1.F.records rid).isSome) :
    ∀ rid, O rid → (s'.1.F.records rid).isSome := fun rid h => by
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (hO rid h)
  obtain ⟨B', hB', -⟩ := k.F.records rid B hB
  rw [hB']; rfl

/-- The program gives on the marked state what it gives on the state, marked. -/
def Slides (X : G.Profile) (M : G.Program → G.Matching) (O : G.Dg → Prop) {α : Type} (p : Plays G α) (V : Vault G) (Tp : Tape G) : Prop :=
  lawWith (inner X M true) p (mark O V, Tp) = (lawWith (inner X M true) p (V, Tp)).map fun r => (r.1, mark O r.2.1, r.2.2)

theorem slides_of_calls {α : Type} {p : Plays G α} (hp : p.Calls (touch O) 0) (hO : ∀ rid, O rid → (V.F.records rid).isSome) :
    Slides X M O p V Tp := by
  unfold Slides
  induction p generalizing V Tp with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hp b) hO)
  | ask c k ih =>
    have h : touch O c = false := by simpa using hp.1
    simp only [lawWith, inner_mark hO c (not_touch h), PMF.bind_map, PMF.map_bind]
    refine bind_congr_support _ fun r hr => ?_
    exact ih r.1 (by simpa [h] using hp.2 r.1) (filed_stays (inner_stays c _ r hr) hO)

theorem bad_mark : Bad X (mark O V, Tp) ↔ Bad X (V, Tp) := by
  have luck (b) : CoinLucky (mark O V, Tp) b ↔ CoinLucky (V, Tp) b := by
    constructor
    · rintro ⟨rid, B, l, o, hB, k⟩
      obtain ⟨B', hB', rfl⟩ := Option.map_eq_some_iff.1 (show (V.F.records rid).map (markB (O rid)) = some B from hB)
      exact ⟨rid, B', l, o, hB', k⟩
    · rintro ⟨rid, B, l, o, hB, k⟩
      exact ⟨rid, markB (O rid) B, l, o, show (V.F.records rid).map _ = _ by rw [show V.F.records rid = some B from hB]; rfl, k⟩
  simp only [Bad, luck]; exact Iff.rfl

end RobustTools.Proof.Batch
