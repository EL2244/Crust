import RobustTables.Proof.Chain.Over.ListPass
import RobustTables.Proof.Chain.Over.Spare
import RobustTables.Proof.Batches.Over.Join

/-! # The last step of a tally: the two sides agree, or both have won -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
namespace Listing
open Batch.Over.Cover
open MoulinCores (coupled_seq)
variable {ε : ℝ} {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {c : Guess F}
  {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}
  {T T' : R.Track} {said : p.Party → Set Y.firm.Fore} {sp br : Prop} {K : p.Party → Name → Finset Name} {u u' : σ} {j : p.Party} {b : Name} {D : Cut}

theorem put_at (T : R.Track) (j b v ph j' b') : (T.put j b v ph).runs j' b' = if j' = j ∧ b' = b then some (v, ph) else T.runs j' b' := by
  show update T.runs j _ j' b' = _
  by_cases h : j' = j
  · subst h; simp [update_apply]
  · simp [h]
/-- What the step gives on the two sides. -/
def Gives (T T' : R.Track) (j : p.Party) (b : Name) (x y : Option Prop × R.Track × Option (p.Party × Name × R.Sight)) : Prop :=
  (x = (none, T, none) ∧ y = (none, T', none)) ∨ ∃ v, T.runs j b = some (v, .committed) ∧ T.offers b ≠ none ∧
    ((x = (some True, T.put j b v .over, some (j, b, v)) ∧ y = (some True, T'.put j b v .over, some (j, b, v))) ∨
      x = (some False, T.put j b v .over, none) ∧ y = (some False, T'.put j b v .over, none))
variable (t : Ties X code g key c υ ω (⟨s, T, said, sp⟩, e, u) ((k, G, W, V), ⟨K, T', br, u', D⟩))
include t
theorem runs_copy : Runs k.home j b ↔ Runs s j b := by
  simp only [Runs, show k.home.front.stage = s.front.stage from t.base.copied.stage, show k.home.takers = s.takers from t.base.copied.takers]
theorem made_copy {M} : Made k.home j M ↔ Made s j M := by simp only [Made, show k.home.has = s.has from t.base.copied.has]
theorem steps (go : Runs s j b) (md : Made s j (K j b)) (l) : Coupled (fun x y => Gives T T' j b x.1 y.1 ∧ x.2 = (e, y.2)) 1 0
    (lawWith (beside (hostL X g) sd) (Chain.running ports code key s T (.list j b l)) (e, u))
    (lawWith (sided g.right sd) (Course.running C' (unnamed G D) ((trueUnder key V).less Y.firm D) T' (.list j b l)) u) := by
  have kn : T'.known = T.known := t.known
  have ru : T'.runs = T.runs := t.runs
  have off : T'.offers b = _ := t.offers b
  have st : (unnamed G D).stage j b = .ready := (t.base.fronts.stage j b).2.1.2 go.1
  rw [Chain.running, beside_onOwn, Course.running, onBatch, kn, off, ru]
  dsimp only
  rcases T.known with _ | n
  · exact Coupled.pure ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  rcases ho : T.offers b with _ | o
  · exact Coupled.pure ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  simp only [Option.map_some, if_pos go, if_pos st]
  refine Alike.run _ _ _ ?_ e u
  rcases h : T.runs j b with _ | ⟨v, _ | _ | _⟩
  case some.committed =>
    have eK : K j b = v.first.2 := ((t.sets j b v _ h nofun).resolve_left fun q => nomatch q.2).2.1
    simp only [if_pos (eK ▸ md)]
    refine (Alike.onTool _).map ?_
    rintro (_ | r) _ rfl
    · exact .inl ⟨by simp, by simp⟩
    · refine .inr ⟨v, h, ho.trans_ne nofun, ?_⟩
      by_cases q : r
      · obtain rfl := eq_true q; exact .inl ⟨by simp, by simp⟩
      · obtain rfl := eq_false q; exact .inr ⟨by simp, by simp⟩
  all_goals exact .pure (.inl ⟨rfl, rfl⟩)
theorem idle (no : ¬ (Runs s j b ∧ Made s j (K j b))) (l) :
    lawWith (beside (hostL X g) sd) (Chain.running ports code key s T (.list j b l)) (e, u) = .pure ((none, T, none), e, u) := by
  rw [Chain.running, beside_onOwn]
  split
  swap
  · rfl
  split_ifs with go
  swap
  · rfl
  rcases h : T.runs j b with _ | ⟨v, _ | _ | _⟩
  case some.committed =>
    have eK : K j b = v.first.2 := ((t.sets j b v _ h nofun).resolve_left fun q => nomatch q.2).2.1
    simp only [if_neg fun q => no ⟨go, eK ▸ q⟩]; rfl
  all_goals rfl
/-- The relation reads no other part of the flags and of the tools. -/
theorem ties_same {sp' br' : Prop} (a : ¬ sp') (a' : ¬ br') (v : σ) :
    Ties X code g key c υ ω (⟨s, T, said, sp'⟩, e, v) ((k, G, W, V), ⟨K, T', br', v, D⟩) :=
  ⟨t.base, rfl, t.known, t.runs, t.offers, t.offered, t.string, t.under, t.staged, t.named, t.ends, t.sets, t.said, a, a', t.cuts⟩
theorem ties_over (w : R.Sight) : Ties X code g key c υ ω (⟨s, T.put j b w .over, said, sp⟩, e, u) ((k, G, W, V), ⟨K, T'.put j b w .over, br, u', D⟩) := by
  refine ⟨t.base, t.side, t.known, ?_, t.offers, t.offered, t.string, t.under, t.staged, t.named, t.ends, fun j' b' v ph h n => ?_, t.said, t.whole, t.unbroken, t.cuts⟩
  · show update T'.runs j (update (T'.runs j) b _) = update T.runs j (update (T.runs j) b _)
    rw [show T'.runs = T.runs from t.runs]
  · dsimp only at h
    rw [put_at] at h
    split_ifs at h
    · cases h; exact (n rfl).elim
    · exact t.sets j' b' v ph h n
/-- A pass that breaks nothing. -/
theorem ties_pass (J : Joined Y E X ε) (go : Runs s j b) {v : R.Sight} (sub : v.first.2 ⊆ (Y.firm.attempts b).toFinset) (md : Made s j v.first.2)
    (cut : D b ≠ none) (ok : ¬ BreaksRead (G, W, V) D b v) {m : Mine F}
    (off : ∀ y, (∀ a ∈ Y.firm.attempts b, y ≠ some (.attempt a)) → m y = s.mine j y)
    (inn : ∀ a ∈ Y.firm.attempts b, m (some (.attempt a)) = { s.mine j (some (.attempt a)) with
      second := fun i _ => lifted (piecesOf C' g.hidden s b a) (v.first.1 a) i j }) :
    Ties X code g key c υ ω (⟨{ s with front := s.front.note ∅ (.pass j b v.first.2), mine := update s.mine j m }, T, said, sp⟩, e, u)
      ((k.note (.pass j b v.first.2), G.note ∅ (.pass j b v.first.2), W, V), ⟨K, T', br, u', D⟩) := by
  have ch : G.chosen = s.front.chosen := t.base.fronts.chosen
  have goes : Goes s.front j b v.first.2 := ⟨go.1, sub, fun K' h => by_contra fun n => ok (.inr ⟨K', ch ▸ h, n⟩)⟩
  have goes' : Goes G j b v.first.2 := (goes_game t.base).2 goes
  have base := rel_true J t.base goes md off fun a ha hy => by
    rw [inn a ha, piecesOf, if_pos ha, show v.first.1 a = (V.nonces a).reply from by_contra fun n =>
      ok (.inl ⟨a, ha, fun q => (Spare.left_iff J t.base go.2 t.cuts cut ha).1.1 q hy, n⟩)]
  refine ⟨base, t.side, t.known, t.runs, t.offers, t.offered, t.string, fun j' b' h => ?_, fun j' b' => ?_, fun b' h => ?_, t.ends, t.sets, ?_, t.whole, t.unbroken, t.cuts⟩
  · dsimp only at h
    rw [note_yes goes, passed_stage] at h
    split_ifs at h
    · rcases h with h | h <;> cases h
    · exact t.under j' b' h
  · dsimp only
    rw [note_yes goes', passed_stage]
    split_ifs with q
    · refine .inr (.inr ?_)
      rw [q.2]
      exact ((t.staged j b).resolve_left (by rw [show G.stage j b = _ from goes'.1]; nofun)).resolve_left (by rw [show G.stage j b = _ from goes'.1]; nofun)
    · exact t.staged j' b'
  · dsimp only
    rw [note_yes goes']; exact t.named b' h
  · dsimp only
    rw [note_yes goes']; exact t.said
end Listing
open Listing
open MoulinCores (coupled_seq)

theorem onList_of (h : Replies) : OnList := by
  intro p F Y C C' E R _ _ X code N ε J g σ sd key c υ ω x _ hx
  rcases x with x | (_ | _ | _ | _ | _ | _ | ⟨j, b, l⟩) | _ <;> try exact hx.elim
  rintro ⟨⟨s, T, said, sp⟩, e, u⟩ ⟨⟨k, G, W, V⟩, K, T', br, u', D⟩ t
  obtain rfl : u' = u := t.side
  have sp₀ : ¬ sp := t.whole
  have br₀ : ¬ br := t.unbroken
  rw [marked, actL, act, lawWith_seq, PMF.map_bind, PMF.map_bind, formBy, runBy]
  by_cases go : Runs s j b ∧ Made s j (K j b)
  swap
  · rw [if_neg fun q => go ⟨(runs_copy t).1 q.1, (made_copy t).1 q.2⟩, idle t go, PMF.pure_bind]
    simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
    exact Coupled.pure (.inr (.inr ⟨rfl, ties_same t (fun q => q.elim sp₀ fun q => nomatch q.1) br₀ _⟩))
  rw [if_pos ⟨(runs_copy t).2 go.1, (made_copy t).2 go.2⟩, inGame, PMF.map_comp, PMF.map]
  obtain ⟨go, md⟩ := go
  refine coupled_seq (steps t go md l) ?_
  rintro ⟨x, _⟩ ⟨y, w⟩ ⟨⟨rfl, rfl⟩ | ⟨v, hv, off, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl⟩
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map, comp, reduceCtorEq, if_false]
    exact Coupled.pure (.inr (.inr ⟨rfl, ties_same t (fun q => q.elim sp₀ fun q => nomatch q.1) br₀ _⟩))
  · obtain ⟨-, eK, sub⟩ := (t.sets j b v _ hv nofun).resolve_left fun q => nomatch q.2
    have eK : K j b = v.first.2 := eK
    simp only [Option.elim_some, lawWith_map, beside_below, passing, runL_map, runL_pieces, PMF.pure_map, comp, if_true, eK]
    refine Coupled.pure (.inr ?_)
    have rep := h p F Y C C' E R X code N ε J g key c υ ω (s, e) (k, G, W, V) j b v.first.1 t.base
    have cut : D b ≠ none := (t.offered b off).2
    have iff {a} (ha : a ∈ Y.firm.attempts b) := (Spare.left_iff J.joined t.base go.2 t.cuts cut ha).1
    have ch : G.chosen = s.front.chosen := t.base.fronts.chosen
    by_cases q : BreaksRead (G, W, V) D b v
    · refine .inl ⟨?_, .inr q, guess_eq t.base.twin⟩
      rcases q with q | q
      · exact .inr ⟨rfl, v, _, hv, rep.2 (q.imp fun a z => ⟨z.1, by_contra fun n => z.2.1 ((iff z.1).2 n), z.2.2⟩)⟩
      · exact .inl (.inr (ch ▸ q))
    · refine .inr ⟨rfl, ties_same (ties_over (ties_pass t J.joined go sub (eK ▸ md) cut q (fun y hy => ?_) fun a ha => if_pos ha) v) ?_ (fun z => z.elim br₀ q) _⟩
      · rcases y with _ | a | _ | _
        case some.attempt => exact if_neg fun ha => hy a ha rfl
        all_goals rfl
      · rintro ((z | z) | ⟨-, v', ph, z, wrong⟩)
        · exact sp₀ z
        · exact q (.inr (ch ▸ z))
        · cases hv.symm.trans z
          exact q (.inl ((rep.1 wrong).imp fun a z => ⟨z.1, fun n => (iff z.1).1 n z.2.1, z.2.2⟩))
  · have no : ¬ (some False = some True) := by simp
    simp only [Option.elim_none, lawWith_pure, PMF.pure_map, comp, if_neg no]
    exact Coupled.pure (.inr (.inr ⟨rfl, ties_same (ties_over t v) (fun q => q.elim sp₀ fun q => no q.1) br₀ _⟩))

end RobustTables.Chain.Onto
