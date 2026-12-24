import Graupel.Adaptive.Whole.Proof.GatesBase
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.WaitAll
/-! # Copies after influenced keys: values wait for the opening -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable)
open Graupel.Falls.Wide.Wait (HL HR rL rR Late Rec boxL boxR gLeft gRight givesL givesR clash_stays law)
open Graupel.Resets.Wide (Setting Dealt Memory setting dealing sealing good_start)
open Graupel.Resets.Wide.Wait (Rel codeR serve_sim d_dealing fin_lost fin_le rel_start)
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (g g' : (z : Table') → z.Ans)
namespace Wait

/-- On the empty memory the relation reads neither the setting nor the keys. -/
theorem rel_move {g} {P P' : Setting E} {κ κ' a t b r} (k : Rel g P κ .start a t b r) : Rel g P' κ' .start a t b r :=
  have no {y v} (e : b.kept y = some v) : False := nomatch (k.sealing.kept e).1
  ⟨k.seals, k.gate, k.pads, good_start, ⟨k.sealing.apart, k.sealing.new, nofun, nofun, nofun, fun e => (no e).elim, k.sealing.plain⟩,
    ⟨k.tossed.bad, fun e => (no e).elim, fun p l => let ⟨_, _, e, _⟩ := k.tossed.due p l; (no e).elim, fun _ _ => .inr nofun,
      k.tossed.draws⟩, nofun, k.coin⟩
/-- The simulation between the two boxes at fixed tables. -/
abbrev j := simJudge (HL g g') (HR g g')
/-- A call before the change keeps the relation on the empty memory. -/
theorem j_early {P : Setting E} {κ a b} {w : Late × Rec} (k : Rel g P κ .start a w.1 b w.2) (x) :
    (j g g').J w (beforeChange P (sealing P κ) x (.start, a)) (beforeChange P (codeR P κ) x (.start, b)) fun u v w =>
      w.1.1.clash ∨ u.1 = v.1 ∧ ∃ a b, u.2 = (.start, a) ∧ v.2 = (.start, b) ∧ Rel g P κ .start a w.1 b w.2 := by
  cases x
  case ora z =>
    refine (j g g').mono (leaves_post (L := fun u => u.2.1 = .start) (post := fun u v w => Wide.Wait.Post g P κ (u, w.1) (v, w.2))
      (serve_sim k (.ora z)) (leaves_map _ fun _ => rfl)) ?_
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ w ⟨rfl, c | ⟨e, rfl, k⟩⟩
    exacts [.inl c, .inr ⟨e, _, _, rfl, rfl, k⟩]
  all_goals exact (j g g').ret (.inr ⟨rfl, a, b, rfl, rfl, k⟩)
/-- The states of the two layers, before and after the change. -/
def Both (a : (committed S F n N C rel).σ) (b : (tossing S F n N C rel).σ) (w : Late × Rec) : Prop :=
  (∃ c κ s s', a = .inl (c, κ, .start, s) ∧ b = .inl (c, κ, .start, s') ∧ Rel g (setting F n N C κ) κ .start s w.1 s' w.2) ∨
  ∃ c h κ m s s', a = .inr (c, h, κ, m, s) ∧ b = .inr (c, h, κ, m, s') ∧ Rel g (setting (named F h) n N C κ) κ m s w.1 s' w.2
theorem j_first : (j g g').J ((.start _, fun _ => none), .start Wide.coins) ((committed S F n N C rel).first ())
    ((tossing S F n N C rel).first ()) fun a b w => w.1.1.clash ∨ a.1 = b.1 ∧ Both S F n N C rel g a.2 b.2 w := by
  let w : Late × Rec := ((.start _, fun _ => none), .start Wide.coins)
  let Start (a : Wide.Handed × Dealt × Memory E × Gate.State) (b : Wide.Handed × Dealt × Memory E × Wide.Wait.Right E)
      (w' : Late × Rec) : Prop := ∃ κ, a = (b.1, κ, .start, .start) ∧ b.2 = (κ, .start, .start .start ()) ∧ w' = w
  have deal : (j g g').J w (dealing n fun z => rL g (.top z)) (dealing n fun z => rR g (.top z)) fun a b w' => a = b ∧ w' = w :=
    Sim.congr (.map (.same _ fun _ _ => ⟨rfl, rfl⟩)) (d_dealing n g (givesL g g') _) (d_dealing n g (givesR g g') _)
  refine (j g g').map ((j g g').map ((j g g').map deal (post := Start) ?_) (post := Start) ?_) ?_
  · rintro κ _ _ ⟨rfl, rfl⟩; exact ⟨κ, rfl, rfl, rfl⟩
  · rintro _ ⟨_, _⟩ _ ⟨κ, rfl, rfl, rfl⟩; exact ⟨κ, rfl, rfl, rfl⟩
  · rintro _ ⟨_, _⟩ _ ⟨κ, rfl, rfl, rfl⟩; exact .inr ⟨rfl, .inl ⟨false, κ, _, _, rfl, rfl, rel_start g _ κ⟩⟩
attribute [local irreducible] Tamper.Change.passes in
theorem j_host (x a b w) (r : Both S F n N C rel g a b w) :
    (j g g').J w ((committed S F n N C rel).host x a) ((tossing S F n N C rel).host x b)
      fun a b w => w.1.1.clash ∨ a.1 = b.1 ∧ Both S F n N C rel g a.2 b.2 w := by
  obtain ⟨c, κ, s, s', rfl, rfl, l⟩ | ⟨c, h, κ, m, s, s', rfl, rfl, l⟩ := id r
  · rcases x with (x | d) | y
    · refine (j g g').map ((j g g').map (j_early g g' l x) (post := fun a b w => w.1.1.clash ∨ a.1 = b.1 ∧ ∃ s s',
        a.2 = (κ, .start, s) ∧ b.2 = (κ, .start, s') ∧ Rel g (setting F n N C κ) κ .start s w.1 s' w.2) ?_) ?_
      · rintro ⟨_, _⟩ ⟨_, _⟩ w (q | ⟨e, s, s', rfl, rfl, u⟩); exacts [.inl q, .inr ⟨e, s, s', rfl, rfl, u⟩]
      · rintro ⟨_, _⟩ ⟨_, _⟩ w (q | ⟨e, s, s', rfl, rfl, u⟩); exacts [.inl q, .inr ⟨e, .inl ⟨c, κ, s, s', rfl, rfl, u⟩⟩]
    · cases c
      exacts [(j g g').ret (.inr ⟨rfl, r⟩), (j g g').ret (.inr ⟨rfl, .inr ⟨_, _, _, _, s, s', rfl, rfl, rel_move l⟩⟩)]
    · cases c
      exacts [(j g g').draw _ fun _ _ => (j g g').ret (.inr ⟨rfl, .inl ⟨true, _, s, s', rfl, rfl, rel_move l⟩⟩), (j g g').ret (.inr ⟨rfl, r⟩)]
  · rcases x with (x | d) | y
    swap; · exact (j g g').ret (.inr ⟨rfl, r⟩)
    swap; · exact (j g g').ret (.inr ⟨rfl, r⟩)
    let P := setting (named F h) n N C κ
    refine (j g g').map ((j g g').map ((j g g').map (mid := fun u v w => Wide.Wait.Post g P κ (u, w.1) (v, w.2)) (serve_sim l x)
      (post := fun a b w => w.1.1.clash ∨ a.1 = b.1 ∧ ∃ m s s', a.2 = (κ, m, s) ∧ b.2 = (κ, m, s') ∧ Rel g P κ m s w.1 s' w.2) ?_)
      (post := fun a b w => w.1.1.clash ∨ a.1 = b.1 ∧ ∃ m s s', a.2 = (h, κ, m, s) ∧ b.2 = (h, κ, m, s') ∧ Rel g P κ m s w.1 s' w.2) ?_) ?_
    · rintro ⟨_, m, s⟩ ⟨_, _, s'⟩ w (q | ⟨e, rfl, l⟩); exacts [.inl q, .inr ⟨e, m, s, s', rfl, rfl, l⟩]
    · rintro ⟨_, _⟩ ⟨_, _⟩ w (q | ⟨e, m, s, s', rfl, rfl, l⟩); exacts [.inl q, .inr ⟨e, m, s, s', rfl, rfl, l⟩]
    · rintro ⟨_, _⟩ ⟨_, _⟩ w (q | ⟨e, m, s, s', rfl, rfl, l⟩); exacts [.inl q, .inr ⟨e, .inr ⟨c, h, κ, m, s, s', rfl, rfl, l⟩⟩]
theorem worth (B) : ((boxL g).under (committed S F n N C rel) (gLeft g g')).worth B ≤
    ((boxR g).under (tossing S F n N C rel) (gRight g g')).worth B := by
  have zero (t) : Hop.val (HL g g') (boxL g).fin (pure false) t = 0 := (val_ret ..).trans (PMF.pure_apply_of_ne false true nofun)
  refine worth_le ((boxL g).under (committed S F n N C rel) (gLeft g g')) ((boxR g).under (tossing S F n N C rel) (gRight g g'))
    (fun s s' => Both S F n N C rel g s.1 s'.1 (s.2, s'.2)) (fun s => s.2.1.clash) ?_ ?_ ?_ ?_ ?_ B
  · rintro x ⟨s, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact clash_stays g g' d u h'
  · rintro o ⟨_ | ⟨_ | _, h, κ, m, a⟩, t⟩ d
    exacts [zero t, zero t, fin_lost (named F h) n N C rel g g' o κ m a d]
  · refine Sim.congr (q := _) (q' := _) ?_ (PMF.pure_bind ..) (PMF.pure_bind ..)
    exact .map (j_first S F n N C rel g g')
  · rintro x ⟨a, t⟩ ⟨b, r⟩ k -
    exact .map (j_host S F n N C rel g g' x a b (t, r) k)
  · rintro o ⟨_, t⟩ ⟨_, r⟩ (⟨c, κ, s, s', rfl, rfl, k⟩ | ⟨_ | _, h, κ, m, s, s', rfl, rfl, k⟩) -
    exacts [(zero t).trans_le zero_le, (zero t).trans_le zero_le, fin_le (named F h) n N C rel g g' k o]
def leftPart : Up.Part ((committed S F n N C rel).comp (Commit.last _)) law :=
  let p := Wide.Wait.leftPart F n N C rel; ⟨p.e, p.m, p.inj, p.law⟩
def rightPart : Up.Part ((tossing S F n N C rel).comp (Toss.real Wide.coins)) law :=
  let p := Wide.Wait.rightPart F n N C rel; ⟨p.e, p.m, p.inj, p.law⟩
end Wait
theorem waits_le : Waits := fun S E F n N C rel B _ _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart S F n N C rel) (Wait.rightPart S F n N C rel) B B fun G => ?_
  convert Wait.worth S F n N C rel (fun z => G (.inl z)) (fun z => G (.inr z)) B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Resets.After
