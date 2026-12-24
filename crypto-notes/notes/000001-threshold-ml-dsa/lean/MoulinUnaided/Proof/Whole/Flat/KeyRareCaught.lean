import MoulinUnaided.Proof.Shared.KeyCaught
import MoulinUnaided.Proof.Shared.KeyTop
import MoulinUnaided.Proof.Whole.Flat.KeyRareCaughtGame
open Common Common.Hop Moulin Moulin.Proof Moulin.Proof.Box MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Moulin.Proof.Tally
open Moulin.Engine (Move World Task Rules)
open MoulinUnaided.Engine.Shared (Naming answer hybrid Peeks answer_early answer_late)
open MoulinUnaided.Whole.CrsLayer (marks four watch Clear RarePair)
open MoulinUnaided.Whole.CrsLayer.Caught
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.Parts.Catch
open Moulin.Proof.Taken.Lone (on_le veils_rare)
open Common (Game Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {D : Finset (Fin 256)}

theorem counting (ρ : Rules (eng G)) (S π) (x : Move (Relaxed.coordinator (Keyed G D))) (w m) :
    Tallies (Tally.below Catch.tally) (Engine.inIdeal (Engine.Shared.answer ρ S (hybrid ρ S π ρ.nb) x w)) m fun r m' => CrsLayer.Caught.Counts ρ S x w r.2 m m' := by
  by_cases hx : ∀ c v, x ≠ .pass c v
  · refine (Catch.still_boxing ?_ m).mono fun _ _ e => .inl ⟨.inl hx, e⟩
    by_cases hp : Peeks w x
    · obtain ⟨e, d, rfl, he⟩ := hp.coin
      rw [answer_early ρ S _ he]; trivial
    · rw [answer_late ρ S _ hp]; exact cnt_other _ _ _ _ hx _
  push Not at hx
  obtain ⟨c, v, rfl⟩ := hx
  rw [answer_gate]
  rcases hc : w.runs[c]? with _ | a <;> simp only [Engine.answer, hc]
  · exact .inl ⟨.inr rfl, rfl⟩
  split
  swap
  · exact .inl ⟨.inr rfl, rfl⟩
  next g =>
  simp only [hybrid]
  split
  swap
  · simp only [real, Engine.real]
    cases w.entry ρ _ a <;> exact .inl ⟨.inr rfl, rfl⟩
  unfold World.finalCall
  rcases hk : a.kept with _ | κ
  · exact .inl ⟨.inr rfl, rfl⟩
  dsimp only
  rcases ho : κ.out with _ | out
  · exact .inl ⟨.inr rfl, rfl⟩
  rintro ⟨_ | y, _⟩
  · exact .inl ⟨.inr rfl, rfl⟩
  refine .inr ⟨c, a, κ, out, ⟨hc, g.1, g.2.1, g.2.2.2⟩, hk, ho, rfl, ?_⟩
  show noted (w.past ρ (S a.dg.1) a κ).back true m = _
  refine Prod.ext rfl (if_congr ⟨fun ⟨r, hr, off⟩ => ⟨r, Task.back_to _ ▸ hr, off⟩, fun ⟨r, hr, off⟩ => ⟨r, ?_, off⟩⟩ rfl rfl)
  exact (Task.back_to _).symm ▸ hr
attribute [local irreducible] Engine.crs trapdoors in
theorem numbers (ν : Engine.Shared.Naming (eng G)) (ρ : Rules (eng G)) : Numbers (F := Keyed G D) (nBind (G := G) (ι := Names G)) ν ρ :=
  ⟨(lists ν ρ).1, fun x t m => tallies_bind (counting ρ _ _ x t.2 m) fun _ _ e => e⟩
attribute [local irreducible] Game.chance Layer.run in
theorem caught : Caught := fun G D nb last A ok =>
  (missed_le (pulled (ProtocolLayer.bound false last) Store.ring (KeyStore.withTrapdoors D)) ((serves G).2.2.2 ok) (rules_ok nb)
    (tenth ok nb) (numbers _ _) (·.2) ((coinsOf D nb).run A)).trans_eq
      (missing_eq D _ _ (ProtocolLayer.bound false last) (rules G nb) _ A).symm

def Spares (last : Unit → State G → X Bool) : Prop := ∀ O (s : State G) l l', (∀ r ∈ l', r ∈ l) →
  fixed O (last () (s.but l)) true ≤ fixed O (last () (s.but l')) true
theorem fair_but {s : State G} {l l'} (h : ∀ r ∈ l', r ∈ l) {r} (e : r ∈ (s.but l).fair) : r ∈ (s.but l').fair :=
  let ⟨a, b⟩ := List.mem_filter.1 e; List.mem_filter.2 ⟨a, decide_eq_true fun c => of_decide_eq_true b (h r c)⟩
theorem broken_spares : Spares (G := G) brokenAt := fun O s l l' h => by
  simp only [brokenAt, Box.fixed_bind, fixed_matrices, PMF.pure_bind, Box.fixed_pure, show ∀ l, (s.but l).reports = s.reports from fun _ => rfl]
  exact true_le (Or.imp (fun ⟨x, m, a, e⟩ => ⟨x, m, fair_but h a, e⟩)
    fun ⟨x, m, y, m', e, a, a', c⟩ => ⟨x, m, y, m', e, fair_but h a, fair_but h a', c⟩)
theorem unfit_spares : Spares (G := G) unfitAt := fun O s l l' h => by
  simp only [unfitAt, Box.fixed_bind, fixed_matrices, PMF.pure_bind, Box.fixed_pure, show ∀ l, (s.but l).stored = s.stored from fun _ => rfl]
  exact true_le (Or.imp_right (Or.imp (fun ⟨x, m, a, e⟩ => ⟨x, m, fair_but h a, e⟩)
    fun ⟨x, m, y, m', e, a, a', c⟩ => ⟨x, m, y, m', e, fair_but h a, fair_but h a', c⟩))
theorem on_either {I Q σ α β : Type} {R : Q → Type} (first : X (I × σ)) (host : (x : Q) → σ → X (R x × σ)) (l : α → σ → X Bool)
    (l' : β → σ → X Bool) (f : β → α) (e : β → Bool) (h : ∀ O b s, ¬ e b → fixed O (l (f b) s) true ≤ fixed O (l' b s) true)
    (B : I → Prog Q R β) : (Game.on Ora.law first host l).chance (fun i => f <$> B i) ≤
      (Game.on Ora.law first host l').chance B + (Game.on Ora.law first host fun b _ => pure (e b)).chance B := by
  have := (@fixes _ _ _ _ _ _ _ Ora.law first host l' B).2.2 (play first host l fun i => f <$> B i)
    (play first host l' B) (play first host (fun b _ => pure (e b)) B) 1 0 ENNReal.one_ne_top
    ENNReal.zero_ne_top fun O => by
      rw [one_mul, add_zero, play, play, play]
      simp only [Box.fixed_bind, bind_true, serve_map, bind_map_left]
      refine le_of_le_of_eq (Common.mean_mono _ fun y _ => le_of_le_of_eq (Common.mean_mono _ fun r _ => ?_) (Common.mean_add ..))
        (Common.mean_add ..)
      by_cases c : e r.1
      · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by simp [Box.fixed_pure, c]))
      · exact le_add_right (h O _ _ c)
  simpa only [chance_on, ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this
attribute [local irreducible] layoutOf placing Game.chance Layer.run Engine.soundnessError
theorem boxed_le (P : Low) (caught : Caught) (rare : RarePair) (ok : G.Ok) {last : Unit → State G → X Bool} {nb : ℕ} {z}
    {B : Parts.Inner G Unit} {u : Gains} {N : ℕ} (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) ((watch (ProtocolLayer.face G) z).run B))
    (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) ((watch (ProtocolLayer.face G) z).run B) N) (clear : ∀ i, Clear z (B i))
    (sp : Spares last) (hl : Unlisted (spare last)) (hb : Join.Blind (spare last)) (hu : PadLayer.Unread (spare last))
    {x} (h : ∀ A, (offGame last).chance A ≤ x) : Parts.chance D (spare last) (boxedOf D nb ((watch (ProtocolLayer.face G) z).run B)) ≤ x + Parts.hides G +
      four D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (spare last)) (rules G nb) veils ((watch (ProtocolLayer.face G) z).run B)
        (1 / Moulin.P ^ 3) u N := by
  obtain ⟨-, narrow, profile, more⟩ := P.carried G _ (spare last)
  have b := rare _ _ D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false (spare last)) (rules G nb) Join.Ask.isOra B z u N
    ((serves G).2.2.2 ok) (P.fits G nb) narrow (fun c => ((more _ _ _ (pure c)).2 nb ok).1) profile hv hs clear veils (1 / Moulin.P ^ 3)
    (by positivity) fun _ => veils_rare
  have k := caught G D nb (spare last) ((watch (ProtocolLayer.face G) z).run B) ok
  have cov := P.covers.out G _ D nb ((watch (ProtocolLayer.face G) z).run B)
  generalize (watch (ProtocolLayer.face G) z).run B = A at *
  let C : CheckKeys.Caller G (Names G) (Store D (eng G)) (Unit × List ℕ) := fun y => (fun b => ((), b.2)) <$> tallied (boxedOf D nb A) y
  have a := P.hidden G _ _ _ _ _ _ _ (spare last) C (good D P ok)
    (fun y => Law.calls_map.2 (Law.calls_map.1 (tallied_fst (boxedOf D nb A) y ▸ cov y))) hl
  rw [ideal_eq P hb hu] at a
  have e := Tally.spared last (ideal C) (Tally.relayed (Tally.padded (Tally.lately _ _ fun y => (tallied_reports _ y).map)) ())
  have c : Parts.chance D (spare last) (boxedOf D nb A) ≤ Parts.chance D (fun (b : (Unit × List ℕ) × List ℕ) s => last () (s.but b.2))
      (tallied (boxedOf D nb A)) + Parts.chance D (fun (b : (Unit × List ℕ) × List ℕ) _ => pure (decide (∃ r ∈ b.2, r ∉ b.1.2)))
        (tallied (boxedOf D nb A)) := by
    refine le_of_eq_of_le (congrArg _ (funext (tallied_fst (boxedOf D nb A))).symm) ?_
    exact on_either _ _ (fun b (z : _ × Post G) => spare last b z.2.2.2.2.w.1) (fun b z => last () (z.2.2.2.2.w.1.but b.2))
      Prod.fst (fun b : (Unit × List ℕ) × List ℕ => decide (∃ r ∈ b.2, r ∉ b.1.2))
      (fun O b s n => sp O _ _ _ fun r hr => not_not.1 fun q => n (decide_eq_true ⟨r, hr, q⟩)) _
  have d : Parts.chance D (fun (b : (Unit × List ℕ) × List ℕ) s => last () (s.but b.2)) (tallied (boxedOf D nb A)) ≤ Parts.chance D (spare last) C :=
    Taken.Lone.on_le (l := fun (b : (Unit × List ℕ) × List ℕ) (z : _ × Post G) => last () (z.2.2.2.2.w.1.but b.2))
      (l' := fun (b : Unit × List ℕ) z => spare last b z.2.2.2.2.w.1) _ _
      (fun b : (Unit × List ℕ) × List ℕ => ((), b.2)) (fun _ _ _ => le_rfl) _
  linarith [h (fun i => Prod.fst <$> ideal C i), show Parts.hides G = CheckKeys.hides G _ from rfl,
    show (Box.game (spare last)).chance (ideal C) = _ from e]
end MoulinUnaided.Whole.Lines.KeyPairs
