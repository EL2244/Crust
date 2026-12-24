import Moulin.Proof.Majority.Roster.FirmScribeIdeal
import Moulin.Proof.Majority.Sure.Plan
open Moulin.Proof Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Engine (M Top)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled)
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open Moulin.Proof.Real.Firm.Scribe (Notes cook sheet verdict_recs cook_map took_up scribed Sure both compare on_le play_onto drop_list Holds)
open Moulin.Proof.Taken.Firm (booked ideal)
open Moulin.Proof.Taken.Firm.Scribe (looks noted see Fits Steps noteTop init_fst answer_fst booked_look around_fits init_fits pulled_init pulled_answer pulled_look pulled_fits pulled_starts play_ideal top_look top_holds first_holds scribed_calls)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {ι Y : Type} {b : Bool} {s s' : Box.State G}

def judged (byMsg : Bool) (o : Plea × Real.Firm.Scribe.Notes G) (s : Box.State G) : X Bool := verdict byMsg o.1 s (cook s o.2 o.2.counts)
theorem marked_cook (n) (F F' : ℕ → Run G → Prop) : marked s (cook s n F) = marked s (cook s n F') := by
  simp only [marked, cook, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun c => ?_)
  cases s.led c with
  | none => rfl
  | some x =>
    simp only [Option.elim, sheet, List.map_filterMap]
    refine congrArg (List.filterMap · _) (funext fun i => ?_)
    split_ifs <;> rfl
theorem led_map (f : Request G → Request G) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.map f)
    (hf : ∀ a, (f a).run = a.run ∧ (f a).party = a.party) (c) : s'.led c = (s.led c).map fun x => (x.1, f x.2) := by
  simp only [State.led, hr, hw, List.getElem?_map]
  cases s.requests[c]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, (hf a).1, (hf a).2]
    cases s.runs[a.run]? with
    | none => rfl
    | some u => simp only [Option.bind_some]; split_ifs <;> rfl
theorem complete_map (f : Request G → Request G) (g : ℕ → Item G → Item G) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.map f)
    (hf : ∀ a, (f a).run = a.run ∧ (f a).party = a.party ∧ (f a).picks = a.picks ∧ (f a).seen = a.seen.map (g a.run) ∧
      (f a).start = a.start.map (g a.run))
    (four : ∀ r x y, g r x = .four y ↔ x = .four y) (inj : ∀ r, Injective (List.map (g r)))
    (tag : ∀ P r L, s'.Tagged P r (L.map (g r)) ↔ s.Tagged P r L) (e : Entry) : Complete s' e ↔ Complete s e := by
  have cut {r} {l : Seen G} {y L'} : l.map (g r) = .four y :: L' ↔ ∃ L, l = .four y :: L ∧ L.map (g r) = L' := by
    cases l <;> simp [four, and_assoc]
  have began (r L j) : Began s' r (L.map (g r)) j ↔ Began s r L j := by
    simp only [Began, hw, List.mem_map, exists_exists_and_eq_and, (hf _).1, (hf _).2.1, (hf _).2.2.2.1]
    refine exists_congr fun a => and_congr_right' (and_congr_right' (and_congr_right fun e => exists_congr fun y => ?_))
    subst e
    exact cut.trans ⟨fun ⟨_, c, d⟩ => inj _ d ▸ c, fun c => ⟨_, c, rfl⟩⟩
  simp only [Complete, led_map f hr hw fun a => ⟨(hf a).1, (hf a).2.1⟩, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, y, _, ⟨⟨u, a⟩, h, rfl, rfl⟩, p, sn, t⟩
    obtain ⟨e₁, -, e₂, e₃, e₄⟩ := hf a
    obtain ⟨L, c, rfl⟩ := cut.1 (e₃ ▸ sn)
    simp only [e₁, e₄, ← List.map_tail, tag, began] at t
    exact ⟨u, a, y, L, h, e₂ ▸ p, c, t⟩
  · rintro ⟨u, a, y, L, h, p, c, t⟩
    obtain ⟨e₁, -, e₂, e₃, e₄⟩ := hf a
    refine ⟨u, f a, y, L.map (g a.run), ⟨(u, a), h, rfl, rfl⟩, e₂ ▸ p, e₃ ▸ cut.2 ⟨L, c, rfl⟩, ?_⟩
    simpa only [e₁, e₄, ← List.map_tail, tag, began] using t
theorem judged_map (f : Request G → Request G) (hc : s'.stored = s.stored) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.map f)
    (hf : ∀ a, (f a).run = a.run ∧ (f a).party = a.party ∧ ∀ τ F c u, sheet τ F c (u, f a) = sheet τ F c (u, a))
    (h : ∀ e, Complete s' e ↔ Complete s e) (o) : judged b o s' = judged b o s := by
  simp only [judged, verdict, verdict_recs hc, cook_map f hr hw hf, marked, h]
theorem judged_blind : Blind (judged (G := G) b) := fun o _ _ => by cases o with | mk o _ => cases o <;> rfl
theorem judged_unread : Unread (judged (G := G) b) := fun o s =>
  let f (a : Request G) : Request G := { a with out2 := none, out3 := none, out4 := none }
  let s' : Box.State G := { s with requests := s.requests.map f }
  judged_map (s := s) (s' := s') f rfl rfl rfl (fun _ => ⟨rfl, rfl, fun _ _ _ _ => rfl⟩) (complete_map (s := s) (s' := s') f (fun _ => id) rfl rfl
    (fun _ => ⟨rfl, rfl, rfl, (List.map_id _).symm, (List.map_id _).symm⟩) (fun _ _ _ => .rfl)
    (fun _ _ _ e => by simpa using e) fun _ _ L => by rw [List.map_id]; rfl) o
theorem judged_unlisted : Unlisted (judged (G := G) b) := fun β o s =>
  judged_map (s := s) (s' := lift β s) (fun a => upWave (β a.run) a) rfl rfl rfl (fun a => ⟨rfl, rfl, fun _ _ _ _ => by simp only [sheet, took_up]; rfl⟩)
    (complete_map (s := s) (s' := lift β s) (fun a => upWave (β a.run) a) (fun r => up (β r)) rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun _ x _ => by cases x <;> simp [up]) (fun r => ups_inj (β r)) fun _ _ _ => tagged_lift β) o

theorem chance_eq {Q I σ τ : Type} {R : Q → Type} {lk : Q} {see : τ → R lk} {note} {f : X (I × τ)} {f' h h'}
    {π : τ → σ} {list : τ → Book} {get : σ → Box.State G} (hf' : f' = (fun y => (y.1, π y.2)) <$> f)
    (e : ∀ x z, h' x (π z) = (fun r => (r.1, π r.2)) <$> h x z)
    (hl : ∀ z, h lk z = pure (see z, z)) {J : τ × Real.Firm.Scribe.Notes G → Prop}
    (hJ : ∀ x z, J z → Sure (fun r => J r.2) (Real.Firm.Scribe.both h see note x z)) (hf : Sure (fun y => J (y.2, .empty)) f)
    (book : ∀ z, J z → list z.1 = cook (get (π z.1)) z.2 z.2.counts) (b B) :
    (Game.on Ora.law f h fun o z => verdict b o (get (π z)) (list z)).chance B =
      (Game.on Ora.law f' h' fun o z => judged b o (get z)).chance (scribed lk note .empty B) := by
  have c g := Real.Firm.Scribe.compare hl hJ .empty hf (fun o z => verdict b o (get (π z)) (list z)) (fun o z => judged b o (get (π z))) B g
  refine le_antisymm (on_le _ fun g => ?_) (on_le _ fun g => ?_) <;> rw [hf', play_onto (π := π) e]
  · exact (c g).2 fun a z j => by rw [book z j]; rfl
  · exact (c g).1 fun a z j => by rw [book z j]; rfl
theorem tops_eq (pads b B) : (tops (booked (G := G) pads (verdict b))).chance B =
    (tops (CheckKeys.bound pads (judged b))).chance (scribed (.base looks) noteTop .empty B) :=
  chance_eq (Q := Steps G) (R := Top.Reply _) (lk := .base looks) (see := see) (note := noteTop) (h := (booked pads (verdict b)).around)
    (h' := (CheckKeys.bound pads (judged b)).around) (π := Prod.fst) (list := Prod.snd) (get := fun z : Post G => z.2.2.2.w.1)
    (init_fst pads (verdict b) (judged b)) (fun x z => by
      cases x with
      | base x => exact answer_fst pads (verdict b) (judged b) x z
      | draw => rfl
      | enter rid e => exact drop_list _ _)
    (fun z => booked_look pads (verdict b) z) (around_fits pads (verdict b)) (init_fits pads (verdict b)) (fun _ j => j.book) b B
theorem carried : Carried := fun G b B => by
  rw [tops_eq, tops_eq]
  exact (CheckKeys.claims.1 G _ _).1 _
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
theorem boxed_eq (pads b B) : (pulled (booked pads (verdict b)) ring k).ideal.chance B =
    (pulled (CheckKeys.bound pads (judged b)) ring k).ideal.chance (scribed looks noted .empty B) :=
  chance_eq (Q := Ask G × Option ι) (R := fun x => CheckLayer.Reply x.1) (σ := Y × Post G) (τ := Y × Post G × Book) (lk := looks)
    (see := fun z => see z.2) (note := noted) (f := (pulled (booked pads (verdict b)) ring k).init)
    (f' := (pulled (CheckKeys.bound pads (judged b)) ring k).init) (h := (pulled (booked pads (verdict b)) ring k).answer)
    (h' := (pulled (CheckKeys.bound pads (judged b)) ring k).answer) (π := fun z => (z.1, z.2.1)) (list := (·.2.2))
    (get := (·.2.2.2.2.w.1)) (J := fun z => Fits (z.1.2, z.2)) (pulled_init pads (verdict b) ring k (judged b))
    (pulled_answer pads (verdict b) ring k (judged b)) (pulled_look pads (verdict b) ring k) (pulled_fits pads (verdict b) ring k)
    (pulled_starts pads (verdict b) ring k) (fun _ j => j.book) b B
theorem ideal_le (b) (B : Caller G ι Y Plea) :
    (game (judged b)).chance (ideal ring k (scribed looks noted .empty B)) ≤ (listed G b).chance (ideal ring k B) := by
  unfold game listed
  refine on_le _ fun g => ?_
  have e := play_onto (h := Box.answer) (h' := noting Box.answer FirmUp.adds) (π := Prod.fst) (fun x z => drop_list _ _)
    (pure ((), (.init : Box.State G), [])) (judged b) (ideal ring k (scribed looks noted .empty B))
  rw [map_pure] at e
  rw [e, play_ideal, play_ideal]
  refine (Real.Firm.Scribe.compare (top_look ring k) (J := fun z => Real.Firm.Scribe.Holds z.2 z.1.2.2) (top_holds ring k) .empty (first_holds ring k)
    (fun a z => verdict b a z.2.2.1 z.2.2.2) (fun a z => judged b a z.2.2.1) B g).1 fun a z ⟨⟨F, K, _⟩, _⟩ => ?_
  rw [K.book, judged, verdict, verdict, marked_cook _ _ F]
theorem boxed : Boxed := fun G ι Y ring k Hides ε b B good covered => by
  have h := Half.claims.1 G _ ι Y ring k Hides ε _ (scribed looks noted .empty B) good
    (fun y => scribed_calls rfl _ (covered y)) (judged_unlisted (b := b))
  rw [PadLayer.claims.2.2.1 G _ _ _ judged_unread, Join.boxed G _ _ _ judged_blind, ← Parts.Layouts.relay_run] at h
  rw [boxed_eq]
  exact h.trans (add_le_add (ideal_le ring k b B) le_rfl)
end MoulinUnaided.Whole.StrongWin
