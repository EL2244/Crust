import Graupel.Adaptive.Keygen.Witness.RoundsLate
import Graupel.Keygen.Links.Witness.JoinedCounts
/-! # All rounds on real messages: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds.Control
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind chance_pos chance_one)
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole (Names View honest)
open Graupel.Keygen.Whole.Counting (serve_one)
open Graupel.Keygen.Links.Relay (Walk)
open Net (Seat Base)
open Net.Control (may_mono may_bind may_serve)
open Wire.Control (At Fits Own Mine order turn asks seeing down mem_down)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first signing_corrupt)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {n : ℕ} {g : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z}
  {s : Crs (Base N)} {α : Type}

/-- Answers on the path: no bits, no weights, no pads, no tags, and the coins c. -/
def simple (c : Keygen.Links.Coins) : (z : Wire.Cell J.late ⊕ Tag J) → Ground J z
  | .inl (.inl (.inr (.projection _))) | .inl (.inl (.inr (.claims _))) | .inr _ | .inl (.inr (.inr (.inl _))) => 0
  | .inl (.inr (.inr (.inr _))) => c | .inl z => (Wire.Cell.law J.late z).support_nonempty.some
theorem simple_mem (c z) : simple c z ∈ (laws (Wire.Cell.law J.late) (fun _ : Tag J => unif Key) z).support := by
  rcases z with ((z | _ | _ | _) | z | z | z) | z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
theorem may_crs {P} {k : Crs (Base N) → Prog (Below J) (Below.Ans J) α} {z}
    (hs : s ∈ (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))).support) (h : May g ((k s).serve pot z) P) :
    May g ((Moulin.Engine.draws Moulin.Engine.crs >>= k).serve pot z) P := by
  generalize Moulin.Engine.crs (G := Base N) = p at hs
  induction p with
  | ret b => exact ((PMF.mem_support_pure_iff ..).1 hs : s = b) ▸ h
  | coin n k ih => obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 hs; exact ⟨i, hi, ih i m⟩
  | ask x k ih =>
    cases x with
    | hash x => exact ih _ hs
    | _ => obtain ⟨i, hi, m⟩ := (PMF.mem_support_bind_iff ..).1 hs; exact ⟨i, hi, ih i m⟩
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem reached : Reached := fun T N J E F c n when ι msg two room most one le skip few => by
  obtain ⟨s, hs, r, τ, a, h, d, hd, bit, small, sum⟩ := Net.Control.course (two.trans room) most
  obtain ⟨q, quiet⟩ := Keygen.Links.Control.quiet
  let g := simple (J := J) q
  let S : Finset (Seat N) := {j | when j.party = 23}
  have party (i : Party) (lt : i.val < N) : Seat.party (⟨i, lt⟩ : Seat N) = i := Fin.ext (Net.Control.party_val most _)
  have mem (i : Party) : i ∈ S.image Seat.party ↔ i.val < N ∧ when i = 23 := by
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, e, e'⟩ => e' ▸ ⟨(Net.Control.party_val most j).trans_lt j.2, e⟩, fun ⟨lt, e⟩ => ⟨⟨i, lt⟩, (party i lt).symm ▸ e, party i lt⟩⟩
  have early : down when N 24 0 = S.image Seat.party := Finset.ext fun i => by rw [mem, mem_down]; omega
  have small' : #S < T := by
    rw [← card_image_of_injective S (Net.Control.party_inj most)]
    exact (card_le_card fun i m => mem_filter.2 ⟨mem_univ _, by rw [mem] at m; omega⟩).trans_lt few
  have fell (j : Seat N) : j.party ∈ S.image Seat.party ↔ j ∈ S := (Net.Control.party_inj most).mem_finset_image
  refine chance_pos _ (simple_mem q) (may_bind (may_crs hs ?_))
  rw [serve_seq, flat]
  refine may_bind (may_bind (may_serve (may_mono (may_starts h one ⟨nofun, nofun, fun _ => rfl, nofun⟩) fun y ⟨calm, ready⟩ => ?_)))
  rw [List.range_eq_range']
  refine may_serve (may_mono (may_rounds (fun _ => rfl) h (by simp) ι 0 _ _ (by omega) calm ready) fun y ⟨calm, ready⟩ => may_serve (may_mono
    (may_falls most small' fallen_first (fun _ m => absurd m List.not_mem_nil) calm ready) fun y ⟨v₀, calm, ready, seats, store, gone, still⟩ => may_serve (may_mono
      (may_rounds (fun _ => rfl) h fell (21 - ι) ι _ _ (by omega) calm (Nat.zero_add ι ▸ ready)) fun ⟨b, y⟩ ⟨calm, ready⟩ => ?_)))
  rw [Nat.add_sub_cancel' le] at ready
  refine may_serve (may_mono (may_passes (fun _ => rfl) most h fell calm ready) ?_)
  rintro ⟨_, ⟨u, C⟩, v, z⟩ ⟨same, out, went⟩
  dsimp only at same out went ready
  let y := Wire.Control.pull fun x => g (.inl x)
  let W : Walk J.late := ⟨⟨y, N, fun _ _ => default, fun _ => False, True⟩, T, first, b.d,
    fun i => Moulin.Engine.nth (fun j => rows s j (a j)) i, d, fun _ => Keygen.Whole.Relay.Rates.still, d.coin,
    y (.inl (.inl (.inl (.expandA ((d.coin 0).bytes 10))))), (y (.inl (.inl (.inl (.halvesSk ((d.coin 0).bytes 12))))),
      y (.inl (.inl (.inl (.halvesOk ((d.coin 0).bytes 12)))))), 0, 0, y (.inl (.inl (.inr (.forms (d.coin 3)))))⟩
  have tied : W.Tied := ⟨by show 0 < T; omega, room, most, fun _ _ _ _ _ => rfl, ?_, fun _ _ => quiet.1, fun _ _ => quiet.2,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  swap
  · refine Eq.trans ?_ sum
    refine (sum_bij (fun (j : Seat N) _ => j.party) (fun j _ => mem_filter.2 ⟨mem_univ _, (Net.Control.party_val most j).trans_lt j.2⟩)
      (fun _ _ _ _ e => Net.Control.party_inj most e) (fun i m => ⟨_, mem_univ _, party i (mem_filter.1 m).2⟩) fun j _ => ?_).symm
    show _ = Moulin.Engine.nth (fun j => rows s j (a j)) (Seat.party j).val
    rw [Net.Control.party_val most, Moulin.Engine.nth, dif_pos j.2]; rfl
  have good {i : Party} (lt : i.val < N) (n : i ∉ S.image Seat.party) : (⟨i, lt⟩ : Seat N) ∉ S := fun m => n (party i lt ▸ (fell _).2 m)
  have start : At W (down when N 24 0) W.start v := by
    obtain ⟨_, t, _⟩ := v
    obtain rfl := same
    refine ⟨early ▸ gone, still, congrArg Prod.snd store, fun i lt n => ⟨⟨?_, fun n => absurd rfl n, congrArg (·.1.vowed i) store⟩, nofun⟩⟩
    have := (went _ (good lt (early ▸ n))).2
    rw [party, seats] at this
    refine this.trans ?_
    simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos (show i.val < N from lt)]
  refine Sure.may ((sure_late (D := S.image Seat.party) (fun i n => ?_) (even_all when msg fun i e m => ?_) (wins (W := W) ⟨rfl, rfl, rfl, rfl⟩
    tied hd bit (Keygen.Whole.Relay.Rates.sizes T N ∅ small ..) skip few start (fun i => ?_) c msg)).mono fun r e => ?_)
  · split_ifs with lt
    exacts [party i lt ▸ (went _ (good lt n)).1, out i (not_lt.1 lt)]
  · rw [if_pos ((mem i).1 m)] at e; cases e
  · rw [Wire.Control.Kept, early]
    by_cases m : i.val < N ∧ when i = 23
    · rw [if_pos m, if_pos ⟨m.1, (mem i).2 m⟩]
      refine ⟨_, rfl, ⟨?_, fun n => absurd rfl n, rfl⟩, rfl⟩
      simp only [W, Keygen.Links.Relay.Walk.start, Moulin.Engine.nth, dif_pos m.1,
        ready.own ⟨i, m.1⟩ ((fell _).1 ((party i m.1).symm ▸ (mem i).2 m)), h.last]
      rfl
    · rw [if_neg m, if_neg fun e => m ((mem i).1 e.2)]
  · obtain ⟨f, _, ⟨b, t, w, k, l⟩, z'⟩ := r
    refine may_ret ?_
    exact may_mono (sure_cells (z := z') e.1).may fun _ q => q.1
theorem sure_top {x : Move T J F} {u : Front J} {C v z P} (late : ∀ y, x ≠ .late y) (h : Sure g ((moves n (own T J F s) C x u).serve
    (base T F) (v, z)) fun y => P (y.1.1, (y.1.2, C), y.2)) : Sure g ((move T J F x).serve (top T F n s) ((u, C), v, z)) P := by
  rw [move, serve_call, top, tracked, serve_map]
  refine sure_map.2 (sure_map.2 (h.mono fun y q => ?_))
  cases x <;> first | exact q | exact absurd rfl (late _)
theorem sure_crs {P} {k : Crs (Base N) → Prog (Below J) (Below.Ans J) α} {z} (h : ∀ s, Sure g ((k s).serve pot z) P) :
    Sure g ((Moulin.Engine.draws Moulin.Engine.crs >>= k).serve pot z) P := by
  generalize Moulin.Engine.crs (G := Base N) = p
  induction p with
  | ret b => exact h b
  | coin n k ih => exact fun i _ => ih i
  | ask x k ih =>
    cases x with
    | hash x => exact ih _
    | _ => exact fun i _ => ih i
/-- The commitment c of party j for the step s opens with the value that G holds. -/
def Vowed (z : Pot J) (s : Nonces N × Echo) (j : Seat N) (c : Moulin.Engine.Piece) : Prop := ∃ w r y, z.vowed (s, j) = some ((c, w), some r) ∧ z.com (s, j, r) = some (c, y)
theorem vowed_commit {z : Pot J} {s j y} (m : y ∈ (Tosses.host true (.commit s j) z).support) :
    (z.vowed (s, j) = none → Vowed y.2 s j y.1.1) ∧ ∀ s' c, s' ≠ s → (Vowed z s' j c → Vowed y.2 s' j c) := by
  simp only [Tosses.host] at m
  rcases e : z.vowed (s, j) with _ | c <;> rw [e] at m
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨nofun, fun _ _ _ => id⟩
  rw [if_pos (.inl trivial)] at m
  obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  exact ⟨fun _ => ⟨y.2 + J.enc x, r, y.2, by simp, by simp⟩, fun s' c ne ⟨w, r', y', a, b⟩ => ⟨w, r', y', by simp [ne, a], by simp [ne, b]⟩⟩
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem opens : Opens := fun T N J E F n j ns two most one named => by
  refine chance_one _ fun g => sure_map.2 (sure_crs fun s => ?_)
  rw [serve_map, flat]
  refine sure_map.2 (sure_map.2 (sure_serve_bind.2 (sure_top (fun _ e => by cases e) ?_)))
  simp only [moves]
  rw [if_neg (by simp [Front.start]; omega), serve_map]
  rintro _ m
  rw [Net.begin, Net.Control.settle_eq] at m
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine sure_serve_bind.2 (sure_top (fun _ e => by cases e) ?_)
  simp only [moves]
  rw [if_neg (by simp [Front.start, Front.put, named, Net.Control.stepped, Net.World.put, Net.World.fresh])]
  refine sure_serve_bind.2 fun y₁ m₁ => sure_serve_bind.2 fun y₂ m₂ => sure_serve_bind.2 fun y₃ m₃ => sure_serve_bind.2 (sure_top (fun _ e => by cases e) ?_)
  obtain ⟨w, r, p, vow, com⟩ := (vowed_commit m₃).2 _ _ (by simp) ((vowed_commit m₂).2 _ _ (by simp) ((vowed_commit m₁).1 rfl))
  simp only [moves]
  rw [if_neg (notMem_empty _)]
  refine sure_serve_bind.2 ?_
  rw [move, serve_call, top, tracked, serve_map]
  refine sure_map.2 (sure_map.2 ?_)
  have e := signing_corrupt (T := T) (N := N) (F := F) j.party (Keygen.first T N F) []
  rw [fallen_first, if_pos ⟨by rw [card_empty]; omega, notMem_empty _⟩] at e
  simp only [moves, serve_map]
  refine sure_map.2 ((sure_later (.fall j.party) (fun _ _ e => by cases e) (P := fun r => r.1.isSome) ?_).mono ?_)
  · refine Keygen.Whole.Relay.sure_neg (by rw [Net.Control.party_val most]; exact not_le.2 j.2) ?_
    erw [e]; rfl
  rintro ⟨_ | f, v, _⟩ ⟨some, rfl⟩
  · cases some
  refine sure_serve_bind.2 (sure_top (fun _ e => by cases e) ?_)
  simp only [moves]
  rw [if_pos (mem_insert_self ..), serve_map]
  rintro y m
  simp only [Tosses.host, vow] at m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  refine sure_serve_bind.2 (sure_top (fun _ e => by cases e) ?_)
  rintro _ m
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  erw [com] at hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  exact ⟨trivial, rfl, rfl, rfl⟩
theorem trueTags : TrueTags := fun N J Q R C f l i e d x same => by
  rw [tested, show (fun p : Seat N => _) = fun p : Seat N => (pure True : Prog Q R Prop) from funext fun p => by
    split_ifs
    · rw [same p, min_comm, max_comm]; exact (congrArg pure (eq_true rfl) : (pure _ : Prog Q R Prop) = _)
    · rfl, each_pure]
  exact (congrArg pure (eq_true fun _ => trivial) : (pure _ : Prog Q R Prop) = _)
set_option exponentiation.threshold 512 in
theorem truePlaces : TruePlaces := fun _ _ _ _ _ _ _ _ _ h => by simp [h, Echo.number]
theorem claims : Claims := ⟨reached, opens, trueTags, truePlaces, falseTag, falseOpening⟩
end Graupel.Adaptive.Keygen.Rounds.Control
