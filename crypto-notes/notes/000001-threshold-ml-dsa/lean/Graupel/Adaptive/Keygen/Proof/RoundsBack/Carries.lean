import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Fall
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Links
/-! # In the cell of h, the pads may carry the move and the offset -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public honest lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same with_left)
open Net (Seat Base)
open Rounds (Joint)
open Wire (note)
open Wire.Laying (only_each)
open Back.Gather (Low inCell law_pass)
open Back.Gather.Carry (bind_one)
open Link (felled holding_fall law_lower still_fallen still_ordered still_shows ordered_keeps)
open Plays (mem_honest)
variable {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {d : Keygen.Whole.Drawn}
  {c : Halves} {o : Padded} {e : Wire.Spare} {y : Tapes} {J : Joint N} {h : Seat N} {s : Crs (Base N)} {π : Trapdoor (Base N)} {ν m : Tallies}

/-! ## The later rounds -/
section
variable {Λ : Keygen.Links.Tools} {u : Stage Λ} {a b : Sheet Λ U} {G : Spot Λ → Padded}
/-- The counts after the call x with the answer r. -/
def counted (C : Finset Party) (m : Tallies) : (x : Wire.Call Λ T N F) → x.Ans Λ T N F → Tallies
  | .fall i, r => if r.isSome then NetBack.Carry.step N i C m else m
  | _, _ => m
theorem shows_plain (k : Wire.Desk Λ) (j x z K) : Only Plain (k.shows T N 0 e j x z K : Lower Λ T N F _) := by
  unfold Wire.Desk.shows
  dsimp only
  split_ifs <;> repeat first
    | exact trivial
    | exact (⟨trivial, fun _ => trivial⟩ : Only Plain (note (.write (.inr (.inr _)) _)))
    | refine Only.bind (only_each fun _ => only_ite ⟨cell_far _ _ _ _, fun _ => trivial⟩ trivial) fun _ => ?_
    | refine Only.bind (p := note _) ⟨id, fun _ => trivial⟩ fun _ => ?_
theorem coupled_left {α β : Type} {p : PMF α} {p' : PMF β} {I : α → Prop} (u : ∀ r ∈ p.support, I r) : Coupled (fun r _ => I r) 1 0 p p' :=
  (with_left (Rel := fun _ _ => True) (fun φ φ' _ le => by
    rw [one_mul, add_zero]
    exact (mean_const p' _).symm.trans_le (mean_mono _ fun x _ => (mean_mono _ fun x' _ => le x' x trivial).trans_eq (mean_const ..))) u).mono
    (fun _ _ => And.left) le_rfl le_rfl
theorem acting_fall (j : Party) : (acting N loads P d c o e y (.fall j) u : Lower Λ T N F _) = if N ≤ j.val then pure (none, u) else
    lower N (pass T N F (.corrupt j)) >>= (·.elim (pure (none, u)) fun g => u.handing N o j >>= fun _ => felled e u j g) := by
  simp only [acting, felled, map_eq_pure_bind]
theorem relay_plain (z) : Only Plain (lower N (relay T N F P z) : Lower Λ T N F _) := relay_only (fun _ => id) z
/-- How a call moves the fallen parties, here and below. -/
theorem holding_moves (x) (sane : U.fallen a.2.2 = u.desk.fallen ∧ #u.desk.fallen < T) :
    ∀ r ∈ (lawWith (sheets U) (holding loads P d c o e y h.party x u) a).support, (U.fallen r.2.2.2 = r.1.2.desk.fallen ∧ #r.1.2.desk.fallen < T) ∧
      (r.1.2.desk.fallen = u.desk.fallen ∧ counted u.desk.fallen m x r.1.1 = m ∨ ∃ i ∈ honest N u.desk.fallen,
        r.1.2.desk.fallen = insert i u.desk.fallen ∧ counted u.desk.fallen m x r.1.1 = NetBack.Carry.step N i u.desk.fallen m) := by
  intro r hr
  have plain {β : Type} {p : Lower Λ T N F β} (w) (hw : w ∈ (lawWith (sheets U) p a).support) (c : Only Calm p) : U.fallen w.2.2.2 = u.desk.fallen :=
    (calm_law c a w hw).trans sane.1
  rcases x with x | z | z | ⟨i, x⟩ | i | z | ⟨j, x⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨⟨plain w hw ?_, sane.2⟩, .inl ⟨rfl, rfl⟩⟩
    split_ifs with q
    exacts [⟨by rintro i ⟨⟩; exact q, fun _ => trivial⟩, trivial]
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨⟨plain w hw (relay_only (fun _ => id) _), sane.2⟩, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨⟨plain w hw ⟨trivial, fun _ => trivial⟩, sane.2⟩, .inl ⟨rfl, rfl⟩⟩
  · rw [holding] at hr
    split_ifs at hr
    · have k := (lawWith_leaves (ordered_keeps ..) _ r hr).2.2.1
      exact ⟨⟨((still_fallen (still_ordered ..) a r hr).trans sane.1).trans k.symm, k ▸ sane.2⟩, .inl ⟨k, rfl⟩⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨sane, .inl ⟨rfl, rfl⟩⟩
  · rw [holding_fall] at hr
    split_ifs at hr with big
    · rw [mem_lawWith_pure.1 hr]; exact ⟨sane, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    rw [law_lower, law_pass, PMF.map_comp] at hw
    obtain ⟨⟨_ | g, v⟩, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw <;> obtain ⟨iff, q⟩ := U.falls i _ _ hv
    · rw [mem_lawWith_pure.1 hr]; exact ⟨⟨q.trans sane.1, sane.2⟩, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨new, lt⟩ := iff.1 rfl
    rw [sane.1] at new lt q
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨⟨(still_fallen (still_shows ..) _ z hz).trans q, (card_insert_of_notMem new).trans_lt lt⟩,
      .inr ⟨i, mem_honest.2 ⟨not_le.1 big, new⟩, rfl, rfl⟩⟩
  · simp only [holding, acting] at hr
    split_ifs at hr
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨⟨plain w hw ⟨trivial, fun _ => trivial⟩, sane.2⟩, .inl ⟨rfl, rfl⟩⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨sane, .inl ⟨rfl, rfl⟩⟩
  · rw [mem_lawWith_pure.1 hr]; exact ⟨sane, .inl ⟨rfl, rfl⟩⟩
variable (N P o ν) in
def Tied (m : Tallies) (u : Stage Λ) (a b : Sheet Λ U) : Prop := Sound P u b.2 ∧ ∃ G, Pair G a b ∧ Owes N o ν m G u b.1
/-- **One call** of the later rounds on the two tables. -/
theorem holding_both (keep : Retains U) (x) (st : NetBack.Carry.Stream N h.party ν u.desk.fallen m) (sane : U.fallen a.2.2 = u.desk.fallen)
    (tied : Tied N P o ν m u a b) (late : ∀ j z, x = .seat j z → u.move ≠ none ∧ (u.desk.seats j).round = 21) :
    Coupled (fun r r' => NetBack.Carry.Stream N h.party ν r.1.2.desk.fallen (counted u.desk.fallen m x r.1.1) →
        r.1 = r'.1 ∧ Tied N P o ν (counted u.desk.fallen m x r.1.1) r.1.2 r.2 r'.2) 1 0
      (lawWith (sheets U) (holding loads P d c o e y h.party x u) a) (lawWith (sheets U) (acting N loads P d c o e y x u) b) := by
  obtain ⟨sound, G, pair, owes⟩ := tied
  have plain {β : Type} {p : Lower Λ T N F β} (q : Only Plain p) {u' : Stage Λ} {m' G' a b} (sound : Sound P u' b.2) (pair : Pair G' a b)
      (owes : Owes N o ν m' G' u' b.1) : Coupled (fun r r' => r.1 = r'.1 ∧ Tied N P o ν m' u' r.2 r'.2) 1 0
        (lawWith (sheets U) p a) (lawWith (sheets U) p b) :=
    (plain_both (P := P) (S := fun _ => False) keep owes.flat q pair).mono (fun r r' v =>
      ⟨v.1, sound.mono v.2.2.grows, G', v.2.1, owes.still rfl rfl rfl rfl rfl v.2.2⟩) le_rfl le_rfl
  have mapped {β γ : Type} {p : Lower Λ T N F β} (q : Only Plain p) (f : β → γ) : Coupled (fun r r' => r.1 = r'.1 ∧ Tied N P o ν m r.1.2 r.2 r'.2) 1 0
      (lawWith (sheets U) ((fun z => (f z, u)) <$> p) a) (lawWith (sheets U) ((fun z => (f z, u)) <$> p) b) := by
    rw [lawWith_map, lawWith_map]
    exact Coupled.map ((plain q sound pair owes).mono (fun r r' v => ⟨by rw [v.1], v.2⟩) le_rfl le_rfl)
  have still {β : Type} (z : β) : Coupled (fun r r' => r.1 = r'.1 ∧ Tied N P o ν m r.1.2 r.2 r'.2) 1 0
      (lawWith (sheets U) (pure (z, u) : Lower Λ T N F _) a) (lawWith (sheets U) (pure (z, u) : Lower Λ T N F _) b) :=
    Coupled.pure ⟨rfl, sound, G, pair, owes⟩
  rcases x with x | z | z | ⟨i, x⟩ | i | z | ⟨j, x⟩
  · refine (mapped (p := if Wire.Open Λ T N F u.desk.seats x then lower N (pass T N F x) else pure (refusal T N F x)) ?_ id).mono (fun _ _ v _ => v) le_rfl le_rfl
    split_ifs with q
    exacts [⟨by rintro i ⟨⟩; exact q, fun _ => trivial⟩, trivial]
  · exact (mapped (p := lower N (relay T N F P (.inr z))) (relay_plain _) id).mono (fun _ _ v _ => v) le_rfl le_rfl
  · exact (mapped (p := note (.read (.inl z))) ⟨trivial, fun _ => trivial⟩ id).mono (fun _ _ v _ => v) le_rfl le_rfl
  · rw [holding, acting]
    split_ifs with hi
    · exact (ordered_both keep st hi sound pair owes).mono (fun r r' v _ => ⟨v.1, v.1 ▸ v.2.2.2.1, v.1 ▸ v.2.2.2.2⟩) le_rfl le_rfl
    · exact (still _).mono (fun _ _ v _ => v) le_rfl le_rfl
  · rw [holding_fall, acting_fall]
    split_ifs with big
    · exact Coupled.pure fun _ => ⟨rfl, sound, G, pair, owes⟩
    rw [lawWith_seq, lawWith_seq, law_lower, law_lower, ← pair.low, PMF.bind_map, PMF.bind_map]
    refine bind_same _ fun ⟨g, l⟩ hg => ?_
    have grows := low_grows (P := P) keep _ _ _ ((lawWith_call ..).symm ▸ hg :)
    have sound' : Sound P u l := (pair.low ▸ sound).mono grows
    have pair' : Pair G (a.1, l) (b.1, l) := ⟨pair.pairs, pair.others, rfl⟩
    rcases g with _ | g
    · exact Coupled.pure fun _ => ⟨rfl, sound', G, pair', owes⟩
    rw [law_pass] at hg
    obtain ⟨v, hv, q⟩ := (PMF.mem_support_map_iff ..).1 hg
    have new := ((U.falls i _ _ hv).1.1 (by rw [show v.1 = some g from congrArg Prod.fst q]; rfl)).1
    by_cases st' : NetBack.Carry.Stream N h.party ν (insert i u.desk.fallen) (NetBack.Carry.step N i u.desk.fallen m)
    swap
    · refine (coupled_left (I := fun r => ¬ NetBack.Carry.Stream N h.party ν r.1.2.desk.fallen (counted u.desk.fallen m (.fall i) r.1.1))
        fun r hr => ?_).mono (fun r r' v w => (v w).elim) le_rfl le_rfl
      obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr
      exact st'
    obtain ⟨b', G', law, low, pair'', owes'⟩ := handing_law (b := (b.1, l)) (mem_honest.2 ⟨not_le.1 big, sane ▸ new⟩) st' sound' pair' owes
    change Coupled _ 1 0 (lawWith (sheets U) (felled e u i g) (a.1, l)) (lawWith (sheets U) (u.handing N o i >>= fun _ => felled e u i g) (b.1, l))
    rw [lawWith_seq, law, PMF.pure_bind]
    dsimp only [Link.felled]
    rw [lawWith_map, lawWith_map]
    exact Coupled.map ((plain (shows_plain ..) (u' := fell u i) (low ▸ sound'.fell) pair'' owes').mono (fun r r' v _ => ⟨rfl, v.2⟩) le_rfl le_rfl)
  · simp only [holding, acting]
    split_ifs with q
    swap; · exact (still _).mono (fun _ _ v _ => v) le_rfl le_rfl
    rcases z with z | z
    swap; · exact (mapped (p := note (.read (.inr (.inr z)))) ⟨trivial, fun _ => trivial⟩ some).mono (fun _ _ v _ => v) le_rfl le_rfl
    have free (r j ι d v) : ¬ Mark N u z r j ι d v := fun k =>
      ((shown_iff (sound.out r) k.ne ..).1 (k.cell ▸ q)).elim (mem_honest.1 k.first).2 (mem_honest.1 k.second).2
    rw [lawWith_map, lawWith_map, note, lawWith_call, lawWith_call]
    refine Coupled.map ((read_both (P := P) (S := (· = z)) z (fun _ => rfl) pair).mono (fun r r' v _ => ⟨?_, sound.mono v.2.2.1.grows, G, v.2.1,
      fun z' r j ι d w k => ⟨(owes.owed _ _ _ _ _ _ k).1, v.2.2.1.keeps z' (k.cell ▸ spot_pad ..) (owes.owed _ _ _ _ _ _ k).2⟩,
      fun z' n => ⟨(owes.free z' n).1, fun p c => (v.2.2.1.pads z' p fun k => c (k ▸ q)).trans ((owes.free z' n).2 p c)⟩⟩) le_rfl le_rfl)
    rw [v.1, (owes.free z free).1, plus_zero]
  · obtain ⟨move, round⟩ := late j x rfl
    have other {k} (n : k ≠ j) (a') : update u.desk.seats j a' k = u.desk.seats k := update_of_ne n ..
    refine Coupled.pure fun _ => ⟨rfl, ⟨fun k => ?_, fun n => (move n).elim, fun k => ?_, sound.out, fun k => ?_, fun k => ?_, fun k => ?_⟩,
      G, pair, owes.still (P := P) rfl rfl rfl rfl rfl .refl⟩ <;> dsimp only <;> by_cases n : k = j <;>
      first | (subst n; rw [update_self]) | rw [other n]
    exacts [sound.me k, sound.me k, fun _ => sound.blank k (.inl round), sound.blank k, fun n => absurd n (show ¬ 23 ≤ 22 by decide), sound.now k,
      fun ι _ _ q => (nomatch ((sound.blank k (.inl round)).2 ι).symm.trans q), sound.reads k,
      fun _ _ => sound.unvowed k round.ge (by omega), sound.unvowed k]
end

/-! ## Whole runs -/
variable (J U) in
abbrev Left := ((Deck J × Prop) × Sheet J.late U) × Tallies
variable (J U) in
abbrev Right := (Deck J × Sheet J.late U) × Tallies
def ghost (C : Finset Party) (m : Tallies) : (x : Calls T F J) → x.Ans T F J → Tallies | .inl x, r => counted C m x r | _, _ => m
variable (loads P d c o e y h s π) in
def left (x : Calls T F J) (u : Left U J) : PMF (x.Ans T F J × Left U J) :=
  (under (sheets U) (decked loads P d c o e y h s π) x u.1).map fun r => (r.1, r.2, ghost u.1.1.1.2.2.2.2.desk.fallen u.2 x r.1)
variable (loads P d c o e y h s π) in
def right (x : Calls T F J) (u : Right U J) : PMF (x.Ans T F J × Right U J) :=
  (under (sheets U) (deck T loads F J P d c o e y s π (· = h)) x u.1).map fun r => (r.1, r.2, ghost u.1.1.2.2.2.2.desk.fallen u.2 x r.1)
def Sane (u : Left U J) : Prop := U.fallen u.1.2.2.2 = u.1.1.1.2.2.2.2.desk.fallen ∧ #u.1.1.1.2.2.2.2.desk.fallen < T
variable (h) in
def Opened (ν : Tallies) (u : Left U J) : Prop := ¬ u.1.1.2 ∧ (Sane u → NetBack.Carry.Stream N h.party ν u.1.1.1.2.2.2.2.desk.fallen u.2)
variable (P o) in
def Linked (ν : Tallies) (u : Left U J) (v : Right U J) : Prop :=
  Sane u ∧ v.1.1 = u.1.1.1 ∧ v.2 = u.2 ∧ Tied N P o ν u.2 u.1.1.1.2.2.2.2 u.1.2 v.1.2
/-- A call that does not go to the later rounds reads no table, and it may set the move once. -/
theorem side (x) (v : Deck J) : ∃ μ : PMF (Calls.Ans T F J (.inr x) × Deck J), (∀ t : Sheet J.late U,
    lawWith (sheets U) (deck T loads F J P d c o e y s π (· = h) (.inr x) v) t = μ.map (·, t)) ∧
    ∀ r ∈ μ.support, r.2.2.2.2.2 = v.2.2.2.2 ∨ v.2.2.2.2.move = none ∧ ∃ z, r.2.2.2.2.2 = { v.2.2.2.2 with move := some z } := by
  obtain ⟨t, g, f, l, u⟩ := v
  rcases x with (x | z) | ⟨j, x⟩ | ⟨w, z⟩
  · exact ⟨(MoulinUnaided.EngineWire.Tosses.host true x t).map fun r => (r.1, r.2, g, f, l, u), fun _ => by
      rw [deck, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl, fun r hr => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl rfl⟩
  · rw [deck]
    rcases g z with _ | x
    · exact ⟨(unif Key).map fun x => (x, t, update g z (some x), f, l, u), fun _ => by
        rw [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl, fun r hr => by
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl rfl⟩
    · exact ⟨.pure _, fun _ => Eq.symm (PMF.pure_map ..), fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl rfl⟩
  · exact ⟨.pure _, fun _ => Eq.symm (PMF.pure_map ..), fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl rfl⟩
  · refine ⟨.pure _, fun _ => Eq.symm (PMF.pure_map ..), fun r hr => ?_⟩
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    dsimp only
    split_ifs with q
    exacts [.inl rfl, .inr ⟨Option.not_isSome_iff_eq_none.1 q, _, rfl⟩]
theorem left_late (x : Wire.Call J.late T N F) (t g f l u a) (w : Sheet J.late U) (m) : left loads P d c o e y h s π (.inl x) ((((t, g, f, l, u), a), w), m) =
    (lawWith (sheets U) (holding loads P d c o e y h.party x u) w).map fun r =>
      (r.1.1, (((t, g, f, l, r.1.2), a ∨ Early (.inl x) u), r.2), counted u.desk.fallen m x r.1.1) := by
  rw [left, under, decked, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem left_side (x) (v : Deck J) (a) (w : Sheet J.late U) (m) : left loads P d c o e y h s π (.inr x) (((v, a), w), m) =
    (lawWith (sheets U) (deck T loads F J P d c o e y s π (· = h) (.inr x) v) w).map fun r => (r.1.1, ((r.1.2, a), r.2), m) := by
  rw [left, under, decked, lawWith_map, PMF.map_comp, PMF.map_comp]
  · rfl
  · nofun
theorem moves_left (x : Calls T F J) (u : Left U J) : ∀ r ∈ (left loads P d c o e y h s π x u).support,
    (Sane u → Sane r.2) ∧ ∀ ν, Opened h ν r.2 → Opened h ν u := by
  obtain ⟨⟨⟨⟨t, g, f, l, u⟩, a⟩, w⟩, m⟩ := u
  intro r hr
  rcases x with x | x
  · rw [left_late] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨fun k => (holding_moves (m := m) x k z hz).1, fun ν q => ⟨fun k => q.1 (.inl k), fun k => ?_⟩⟩
    obtain ⟨k', ⟨x₁, x₂⟩ | ⟨i, -, x₁, x₂⟩⟩ := holding_moves (m := m) x k z hz <;> have := q.2 k' <;> dsimp only at this ⊢ <;> rw [x₁, x₂] at this
    exacts [this, this.before]
  · obtain ⟨μ, law, keeps⟩ := side (U := U) (loads := loads) (P := P) (d := d) (c := c) (o := o) (e := e) (y := y) (h := h) (s := s) (π := π) x (t, g, f, l, u)
    rw [left_side, law, PMF.map_comp] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have same : z.2.2.2.2.2.desk = u.desk := by rcases keeps z hz with k | ⟨-, _, k⟩ <;> rw [k]
    unfold Opened Sane
    dsimp only [comp_apply]
    rw [same]
    exact ⟨id, fun _ => id⟩
theorem step_both (keep : Retains U) (ν : Tallies) (x : Calls T F J) {u v} (opens : Opened h ν u) (k : Linked (U := U) P o ν u v) :
    Coupled (fun r r' => ¬ Opened h ν r.2 ∨ r.1 = r'.1 ∧ Linked P o ν r.2 r'.2) 1 0
      (left loads P d c o e y h s π x u) (right loads P d c o e y h s π x v) := by
  suffices Coupled (fun r r' => Sane r.2 → Opened h ν r.2 → r.1 = r'.1 ∧ Linked P o ν r.2 r'.2) 1 0
      (left loads P d c o e y h s π x u) (right loads P d c o e y h s π x v) from
    (with_left this fun r hr => (moves_left x u r hr).1 k.1).mono (fun _ _ a => (Classical.em _).symm.imp_right (a.2 a.1)) le_rfl le_rfl
  obtain ⟨⟨⟨⟨t, g, f, l, u⟩, a⟩, w⟩, m⟩ := u
  obtain ⟨⟨_, w'⟩, _⟩ := v
  obtain ⟨sane, e₁, e₂, tied⟩ := k
  dsimp only at e₁ e₂ tied
  subst e₁ e₂
  rcases x with x | x
  · by_cases early : Early (.inl x) u
    · refine (coupled_left (I := fun r : _ × Left U J => r.2.1.1.2) fun r hr => ?_).mono (fun r r' v _ q => (q.1 v).elim) le_rfl le_rfl
      rw [left_late] at hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inr early
    rw [left_late, right, under, deck, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((holding_both keep x (opens.2 sane) sane.1 tied fun j z q => ?_).mono (fun r r' v k q => ?_) le_rfl le_rfl)
    · exact ⟨fun n => early ⟨j, z, congrArg _ q, .inl n⟩, by_contra fun n => early ⟨j, z, congrArg _ q, .inr n⟩⟩
    · obtain ⟨v₁, v₂⟩ := v (q.2 k)
      exact ⟨congrArg Prod.fst v₁, k, by dsimp only [comp_apply]; rw [v₁], by dsimp only [comp_apply, ghost]; rw [v₁], v₂⟩
  · obtain ⟨μ, law, keeps⟩ := side (U := U) (loads := loads) (P := P) (d := d) (c := c) (o := o) (e := e) (y := y) (h := h) (s := s) (π := π) x (t, g, f, l, u)
    rw [left_side, right, under, law, law, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine map_same _ fun z hz k _ => ⟨rfl, k, rfl, rfl, ?_⟩
    dsimp only [comp_apply] at tied ⊢
    rcases keeps z hz with q | ⟨none, x, q⟩ <;> rw [q]
    · exact tied
    obtain ⟨sound, G, pair, owes⟩ := tied
    have blank (r ι) : u.read r ι = .none := (sound.blank r (.inl (sound.idle none r))).2 ι
    exact ⟨{ sound with idle := nofun }, G, pair, fun _ r _ ι _ _ k => (nomatch (blank r ι).symm.trans k.read),
      fun z _ => owes.free z fun r _ ι _ _ k => nomatch (blank r ι).symm.trans k.read⟩
theorem shifts : Shifts := fun T N J loads E F h U P d c o e y l s π keep fit _ start α Y => by
  have abs := lawWith_abs (h := left loads P d c o e y h s π) Prod.fst (h' := under (sheets U) (decked loads P d c o e y h s π))
    (fun x s => (PMF.map_comp ..).trans (PMF.map_id _)) Y (((Deck.first J, False), fun _ => none, l), 0)
  have abs' := lawWith_abs (h := right loads P d c o e y h s π) Prod.fst (h' := under (sheets U) (deck T loads F J P d c o e y s π (· = h)))
    (fun x s => (PMF.map_comp ..).trans (PMF.map_id _)) Y ((Deck.first J, fun _ => none, l), 0)
  rw [← abs, ← abs', mean_map, mean_map]
  have := Adaptive.cells _ _ _ _ _ _ (left loads P d c o e y h s π) (right loads P d c o e y h s π)
    (.pure (((Deck.first J, False), fun _ => none, l), 0)) (.pure ((Deck.first J, fun _ => none, l), 0)) (·.2) (·.2) (Opened h) (Linked P o)
    (fun r => ind (¬ r.2.1.1.2 ∧ ¬ r.2.1.1.1.2.2.2.1) * inCell h.party U r.1.1 r.2.1.1.1.2.2.2.2.desk.fallen r.2.1.2.2.2)
    (fun r => ind (¬ r.2.1.1.2.2.2.1) * inCell h.party U r.1.1 r.2.1.1.2.2.2.2.desk.fallen r.2.1.2.2.2) ?_
    (fun ν x u shut r hr opens => shut ((moves_left x u r hr).2 ν opens)) ?_ (fun ν x u v => step_both keep ν x)
    (fun _ => mul_le_one' (ind_le_one _) (mul_le_one' (ind_le_one _) (U.le_one ..))) ?_ Y
  · simpa only [PMF.pure_bind] using this
  · intro r ne
    refine ⟨fun a => ne (mul_eq_zero_of_left (ind_neg fun q => q.1 a) _), fun sane => ?_⟩
    have q : lead N r.2.1.1.1.2.2.2.2.desk.fallen = h.party := by_contra fun q => ne (mul_eq_zero_of_right _ (mul_eq_zero_of_left (ind_neg q) _))
    exact .done (q ▸ (Plays.lead_mem fit.1 fit.2.1 sane.2).1) q
  · refine fun ν => Coupled.pure (.inr ⟨⟨start, (Nat.zero_le _).trans_lt fit.2.2⟩, rfl, rfl, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩,
      fun _ => Subset.rfl, fun _ n => absurd n (show ¬ 23 ≤ 21 by decide), nofun, fun _ _ _ => rfl⟩, 0, ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩,
      fun _ _ _ _ _ _ k => (nomatch k.read), fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩)
  · rintro a u v ⟨-, e₁, e₂, -, G, pair, -⟩ -
    refine ⟨e₂, ?_⟩
    dsimp only
    rw [e₁, pair.low]
    exact mul_le_mul_left (ind_mono And.right) _
end Graupel.Adaptive.Keygen.RoundsBack.Carry
namespace Graupel.Adaptive.Keygen.RoundsBack
theorem carries : Carries := Carry.carries_of Carry.links Carry.shifts
end Graupel.Adaptive.Keygen.RoundsBack
