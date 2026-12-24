import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Ends
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries
/-! # The layer over the code of h, above a host below: whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View Draw Padded Halves Public Stream honest handed lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Graupel.Keygen.Links (Tools Seat Order Message Peer)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open RoundsBack (Tapes sheets posed primed exacted)
open scoped ENNReal
open Back.Gather (Low low known)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {U : Back.Under T N F}
  {Pb : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {Y : Tapes} {P : Stand} {α β : Type}

/-! ## The other calls -/
/-- Both games run one program, which takes no entry out of the tables, and they keep their states. -/
theorem same_run {γ : Type} (p : RoundsBack.Lower Λ T N F α) {f : α → γ × Desk Λ × Back.Lone} {f' : α → γ × Desk Λ} {u v} {t : Notes Λ × Low U}
    (rel : Rel T N h U P (Y h).1 (u, t) (v, t)) (grows : ∀ r ∈ (lawWith (sheets U) p t).support, ∀ z y, t.1 z = some y → r.2.1 z = some y)
    (e : ∀ a, (f a).1 = (f' a).1 ∧ (f a).2 = u ∧ (f' a).2 = v) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel T N h U P (Y h).1 (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (sheets U) (f <$> p) t) (lawWith (sheets U) (f' <$> p) t) := by
  rw [lawWith_map, lawWith_map]
  refine map_same _ fun r hr => ⟨(e _).1, rfl, ?_⟩
  dsimp only
  rw [(e _).2.1, (e _).2.2]
  exact rel.2.holds (grows r hr)
theorem lower_grows (p : Below T N F α) (t : Notes Λ × Low U) :
    ∀ r ∈ (lawWith (sheets U) (RoundsBack.lower N p) t).support, ∀ z y, t.1 z = some y → r.2.1 z = some y := fun r hr => by
  rw [show t = (t.1, t.2) from rfl, law_lower] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact fun _ _ => id
theorem read_grows (Pb : Public) (x) (t : Notes Λ × Low U) :
    ∀ r ∈ (lawWith (sheets U) (note (.read x)) t).support, ∀ z y, t.1 z = some y → r.2.1 z = some y := fun r hr => by
  rw [show t = (t.1, t.2) from rfl, show (note (.read x) : RoundsBack.Lower Λ T N F _) = up T N F Pb (note (.read x)) from rfl, law_up] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact (holds_law (p := note (.read x)) (Near.call trivial) _ y hy).2
theorem step_other (x) (a : ∀ i r, x ≠ .inl (.order i r)) (a' : ∀ j, x ≠ .inl (.fall j)) {u v}
    (rel : Rel (Λ := Λ) T N h U P (Y h).1 u v) :
    Step (loads := loads) (Pb := Pb) (d := d) (b := b) (o := o) (e := e) (P := P) (Y := Y) (h := h) x u v := by
  have rel' := rel
  obtain ⟨⟨k', n, z, C⟩, _⟩ := u
  obtain ⟨k, t, l⟩ := v
  obtain ⟨rfl, tied⟩ := rel
  obtain ⟨x', y, L, rfl, pts⟩ := tied.cover
  dsimp only at tied pts rel'
  obtain rfl : n = k.named := tied.named
  unfold Step under
  dsimp only
  rw [posed_lone, priming_other _ a]
  rcases x with (x | x | x | ⟨i, r⟩ | j | x | ⟨j, w⟩) | σ <;> rw [serving, RoundsBack.middle]
  · have op : Open Λ T N F (veiled h k x' y L).seats x ↔ Open Λ T N F k.seats x := by
      cases x <;> simp only [Open, veiled_seats, veil_round]
    by_cases q : Open Λ T N F k.seats x
    swap
    · rw [if_neg q, if_neg (mt op.1 q)]; exact Coupled.map (Coupled.pure ⟨rfl, rel'⟩)
    rw [if_pos q, if_pos (op.2 q)]
    have one : (naming h (veiled h k x' y L) (.inl (.inl (.move x)))).serve (lone h Pb d b o) (k.named, z, C) =
        (·, k.named, z, C) <$> RoundsBack.lower N (pass T N F x) := by
      rcases x with x | ⟨i, r, x⟩ | i | ⟨_, x⟩
      exacts [(serve_call ..).trans (via_map ..), (serve_call ..).trans (via_map ..), q.elim, x.elim]
    rw [via_map, serve_map, solo', via_call, one, Functor.map_map, Functor.map_map]
    exact Coupled.map (same_run _ rel' (lower_grows _ _) fun _ => ⟨rfl, rfl, rfl⟩)
  · erw [via_map, serve_map, solo', via_call, serve_call]
    erw [show lone h Pb d b o (.inl (.inl (.stream x))) (k.named, z, C) = (·, k.named, z, C) <$> RoundsBack.lower N (relay T N F Pb (.inr x)) from
      via_map .., Functor.map_map, Functor.map_map]
    exact Coupled.map (same_run _ rel' (lower_grows _ _) fun _ => ⟨rfl, rfl, rfl⟩)
  · erw [via_map, serve_map, note, via_call, serve_call, Functor.map_map, Functor.map_map]
    exact Coupled.map (same_run (note (.read (.inl x))) rel' (read_grows Pb _ _) fun _ => ⟨rfl, rfl, rfl⟩)
  · exact absurd rfl (a i r)
  · exact absurd rfl (a' j)
  · by_cases s : Shown k.fallen x
    · rw [if_pos s, if_pos (show Shown (veiled h k x' y L).fallen x from s)]
      erw [via_map, serve_map, note, via_call, serve_call, Functor.map_map, Functor.map_map]
      exact Coupled.map (same_run (note (.read (.inr x))) rel' (read_grows Pb _ _) fun _ => ⟨rfl, rfl, rfl⟩)
    · rw [if_neg s, if_neg (show ¬ Shown (veiled h k x' y L).fallen x from s)]; exact Coupled.map (Coupled.pure ⟨rfl, rel'⟩)
  · refine Coupled.map (Coupled.pure ⟨rfl, rfl, ?_⟩)
    by_cases q : ¬ false = true ∧ j ∈ honest N k.fallen ∧ j ≠ h ∧ (k.seats j).round = 21
    swap
    · rw [seated, seated, if_neg q, if_neg (by rwa [veiled_seats, veil_round])]; exact tied
    have ne : ¬ h = j := fun m => q.2.2.1 m.symm
    have := tied_enter (m := k.named) tied pts (· = j) (fun _ => w) (by rintro _ rfl; exact q.2.2.2) (if_neg ne ▸ rfl)
    rw [if_neg ne, entered_one, veiled_one, if_neg q.2.2.1] at this
    rw [seated, seated, if_pos q, if_pos (by rwa [veiled_seats, veil_round])]
    exact this
  · rcases q : k.named with _ | _
    swap
    · rw [if_pos rfl, if_pos (show (veiled h k x' y L).named = true from q)]
      exact Coupled.map (Coupled.pure ⟨rfl, rfl, q ▸ tied⟩)
    rw [if_neg (show ¬ (veiled h k x' y L, false, z, C).1.named = true from fun s => nomatch q.symm.trans s), if_pos Bool.false_ne_true,
      if_neg Bool.false_ne_true]
    refine Coupled.map (Coupled.pure ⟨rfl, rfl, ?_⟩)
    have := tied_enter (m := true) tied pts (· = h) (fun _ => handed N (Keygen.others N h) σ d.whole h) (by rintro _ rfl; exact tied.order.waits q)
      (if_pos rfl ▸ ⟨q, rfl⟩)
    rw [if_pos rfl, entered_one, veiled_one, if_pos rfl] at this
    exact this

/-! ## The fallen parties below -/
/-- A call that is no fall. -/
def Safe : (After.Call After.ideal F T N ⊕ Stream) ⊕ Note Λ → Prop | .inl (.inl (.inl (.inl (.corrupt _)))) => False | _ => True
theorem safe_law {p : RoundsBack.Lower Λ T N F α} (hp : Calm Safe p) (t) :
    ∀ r ∈ (lawWith (sheets U) p t).support, U.fallen r.2.2.2 = U.fallen t.2.2 := by
  induction p generalizing t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) t r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih y.1 (hp.2 _) y.2 r hb).trans ?_
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases x with (x | x) | x
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
      exact Back.Gather.Carry.calm_left (by rintro i rfl; exact hp.1) hw
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
      exact Back.Gather.Carry.calm_right hw
    · rcases x with z | _ | _ | _ <;> simp only [noting] at hu
      · cases q : t.1 z <;> rw [q] at hu
        · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
          exact congrArg (fun l : Low U => U.fallen l.2) (mem_lawWith_sample.1 hw).2
        · rw [mem_lawWith_pure.1 hu]
      all_goals rw [mem_lawWith_pure.1 hu]
theorem safe_relay (z) : Calm (Safe (Λ := Λ)) (RoundsBack.lower N (relay T N F Pb z)) := by
  rcases z with z | (ω | ω | ω)
  · exact ⟨trivial, fun _ => trivial⟩
  all_goals simp only [relay]; split_ifs; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem safe_up (p : Base Λ α) : Calm Safe (up T N F Pb p) :=
  calm_via (fun z => by rcases z with z | z; exacts [safe_relay z, ⟨trivial, fun _ => trivial⟩]) p
theorem fallen_kept (x) {v : Desk Λ × Notes Λ × Low U} (fell : U.fallen v.2.2.2 = v.1.fallen) :
    ∀ r ∈ (under (sheets U) (RoundsBack.middle h loads Pb d b o e Y P) x v).support, U.fallen r.2.2.2.2 = r.2.1.fallen := fun r hr => by
  obtain ⟨k, t⟩ := v
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have go {p : RoundsBack.Lower Λ T N F (RoundsBack.Asked.Ans x × Desk Λ)} (a : Calm Safe p) (a' : Leaves (·.2.fallen = k.fallen) p)
      (m : w ∈ (lawWith (sheets U) p t).support) : U.fallen w.2.2.2 = w.1.2.fallen :=
    ((safe_law a t w m).trans fell).trans (lawWith_leaves a' t w m).symm
  rcases x with (x | x | x | ⟨i, r⟩ | j | x | ⟨j, u⟩) | σ
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle]
    · refine calm_map _ (Near.ite (fun a => ?_) fun _ => trivial)
      cases x <;> first | exact a.elim | exact ⟨trivial, fun _ => trivial⟩
    · exact leaves_map (leaves_all _) fun _ _ => rfl
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle]
    exacts [calm_map _ (safe_relay _), leaves_map (leaves_all _) fun _ _ => rfl]
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle]
    exacts [⟨trivial, fun _ => trivial⟩, fun _ => rfl]
  · rw [middle_eq k i r k] at hw
    refine go (Near.seq (safe_up _) fun _ => Near.seq (safe_up _) fun u => calm_map _ ?_) (leaves_seq (leaves_all _) fun _ _ =>
      leaves_seq (P := fun u => u.2.1.fallen = k.fallen) (Keygen.Links.Trim.leaves_via ?_ _) fun u a => leaves_map (leaves_all _) fun _ _ => ?_) hw
    · cases u.2.2.2; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
    · refine leaves_ite rfl (leaves_seq (leaves_all _) fun z _ => ?_)
      have same : (settle N h k i r z).2.2.fallen = k.fallen := by unfold settle; split_ifs <;> rfl
      unfold midTail
      dsimp only
      split
      · exact leaves_ite same (leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => same)
      · refine leaves_ite same (leaves_ite ?_ ?_) <;> refine leaves_seq (leaves_all _) fun _ _ => ?_ <;>
          exact leaves_ite (leaves_seq (leaves_all _) fun _ _ => same) same
      · exact same
    · obtain ⟨_ | m, k'⟩ := u
      · exact a
      · simp only [post]; split_ifs <;> exact a
  · rw [RoundsBack.middle] at hw
    dsimp only at hw
    by_cases q : N ≤ j.val ∨ j = h
    · rw [if_pos q] at hw; rw [mem_lawWith_pure.1 hw]; exact fell
    rw [if_neg q] at hw
    obtain ⟨g, hg, hw⟩ := mem_lawWith_seq.1 hw
    rw [show t = (t.1, t.2) from rfl, law_lower, Back.Gather.law_pass, PMF.map_comp] at hg
    obtain ⟨⟨_ | u, l'⟩, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hg <;> have f := (U.falls j _ _ hu).2
    · rw [mem_lawWith_pure.1 hw]; exact f.trans fell
    · obtain ⟨s, hs, hw⟩ := mem_lawWith_seq.1 hw
      rw [← shows_via (relay T N F Pb)] at hs
      rw [mem_lawWith_pure.1 hw]
      exact ((safe_law (safe_up _) _ s hs).trans f).trans (congrArg (insert j) fell)
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle] <;> split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial, fun _ => rfl, rfl]
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle]
    exacts [trivial, rfl]
  · refine go ?_ ?_ hw <;> rw [RoundsBack.middle] <;> split_ifs
    exacts [trivial, trivial, rfl, rfl]
theorem with_right {R : α → β → Prop} {I : β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) (i : ∀ b ∈ q.support, I b) :
    Coupled (fun a b => R a b ∧ I b) 1 0 p q := fun G G' one le =>
  (c G (fun b => if I b then G' b else ⊤) one fun a b r => by split_ifs with m; exacts [le a b ⟨r, m⟩, le_top]).trans_eq
    (by rw [mean_congr q fun b hb => if_pos (i b hb)])
theorem tied_first (f x) (a) : Tied T N h f (RoundsBack.standing a x) (.start Λ, ∅, none) (.start Λ) (false, 0, .start f x 0, ∅, none) fun _ => none := by
  refine ⟨notMem_empty h, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, nofun, fun j e => by simp [Desk.start, Seat.blank] at e,
      nofun, fun _ _ => nofun, by simp [Desk.start], fun _ => Subset.rfl, fun _ _ => nofun⟩,
    ⟨0, 0, fun _ => none, ?_, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ => rfl, fun _ e => by simp [Desk.start, Seat.blank] at e, fun _ => rfl, nofun⟩,
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, nofun, fun e => by simp [Desk.start, Seat.blank] at e, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun, nofun⟩,
    rfl, nofun⟩
  refine congrArg (fun s => ({ Desk.start Λ with seats := s } : Desk Λ)) (funext fun j => ?_)
  unfold veil; split_ifs <;> rfl
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
namespace Graupel.Adaptive.Keygen.RoundsBack
open Common Wire.Hide.Veil
theorem masks : Masks := fun Λ T N h loads E F U P d b o y l hU fit zero none e x Y => by
  have run := Keygen.Whole.Mirror.run (h := under (sheets U) (posed h loads P d b o e y))
    (h' := under (sheets U) (middle h loads P d b o e y (standing (y h).2 x))) (Lost := fun _ => False)
    (Rel := fun u v => Rel T N h U (standing (y h).2 x) (y h).1 u v ∧ U.fallen v.2.2.2 = v.1.fallen) (fun _ _ => False.elim) (fun z u v r => by
      refine (with_right (show Wire.Hide.Veil.Step z u v from ?_) (fallen_kept z r.2)).mono (fun _ _ a => .inr ⟨a.1.1, a.1.2, a.2⟩) le_rfl le_rfl
      by_cases a : ∃ i q, z = .inl (.order i q)
      · obtain ⟨i, q, rfl⟩ := a; exact step_order hU zero fit rfl rfl i q r.1
      by_cases a' : ∃ j, z = .inl (.fall j)
      · obtain ⟨j, rfl⟩ := a'; exact step_fall j r.1 r.2
      · exact step_other z (fun i q m => a ⟨i, q, m⟩) (fun j m => a' ⟨j, m⟩) r.1) Y
    (s := ((.start Λ, false, .start (y h).1 x 0, ∅), fun _ => .none, l)) (t := (.start Λ, fun _ => .none, l)) ⟨⟨rfl, tied_first ..⟩, none⟩
  refine (run _ _ (fun _ => U.le_one ..) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro r r' (a | ⟨a, ⟨t, tied⟩, -⟩)
  · exact a.elim
  obtain ⟨x', y', L, cover, -⟩ := tied.cover
  rw [a, t, cover, kept, Back.Gather.inCell]
  split_ifs with m
  · exact ((congrArg (· * _) (ind_pos m)).trans (one_mul _)).ge
  · rw [U.spoilt]; exact zero_le
end Graupel.Adaptive.Keygen.RoundsBack
