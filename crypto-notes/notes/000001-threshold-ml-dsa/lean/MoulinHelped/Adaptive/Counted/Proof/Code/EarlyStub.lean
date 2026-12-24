-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyStub`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyMake
import MoulinHelped.Adaptive.Counted.Proof.Code.PkEngineTop
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup}

namespace Early
theorem start_made (k : Kit G) : Made (2 ^ 17 + 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo → Ev E (tuple [wt, code i, wo]) (⟨t, i, o⟩ : Ctx G) ctx0 c (2 ^ 32 + 2 ^ 9 * π + 20) :=
  ⟨_, fun E β π _ t i o wt wo h e g => ((((ev_at' .fst 1 h).comp fun _ p => (view_made k).spec E β π t _ p).two
    (ev_at' (y := ()) (p := fun _ u => u = tuple [code i, wo]) .snd 1 rfl)).as (r' := ctx0) (by
      rintro _ ⟨_, _, rfl, p, rfl⟩; exact ⟨p, ⟨⟨rfl, seat_size i⟩, e⟩, g⟩)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_slots {E : Library} {x : Ctx G} {u : Val} (h : ctx0 x u) : Ev E u (x.t.slots = 0) (sized 2)
    (ap .eq (.comp (placeCode 21) (.comp (placeCode 0) .id)) (.num 0)) 70 :=
  have : Has ctx0 x u := ⟨h⟩; (seek E u (x.t.slots = 0)).le (by decide +kernel)
theorem ctxr_made : Made (2 ^ 19) fun g => ∀ (G : Setup) E (x : Ctx G) u, ctx0 x u → Ev E u x ctxr g (77 * 2 ^ 34 + 200) :=
  ⟨_, fun G E x u h => ((ev_slots h).branch (fun _ => test_zero)
    (fun e => (ctx_made.spec G E x u ⟨h⟩).comp fun _ p => ev_plainr (ev_id p) e)
    fun e => (PkDeal.pk0_made.spec G E x u ⟨h⟩ e).comp fun u p => ev_ctxr (ev_id p.1) (((PkDeal.kept_made.spec G E x u ⟨p⟩).keep fun w q =>
      PkDeal.cxOn_made.spec G E x u w ⟨p⟩ ⟨q⟩).as fun _ q => by rw [Plan.cx_packed e]; exact q.le (by norm_num))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def outsFor (t : Task G) : ℕ := if t.receivers = ∅ then 129 * 2 ^ 36 else 31 * 2 ^ 30
end Early
open MoulinHelped.Adaptive.Code.Early

theorem memberAt_made (k : Kit G) : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    PlaysEarly β E t o (tuple [wt, code i, wo]) (t.plan.party t i) (keptAt i o) c (100 * 2 ^ 42 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => (Plays.on ((start_made k).spec E β π t i o wt wo h e g) fun u p =>
    Plays.branch (ev_slots p) (fun _ => test_zero) (Early.member_made.spec G E β ⟨t, i, o⟩ u p)
      (Engine.member_made.spec G E β ⟨t, i, o⟩ u p)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem member_made (k : Kit G) : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    PlaysEarly β E t o (tuple [wt, code i, wo]) (t.plan.party t i) (keptAt i o) c (2 ^ 53 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => ((memberAt_made k).spec E β π t i o wt wo h e g).le (by omega), Sized.out⟩
theorem outsFor_made (k : Kit G) : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i j : Party G) (o : PartyState G)
    (h : List (Event G Empty)) (κ : PrepResult G) (wt wo wh : Val), task t wt → j ∈ seats t → own t o wo → events β never h wh →
    (play (fun x _ => x.elim) h (t.plan.party t i)).1 = .done κ →
    Ev E (pair (tuple [wt, code j, wo]) wh) κ (keptAt j o) c (outsFor t + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i j o l κ wt wo wh h e g q q' => (use2 ((start_made k).spec E β π t j o wt wo h e g).inRound (ev_snd q) fun u w p p' =>
    (ev_slots p).inRound.branch (m' := outsFor t - 2 ^ 32 - 200) (m'' := outsFor t - 2 ^ 32 - 200) (fun _ => test_zero)
      (fun hk => (Early.outs_made.spec G E β ⟨t, j, o⟩ i l κ u w p hk p' q').le (by unfold walked outsFor; dsimp only; split_ifs <;> omega))
      fun hk => (Engine.outs_made.spec G E β ⟨t, j, o⟩ i l κ u w p hk p' q').le (by rw [outsFor, if_pos (Task.new_packed hk)]; omega)).le
    (by unfold outsFor; split_ifs <;> omega), Sized.out.trans (by decide +kernel)⟩
theorem padOverAt_made (G : Setup) : Made (2 ^ 14) fun c => ∀ (E : Library) [Fair G] (t : Task G) (i : Party G) (s : Finset (Party G))
    (keys : Party G → PairStreams × PairStreams) (u : Use) (ws wk : Val), seatSet s ws → (∀ j ∈ s, j ∈ seats t) → atSeats t arcs keys wk →
    Ev E (tuple [code i, ws, wk, code u]) (padOver i s keys u) vals c (33 * 2 ^ 34) :=
  ⟨_, fun E _ t i s keys u ws wk h e g => ((ev_padTo (N := 2 ^ 21) (ev_at' (y := s) (p := band t 256) (placeCode 1) 3
    (Sub.out (r := crew t 256) _ _ (many_of (seatSet_sort h h.2) fun j p => e j ((mem_sort _).1 p))))
    (ev_at' (y := i) (p := sized 257) .fst 1 ⟨rfl, seat_size i⟩) (ev_at' (placeCode 2) 5 g) (ev_at' (y := u) (p := sized 11) (placeCode 3) 7 ⟨rfl, Small.out u⟩)
    (ev_upto (by decide))).comp fun w p => ev_vals (N := 2 ^ 21) (ev_upto (by decide)) (by decide)
      (fun k l => ev_at (ev_at' (p := lower (2 ^ 21) twin) .fst 1 p) (ev_snd (upto_sized k.ok)) l) (padOver_far keys u)).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shareAt_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    Ev E (tuple [wt, code i, wo]) (t.plan.additiveShare t i o) vecP c (97 * 2 ^ 34 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => ((((start_made k).spec E β π t i o wt wo h e g).comp fun u p => ctxr_made.spec G E _ u p).comp
    fun u p => Early.share_made.spec G E ⟨t, i, o⟩ u ⟨p⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem yAt_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    Ev E (tuple [wt, code i, wo]) (t.plan.roundedShare t i o) (lower 64 (pairs 72)) c (99 * 2 ^ 34 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => ((((start_made k).spec E β π t i o wt wo h e g).comp fun u p => ctxr_made.spec G E _ u p).comp
    fun u p => Early.y_made.spec G E ⟨t, i, o⟩ u ⟨p⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem member_within (hG : G.Ok) {t : Task G} (ht : t.Ok) (i : Party G) : Within (t.plan.party t i) 30 :=
  (Engine.within t i).mono (by omega)
end MoulinHelped.Adaptive.Code
