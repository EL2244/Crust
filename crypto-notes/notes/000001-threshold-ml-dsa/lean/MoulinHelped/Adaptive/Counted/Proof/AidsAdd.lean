import MoulinHelped.Adaptive.Counted.Proof.AidsCall
/-! # What a party adds as it passes the commit point -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code.Aid
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common Simulator Safe MoulinMajority
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem join_made : Made (2 ^ 13) fun g => ∀ E (z : Held (Cost.both (Cost.both twin keep) (Cost.both vals vals))),
    Ev E z.w (z.a.1.1 • z.a.1.2 + Pi.single .pad z.a.2.1 + Pi.single .wideMask z.a.2.2) keep g (2 ^ 42 + 2 ^ 40) :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gain_made : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] [Bad] (s t : Task G) (y : Moved G) ω (j : Party G) ws wt wy wω wF,
    task s ws → task t wt → moved y wy → coinsAt s ω wω → flags G.corrupt wF → j ∈ seats s →
    Ev E (pair (pair (pair ws wt) (pair wy wω)) (pair (code j) wF)) (Moved.added { y with crew := s.holders } ω t j) keep g
      (2 ^ 42 + 2 ^ 41 + 2 ^ 11 * π) :=
  ⟨_, fun E β π _ _ s t y ω j ws wt wy wω wF hs ht hy hω hF e => by
    generalize hv : pair (pair (pair ws wt) (pair wy wω)) (pair (code j) wF) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair (pair ws wt) (pair wy wω)) (pair (code j) wF)) u c n] :
      Ev E v x r c n := hv ▸ fetch p
    have S := at' hs; have T := at' ht; have Y := at' hy; have W := at' hω; have F := at' hF
    have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩
    clear at'
    have K := use2 (S.two (W.place (r' := streams s) 2 fun _ p => p.2.2.1)) J (e := fun i => (lateOf ω.π j i, lateOf ω.π i j)) (s := atSeats s arcs)
      fun _ _ ⟨u, u', q, p, p'⟩ p'' => q ▸ p''.1 ▸ (keys_made k).spec E β π s _ j u u' p p' e
    have P := ev_pad J (ev (s.holders \ G.corrupt)) K (fun i g => mem_seats.2 (mem_union_left _ (holders_sub _ (mem_sdiff.1 g).1)))
      ((card_le_card (sdiff_subset.trans (holders_sub _))).trans (card_old S.ok))
    have L := use2 (T.two J) F fun _ w ⟨u, u', q, p, p'⟩ p'' => q ▸ (leads_made G).spec k E β π t j u u' w (Sub.out _ _ p) p' p''
    have M := evIte (d := inferInstance) (ev (t.attempts ≠ 0)) (fun _ => Ev.blank (x := (0 : Vals)) (r := vals)) fun _ => evIte (d := inferInstance) L
      (fun _ => Y.place (y := y.own) 2 fun _ p => p.2.2.1) fun _ =>
        (atSeats.get (s := fun v => vals (wideOf v)) (W.place 1 fun _ p => p.2.1.1) J e).as (e' := wideOf (ω.wide j)) fun _ => id
    refine (evIte (ev (t.receivers ≠ ∅)) (fun _ => Ev.blank) fun _ => (ev_pair (ev_pair (ev_zAt (ev t.committee) (ev (G.point j)) F)
      (Y.place (y := y.total) 0 fun _ p => p.1)) (ev_pair P M)).comp fun u p => join_made.spec E ⟨_, u, p⟩).le ?_
    clear M L P K J F W Y T S
    (try simp only [wd_eq, Code.sizes]); omega, Sized.out.trans (by decide +kernel)⟩
theorem adding_made : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] (I : SessionId G) e wI we wF, rid I wI → entered β e we →
    flags G.corrupt wF → e.party ∈ seats I.1 →
    Cost.Ex E δ (notePort β φ) (tuple [wI, we, wF]) (Stored.adding I e) (entered β) c (2 ^ 43 + 2 ^ 12 * π + 2 * φ.sec) :=
  ⟨_, fun E β π _ δ φ _ I e wI we wF hI he hF m => by
    rw [tuple3]
    generalize hv : pair wI (pair we (pair wF (num 0))) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair wI (pair we (pair wF (num 0)))) u c n] : Ev E v x r c n := hv ▸ fetch p
    have N := at' hI; have X := at' he; have F := at' hF
    clear at'
    have last (y : Held (moved (G := G))) (ω : Held (coinsAt I.1)) (u u') : Ev E (pair (pair (pair (pair v u) y.w) u') ω.w)
        { e with out := e.out + Moved.added { y.a with crew := I.1.holders } ω.a e.transcript.task e.party } (entered β) _ _ :=
      have X := X.inRound (s := u) |>.inRound (s := y.w) |>.inRound (s := u') |>.inRound (s := ω.w)
      have J := X.place (y := e.party) 0 fun _ p => p.2.1
      have D := X.place (y := e.transcript) 1 fun _ p => p.2.2.1
      ev_six J D (X.place (y := e.runNo) 2 fun _ p => p.2.2.2.1) (X.place (y := e.keyNo) 3 fun _ p => p.2.2.2.2.1)
        (X.place (y := e.revealed) 4 fun _ p => p.2.2.2.2.2.1) (call2 (f := (· + ·)) (addK.spec E) (X.place (y := e.out) 5 fun _ p => p.2.2.2.2.2.2)
          (use2 (((N.comp (e' := I.1) fun u p => evAt .fst p.2.2 rfl).inRound.inRound.inRound.inRound.two (ev e.transcript.task)).two
            ((fetch y.ok).two (ev_snd ω.ok))) (J.two F.inRound.inRound.inRound.inRound) (by
              rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, rfl, p₂, p₃⟩ ⟨_, _, rfl, ⟨rfl, -⟩, p₄⟩
              exact (gain_made k).spec E β π _ _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ m)))
        fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨he.1, g₀, g₁, g₂, g₃, g₄, g₅⟩
    refine exLe (exBind (ex_marked (X.place (y := e.runNo) 2 fun _ p => p.2.2.2.1)) fun o => Chain.Ex.some (ev_snd o.ok)
      (fun q => by rw [q]; exact exPure X.inRound) fun y wy q py => by
        rw [q]
        exact exBind (ex_coins N.inRound.inRound) fun o' => Chain.Ex.some (ev_snd o'.ok) (fun q => by rw [q]; exact exPure X.inRound.inRound.inRound)
          fun ω wω q pω => by rw [q]; exact exPure (last ⟨y, wy, py⟩ ⟨ω, wω, pω⟩ _ _)) ?_
    clear last
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Aid
