import MoulinHelped.Adaptive.Counted.Proof.Code.LateWave
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatPack
import MoulinHelped.Adaptive.Counted.Proof.Pads
import MoulinHelped.Adaptive.Counted.Proof.TablesDrop
/-! # The pads that keep the shares of the deposit -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G}
open Pads

theorem movePads_on [Bad] (s : Finset (Party G)) (x : Use) (h : Party G) (v : Party G → Vals) :
    movePads s x h v = movePads s x h fun i => if i ∈ s then v i else 0 := by
  funext a b u
  simp only [movePads, LinearMap.coe_mk, AddHom.coe_mk, moveArc, mem_erase, mem_sdiff]
  split_ifs <;> simp_all
/-- The points at the commit point, and these points after the later move. -/
def points (z : (OutputShares × Twin × Twin) × (OutputShares × OutputShares) × Vals) : OutputShares × OutputShares :=
  let o := update (z.1.1 + z.1.2.1 • z.2.1.1) .key (cut (2944, 1280) z.2.2); (o, o + z.1.2.2 • z.2.1.2)
theorem points_made : Made (2 ^ 15) fun c => ∀ E (z : Held (Cost.both (Cost.both keep (Cost.both twin twin)) (Cost.both (Cost.both keep keep) vals))),
    Ev E z.w (points z.a) (Cost.both keep keep) c (18 * 2 ^ 39) :=
  ⟨_, fun E z => ((Ev.want (e := (points z.a).1) (r := keep) (h := by unfold points; infer_instance)).keep fun u p => ev_pair (ev_snd p)
    (call2 (f := (· + ·)) (addK.spec E) (ev_snd p) (Ev.want (e := z.a.1.2.2 • z.a.2.1.2) (r := keep)))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem lack_made (k : Kit G) : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] (t : Task G) i p (o : OutputShares × OutputShares) wt wp wo, task t wt →
    i ∈ seats t → pool p wp → Cost.both keep keep o wo →
    Ev E (pair (tuple [wt, code i, wp]) wo) (depositShare t i p o.1 - depositShare t i p o.2) vals c (29 * 2 ^ 37 + 800 * π) :=
  ⟨_, fun E β π _ t i p o wt wp wo h e h' g => by
    let by' (c : Code) : Code := .pair (.comp .fst .fst) (three (.comp (placeCode 1) .fst) (.comp (placeCode 2) .fst) (.comp c .snd))
    exact (use2 (evAfter (c' := by' .fst) (k := 23) ((term_made k).spec E β π t i p _ wt wp _ h e h' g.1) rfl)
      (evAfter (c' := by' .snd) (k := 23) ((term_made k).spec E β π t i p _ wt wp _ h e h' g.2) rfl) (less_made.spec E _ _)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem redeposit (A : Tables (G := G)) (H : Holds k) : Redeposit k := by
  unfold Holds at H
  apply Exists.intro; refine ⟨fun E β π _ D j S d w h κ share y x p e T ws wy wx wp we wT g _ ⟨a, done⟩ p₁ p₂ p₃ p₄ p₅ p₆ => ?_, ?_⟩
  · have := g.readSaid
    set u := tuple [code h, ws, wy, wx, wp, we, wT]
    have d₀ : Ev E (pair w u) d (digest β) _ _ := inferInstance
    have t₀ : Ev E (pair w u) d.task task _ _ := inferInstance
    have at' (n : ℕ) {α : Type} {r : Cost.Rep α} {a : α} (q : r a (place n u)) : Ev E (pair w u) a r _ _ := (ev_snd (x := ()) (r := same u) rfl).place n fun _ e => e ▸ q
    have Y := at' 2 p₂
    have Y₀ := Y.place 0 (r' := keep) fun _ q => q.1
    have Y₃ := Y.place 3 (r' := keep) fun _ q => q.2.2.2.2.2
    have X := at' 3 p₃
    have L : Ev E (pair w u) (y.total - y.first + x) keep _ _ := have := call2 (f := (· - ·)) (subK.spec E) Y₀ Y₃; inferInstance
    have V := (ev_pair Y₃ L).keep fun z q => evCells (f := fun i => if i ∈ d.task.holders then Patch.deposit D j d.task.afterCommit p (fun i =>
        update (κ.out i (Patch.holds D S d T e i) + zeroOn D d.task.committee i • y.first) .key (cut (2944, 1280) (share i))) (y.total - y.first + x) i else 0)
      (inferInstance : Ev E _ (holds d.task) (many seat 128) _ _).inRound fun i m => by
        have m : i.a ∈ d.task.holders := (mem_sort _).1 m
        have s : i.a ∈ seats d.task := g.mem_seats.2 (holders_sub _ m)
        have W : Ev E (pair (pair (pair w u) z) i.w) () (same w) _ _ := Early.ev_at' (.comp .fst (.comp .fst .fst)) 5 rfl
        have I := ev_snd (E := E) (v := pair (pair w u) z) i.ok
        have O := (use2 (ev_three t₀.inRound.inRound I (Part.ev (x := (T, e, i.a)) H g W (ev_pair (at' 6 p₆).inRound.inRound (ev_pair (at' 5 p₅).inRound.inRound I)) s))
          (d₀.comp (gots_made.spec G E β d)).inRound.inRound fun _ b ⟨_, _, _, e₁, q₁, ⟨e₂, _⟩, q₃⟩ q => e₁ ▸ e₂ ▸
            (outsFor_made k).spec E β π _ a i.a _ _ κ _ _ b q₁ s q₃ q (by rw [play_replies, done])).comp
          (e' := κ.out i.a _) (r' := keep) fun _ q => Early.ev_at' .snd 1 q.2.1
        have Q := call1 (points_made.spec E) (ev_pair (ev_pair O (Part.ev (drop_made k) g W I trivial))
          (ev_pair (ev_snd q).inRound ((at' 1 p₁).inRound.inRound.atParty I s)))
        exact (use2 (ev_three (inferInstance : Ev E _ d.task.afterCommit task _ _).inRound.inRound I (at' 4 p₄).inRound.inRound) Q
          fun _ b ⟨_, _, _, e₁, q₁, ⟨e₂, _⟩, q₃⟩ q => e₁ ▸ e₂ ▸ (lack_made k).spec E β π _ i.a p _ _ _ b q₁
            (by rw [Code.mem_seats, after_old]; exact mem_union_left _ m) q₃ q).as fun _ q => by rw [if_pos m, Patch.deposit, after_home]; exact q
    rw [Stored.redeposit, @movePads_on _ (Bad.of D)]
    refine (use5 (g.readFallen.out E).inRound (inferInstance : Ev E _ d.task.holders seatSet _ _) (ev_num 4 4) (at' 0 (r := seat) ⟨rfl, seat_size h⟩) V
      fun _ _ _ _ _ q₁ q₂ q₃ q₄ q₅ => q₃.1 ▸ q₄.1 ▸ letI := Bad.of D; A.2.1.spec E d.task _ .online h _ _ _ _ ((mem_fallen (F := D)).symm ▸ q₁) q₂
        (fun i m => g.mem_seats.2 (holders_sub _ m)) fun i _ => q₅.table (fun i m => by rw [if_neg fun q => m ((mem_sort _).2 q)]; exact Blank.out) i).le ?_
    rw [Early.outsFor, if_pos g.home.2.1]
    exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code
