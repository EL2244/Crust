import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGameFeed
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreKeyFine
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinHelped.Sealed.OnBytes.Core (take_pass second)
variable (hG : G.Ok) (td : Tidy d z) {root : Root G} {p : Base G}
include hG td
/-- The runs of all honest parties of a task start. -/
theorem game_start {t : Task G} (ok : t.Ok) (held : ∀ j ∈ t.parties \ G.corrupt, (z.2.share t j).isSome) (known : ∀ k ∈ keyIn t, k ∈ d.stored)
    (room : z.1.runs.length + min G.n 256 ≤ G.maxRuns ∧ leaders z.1 t.cap.1 < t.cap.2) : ∃ res new d',
    rights g ((honest (everyone t)).mapM fun j => (fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t)) (d, z, u, used) =
      .pure (res, d', ({ z.1 with runs := z.1.runs ++ new }, z.2), u, used) ∧
    Tidy d' ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧ d'.sids = d.sids ∧ new.length ≤ min G.n 256 ∧
    (∀ k, leaders { z.1 with runs := z.1.runs ++ new } k ≤ leaders z.1 k + if k = t.cap.1 then 1 else 0) ∧
    (∀ j c, res.lookup j = some (.inl c) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    ∀ j ∈ everyone t \ G.corrupt, ∃ c, res.lookup j = some (.inl c) := by
  have len : (honest (everyone t)).length ≤ min G.n 256 := by
    rw [honest, length_sort]
    refine le_min ((card_le_univ _).trans_eq (Fintype.card_fin _)) ((card_le_card sdiff_subset).trans ((card_union_le ..).trans ?_))
    have a := (card_le_card ok.1).trans (Packed.card_on_le hG _)
    have b : #t.receivers ≤ 128 := by cases t <;> first | exact Packed.card_on_le hG _ | exact Nat.zero_le _
    omega
  obtain ⟨res, new, d', e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := starts_low (g := g) (u := u) (used := used) ok (honest (everyone t)) (sort_nodup ..) (fun j m => by
      have m := (mem_sort _).1 m
      refine ⟨m, ?_⟩
      by_cases c : j ∈ t.parties
      · exact held j (mem_sdiff.2 ⟨c, (mem_sdiff.1 m).2⟩)
      · cases t <;> simp [State.share, c]) td known ⟨by omega, fun _ => room.2⟩
  exact ⟨res, new, d', e₁, e₂, e₃, e₄ ▸ len, fun k => (e₅ k).trans (by split_ifs with a b <;> first | omega | exact (b a.2).elim), e₆, fun j m => e₇ j ((mem_sort _).2 m)⟩
variable (st : Seated o)
include st
/-- The reply to round 1. -/
theorem game_first {no rounds} {b : Bool} (eb : b = !isBatch o.t) (rt : root o.x.i = .inl no) (below : ∀ j c, root j = .inl c → c < z.1.runs.length)
    (fresh : z.1.runs[no]? = some (freshRun o.x.i o.t)) (tb : Both.Tabled g z o.t root o.x.rid) (sid : ∀ x ∈ d.sids.lookup o.x.rid, x = (o.t, root))
    {named : Names G} (nm : named = fun j => if isBatch o.t ∧ j ∈ G.corrupt then some (lined g K o j) else none) : ∃ y d' z',
    rights g (deed (.reply no (firstOf root o.x.rid) ⟨named, 0, ∅⟩ (some (o.x, o.x.rid, b)))) (d, z, u, used) =
      .pure ((y, none), d', z', u, if b then (o.x.i, o.x.s, o.x.rid) :: used else used) ∧ bodyOf y = dealtAt W g K o ∧
    Moved (some no) none z z' ∧ Tidy d' z' ∧ z'.2 = z.2 ∧ d'.sids = (o.x.rid, o.t, root) :: d.sids ∧ Both.Tabled g z' o.t root o.x.rid ∧
    (∀ I, I ≠ sidOf o.t root o.x.rid → z'.1.tables.lookup I = z.1.tables.lookup I) ∧
    if isBatch o.t then Mirror z' (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) ⟨no, rounds, none, false, none, 0⟩ (runAt W g K o []).2
    else Dealt g o z' root ⟨no, rounds, none, false, none, 0⟩ := by
  obtain ⟨ok, mem, hi⟩ := st
  let σ : Streams G := if isBatch o.t then streams g K o else early g o.x.i o.x.rid
  let σ' : Streams G := if isBatch o.t then lined g K o else early g o.x.i o.x.rid
  let a₀ : Batch G := ⟨o.x.i, ⟨o.t, [{}]⟩, ⟨σ, 0, 0⟩, [], none, none⟩
  obtain ⟨s, k, q, e₁, e₂⟩ : ∃ s k, second o.t o.x.i = .send s k ∧ s.body a₀.own = dealtAt W g K o ∧
      (if isBatch o.t then (runAt W g K o []).2 else (keyRun g o (early g o.x.i o.x.rid) []).2.1) = { batch := some (Sessions.next a₀ a₀.own (.send s k)) } := by
    by_cases bt : isBatch o.t
    · obtain ⟨tags, e⟩ := OnBytes.Core.begin_eval (D := formOf W) (o := ora g) (κ := OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid)
        (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (c := 0) (admits bt ok mem)
      have e' : runAt W g K o [] = _ := (run_batch bt).trans e
      rw [← streams_batch bt] at e'
      obtain ⟨bd, sn⟩ := sent_nil (W := W) (g := g) (K := K) ok mem
      rw [dealt_batch bt, msgAt, if_pos bt]; rw [e'] at sn ⊢
      simp only [a₀, σ, if_pos bt]
      change ∃ s k, OnBytes.Core.dealSteps o.t o.x.i = _ ∧ _
      generalize OnBytes.Core.dealSteps o.t o.x.i = q at *
      cases q <;> first | exact ⟨_, _, rfl, rfl, rfl⟩ | cases sn
    · obtain ⟨k, e⟩ := party_deal (i := o.x.i) bt
      refine ⟨_, k, e, ?_, ?_⟩
      · rw [dealt_key bt]; simp only [a₀, σ, if_neg bt]
      · rw [if_neg bt]; simp only [keyRun, eval_dealt, a₀, σ, if_neg bt]; rw [show second o.t o.x.i = _ from e]; rfl
  have db : s.body ⟨σ', 0, 0⟩ = s.body a₀.own := by
    by_cases bt : isBatch o.t
    · have df := OnBytes.Core.deaf_deal (i := o.x.i) (t := o.t) (let ⟨S, key, n, _, _, e, _⟩ := OnBytes.Core.after_batched (isBatch_iff.symm.trans bt); ⟨S, key, n, e⟩)
      rw [show OnBytes.Core.dealSteps o.t o.x.i = _ from q] at df
      exact df.1 a₀.own σ' (by simp only [a₀, σ, σ', if_pos bt]; exact off_lined bt)
    · simp only [a₀, σ, σ', if_neg bt]
  have lt := (List.getElem?_eq_some_iff.1 fresh).1
  let pr : Private G := ⟨named, 0, ∅⟩
  have e₀ : z.1.late Task.plan (.reply no (firstOf root o.x.rid) pr) = z.1 := late_same fresh (.inl (by simp [freshRun]))
  have hr : z.1.hears no (firstOf root o.x.rid) pr = some (.inr (.send s k)) := by
    simp only [World.hears, fresh, Option.bind_eq_bind, Option.bind_some]
    obtain ⟨k₀, e₀, e₁⟩ : ∃ k₀, (o.t.plan.party o.t o.x.i).cont = some k₀ ∧ ∀ r l, k₀ r l = second o.t o.x.i := ⟨_, rfl, fun _ _ => rfl⟩
    rw [take_pass (a := freshRun o.x.i o.t) (s := {}) (b := {}) e₀ rfl nofun (fun _ m => by simp at m), e₁, q]
    exact congrArg some (if_neg fun u => u.2 ⟨rt, below⟩)
  have sd : (⟨o.t, [firstOf root o.x.rid]⟩ : Transcript G).sid = some (sidOf o.t root o.x.rid) := rfl
  have bl : Sessions.Below z.1.runs.length (sidOf o.t root o.x.rid) := fun j c e => by
    simp only [sidOf] at e; split_ifs at e; exact below j c (Option.some.inj e)
  obtain ⟨T, w₁, tT, w₁e, tl, others, tbl, d₁⟩ : ∃ T w₁, (∀ a b, if isBatch o.t then Shut (pairOf a b) →
        let y := base g (.streams (cellAt g (.key o.x.rid (pairOf a b))) (nums none ∅ a b)); T a b = if a < b then update y .online (cellAt g (.lane o.x.rid (a, b))) else y
        else T a b = extraAt g (.flow o.x.rid a b)) ∧
      w₁ = { z.1 with tables := w₁.tables } ∧ w₁.tables.lookup (sidOf o.t root o.x.rid) = some T ∧
      ((∀ I, I ≠ sidOf o.t root o.x.rid → w₁.tables.lookup I = z.1.tables.lookup I) ∧ ∀ I T, z.1.tables.lookup I = some T → w₁.tables.lookup I = some T) ∧
      (∀ x ∈ w₁.tables, Sessions.Below z.1.runs.length x.1) ∧
      fixed g (z.1.drawn (coded (fed false (u, used) (some (o.x, o.x.rid, b)))) ⟨o.t, [firstOf root o.x.rid]⟩ z.2) = .pure (w₁, z.2) := by
    simp only [World.drawn, sd]
    rcases v : z.1.tables.lookup (sidOf o.t root o.x.rid) with _ | T
    · let T : Table G := fun a c => if b then extraAt g (.flow o.x.rid a c) else
        let y := if Shut (pairOf a c) then base g (.streams (cellAt g (.key o.x.rid (pairOf a c))) (nums none ∅ a c)) else cellAt g (.streams o.x.rid a c)
        if a < c then update y .online (cellAt g (.lane o.x.rid (a, c))) else y
      refine ⟨T, { z.1 with tables := (sidOf o.t root o.x.rid, T) :: z.1.tables }, fun a c => ?_, rfl, by simp,
        ⟨fun I n => by rw [List.lookup_cons, beq_false_of_ne n], fun I T' c => OnBytes.Core.lookup_new v c⟩,
        fun x mx => (List.mem_cons.1 mx).elim (fun e => e ▸ bl) (td.tables x), ?_⟩
      · by_cases bt : isBatch o.t <;> simp only [T, eb, bt] <;> simp +contextual
      · rw [if_neg (by simp)]
        show fixed g ((_ <$> each _ _) >>= _) = _
        rw [bind_map_left, fixed_bind, fixed_each' (v := T) fun a => fixed_each' fun c => by
          simp only [T, Bool.false_eq_true, false_or]; split_ifs <;> first | rfl | contradiction, PMF.pure_bind]; rfl
    · exact ⟨T, z.1, tb T v, rfl, v, ⟨fun _ _ => rfl, fun _ _ => id⟩, td.tables, rfl⟩
  let a' := heard (freshRun o.x.i o.t) (firstOf root o.x.rid) pr 0
  have un (j) (c : ¬ (isBatch o.t ∧ j ∈ G.corrupt)) : a'.own.1.named j = none := by simp [a', heard, freshRun, pr, nm, c]
  have ow (w : World G) (c : w.tables = w₁.tables) (b : PrepRun G) (e₁ : b.transcript = a'.transcript) (e₂ : b.own = a'.own) (e₃ : b.party = o.x.i) :
      w.own b = ⟨σ', 0, 0⟩ := by
    rw [own_eq (I := sidOf o.t root o.x.rid) (by rw [e₁]; rfl) (c ▸ tl)]
    simp only [ownWith, e₂, e₃, PartyState.mk.injEq]
    refine ⟨funext fun j => ?_, ?_, rfl⟩
    · have t₁ := tT o.x.i j; have t₂ := tT j o.x.i
      by_cases bt : isBatch o.t
      · by_cases c : j ∈ G.corrupt
        · simp [a', heard, freshRun, pr, nm, c, bt, σ']
        · have sh : Shut (pairOf o.x.i j) := by rcases le_total o.x.i j with v | v <;> simp [Shut, pairOf, v, hi, c]
          have nc : ¬ (o.x.i ∈ G.corrupt ∨ j ∈ G.corrupt) := fun v => v.elim hi c
          rw [if_pos bt] at t₁ t₂
          rw [un j fun v => c v.2, Option.getD_none, if_neg c, t₁ sh, t₂ (pair_swap o.x.i j ▸ sh)]
          simp only [σ', if_pos bt]
          unfold lined OnBytes.Core.lined OnBytes.Core.streams OnBytes.Core.runKey; rw [if_neg c, if_neg nc, Sessions.pair_swap j o.x.i]; rfl
      · rw [if_neg bt] at t₁ t₂
        rw [un j fun v => bt v.1, Option.getD_none, t₁, t₂]; simp only [σ', if_neg bt, early]
    · simp only [a', heard, freshRun]; unfold Task.receives; split_ifs <;> first | rfl | (funext b j x; simp [pr])
  have m := reply_move (g := g) (u := u) (used := used) (x := (o.x, o.x.rid, b)) e₀ fresh hr d₁ (fun c => by cases c.1) (fun _ => rfl)
    (y := .sent (s.body a₀.own)) (w := w₁.flown no a' s k) (s := z.2) (by rw [settle_fly]; erw [ow w₁ rfl a' rfl rfl rfl, db]; rfl)
  have rs : w₁.runs = z.1.runs := by rw [w₁e]
  have runs : (w₁.flown no a' s k).runs = z.1.runs.set no { a' with wait := some k, log := (s, s.body (w₁.own a')) :: a'.log } := by simp only [World.flown, rs]
  have mi : Mirror (w₁.flown no a' s k, z.2) (firstOf root o.x.rid) o.t σ' (fun _ => False) ⟨no, rounds, none, false, none, 0⟩
      { batch := some (Sessions.next a₀ a₀.own (.send s k)) } :=
    ⟨rfl, { a' with wait := some k, log := (s, s.body (w₁.own a')) :: a'.log }, by simp [runs, lt], rfl, rfl, by simp only [ow w₁ rfl a' rfl rfl rfl, db]; rfl, rfl,
      ow _ rfl _ rfl rfl rfl, by show ((some (sidOf o.t root o.x.rid)).bind (w₁.tables.lookup ·)).isSome; simp [tl]⟩
  refine ⟨.sent (s.body a₀.own), { d with rids := (no, o.x.rid) :: d.rids, sids := (o.x.rid, o.t, root) :: d.sids }, (w₁.flown no a' s k, z.2),
    (deed_first td fresh sid m).trans (by cases b <;> rfl), e₁, ⟨⟨by simp [runs], leaders_set fresh runs rfl rfl, fun e n => by
      rw [runs]; exact List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl, ?_, List.Subset.refl _, others.2⟩, rfl⟩,
    td.set fresh runs (fun j c => un j fun v => c v.2) rfl (fun I e => by cases sd.symm.trans e; exact bl) tbl (by rw [World.flown, w₁e]; exact td.passed)
      (by simp [a', heard, freshRun, firstOf]) fun n v => by rw [List.lookup_cons, beq_false_of_ne v], rfl, rfl, fun T' c => by cases tl.symm.trans c; exact tT, others.1, ?_⟩
  · simp only [World.flown]; rw [w₁e]; split_ifs
    exacts [List.subset_cons_self _ _, List.Subset.refl _]
  · split_ifs at e₂ ⊢ with bt
    · rw [e₂]; simpa only [σ', if_pos bt] using mi
    · refine ⟨by rw [e₂]; exact (copy_iff (t := o.t) (spent := fun _ => False) rfl rfl).2 (by simpa only [σ', σ, a₀, Sessions.next, if_neg bt] using mi), fun a ha => ?_⟩
      simp only [runs, List.getElem?_set_self lt, Option.mem_def, Option.some.injEq] at ha
      subst ha; exact funext fun j => un j fun v => bt v.1
/-- End before the commit point. -/
theorem game_abort (bt : isBatch o.t) (mi : Mirror z (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) p (runAt W g K o H).2) (s : Sent W g K o H)
    (early : H.length + 1 < OnBytes.Core.lockAt o.t) : ∃ dith z', rights g (deed (.abort p.no)) (d, z, u, used) =
      .pure (.disclosed (lined g K o) dith, d, z', u, used) ∧ Moved (some p.no) none z z' ∧ Tidy d z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  have ad := admits bt st.ok st.mem
  rw [run_batch bt] at mi; rw [sent_batch bt] at s
  have fl : (flat H).length = H.length := List.length_map _
  obtain ⟨st₁, st₂, -⟩ := s.stage ad
  have h0 : (batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)).2.phases 0 = none := by simpa using mt st₁.1 (by omega)
  obtain ⟨a, hb, seat, task, ea, -⟩ := s.fine ad
  obtain ⟨k, y, w, hd⟩ := (s.waits ad).2 h0 a hb
  obtain ⟨rt, len, -⟩ := ea h0
  have nc : ¬ y.1.step matches .commit := fun c => (by omega : (flat H).length + 1 ≠ OnBytes.Core.lockAt o.t) (st₂.1 (by
    simp only [commits, h0, hb, Option.any_some, hd]; cases e : y.1.step <;> simp_all))
  simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at mi
  obtain ⟨-, a', ha, -, dg, head, wait, own, -⟩ := mi
  replace ha := Option.mem_def.1 ha
  have m : plays g (move (.abort p.no)) (z, u, used) = .pure (.disclosed (lined g K o) a'.own.2,
      ({ z.1 with runs := z.1.runs.set p.no { a' with wait := none } }, z.2), u, used) := by
    refine plays_move (x := .abort p.no) Bool.false_ne_true none ?_
    rw [show z.1.late Task.plan (.abort p.no) = z.1 from rfl, answer_stop, ha]
    refine congrArg (fun y => PMF.pure ((y, _), z.2)) ?_
    rw [if_pos ⟨by rw [wait, w]; rfl, by rw [dg]; exact task ▸ OnBytes.Core.attempts_pos ad, by simp [dg, rooted],
      fun v mv => by rw [head, hd] at mv; cases mv; cases e : y.1.step <;> simp_all⟩, own]
  exact ⟨_, _, rights_step ((plays_then _ m).trans rfl), ⟨⟨List.length_set, leaders_set ha rfl rfl rfl, fun e n => List.getElem?_set_ne fun v => n (by rw [v]),
    fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl⟩,
    td.set (rids := d.rids) (sids := d.sids) (b := { a' with wait := none }) (w := { z.1 with runs := z.1.runs.set p.no { a' with wait := none } }) ha rfl (td.unnamed a' (List.mem_of_getElem? ha)) rfl (td.rids a' (List.mem_of_getElem? ha)) td.tables td.passed
      (td.tasks _ _ ha).2 fun _ _ => rfl, rfl, rfl⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
