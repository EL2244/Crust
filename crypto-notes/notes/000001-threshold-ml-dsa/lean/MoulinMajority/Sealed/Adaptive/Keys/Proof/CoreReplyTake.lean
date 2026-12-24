import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreGive
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreMarkA
import MoulinMajority.Sealed.Adaptive.Proof.CoreReplyTake
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.Core (took' lastIn partOf reply_eq dueTest afterInner)
variable {g : Fix G} {K : Lens G} {s : Mid G} {b : Books W} {i : Party G} {a : Seat G} {r : Broadcast G} {handed : Bool → Party G → Vals}
  {tags : Party G → Mac} {sm : Option Mark} {list : Party G → Dig} {armed : List (Request (types G Unit))} {σ : Under G}

/-! # A reply on both sides -/
abbrev viewAt (a : Seat G) (r : Broadcast G) (list : Party G → Dig) : Hashed G := .view a.proc.th r (only (tagging a.proc.t a.proc.depth) list)
abbrev heardAt (g : Fix G) (x : Hashed G) : (Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct)) × Dig := (.inl x, base g (.hash x))
abbrev dropOf (a : Seat G) : Seat G := { a with proc.live := false }
def dueAt (a : Seat G) (sm : Option Mark) : Acts G Bool :=
  if a.proc.depth = 1 then pure sm.isNone else sm.elim (pure false) fun y => wish (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) y))
abbrev Seat.recs (a : Seat G) (i : Party G) : Shares G := (keyIn a.proc.t).toList.map (i, ·, a.share)
/-- The draws and the inner step. -/
def middle (W : Gear G) (i : Party G) (a : Seat G) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (th : Dig) : Acts G (Keys.Moved G) :=
  if isBatch a.proc.t then old a.ring (a.proc.coins i r.sid) >>= fun c =>
    old a.ring (a.proc.inner i (formOf W) (Seat.recs a i) c a.proc.th th 0 (.inr (.reply r handed tags))) >>= fun y => pure (y.1, y.2, none)
  else (if a.proc.t matches .keygen _ ∧ commits a.proc.memory then wish (.wide a.proc.source th) else pure 0) >>= fun u =>
    (replied i a.proc.t a.proc.memory a.share a.proc.rid u r handed tags).via (a.needs i a.proc.th th)
def lastAt (i : Party G) (p : Proc G) : Bool := if isBatch p.t then lastIn i p else p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
def endsAt (a : Seat G) (p : Proc G) (y : Response G) : Word G × Seat G := if isBatch p.t then ((Sealed.Core.ends p y).1, { a with proc := (Sealed.Core.ends p y).2 }) else (.nothing, dropOf a)
abbrev recordOf (κ : Ring G) (x : KeyInfo × Vals) : Record G := (x.1, x.2, fun j => if j ∈ G.members x.1.committee then κ j else none)
abbrev goneOn (i : Party G) (a : Seat G) (p : Proc G) : Seat G := { a with proc := { p with live := ¬ lastAt i p } }
/-- What follows the inner step. -/
def ending' (W : Gear G) (i : Party G) (a : Seat G) (p : Proc G) (y : Keys.Moved G) : Acts G (Result G) := match y.1.1 with
  | .sent m => (if isBatch p.t then wish (.old a.ring (.seeds p.source p.first)) else pure 0) >>= fun u =>
      wish (.old a.ring (.close .view p.th (tagging p.t p.depth) (lastAt i p) (p.bytes i (formOf W) m u y.1.2))) >>= fun z =>
      pure (some (.sealed z, goneOn i a p, y.2.2.map (recordOf a.ring)))
  | z => pure (some ((endsAt a p z).1, (endsAt a p z).2, none))
theorem alike {p p' : Acts G α} {f f' : α → Acts G β} (h : p = p') (h' : ∀ x, f x = f' x) : p >>= f = p' >>= f' := by rw [h, funext h']
theorem take_eq (lv : a.proc.live) (wt : a.proc.waits) : a.take W i armed (.layer (.reply r handed tags sm list)) =
    wish (.old a.ring (.hash (partOf handed tags sm))) >>= fun h => if list i ≠ h then pure (some (.nothing, dropOf a, none)) else dueAt a sm >>= fun ok =>
    if ¬ ok ∨ isBatch a.proc.t ∧ r.request.1 ≠ [] then pure (some (.nothing, dropOf a, none)) else wish (.old a.ring (.hash (viewAt a r list))) >>= fun th =>
    middle W i a r handed tags th >>= fun y => ending' W i a (took' a.proc th r y.2.1) y := by
  by_cases kb : isBatch a.proc.t
  · have e : a.proc.take i (formOf W) (Seat.recs a i) armed (.reply r handed tags sm list) = a.proc.reply i (formOf W) (Seat.recs a i) r handed tags sm list :=
      (if_neg (not_not.2 lv)).trans (if_pos wt)
    have tg (d) : tagging a.proc.t d = taggers a.proc.t d := tagging_batch kb d
    refine (if_pos (by revert kb; cases a.proc.t <;> exact id)).trans ?_
    rw [show a.proc.take i (formOf W) _ armed _ = _ from e, reply_eq, old_bind, old_want, _root_.map_bind]
    refine congrArg _ (funext fun h => ?_)
    split_ifs
    · rfl
    rw [old_bind, _root_.map_bind]
    refine congr (congrArg _ ?_) (funext fun ok => ?_)
    · unfold dueTest dueAt; rw [tg]; split_ifs
      · rfl
      · cases sm <;> rfl
    simp only [kb, true_and]
    split_ifs
    · rfl
    rw [old_bind, old_want, _root_.map_bind, viewAt, tg]
    refine congrArg _ (funext fun v => ?_)
    rw [middle, if_pos kb, old_bind, _root_.map_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun c => ?_)
    rw [old_bind, _root_.map_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun y => ?_)
    have kb' : isBatch (took' a.proc v r y.2).t := kb
    rw [LawfulMonad.pure_bind]
    have la : lastAt i (took' a.proc v r y.2) = _ := if_pos kb'
    unfold afterInner ending' endsAt goneOn
    dsimp only
    rw [la, tagging_batch kb']
    rcases y with ⟨⟨_ | m | j | _, τ⟩, μ⟩ <;> simp only [if_pos kb'] <;> rfl
  · have e (v : Dig) (y : Keys.Moved G) : ending' W i a (took' a.proc v r y.2.1) y = (match y.1.1 with
        | .sent b => let p := took' a.proc v r y.2.1; let last := p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
          wish (.old a.ring (.close .view v (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 y.1.2))) >>= fun z =>
            pure (some (.sealed z, { a with proc := { p with live := ¬ last } }, y.2.2.map (recordOf a.ring)))
        | _ => a.drop) := by
      have kb' : ¬ isBatch (took' a.proc v r y.2.1).t := kb
      have la : lastAt i (took' a.proc v r y.2.1) = _ := if_neg kb'
      unfold ending' endsAt goneOn
      rw [la]
      rcases y.1.1 with _ | m | j | _ <;> simp only [if_neg kb', decide_eq_true_eq] <;> rfl
    refine (if_neg fun u => kb (by revert u; cases a.proc.t <;> exact id)).trans ((if_pos ⟨lv, wt⟩).trans ?_)
    simp only [e]
    unfold Seat.reply dueAt
    refine alike (by rfl) fun h => ?_
    by_cases c₁ : list i ≠ h
    · rw [if_pos c₁, if_pos c₁]; rfl
    rw [if_neg c₁, if_neg c₁]
    by_cases c₂ : a.proc.depth = 1 <;> simp only [c₂, if_true, if_false] <;> refine alike (by first | rfl | cases sm <;> rfl) fun ok => ?_
    all_goals
      by_cases c₃ : ¬ ok
      · rw [if_pos c₃, if_pos (.inl c₃)]; rfl
      rw [if_neg c₃, if_neg fun u : _ ∨ _ => u.elim c₃ fun v => kb v.1]
      refine alike (by rfl) fun v => ?_
      rw [middle, if_neg kb, LawfulMonad.bind_assoc]
      clear e
      obtain ⟨⟨t, so, no, rid, fi, th, pa, ag, li, me, ph⟩, κ, sh, se⟩ := a
      cases t <;> first | exact (kb rfl).elim | skip
      all_goals dsimp only; split_ifs <;> refine alike (by rfl) fun u => alike (by rfl) fun y => ?_
      all_goals rcases y with ⟨⟨_ | m | j | _, τ⟩, μ⟩ <;> rfl
theorem left_then {p : Acts G α} {x s'} (f : α → Acts G β) (h : lefts W g i p s = (x, s')) : lefts W g i (p >>= f) s = lefts W g i (f x) s' := by
  rw [lefts, runs_bind, show runs W g true true true i p s = _ from h]
theorem left_hash (κ x) : lefts W g i (wish (.old κ (.hash x))) s = (base g (.hash x), { s with seen := heardAt g x :: s.seen }) := runs_wish ..
/-- The test of the sum over the service. -/
def dueOut (g : Fix G) (K : Lens G) (s : Mid G) (i : Party G) (a : Seat G) (sm : Option Mark) : Prop := let S := tagging a.proc.t a.proc.depth
  if a.proc.depth = 1 then sm = none else s.formed.lookup (.view, a.proc.th, i) = some (S, a.ring) ∧ s.Out .view a.proc.th S i a.ring ∧
    sm = some (sum g K i a.ring .view a.proc.th S)
theorem left_due (sees : Sees W g s K i a.ring) : lefts W g i (dueAt a sm) s = (decide (dueOut g K s i a sm), s) := by
  unfold dueAt dueOut; split_ifs
  · cases sm <;> simp
  · cases sm with
    | none => simp
    | some y =>
      refine (runs_wish ..).trans ((does_due ..).trans (Prod.ext (decide_eq_decide.2 ?_) rfl))
      simp [sees.1, sum, and_assoc]
variable (lv : a.proc.live) (wt : a.proc.waits)
include lv wt in
theorem left_bad (ft : Fits W g s K) (us : Uses s.toChest i a.ring) (h : list i ≠ base g (.hash (partOf handed tags sm)) ∨ ¬ dueOut g K s i a sm ∨ isBatch a.proc.t ∧ r.request.1 ≠ []) :
    lefts W g i (a.take W i armed (.layer (.reply r handed tags sm list))) s =
      (some (.nothing, dropOf a, none), { s with seen := [heardAt g (partOf handed tags sm)] ++ s.seen }) := by
  rw [take_eq lv wt, left_then _ (left_hash ..)]
  split_ifs with c
  · rfl
  rw [left_then _ (left_due (K := K) (by exact Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us))), if_pos (by exact (h.resolve_left c).imp_left fun u v => u (of_decide_eq_true v))]; rfl
include lv wt in
theorem left_on (ft : Fits W g s K) (us : Uses s.toChest i a.ring) (h₁ : list i = base g (.hash (partOf handed tags sm))) (h₂ : dueOut g K s i a sm) (q : isBatch a.proc.t → r.request.1 = []) :
    let th := base g (.hash (viewAt a r list))
    lefts W g i (a.take W i armed (.layer (.reply r handed tags sm list))) s = lefts W g i (middle W i a r handed tags th >>= fun y => ending' W i a (took' a.proc th r y.2.1) y)
      { s with seen := [heardAt g (viewAt a r list), heardAt g (partOf handed tags sm)] ++ s.seen } := by
  intro th
  rw [take_eq lv wt, left_then _ (left_hash ..), if_neg (not_not.2 h₁), left_then _ (left_due (K := K) (by exact Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us))),
    if_neg (not_or.2 ⟨fun u => u (decide_eq_true (by exact h₂)), fun u => u.2 (q u.1)⟩), left_then _ (left_hash ..)]
  rfl
/-- The inner step, on the dithers c and the wide integers u. -/
def stepOf (W : Gear G) (i : Party G) (a : Seat G) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (c : Sessions.Coins G) (u : Vals) :
    Code G (Keys.Moved G) :=
  if isBatch a.proc.t then (fun y => (y.1, y.2, none)) <$> Sessions.step (V := Unit) (formOf W).level i (Seat.recs a i) c a.proc.memory 0 (.inr (.reply r handed tags))
  else replied i a.proc.t a.proc.memory a.share a.proc.rid u r handed tags
def coinsOf (g : Fix G) (i : Party G) (a : Proc G) (salt : Dig) : Sessions.Coins G :=
  if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => Sealed.Core.dithers (narrow g) (a.sown i) salt else 0
def wideFor (g : Fix G) (i : Party G) (a : Proc G) (th : Dig) : Vals := if a.t matches .keygen _ ∧ commits a.memory then wideOf (extraAt g (.wide i a.source th)) else 0
/-- The note of a call for wide integers. -/
def askedBy (i : Party G) (a : Proc G) (th : Dig) : List (Party G × Source × Dig) := if a.t matches .keygen _ ∧ commits a.memory then [(i, a.source, th)] else []
theorem asked_batch {a : Proc G} (kb : isBatch a.t) (th) : askedBy i a th = [] := if_neg fun c => by revert kb c; cases a.t <;> simp [isBatch]
/-- New notes on the kind of a hash. -/
def NewKinds (a : Proc G) (th : Dig) (ks : List (Dig × Bool)) : Prop := ∀ y ∈ ks, isBatch a.t ∧ y = (a.first, false) ∨ ¬ isBatch a.t ∧ y = (th, true)
theorem left_seeds {κ u th} (n : ¬ s.Crossed th false) : lefts W g i (wish (.old κ (.seeds u th))) s = (cellAt g (.seeds i u th), s.note th false) :=
  (runs_wish ..).trans ((does_seeds ..).trans (if_neg fun c => n c.2))
theorem left_middle (ft : Fits W g s K) (us : Uses s.toChest i a.ring) (own : Owned i a.proc.memory) (bs : a.proc.memory.batch.isSome) (σ th) (n₁ : isBatch a.proc.t → ¬ s.Crossed a.proc.first false)
    (n₂ : ¬ isBatch a.proc.t → ¬ s.Crossed th true) : ∃ ks, NewKinds a.proc th ks ∧
    let y := Hop.eval (leftAns g K i a.ring σ a.proc.th th s) (stepOf W i a r handed tags (coinsOf g i a.proc r.sid) (wideFor g i a.proc th))
    lefts W g i (middle W i a r handed tags th) s = (y, { s with kinds := ks ++ s.kinds, asked := askedBy i a.proc th ++ s.asked, made := madeOn i a.ring th 0 (y.1, y.2.1) ++ s.made }) := by
  unfold middle stepOf coinsOf wideFor
  by_cases kb : isBatch a.proc.t
  · simp only [if_pos kb, Proc.coins, asked_batch kb]
    split_ifs with c
    · refine ⟨[(a.proc.first, false)], fun y u => .inl ⟨kb, List.mem_singleton.1 u⟩, ?_⟩
      have : lefts W g i (old a.ring (want (.seeds a.proc.source a.proc.first) >>= fun seeds =>
          (fun v _ => v) <$> each 64 fun c => ditherAt i <$> want (.pub (.dither (seeds c) a.proc.rid r.sid i c)))) s =
          ((fun _ => Sealed.Core.dithers (narrow g) (a.proc.sown i) r.sid : Sessions.Coins G), s.note a.proc.first false) := by
        rw [old_bind, old_want, left_then _ (left_seeds (n₁ kb)), old_map, old_each]
        refine (runs_map ..).trans ?_
        rw [runs_each (v := Sealed.Core.dithers (narrow g) (a.proc.sown i) r.sid) fun c => by rw [old_map, old_want, runs_map, runs_wish, does_pub]; rfl]
      rw [left_then _ this, left_then _ (lefts_inner (K := K) a.proc own σ _ _ _ _ _ _ bs _ (by exact Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us))), eval_map]; rfl
    · refine ⟨[], nofun, ?_⟩
      rw [old_pure, LawfulMonad.pure_bind, left_then _ (lefts_inner (K := K) a.proc own σ _ _ _ _ _ _ bs _ (by exact Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us))), eval_map]; rfl
  · simp only [if_neg kb, askedBy]
    split_ifs with c
    · refine ⟨[(th, true)], fun y u => .inr ⟨kb, List.mem_singleton.1 u⟩, ?_⟩
      have : lefts W g i (wish (.wide a.proc.source th)) s = (wideOf (extraAt g (.wide i a.proc.source th)), { s.note th true with asked := (i, a.proc.source, th) :: s.asked }) :=
        (runs_wish ..).trans ((does_wide ..).trans (if_neg fun c => n₂ kb c.2))
      rw [left_then _ this, lefts_replied (K := K) a own σ]
      exacts [rfl, Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us)]
    · exact ⟨[], nofun, by rw [LawfulMonad.pure_bind, lefts_replied (K := K) a own σ]; exacts [rfl, Fits.sees (Fits.congr ft (by exact ⟨rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (by exact us)]⟩
theorem left_sent {p : Proc G} {y : Keys.Moved G} {m} (e : y.1.1 = .sent m) (n : isBatch p.t → ¬ s.Crossed p.first false) : ∃ ks u, NewKinds p p.th ks ∧ (isBatch p.t → u = seeds g (p.sown i)) ∧
    let z := does W g true true true i (.old a.ring (.close .view p.th (tagging p.t p.depth) (lastAt i p)
      (p.bytes i (formOf W) m u y.1.2))) { s with kinds := ks ++ s.kinds }
    lefts W g i (ending' W i a p y) s = (some (.sealed z.1, goneOn i a p, y.2.2.map (recordOf a.ring)), z.2) := by
  have last (S l u) (f : Closed → Result G) (s : Mid G) : lefts W g i (wish (.old a.ring (.close .view p.th S l u)) >>= fun z => pure (f z)) s =
      (f (does W g true true true i (.old a.ring (.close .view p.th S l u)) s).1, (does W g true true true i (.old a.ring (.close .view p.th S l u)) s).2) := by
    rw [lefts, runs_bind, runs_wish]; rfl
  by_cases kb : isBatch p.t
  · refine ⟨[(p.first, false)], cellAt g (.seeds i p.source p.first), fun y u => .inl ⟨kb, List.mem_singleton.1 u⟩, fun _ => rfl, ?_⟩
    simp only [ending', e, if_pos kb]
    rw [left_then _ (left_seeds (n kb)), last]; rfl
  · refine ⟨[], 0, nofun, fun u => (kb u).elim, ?_⟩
    simp only [ending', e, if_neg kb]
    rw [LawfulMonad.pure_bind, last]; rfl
theorem left_ends {p : Proc G} {y : Keys.Moved G} (e : ∀ m, y.1.1 ≠ .sent m) : lefts W g i (ending' W i a p y) s = (some ((endsAt a p y.1.1).1, (endsAt a p y.1.1).2, none), s) := by
  unfold ending'; split
  · exact (e _ ‹_›).elim
  · rfl
variable (shown : Shows g b K) (us : Uses b.chest i a.ring) {c : Chest G}
/-- The test of the sum in the books. -/
def dueIn (g : Fix G) (K : Lens G) (b : Books W) (i : Party G) (a : Seat G) (sm : Option Mark) : Prop := let S := tagging a.proc.t a.proc.depth
  if a.proc.depth = 1 then sm = none else b.Out .view a.proc.th S i a.ring ∧ sm = some (sum g K i a.ring .view a.proc.th S)
include shown us
theorem right_due : mocks g b i (dueAt a sm) c σ = .pure ((decide (dueIn g K b i a sm), c), σ) := by
  unfold dueAt dueIn; split_ifs
  · cases sm <;> simp [mocks_pure]
  · cases sm with
    | none => simp [mocks_pure]
    | some y =>
      refine (mocks_wish (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) y))).trans ?_
      rw [Books.mock]; split_ifs with u
      · rw [rights_map _ (rights_map _ (rights_sum shown us ..))]; simp [u]
      · rw [rights_map _ (rights_pure ..)]; simp [u]
include lv wt
theorem right_bad (h : list i ≠ base g (.hash (partOf handed tags sm)) ∨ ¬ dueIn g K b i a sm ∨ isBatch a.proc.t ∧ r.request.1 ≠ []) :
    mocks g b i (a.take W i armed (.layer (.reply r handed tags sm list))) c σ =
      .pure ((some (.nothing, dropOf a, none), { c with seen := [heardAt g (partOf handed tags sm)] ++ c.seen }), σ) := by
  rw [take_eq lv wt, mocks_then _ (mocks_hash ..)]
  split_ifs with u
  · exact mocks_pure ..
  rw [mocks_then _ (right_due shown us), if_pos ((h.resolve_left u).imp_left fun u => by simpa using u)]; exact mocks_pure ..
theorem right_good (bs : a.proc.memory.batch.isSome) (h₁ : list i = base g (.hash (partOf handed tags sm))) (h₂ : dueIn g K b i a sm) (q : isBatch a.proc.t → r.request.1 = []) :
    let th := base g (.hash (viewAt a r list))
    let y := Hop.eval (rightAns g K b i a.ring a.proc.th) (stepOf W i a r handed tags (Sealed.Core.blank a.proc i) 0)
    let p := took' a.proc th r y.2.1
    mocks g b i (a.take W i armed (.layer (.reply r handed tags sm list))) c σ = .pure ((some (match y.1.1 with
      | .sent _ => (.sealed ([], [], []), goneOn i a p, y.2.2.map (recordOf a.ring))
      | z => ((endsAt a p z).1, (endsAt a p z).2, none)),
      { c with seen := [heardAt g (viewAt a r list), heardAt g (partOf handed tags sm)] ++ c.seen, asked := askedBy i a.proc th ++ c.asked }), σ) := by
  intro th y p
  have mid (c : Chest G) : mocks g b i (middle W i a r handed tags th) c σ = .pure ((y, { c with asked := askedBy i a.proc th ++ c.asked }), σ) := by
    unfold middle
    by_cases kb : isBatch a.proc.t
    · have coins : mocks g b i (old a.ring (a.proc.coins i r.sid)) c σ = .pure ((Sealed.Core.blank a.proc i, c), σ) := by
        unfold Proc.coins Sealed.Core.blank; split_ifs
        · rw [old_bind]
          refine (mocks_then (a := 0) (c' := c) (σ' := σ) _ ((mocks_wish (.old a.ring (.seeds ..))).trans (rights_pure ..))).trans ?_
          rw [old_map, old_each]
          exact mocks_map _ (mocks_each (v := fun _ => ditherAt i 0) fun _ => by
            rw [old_map, old_want]; exact mocks_map _ ((mocks_wish (.old a.ring (.pub (.dither ..)))).trans (rights_pure ..)))
        · exact mocks_pure ..
      rw [if_pos kb, mocks_then _ coins, mocks_then _ (rights_inner shown.lit us _ bs ..), asked_batch kb]
      simp only [y, stepOf, if_pos kb, eval_map]; exact mocks_pure ..
    · rw [if_neg kb]
      refine (mocks_then (a := 0) (c' := { c with asked := askedBy i a.proc th ++ c.asked }) (σ' := σ) _ (by
        unfold askedBy; split_ifs
        exacts [(mocks_wish (.wide ..)).trans (rights_pure ..), mocks_pure ..])).trans ?_
      rw [rights_replied shown.lit a us]; simp only [y, stepOf, if_neg kb]
  rw [take_eq lv wt, mocks_then _ (mocks_hash ..), if_neg (not_not.2 h₁), mocks_then _ (right_due shown us),
    if_neg (not_or.2 ⟨by simpa using h₂, fun u => u.2 (q u.1)⟩), mocks_then _ (mocks_hash ..), mocks_then _ (mid _)]
  show mocks g b i (ending' W i a p y) _ σ = _
  unfold ending'
  rcases y.1.1 with _ | m | j | _
  any_goals exact mocks_pure ..
  dsimp only
  split_ifs
  · exact (mocks_then _ ((mocks_wish (.old a.ring (.seeds ..))).trans (rights_pure ..))).trans
      ((mocks_then _ ((mocks_wish (.old a.ring (.close ..))).trans (rights_pure ..))).trans (mocks_pure ..))
  · exact (mocks_then _ (mocks_pure ..)).trans ((mocks_then _ ((mocks_wish (.old a.ring (.close ..))).trans (rights_pure ..))).trans (mocks_pure ..))
end MoulinMajority.Adaptive.Sealed.Keys.Core
