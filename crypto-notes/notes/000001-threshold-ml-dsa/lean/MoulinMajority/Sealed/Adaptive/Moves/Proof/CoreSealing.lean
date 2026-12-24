import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreEnter
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFeed
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMarkA
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFrame
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSealing
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (mem_others mem_honest lookup_at lookup_ne lookup_mem)
theorem acts_assoc {γ : Type} {g : Fix G} (p : Work W α) (f : α → Work W β) (k : β → Work W γ) (b σ) :
    acts g ((p >>= f) >>= k) b σ = acts g (p >>= fun a => f a >>= k) b σ := congrArg (acts g · b σ) (LawfulMonad.bind_assoc p f k)
theorem acts_pos {g : Fix G} {c : Prop} {_ : Decidable c} {p q : Work W α} {b σ} (h : c) : acts g (if c then p else q) b σ = acts g p b σ := by rw [if_pos h]
theorem acts_neg {g : Fix G} {c : Prop} {_ : Decidable c} {p q : Work W α} {b σ} (h : ¬ c) : acts g (if c then p else q) b σ = acts g q b σ := by rw [if_neg h]
/-- One turn of the loop that opens messages. -/
def turn (b : Books W) (v : Dig) (s : Finset (Party G)) (j : Party G) : Work W (ForInStep PUnit.{1}) := do
  let some y := b.formed.lookup (.view, v, j) | pure (.yield ⟨⟩)
  if b.Out .view v s j y.seat.ring ∧ (b.said.lookup (v, j)).isNone then do opening .view v s j y.seat.ring (← plain j y); pure (.yield ⟨⟩)
  else pure (.yield ⟨⟩)
/-- A first message on v, after its tags. -/
def finishing (i : Party G) (x : Formed G) (v : Dig) (s : Finset (Party G)) (n : ℕ) (give : List Mark) (hashes : List Dig) : Work W (Word G) := do
  let b ← get
  forIn ((honest s).erase i) PUnit.unit fun j _ => turn b v s j
  let body ← if b.Out .view v s i x.seat.ring then do
      let m ← plain i x
      pure (under (← (← get).pad .view v s i x.seat.ring) (List.replicate 48 0 ++ m))
    else (fun c => under c (List.replicate (48 + n) 0)) <$> (cell (.cover .view v i) : Deeds G _)
  modify fun b => { b with sent := ((v, i), body) :: b.sent }
  pure (.sealed (give, hashes, ((← get).sent.lookup (v, i)).getD []))
theorem sealing_on : (sealing i f : Work W _) = get >>= fun b₀ => marking i .view f.seat.proc.th (tagging f.seat.proc.t f.seat.proc.depth) (¬ f.seat.proc.live) f >>= fun y =>
    if ¬ b₀.Gave .view f.seat.proc.th i then
      if ¬ f.seat.proc.t matches .batch .. ∧ f.seat.proc.depth = 2 then
        modify (fun b => { b with made := (List.finRange G.n).map (fun j => (f.seat.ring j, i, j, f.seat.proc.th, W.said (faceOf f.seat.proc.memory 0) i 0)) ++ b.made }) >>= fun _ =>
          finishing i f f.seat.proc.th (tagging f.seat.proc.t f.seat.proc.depth) (W.size f.seat.proc.t i f.seat.proc.past) y.1 y.2
      else finishing i f f.seat.proc.th (tagging f.seat.proc.t f.seat.proc.depth) (W.size f.seat.proc.t i f.seat.proc.past) y.1 y.2
    else get >>= fun b => pure (.sealed (y.1, y.2, (b.sent.lookup (f.seat.proc.th, i)).getD [])) := rfl
/-- The message of j on v opens in the loop. -/
def Due (b : Books W) (v : Dig) (S : Finset (Party G)) (j : Party G) : Prop :=
  ∃ y, b.formed.lookup (.view, v, j) = some y ∧ b.Out .view v S j y.seat.ring ∧ (b.said.lookup (v, j)).isNone
theorem out_congr {b b' : Books W} (e : b.formed = b'.formed) {l v S j κ} : b.Out l v S j κ ↔ b'.Out l v S j κ := by
  unfold Books.Out Books.Met; rw [e]
namespace Both
theorem Half.at' (hf : w.Half m v i E) (hj : j ∉ G.corrupt) {f'} (e : w.B.formed.lookup (.view, v, j) = some f') : ∃ o H, w.At j o v H ∧ f'.seat.ring = o.ring ∧
    j ∈ tagging o.t (H.length + 1) ∧ w.Held .view v j (tagging o.t (H.length + 1)) o.ring (bytesAt W w.g w.K o H v) ∧
    (w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring → E j → w.B.said.lookup (v, j) = none) := by
  obtain ⟨o', r', H', a', -, -, -, mj, -, fo, -, -, -, -, -, -, hd, -, -, -, -, tp⟩ := hf.view v j f' hj e
  exact ⟨o', _, a', fo.2.2, mj, hd, fun u e => (tp u ⟨rfl, e⟩).1⟩
theorem Half.less (h : w.Wide m (fun v' k => (v', k) = (v, i)) fun v' k => (v' = v ∧ E k) ∧ (v', k) ≠ (v, j)) : w.Half m v i fun k => E k ∧ k ≠ j :=
  (congrArg _ (funext₂ fun v' k => propext ⟨fun u => ⟨u.1.1, u.1.2, fun e => u.2 (by rw [u.1.1, e])⟩, fun u => ⟨⟨u.1, u.2.1⟩, fun e => u.2.2 (Prod.mk.inj e).2⟩⟩)).mp h
/-- The loop that opens messages. -/
theorem Half.loop (hG : G.Ok) (sd : Sound w.g) {S : Finset (Party G)} (b₀ : Books W) (L : List (Party G)) (nd : L.Nodup) (h : w.Half m v i E)
    (fm : b₀.formed = w.B.formed) (all : ∀ j ∈ L, E j ∧ j ∉ G.corrupt) (eS : ∀ j o H, w.At j o v H → tagging o.t (H.length + 1) = S) :
    ∃ said made dealt base σ new, (∀ d l pads, acts w.g (forIn L PUnit.unit fun j _ => turn b₀ v S j) (cased w.B d l pads) w.σ =
      .pure ((⟨⟩, { cased w.B d l (new ++ pads) with said := said, made := made, dealt := dealt, base := base }), σ)) ∧
    (w.fed' said made dealt base σ).Half m v i (fun k => E k ∧ ¬ (k ∈ L ∧ Due b₀ v S k)) ∧ (∀ c, c.1 ≠ v → said.lookup c = w.B.said.lookup c) ∧
    ∀ k P, new.lookup k = some P ↔ ∃ j ∈ L, Due b₀ v S j ∧ ∃ o H, w.At j o v H ∧ k = (.view, sum w.g w.K j o.ring .view v S, v, j) ∧
      P = shifted (cellAt w.g (.cover .view v j)) (List.replicate 48 0 ++ bytesAt W w.g w.K o H v) := by
  induction L generalizing w E with
  | nil => exact ⟨_, _, _, _, _, [], fun _ _ _ => acts_pure .., by simpa using h, fun _ _ => rfl, by simp⟩
  | cons j L ih =>
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    by_cases due : Due b₀ v S j
    swap
    · obtain ⟨said, made, dealt, base, σ, new, run, h', sa, pd⟩ := ih sd nd h fm (fun k mk => all k (.tail _ mk)) eS
      refine ⟨said, made, dealt, base, σ, new, fun d l pads => ?_, ?_, sa, fun k P => (pd k P).trans ⟨fun ⟨j', mj, u⟩ => ⟨j', .tail _ mj, u⟩, fun ⟨j', mj, u⟩ =>
        ⟨j', (List.mem_cons.1 mj).resolve_left fun e => due (e ▸ u.1), u⟩⟩⟩
      · rw [List.forIn_cons]
        have one : acts w.g (turn b₀ v S j) (cased w.B d l pads) w.σ = .pure ((.yield ⟨⟩, cased w.B d l pads), w.σ) := by
          unfold turn; split
          · exact (acts_neg fun u => due ⟨_, ‹_›, u⟩).trans (acts_pure ..)
          · exact acts_pure ..
        exact (acts_then _ one).trans (run d l pads)
      · have : (fun k => E k ∧ ¬ (k ∈ j :: L ∧ Due b₀ v S k)) = fun k => E k ∧ ¬ (k ∈ L ∧ Due b₀ v S k) := funext fun k => propext
          (and_congr_right fun _ => not_congr ⟨fun u => ⟨(List.mem_cons.1 u.1).resolve_left fun e => due (e ▸ u.2), u.2⟩, fun u => ⟨.tail _ u.1, u.2⟩⟩)
        rw [this]; exact h'
    obtain ⟨y, fy, oy, sy⟩ := id due
    obtain ⟨o, H, a, er, -⟩ := h.at' (all j (.head _)).2 (fm ▸ fy)
    obtain ⟨said, made, dealt, base, σ, run, h', sa⟩ := h.feed hG sd ⟨rfl, (all j (.head _)).1⟩ (fm ▸ fy) a (by rw [eS j o H a, ← er]; exact (out_congr fm).1 oy)
    replace h' := Half.less h'
    obtain ⟨said', made', dealt', base', σ', new, run', h'', sa', pd⟩ := ih (w := w.fed' said made dealt base σ) sd nd h' fm
      (fun k mk => ⟨⟨(all k (.tail _ mk)).1, fun c => nj (c ▸ mk)⟩, (all k (.tail _ mk)).2⟩) eS
    refine ⟨said', made', dealt', base', σ', new ++ [((.view, sum w.g w.K j o.ring .view v S, v, j), shifted (cellAt w.g (.cover .view v j))
      (List.replicate 48 0 ++ bytesAt W w.g w.K o H v))], fun d l pads => ?_, ?_, fun c n => (sa' c n).trans (sa c fun e => n (by rw [e])), fun k P => ?_⟩
    · rw [List.forIn_cons, turn, fy]
      dsimp only
      rw [if_pos ⟨oy, sy⟩, er]
      refine (acts_assoc ..).trans ((acts_then _ (run d l pads)).trans ((acts_assoc ..).trans ((acts_then _ (acts_opening (K := w.K) ?_ ?_ ..)).trans ?_)))
      · exact h.static.shown
      · exact h.static.uses a.uses
      refine (acts_then _ (acts_pure ..)).trans ?_
      rw [List.append_assoc]; exact run' d l _
    · have : (fun k => E k ∧ ¬ (k ∈ j :: L ∧ Due b₀ v S k)) = fun k => (E k ∧ k ≠ j) ∧ ¬ (k ∈ L ∧ Due b₀ v S k) := funext fun k => propext
        ⟨fun u => ⟨⟨u.1, fun e => u.2 ⟨e ▸ .head _, e ▸ due⟩⟩, fun c => u.2 ⟨.tail _ c.1, c.2⟩⟩,
          fun u => ⟨u.1.1, fun c => u.2 ⟨(List.mem_cons.1 c.1).resolve_left u.1.2, c.2⟩⟩⟩
      rw [this]; exact h''
    · rw [List.lookup_append]
      constructor
      · intro c
        rcases n : new.lookup k with _ | P'
        · rw [n] at c
          by_cases e : k = (.view, sum w.g w.K j o.ring .view v S, v, j)
          · subst e; rw [Option.none_or, lookup_at] at c; cases c; exact ⟨j, .head _, due, o, H, a, rfl, rfl⟩
          · rw [Option.none_or, lookup_ne e] at c; cases c
        · rw [n] at c; cases c
          obtain ⟨j', mj, y⟩ := (pd k _).1 n; exact ⟨j', .tail _ mj, y⟩
      · rintro ⟨j', mj, dj, o', H', a', rfl, rfl⟩
        rcases List.mem_cons.1 mj with rfl | mj
        · obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a'
          have : new.lookup (Label.view, sum w.g w.K j' o.ring .view v S, v, j') = none := Option.eq_none_iff_forall_ne_some.2 fun P c => by
            obtain ⟨j'', mj, -, _, _, -, e, -⟩ := (pd _ _).1 c
            exact nj ((show j' = j'' from congrArg (·.2.2.2) e) ▸ mj)
          rw [this, Option.none_or, lookup_at]
        · rw [(pd _ _).2 ⟨j', mj, dj, o', H', a', rfl, rfl⟩]; rfl
theorem bytes_length : (bytesAt W w.g w.K o H v).length = W.size o.t o.x.i (H.map (·.1)) := List.length_ofFn
/-- The end of the step of the sender i. -/
theorem Half.finish (hG : G.Ok) (sd : Sound w.g) (hf : w.Half m v i fun _ => True) (a : w.At i o v H) (fi : w.B.formed.lookup (.view, v, i) = some f) {S}
    (eS : tagging o.t (H.length + 1) = S) (none₀ : ∀ y, ∀ j ∉ G.corrupt, w.B.pads.lookup (.view, y, v, j) = none)
    (kept : ∀ l y v' j P, (l, v') ≠ (.view, v) ∨ j ∈ G.corrupt → (w.B.pads.lookup (l, y, v', j) = some P ↔
      ∃ x, w.s.formed.lookup (l, v', j) = some x ∧ w.s.held.lookup (l, v', j) = some (y, P) ∧ (j ∈ G.corrupt ∨ w.s.Out l v' x.1 j x.2)))
    (mine' : w.s.Out .view v S i o.ring → w.s.held.lookup (.view, v, i) = none) (theirs : ∀ j ≠ i, j ∉ G.corrupt → w.s.Gave .view v j → w.s.held.lookup (.view, v, j) ≠ none)
    (give hashes) : let body := under (w.pad .view v i S o.ring) (List.replicate 48 0 ++ bytesAt W w.g w.K o H v)
    ∃ B σ, B.desk = w.B.desk ∧ B.log = w.B.log ∧ (∀ c, c.1 ≠ v → B.said.lookup c = w.B.said.lookup c) ∧
      (∀ d l, acts w.g (finishing i f v S (W.size o.t i (H.map (·.1))) give hashes) (cased w.B d l w.B.pads) w.σ =
        .pure ((.sealed (give, hashes, body), cased B d l B.pads), σ)) ∧
      Inv { w with B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 } m := by
  intro body
  have A := hf.apart.1; have T := hf.static.seen
  have er {j} : j ∈ (honest S).erase i ↔ j ≠ i ∧ j ∈ S \ G.corrupt :=
    (List.Nodup.mem_erase_iff (Finset.sort_nodup ..)).trans (and_congr_right fun _ => mem_honest.trans mem_sdiff.symm)
  have eS' (j o' H') (a' : w.At j o' v H') : tagging o'.t (H'.length + 1) = S := by
    obtain ⟨e₁, -, -, -, e₂, -⟩ := a.across A a'; rw [← e₁, ← e₂, eS]
  obtain ⟨o₀, H₀, a₀, ri, -, hd₀, -⟩ := hf.at' a.2.1 fi
  obtain ⟨rfl, rfl⟩ := At.same A T a a₀
  rw [eS] at hd₀
  obtain ⟨said, made, dealt, bs, σ, new, run, h₁, sa, pd⟩ := Half.loop hG sd w.B _ ((Finset.sort_nodup (S \ G.corrupt) (· ≤ ·)).erase i) hf rfl (fun _ u => ⟨trivial, (mem_sdiff.1 (er.1 u).2).2⟩) eS'
  have turns (d l) : (fun j (_ : PUnit.{1}) => turn (cased w.B d l w.B.pads) v S j) = fun j _ => turn w.B v S j := rfl
  have due {j f'} (hj : j ∉ G.corrupt) (n : j ≠ i) (e : w.B.formed.lookup (.view, v, j) = some f') (u : w.B.Out .view v S j f'.seat.ring) : j ∈ (honest S).erase i ∧ Due w.B v S j := by
    obtain ⟨o', H', a', r', mj, -, sd'⟩ := hf.at' hj e
    rw [eS' j o' H' a'] at mj sd'
    exact ⟨er.2 ⟨n, mem_sdiff.2 ⟨mj, a'.2.1⟩⟩, f', e, u, by rw [sd' (r' ▸ u) trivial]; rfl⟩
  have hp : w.Padded (new ++ w.B.pads) := fun l y v' j P => by
    by_cases n : (l, v') = (.view, v) ∧ j ∉ G.corrupt
    · obtain ⟨n, hj⟩ := n
      cases n
      rw [List.lookup_append, none₀ _ _ hj, Option.or_none, pd]
      constructor
      · rintro ⟨j', mj, ⟨f', e', u, -⟩, o', H', a', e, rfl⟩
        obtain rfl : j = j' := congrArg (·.2.2.2) e
        obtain rfl : y = _ := congrArg (·.2.1) e
        obtain ⟨o'', H'', a'', r', -, hd, -⟩ := hf.at' hj e'
        obtain ⟨rfl, rfl⟩ := At.same A T a' a''
        rw [eS' _ _ _ a'] at hd
        exact ⟨_, hd.1, hd.2.resolve_right fun c => theirs j (er.1 mj).1 hj (by rw [Mid.Gave, hd.1]; rfl) c.1, .inr ((hf.out ..).2 (r' ▸ u))⟩
      · rintro ⟨x, e₁, e₂, e₃⟩
        replace e₃ := e₃.resolve_left hj
        obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 ((hf.gave .view v j).1 (by rw [Mid.Gave, show List.lookup _ _ = _ from e₁]; rfl))
        obtain ⟨o', H', a', r', -, hd, -⟩ := hf.at' hj e
        rw [eS' _ _ _ a'] at hd
        cases e₁.symm.trans hd.1
        have n : j ≠ i := fun c => by
          subst c; obtain ⟨rfl, -⟩ := At.same A T a a'; cases (mine' e₃).symm.trans e₂
        obtain ⟨mj, dj⟩ := due hj n e (r' ▸ (hf.out ..).1 e₃)
        rcases hd.2 with y | y
        · cases e₂.symm.trans y; exact ⟨j, mj, dj, o', H', a', rfl, rfl⟩
        · cases e₂.symm.trans y.1
    · have : new.lookup (l, y, v', j) = none := Option.eq_none_iff_forall_ne_some.2 fun P u => by
        obtain ⟨j', mj, -, _, _, -, e, -⟩ := (pd _ _).1 u
        exact n ⟨congrArg (fun k => (k.1, k.2.2.1)) e, (show j = j' from congrArg (·.2.2.2) e) ▸ (mem_sdiff.1 (er.1 mj).2).2⟩
      rw [List.lookup_append, this, Option.none_or]; exact kept l y v' j P ((not_and_or.1 n).imp_right not_not.1)
  have hb (o' H') (a' : w.At i o' v H') : body = under (w.pad .view v i S o.ring) (List.replicate 48 0 ++ bytesAt W w.g w.K o' H' v) := by
    obtain ⟨rfl, rfl⟩ := At.same A T a a'; rfl
  unfold finishing
  by_cases op : w.B.Out .view v S i o.ring
  · obtain ⟨said', made', dealt', bs', σ', run', h₂, sa'⟩ := h₁.feed (w := w.fed' said made dealt bs σ) hG sd ⟨rfl, trivial, fun u => (er.1 u.1).1 rfl⟩ fi a (eS ▸ op)
    replace h₂ := Half.less h₂
    have none' : (new ++ w.B.pads).lookup (.view, sum w.g w.K i o.ring .view v S, v, i) = none := by
      rw [List.lookup_append, none₀ _ _ a.2.1, Option.or_none]
      refine Option.eq_none_iff_forall_ne_some.2 fun P u => ?_
      obtain ⟨j, mj, -, _, _, -, e, -⟩ := (pd _ _).1 u
      exact (er.1 mj).1 (congrArg (·.2.2.2) e).symm
    refine ⟨_, σ', ?_, ?_, ?_, fun d l => ?_, h₂.close (pads := new ++ w.B.pads) (body := body) hd₀.1 a.2.1
      (fun j f' hj e u c => c.1.2 (due hj c.2 e u)) hp hb⟩
    exacts [rfl, rfl, fun c n => (sa' c fun e => n (by rw [e])).trans (sa c n), by
      refine (acts_then _ (acts_get ..)).trans ?_
      rw [turns]
      refine (acts_then _ (run d l w.B.pads)).trans ((acts_pos (by rw [ri]; exact op)).trans ((acts_then _ (run' d l (new ++ w.B.pads))).trans
        ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (rights_cover (K := w.K) (by exact hf.static.shown) (by rw [ri]; exact hf.static.uses a.uses) ..))).trans ?_))))
      rw [ri, show List.lookup _ _ = none from none']
      refine (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_modify ..)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_)))
      simp only [lookup_at, Option.getD_some, body, pad, mine' ((hf.out ..).2 op)]
      rfl]
  · have hd := hd₀.2.resolve_right fun u => op ((hf.out ..).1 u.2)
    have ln : (List.replicate 48 0 ++ bytesAt W w.g w.K o H v).length = 48 + W.size o.t i (H.map (·.1)) := by
      rw [List.length_append, List.length_replicate, bytes_length, a.1]
    have eb := OnBytes.Core.Both.under_self (cellAt w.g (.cover .view v i)) _ (ln ▸ W.fits ..)
    rw [ln] at eb
    refine ⟨_, σ, ?_, ?_, ?_, fun d l => ?_, h₁.close (pads := new ++ w.B.pads) (body := body) hd₀.1 a.2.1
      (fun j f' hj e u c => c.2 (due hj (fun n => op (by subst n; cases fi.symm.trans e; exact ri ▸ u)) e u)) hp hb⟩
    exacts [rfl, rfl, sa, by
      refine (acts_then _ (acts_get ..)).trans ?_
      rw [turns]
      refine (acts_then _ (run d l w.B.pads)).trans ((acts_neg (by rw [ri]; exact op)).trans ?_)
      refine (acts_then _ ((acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_pure ..))).trans ((acts_then _ (acts_modify ..)).trans
        ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_)))
      simp only [lookup_at, Option.getD_some, body, pad, hd]
      rw [← eb]; rfl]
theorem depth_eq {new} (s : w.Sending i o v r H f new) : f.seat.proc.depth = H.length + 2 := by
  have := (Core.Sent.stage s.at'.2.2.1 s.at'.mem s.sent).2.2.2.2.1
  have b : f.seat.proc.memory.batch.isSome := by
    rcases s.shade.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [show (runAt W w.g w.K o _).2.batch = none from e] at this; cases this
    · rw [e]; rfl
  simp [Proc.depth, b, s.past]
/-- The first message of i on v. -/
theorem Inv.sealing (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : w.s.Good) (cl : w.s.Clean) {new} (s : w.Sending i o v r H f new) :
    let w' := w.tagged' i o v r H f new; let S := tagging o.t (H.length + 2)
    ∃ B σ, B.desk = w.B.desk ∧ B.log = w.B.log ∧ (∀ c, c.1 ≠ v → B.said.lookup c = w.B.said.lookup c) ∧
      (∀ d l, acts w.g (sealing i f) (cased w.B d l w.B.pads) w.σ = .pure ((.sealed (w'.s.sealedAt W w.g true i o.ring .view v S (¬ f.seat.proc.live)
        (bytesAt W w.g w.K o ((r, f.handed, v) :: H) v)), cased B d l B.pads), σ)) ∧
      Inv { w' with B := B, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 } m := by
  intro w' S
  have hf : w'.Half m v i fun _ => True := h.enter hG A cl s
  have dp := depth_eq s
  obtain ⟨y, ey⟩ : ∃ y, bytesAt W w.g w.K o ((r, f.handed, v) :: H) v = y := ⟨_, rfl⟩
  let s₀ : Mid G := { w.s with made := new ++ w.s.made }
  have es : w'.s = s₀.closed W w.g true i o.ring .view v S y := by rw [← ey]; rfl
  have eB : w'.B = w.marked i v S f := rfl
  have eg : w'.g = w.g ∧ w'.S = w.S ∧ w'.d = w.d ∧ w'.z = w.z ∧ w'.u = w.u ∧ w'.used = w.used ∧ w'.K = w.K := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear_value w'
  obtain ⟨g', S', s', B', d', z', u', us', fx, op, K'⟩ := w'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eg
  dsimp only at es eB ⊢
  have ag : s₀.Agrees .view v S i o.ring := (h.agrees hG A.1 s.at').1 s.mem
  have c : ¬ s₀.Gave .view v i := fun u => s.fresh ((h.seals.gave ..).1 u)
  have hi := s.at'.2.1
  have cn := closed_new (g := w.g) (κ := o.ring) (m := y) (S := S) (s := s₀) (h.static.fits.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩) s.at'.uses (Option.not_isSome_iff_eq_none.1 fun u => c (h.seals.held _ _ _ u)) c
  have at' : At ⟨w.g, w.S, s', B', w.d, w.z, w.u, w.used, fx, op, w.K⟩ i o v ((r, f.handed, v) :: H) := by
    have := s.at'; rw [es, Mid.closed, if_neg c]; exact this
  have shut {j x} (n : j ≠ i) (e : w.s.formed.lookup (.view, v, j) = some x) : ¬ w.s.Out .view v x.1 j x.2 := fun u => by
    obtain ⟨_, e', -⟩ := u i (mem_sdiff.2 ⟨mem_erase.2 ⟨n.symm, (ag.1 _ (lookup_mem e) rfl).2.1.symm ▸ s.mem⟩, hi⟩)
    exact c (by rw [Mid.Gave, show List.lookup _ _ = _ from e']; rfl)
  obtain ⟨B, σ, e₁, e₂, sa, run, I⟩ := hf.finish (w := ⟨w.g, w.S, s', B', w.d, w.z, w.u, w.used, fx, op, w.K⟩) hG sd at' (f := f) (by rw [eB]; exact lookup_at) (S := S) rfl
    (fun y' j hj => by
      rw [eB]; refine Option.eq_none_iff_forall_ne_some.2 fun P u => ?_
      obtain ⟨x, p₁, -, p₃⟩ := (h.seals.pads ..).1 u
      by_cases n : j = i
      · subst n; exact c (by rw [Mid.Gave, show List.lookup _ _ = _ from p₁]; rfl)
      · exact shut n p₁ (p₃.resolve_left hj))
    (fun l y' v' j P n => by
      have k : (l, v', j) ≠ (.view, v, i) ∨ s₀.Gave .view v i := .inl fun e => by cases e; exact n.elim (· rfl) hi
      show B'.pads.lookup _ = _ ↔ ∃ x, s'.formed.lookup _ = _ ∧ s'.held.lookup _ = _ ∧ (_ ∨ s'.Out _ _ _ _ _)
      rcases n with n | n
      · simp only [eB, es, closed_formed k, closed_held k, closed_out (.inl n)]; exact h.seals.pads ..
      · simp only [eB, es, closed_formed k, closed_held k, n, true_or]
        exact (h.seals.pads ..).trans (by simp only [n, true_or]; rfl))
    (fun u => by
      show s'.held.lookup _ = _
      have u' : s'.Out .view v S i o.ring := u
      rw [es] at u' ⊢; exact (cn.2.resolve_left fun q => q.1 ((closed_out (s := s₀) (.inr rfl)).1 u')).2)
    (fun j n hj u q => by
      have k : (Label.view, v, j) ≠ (.view, v, i) ∨ s₀.Gave .view v i := .inl fun e => n (by cases e; rfl)
      have u' : s'.Gave .view v j := u
      have q' : s'.held.lookup (.view, v, j) = none := q
      rw [es] at u' q'
      obtain ⟨f₀, e₀⟩ := Option.isSome_iff_exists.1 ((h.seals.gave .view v j).1 ((closed_gave (s := s₀).1 u').resolve_left fun e => n (by cases e; rfl)))
      obtain ⟨o₀, r₀, H₀, -, -, -, -, -, -, -, -, -, -, -, -, -, hd₀, -⟩ := h.records.view v j f₀ hj e₀
      rcases hd₀.2 with p | p
      · cases p.symm.trans ((closed_held k).symm.trans q')
      · exact shut n hd₀.1 p.2)
    ((others S i).map fun j => mark w.g w.K i o.ring .view j true v) (hashesOf w.g w.K B'.fresh i o.ring .view v S (¬ f.seat.proc.live))
  refine ⟨B, σ, by rw [e₁, eB]; rfl, by rw [e₂, eB]; rfl, fun c n => (sa c n).trans (by rw [eB]; rfl), fun d l => ?_, I⟩
  have fr : s'.fresh = B'.fresh := (hf.seals _ I.seals.pads).fresh
  have ms : marks (cased w.B d l w.B.pads) w.g w.K i .view v S f = cased { B' with made := w.B.made } d l B'.pads := by
    rw [eB]; exact if_neg s.fresh
  have mk : B'.made = (if ¬ o.t matches .batch .. ∧ H.length + 2 = 2 then (List.finRange G.n).map fun j => (o.ring j, i, j, v, W.said (faceOf f.seat.proc.memory 0) i 0) else []) ++ w.B.made := by
    rw [eB, ← dp, ← s.follows.1, ← s.follows.2.2]; rfl
  have R : acts w.g (finishing i f v S (W.size o.t i (((r, f.handed, v) :: H).map (·.1))) _ _) (cased B' d l B'.pads) w.σ = _ := run d l
  rw [pad] at R
  rw [sealing_on, s.th, s.follows.1, dp, s.past, sealed_at hf.static.fits at'.uses, fr]
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := cased w.B d l w.B.pads) (K := w.K) h.static.shown (by rw [s.follows.2.2]; exact h.static.uses s.at'.uses) ..)).trans ?_)
  rw [ms, s.follows.2.2]
  refine (acts_pos (by exact s.fresh)).trans ?_
  by_cases q : ¬ o.t matches .batch .. ∧ H.length + 2 = 2
  · rw [if_pos q] at mk
    refine (acts_pos q).trans ((acts_then _ (acts_modify ..)).trans ?_)
    dsimp only
    rw [← mk]; exact R
  · rw [if_neg q, List.nil_append] at mk
    refine (acts_neg q).trans ?_
    rw [← mk]; exact R
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
