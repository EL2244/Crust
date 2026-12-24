import Graupel.Proof.Release.AgreesClose
import Graupel.Proof.Strong.Release.AgreesOver
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the last message of an attempt, above the layer guard -/
noncomputable section
namespace Graupel.Release.Marks.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Shown)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up.Ground (drawnAt)
open Graupel.Release.Above (Over note_some built honest_eq lock_eq sent_lock closing_holds val_closing)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}

theorem freed_cons {R : Rosters S} {N κ T} {L : Book S} (c) : freed R N κ T L ⊆ freed R N κ T (c :: L.1, L.2) :=
  freed_mono (L' := (c :: L.1, L.2)) (List.subset_cons_self ..) (List.Subset.refl _)

variable {G : Ground C S} {s : Memory S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Up.Pick} {ls : Ls} {l' : Fin P4}
  {h : Proof.Up.Kept (Value S)} {i : Fin 56} {L : Book S}
theorem val_guarded {τ} (e : (w.t.stage τ).live = some h) (γ : Seen S) (U l F rd) :
    Hop.val (PG G) F (summed U (.close τ l)) ((G.κ, γ), (G.κ, G.store w w.t), rd) =
      F (some (G.closed h (γ.reported G.R G.κ τ l))) ((G.κ, γ.next G.top G.R G.κ (.sum (.close τ l) 0 0) (some 0)),
        (G.κ, G.store w (w.t.set τ .over)), drawnAt (G.R.at h.y.2.1) h.x ++ rd) :=
  (val_call (PG G) (Sum.inl (Held.Ask.sum (.close τ l) _ _)) ..).trans ((Hyb.avg_map ..).trans
    ((val_call G.PR (Sum.inl (Held.Ask.sum (.close τ (γ.reported G.R G.κ τ l)) _ _))
      (fun r t => F r ((G.κ, γ.next G.top G.R G.κ (.sum (.close τ l) U.target fun _ => U.name) r), t)) _).symm.trans (val_closing e ..)))
theorem Ties.close (nm : Names) (z : G.Inv s w) {γ n} (t : Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (T : s.tries n i = .told a W ρ o) (hl : ls i = some l') {p} (noted : (W, ρ, i, p) ∈ L.2) (spot : Spots G w.lots W i p) :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧
      Ties G (⟨a, W, ρ, o, ls, l'⟩ :: L.1, L.2) (Spots G w.lots) t'.1.2 t'.2)
      (op (.close a W ρ o ls l')) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  have one := fun l => (z.closing nm n i a W ρ o ls l' T hl l).2
  obtain ⟨rfl, rfl, sh, st, tl⟩ := show G.Trying s w n i (.told ..) from T ▸ z.ran.tries n i
  have hold := z.holds sh
  have low : (s.tries a.run a.i).rank < 6 := by rw [T]; exact (by decide : 5 < 6)
  have hon : a.party ∈ W.hon G.R := (z.due (x := a.onZ G.T W ρ o ls) hold low).1
  obtain ⟨κ, γ⟩ := γ
  obtain rfl : κ = G.κ := t.follows.key
  set c : Closing S := ⟨a, W, ρ, o, ls, l'⟩
  have signed (u u') (W' r ls' i ct k) (v : (((w.note (c.lock G.T) a u).note (c.z G.T) a u').sent (.z W' r ls' i ct) k).isSome) :
      ∃ d ∈ c :: L.1, d.a.party = k ∧ d.z G.T = .z W' r ls' i ct ∧ (((w.note (c.lock G.T) a u).note (c.z G.T) a u').sent
        (d.lock G.T) k).isSome ∧ d.W.block d.a.i = some d.a.b ∧ d.ls d.a.i = some d.l' := by
    rcases note_some.1 v with v | ⟨e, rfl⟩
    · obtain ⟨d, m, p, q, r, x⟩ := t.signed _ _ _ _ _ _ ((note_some.1 v).resolve_right fun e => nomatch e.1)
      exact ⟨d, .tail _ m, p, q, note_some.2 (.inl (note_some.2 (.inl r))), x⟩
    · exact ⟨c, .head _, rfl, e.symm, note_some.2 (.inl (note_some.2 (.inr ⟨rfl, rfl⟩))), sh.1, hl⟩
  refine over_op G ?_
  rw [imitating, show w.e = G.e from z.stored.1]
  refine .map ?_
  by_cases last : w.Last G.R (a.onZ G.T W ρ o ls) a.party
  swap
  · rw [if_neg last]
    exact .bind (.sample _ fun _ => .bind (.sample _ fun _ => .pure ⟨rfl, t.follows, signed _ _, t.named, fun _ v => freed_cons c (t.freed v)⟩))
  rw [if_pos last]
  have full (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W := by
    by_cases e : k = a.party
    · exact e ▸ sh.2.1
    · obtain ⟨_, _, _, -, -, _, _, _, v, -⟩ := z.other last (mem_erase.2 ⟨e, u⟩); exact v.2.1
  obtain ⟨h, live, m⟩ : ∃ h, (w.t.stage (W.rid G.N, a.i)).live = some h ∧ G.Matches w W a.i h := by
    have := z.boxed.staged W a.i ⟨_, hon⟩ full
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | _ <;> rw [e] at this
    exacts [this.elim, ⟨h, rfl, this.1⟩, ⟨h, rfl, this.1⟩, this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold low u).elim]
  obtain ⟨block, pick, mine⟩ := lock_eq (ρ := ρ) (ls := ls) (l' := l') m sh hon st
  have seen : γ.live (W.rid G.N, a.i) = some (bare h) := (t.follows.mirror.live _).trans (congrArg _ live)
  have err : γ.e = G.e := t.follows.mirror.e
  have same (u : w.Last G.R (a.onLock G.T W ρ o ls l') a.party) : γ.reported G.R G.κ (W.rid G.N, a.i) l' = l' := by
    have all (j) (v : j ∈ h.x.set \ G.R.bad h.y.2.1) : built G h l' a.party = built G h l' j := by
      by_cases e : j = a.party
      · rw [e]
      · exact sent_lock z m hl (honest_eq m ▸ v) (mine ▸ u j (mem_erase.2 ⟨e, (honest_eq m ▸ v : j ∈ W.hon G.R)⟩))
    rw [Seen.reported, seen, err]
    exact if_pos fun j v j' v' => (all j v).symm.trans (all j' v')
  refine .bind (.sample _ fun u F F' le => ?_)
  rw [val_map, val_map]
  refine (val_closing live ..).trans_le (le_of_le_of_eq ?_ (val_guarded live ..).symm)
  refine le_of_le_of_eq (le _ ((G.κ, γ.next G.top G.R G.κ (.sum (.close (W.rid G.N, a.i) l') 0 0) (some 0)), _)
    ⟨rfl, ⟨rfl, rfl, t.follows.mirror.next (x := .sum (.close (W.rid G.N, a.i) l') 0 0) (y := some 0) ⟨rfl, h, live, rfl⟩⟩,
      signed _ _, fun τ y v => ?_, fun mu v => ?_⟩) ?_
  · simp only [Seen.next, seen, Option.elim] at v ⊢
    by_cases e : τ = (W.rid G.N, a.i)
    · rw [e, update_self] at v; cases v
    · exact t.named τ y ((update_of_ne e ..).symm.trans v)
  · simp only [Seen.next, seen, Option.elim] at v
    split_ifs at v with frees
    swap; · exact freed_cons c (t.freed v)
    rcases List.mem_cons.1 v with rfl | v
    swap; · exact freed_cons c (t.freed v)
    obtain ⟨W', j, p', v1, v2, v3, v4, v5, v6⟩ := t.named _ _ seen
    obtain rfl := one last W' j v1 v2 v3
    rw [Seen.Frees, err] at frees
    have mem {k} (u : k ∈ W'.hon G.R) : k ∈ h.x.set \ G.R.bad h.y.2.1 := honest_eq m ▸ u
    have own : c.Holds G.κ G.T := by
      show Holds S G.κ G.T a.party a.b (position a.i) o.2 l'
      rw [block, pick, ← m.2.2.1]
      exact frees.2 _ (mem hon)
    refine mem_freed.2 ⟨c, .head _, p, noted, fun k u => ?_, own, Prod.ext v4.symm (Prod.ext rfl ?_)⟩
    swap; · exact (Option.some.inj (spot.2.symm.trans v6.2)).trans (congrArg (·.getD []) v5).symm
    by_cases e : k = a.party
    · exact ⟨c, .head _, e.symm, rfl, rfl, own⟩
    obtain ⟨d, md, rfl, eq, sent, blk, val⟩ := t.signed _ _ _ _ _ _ (last k (mem_erase.2 ⟨e, u⟩))
    obtain ⟨p, q⟩ := closing_holds z m hl u eq sent blk val (frees.2 _ (mem u))
    refine ⟨d, .tail _ md, rfl, p.trans (Eq.trans ?_ mine.symm), eq, q⟩
    rw [show built G h l' d.a.party = built G h l' a.party from frees.1 _ (mem u) _ (mem hon)]
  · by_cases e : w.Last G.R (a.onLock G.T W ρ o ls l') a.party
    · rw [same e]
    · have snd (x) : (G.closed h x).2 = (G.closed h l').2 := by dsimp only [Ground.closed]
      simp only [if_neg e, Option.getD_some]
      rw [snd (γ.reported ..)]
end Graupel.Release.Marks.Above
