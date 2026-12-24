import Graupel.Proof.Release.AgreesOver
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the last message of an attempt, above the layer guard -/
noncomputable section
namespace Graupel.Release.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Shown)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up.Ground (drawnAt)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}

theorem mem_freed {R : Rosters S} {κ T} {L : List (Closing S)} {mu} : mu ∈ freed R κ T L ↔ ∃ c ∈ L, (∀ k ∈ c.W.task.hon R, ∃ d ∈ L,
    d.a.party = k ∧ d.lock T = c.lock T ∧ d.z T = c.z T ∧ d.Holds κ T) ∧ c.W.mu = mu := by
  simp only [freed, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
theorem freed_cons {R : Rosters S} {κ T} {L : List (Closing S)} (c) : freed R κ T L ⊆ freed R κ T (c :: L) := fun _ m =>
  let ⟨d, a, b, e⟩ := mem_freed.1 m
  mem_freed.2 ⟨d, .tail _ a, fun k u => let ⟨d', a', b'⟩ := b k u; ⟨d', .tail _ a', b'⟩, e⟩
theorem note_some {l : Late C S} {x y a u k} :
    ((l.note x a u).sent y k).isSome ↔ (l.sent y k).isSome ∨ y = x ∧ k = a.party := by
  by_cases e : y = x <;> by_cases e' : k = a.party <;> simp [Late.note, e, e']

variable {G : Ground C S} {s : Memory S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Up.Pick} {ls : Ls} {l' : Fin P4}
  {h : Proof.Up.Kept (Value S)} {i : Fin 56} {L : List (Closing S)}
/-- The input to the pad of the lock that the build of party j gives. -/
abbrev built (G : Ground C S) (h : Proof.Up.Kept (Value S)) (l' : Fin P4) (j : Party) : S.Ct × (Fin 5 → S.R) :=
  lockData (G.R.at h.y.2.1) G.T (bare h).2 l' j
theorem honest_eq (m : G.Matches w W i h) : h.x.set \ G.R.bad h.y.2.1 = W.hon G.R := by rw [m.1, m.2.2.2.2.2.2.2.1]
theorem lock_eq (m : G.Matches w W a.i h) (sh : Shown w W a) (hon : a.party ∈ W.hon G.R) (st : G.Steers w.lots W a.i (some o)) :
    a.b = S.eval G.T h.α ∧ o.2 = h.c ∧
      a.onLock G.T W ρ o ls l' = .lock W ρ ls a.i (built G h l' a.party).1 (built G h l' a.party).2 := by
  obtain ⟨e, rfl, -⟩ := m.member sh hon st
  have b : a.b = S.eval G.T h.α := congrArg At.b e
  refine ⟨b, rfl, ?_⟩
  simp only [At.onLock, At.ctL, At.switched, b, ← m.2.2.1]; rfl
theorem sent_lock (z : G.Inv s w) (m : G.Matches w W i h) (hl : ls i = some l') {k ct c} (hon : k ∈ W.hon G.R)
    (v : (w.sent (.lock W ρ ls i ct c) k).isSome) : (ct, c) = built G h l' k := by
  obtain ⟨⟨r, y⟩, e⟩ := Option.isSome_iff_exists.1 v
  obtain ⟨-, -, -, -, _, -, _, -, b, o', _, sh, st, hl', x, -⟩ := z.padded.sent _ _ _ _ e
  cases hl.symm.trans hl'
  obtain ⟨-, -, -, -, e1, e2⟩ := Whole.Wide.Input.lock.inj (x.trans (lock_eq (a := ⟨r, k, i, b, 0⟩) m sh hon st).2.2)
  exact Prod.ext e1 e2
theorem closing_holds (z : G.Inv s w) (m : G.Matches w W i h) (hl : ls i = some l') {d : Closing S} {ct}
    (hon : d.a.party ∈ W.hon G.R) (same : d.z G.T = .z W ρ ls i ct) (sent : (w.sent (d.lock G.T) d.a.party).isSome)
    (blk : d.W.block d.a.i = some d.a.b) (val : d.ls d.a.i = some d.l')
    (holds : Holds S G.κ G.T d.a.party (S.eval G.T h.α) h.x.k h.c l') :
    d.lock G.T = .lock W ρ ls i (built G h l' d.a.party).1 (built G h l' d.a.party).2 ∧ d.Holds G.κ G.T := by
  obtain ⟨⟨r, k, i', b, f⟩, W₁, ρ₁, o₁, ls₁, l₁⟩ := d
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ : W₁ = W ∧ ρ₁ = ρ ∧ ls₁ = ls ∧ i' = i ∧ _ := Whole.Wide.Input.z.inj same
  obtain rfl : l₁ = l' := Option.some.inj (val.symm.trans hl)
  obtain rfl : b = S.eval G.T h.α := Option.some.inj (blk.symm.trans m.2.2.2.1)
  have form := sent_lock z m hl hon sent
  exact ⟨congrArg (fun y : S.Ct × (Fin 5 → S.R) => Whole.Wide.Input.lock W₁ ρ₁ ls₁ i' y.1 y.2) form,
    (congrArg (fun y : S.Ct × (Fin 5 → S.R) => nearest P4 (S.coef (S.phase G.κ y.1) 0)) form).trans holds.1,
    (m.2.2.1 ▸ holds.2 :)⟩
theorem val_closing {τ} (e : (w.t.stage τ).live = some h) (U l F rd) :
    Hop.val G.PR F (summed U (.close τ l)) ((G.κ, G.store w w.t), rd) =
      F (some (G.closed h l)) ((G.κ, G.store w (w.t.set τ .over)), drawnAt (G.R.at h.y.2.1) h.x ++ rd) :=
  (G.sum_op (.close ..) nofun ..).trans ((val_close _ _ (Up.Stage.live_iff.1 e) _).trans (Ground.val_closed ..))
theorem val_guarded {τ} (e : (w.t.stage τ).live = some h) (γ : Seen S) (U l F rd) :
    Hop.val (PG G) F (summed U (.close τ l)) ((G.κ, γ), (G.κ, G.store w w.t), rd) =
      F (some (G.closed h (γ.reported G.R G.κ τ l))) ((G.κ, γ.next G.top G.R G.κ (.sum (.close τ l) 0 0) (some 0)),
        (G.κ, G.store w (w.t.set τ .over)), drawnAt (G.R.at h.y.2.1) h.x ++ rd) :=
  (val_call (PG G) (Sum.inl (Held.Ask.sum (.close τ l) _ _)) ..).trans ((Hyb.avg_map ..).trans
    ((val_call G.PR (Sum.inl (Held.Ask.sum (.close τ (γ.reported G.R G.κ τ l)) _ _))
      (fun r t => F r ((G.κ, γ.next G.top G.R G.κ (.sum (.close τ l) U.target fun _ => U.name) r), t)) _).symm.trans (val_closing e ..)))
theorem Ties.close (nm : Names) (z : G.Inv s w) {γ n} (t : Ties G L w.toLate (γ, (G.right w).2))
    (T : s.tries n i = .told a W ρ o) (hl : ls i = some l') :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧ Ties G (⟨a, W, ρ, o, ls, l'⟩ :: L) t'.1.2 t'.2)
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
      ∃ d ∈ c :: L, d.a.party = k ∧ d.z G.T = .z W' r ls' i ct ∧ (((w.note (c.lock G.T) a u).note (c.z G.T) a u').sent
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
  · simp only [Seen.next, seen, Option.elim] at v
    by_cases e : τ = (W.rid G.N, a.i)
    · rw [e, update_self] at v; cases v
    · exact t.named τ y ((update_of_ne e ..).symm.trans v)
  · simp only [Seen.next, seen, Option.elim] at v
    split_ifs at v with frees
    swap; · exact freed_cons c (t.freed v)
    rcases List.mem_cons.1 v with rfl | v
    swap; · exact freed_cons c (t.freed v)
    obtain ⟨W', j, v1, v2, v3, v4⟩ := t.named _ _ seen
    obtain rfl := one last W' j v1 v2 v3
    rw [Seen.Frees, err] at frees
    have mem {k} (u : k ∈ W'.hon G.R) : k ∈ h.x.set \ G.R.bad h.y.2.1 := honest_eq m ▸ u
    refine mem_freed.2 ⟨c, .head _, fun k u => ?_, v4.symm⟩
    by_cases e : k = a.party
    · refine ⟨c, .head _, e.symm, rfl, rfl, ?_⟩
      show Holds S G.κ G.T a.party a.b (position a.i) o.2 l'
      rw [block, pick, ← m.2.2.1]
      exact frees.2 _ (mem hon)
    obtain ⟨d, md, rfl, eq, sent, blk, val⟩ := t.signed _ _ _ _ _ _ (last k (mem_erase.2 ⟨e, u⟩))
    obtain ⟨p, q⟩ := closing_holds z m hl u eq sent blk val (frees.2 _ (mem u))
    refine ⟨d, .tail _ md, rfl, p.trans (Eq.trans ?_ mine.symm), eq, q⟩
    rw [show built G h l' d.a.party = built G h l' a.party from frees.1 _ (mem u) _ (mem hon)]
  · by_cases e : w.Last G.R (a.onLock G.T W ρ o ls l') a.party
    · rw [same e]
    · have snd (x) : (G.closed h x).2 = (G.closed h l').2 := by dsimp only [Ground.closed]
      simp only [if_neg e, Option.getD_some]
      rw [snd (γ.reported ..)]
end Graupel.Release.Above
