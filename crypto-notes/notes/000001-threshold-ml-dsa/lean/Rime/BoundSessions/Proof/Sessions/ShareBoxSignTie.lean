import Rime.BoundSessions.Proof.Sessions.ShareBoxCalls
import Rime.BoundSessions.Proof.Sessions.ShareBoxSignRight
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {J : Job ρ W} {G : Group (Gs ρ W)} {s : State ρ W} {a : Above ρ W}
  {t : BS ρ W} {e : Entry ρ W} {b : Sums.Content ρ W}
structure Ready (g : Table ρ W) (J : Job ρ W) (G : Group (Gs ρ W)) (s : State ρ W) (t : BS ρ W) (e : Entry ρ W)
    (b : Sums.Content ρ W) : Prop where
  (both : Both g G s t e b) (ct : e.ct = J.c.ssid) (S : b.S = J.c.S) (x : b.x J.i = some J.x) (E : t.shares J.i = some J.E)
  (flags : b.flags J.i = none) (mem : J.i ∈ b.honest) (picks : ∀ p ∈ b.picks, p = J.p)
  (blocked : b.picks = none → ∃ h ∈ J.rest, b.flags h = none)
theorem Ready.rest (r : Ready g J G s t e b) : J.rest = b.honest.erase J.i := by rw [Job.rest, ← r.S]; rfl
theorem Ready.bare (r : Ready g J G s t e b) (k ch) : Box.bare t b k ch J.i = J.plain k ch := by
  simp only [Box.bare, Job.plain, r.x, r.E, r.S, Option.elim_some, Option.getD_some]
theorem Ready.released (r : Ready g J G s t e b) {u k} (f : J.flag u k) :
    (J.marked b u).Released k ↔ ∀ h ∈ J.rest, (s.kept.sent (J.c.ssid, k) h).isSome := by
  rw [r.rest, ← r.ct]
  refine ⟨fun x h m => ?_, fun x h m => ?_⟩
  · have := x h (mem_of_mem_erase m)
    simp only [Job.marked, update_of_ne (ne_of_mem_erase m)] at this
    exact (r.both.sent h k).2 this
  · by_cases q : h = J.i
    · subst q; exact ⟨J.flag u, by simp [Job.marked], f⟩
    · simp only [Job.marked, update_of_ne q]
      exact (r.both.sent h k).1 (x h (mem_erase.2 ⟨q, m⟩))
theorem Ready.law (r : Ready g J G s t e b) (u : Coins ρ) : J.law g s.kept.sent u = J.other g t b e u := by
  funext k
  unfold Job.law Job.other
  split_ifs with f
  swap
  · rfl
  congr 1
  unfold Job.share Job.sum
  cases q : b.picks with
  | none =>
    obtain ⟨h, m, n⟩ := r.blocked q
    rw [if_neg fun x => ?_, if_neg (by simp)]
    · rfl
    · obtain ⟨_, y, -⟩ := (r.both.sent h k).1 (r.ct ▸ x h m)
      simp [n] at y
  | some p =>
    obtain rfl := r.picks p q
    by_cases all : ∀ h ∈ J.rest, (s.kept.sent (J.c.ssid, k) h).isSome
    swap
    · rw [if_neg all, if_neg fun x => all ((r.released f).1 x.2)]; rfl
    rw [if_pos all, if_pos ⟨rfl, (r.released f).2 all⟩]
    cases y : J.p k with
    | none => simp [Job.flag, y] at f
    | some x =>
      simp only [Option.map_some, Option.elim_some]
      have each : ∀ h ∈ J.rest, (s.kept.sent (J.c.ssid, k) h).elim 0 (fun y => y.1 - y.2) =
          -(Box.bare t b k x.c h + ((e.sent k h).2 - (e.sent k h).1)) := fun h m => by
        obtain ⟨⟨z, v⟩, w⟩ := Option.isSome_iff_exists.1 (all h m)
        obtain ⟨h1, h2⟩ := r.both.value h k z v (r.ct ▸ w) _ q x y
        rw [w, Option.elim_some, h1, h2]
        generalize Box.bare t b k x.c h = p; generalize (e.sent k h).2 = o
        show z - (p + o) = _
        abel
      rw [sum_congr rfl each, ← add_sum_erase _ _ r.mem, ← r.rest, r.bare, sum_neg_distrib, sum_add_distrib, Job.v, y,
        Option.elim_some]
      congr 1; abel
theorem other_support {u : Coins ρ} {z} (h : z ∈ (each ρ.K (J.other g t b e u)).support) (k) : (z k).isSome = J.flag u k := by
  have : ∀ {n : ℕ} (law : Fin n → PMF (Option (Vec 5 Fq))), ∀ z ∈ (each n law).support, ∀ k, z k ∈ (law k).support := by
    intro n
    induction n with
    | zero => exact fun _ _ _ k => k.elim0
    | succ n ih =>
      intro law z hz k
      obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨v, hv, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      cases k using Fin.cases
      exacts [hx, ih _ v hv _]
  have m := this _ z h k
  unfold Job.other at m
  split_ifs at m with f
  · obtain ⟨y, -, w⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    rw [← w, f]; rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 m]; simpa using f
theorem Both.apart {s' : State ρ W} {t' : BS ρ W} (x : Both g G s t e b) (o : s'.kept.opened = s.kept.opened)
    (sent : ∀ k, s'.kept.sent (e.ct, k) = s.kept.sent (e.ct, k)) (signed : ∀ y ∈ s.kept.signed, y ∈ s'.kept.signed)
    (log : ∀ y ∈ s.base.log, y ∈ s'.base.log) (ht : t'.shares = t.shares) : Both g G s' t' e b :=
  have y := x.more (s' := { s' with kept := { s'.kept with sent := s.kept.sent } }) ⟨o, rfl, signed, log⟩ ht
  { y with
    sent := fun i k => by rw [sent]; exact y.sent i k
    value := fun i k => by rw [sent]; exact y.value i k }
variable {K : Kept ρ W} {tk : Tok ρ} {o : Fin ρ.n → Wraps ρ} {u : Coins ρ} {z : Fin ρ.K → Option (Vec 5 Fq)}
theorem Ready.both_after (r : Ready g J G s t e b) (k : Alike [(J.i, tk, J.c, o)] s.kept K) (hz : ∀ k, (z k).isSome = J.flag u k)
    (l lk) {t' : BS ρ W} (ht : t'.shares = t.shares) :
    Both g G (after s J.i l lk [.answer J.c.ssid (given J.p z)] (J.after g z K)) t' (J.noted g e z) (J.marked b u) := by
  obtain ⟨-, ho, hs⟩ := J.after_same g z K
  have op : (J.after g z K).opened = s.kept.opened := ho.trans k.2.1
  have sg : (J.after g z K).signed = (J.i, tk, J.c, o) :: s.kept.signed := hs.trans k.2.2.2
  have here (j) : (J.after g z K).sent (e.ct, j) = J.put g j (z j) (s.kept.sent (e.ct, j)) := by
    rw [r.ct, J.after_here, k.2.2.1]
  have away (j h) (n : h ≠ J.i) : (J.after g z K).sent (e.ct, j) h = s.kept.sent (e.ct, j) h := by
    rw [here]; cases z j <;> simp [Job.put, update_of_ne n]
  have none (j) : s.kept.sent (e.ct, j) J.i = none := by
    simpa [r.flags] using r.both.sent J.i j
  have mine (j) : (J.after g z K).sent (e.ct, j) J.i = (z j).map (·, J.v g j) := by
    rw [here]; cases z j <;> simp [Job.put, none]
  have new : Signed (J.after g z K) J.i e.ct := ⟨tk, J.c, o, by simp [sg], r.ct.symm⟩
  have y := r.both.more (s' := { after s J.i l lk [.answer J.c.ssid (given J.p z)] (J.after g z K) with
    kept := { J.after g z K with sent := s.kept.sent } }) (t' := t')
    ⟨op, rfl, fun x m => by simp [sg, m], fun _ => List.mem_append_right _⟩ ht
  refine ⟨y.opened, y.bound, y.made, y.picks, y.waiting, fun _ => ⟨_, new⟩, fun h f => ?_, fun h j => ?_,
    fun h j zz v w p hp x hx => ?_, fun h f hf j fj p hp x hx => ?_⟩
  · by_cases q : h = J.i
    · exact q ▸ new
    · exact y.flags h (by simpa only [Job.marked, update_of_ne q] using f)
  · by_cases q : h = J.i
    · subst q; exact (congrArg (Option.isSome · = true) (mine j)).to_iff.trans (by simp [Job.marked, hz])
    · exact (congrArg (Option.isSome · = true) (away j h q)).to_iff.trans
        (by simpa only [Job.marked, update_of_ne q] using r.both.sent h j)
  · by_cases q : h = J.i
    · subst q
      obtain rfl := r.picks p hp
      have w := (mine j).symm.trans w
      obtain ⟨z₀, hz₀, w⟩ := Option.map_eq_some_iff.1 w
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj w
      have bb : Box.bare t' (J.marked b u) j x.c J.i = J.plain j x.c := by rw [← r.bare]; unfold Box.bare; rw [ht]; rfl
      simp only [Job.noted, update_self, hz₀, Option.map_some, Option.getD_some, bb, Job.v, Option.mem_def.1 hx, Option.elim_some,
        and_self]
    · simp only [Job.noted, update_of_ne q]
      exact y.value h j zz v ((away j h q).symm.trans w) p hp x hx
  · by_cases q : h = J.i
    · subst q
      obtain rfl := r.picks p hp
      obtain rfl : J.flag u = f := by simpa [Job.marked] using hf
      refine ⟨given J.p z, by simp [after, Job.noted, r.ct], List.mem_filterMap.2 ⟨j, List.mem_finRange _, ?_⟩⟩
      obtain ⟨z₀, hz₀⟩ := Option.isSome_iff_exists.1 ((hz j).trans fj)
      simp [hz₀, Option.mem_def.1 hx]
    · exact y.give h f (by simpa only [Job.marked, update_of_ne q] using hf) j fj p hp x hx
theorem Ready.tie (r : Ready g J G s t e b) (x : Tie g s a t) (hG : s.base.group = some G) {n : ℕ} (he : a.entries[n]? = some e)
    (k : Alike [(J.i, tk, J.c, o)] s.kept K) (hz : ∀ k, (z k).isSome = J.flag u k) (l) {lk lk' : Link ρ W} (hl : strip lk' = strip lk) :
    Tie g (after s J.i l lk [.answer J.c.ssid (given J.p z)] (J.after g z K))
      (later a { a with entries := a.entries.set n (J.noted g e z) } J.i l lk' [.answer J.c.ssid (given J.p z)])
      { t with contents := t.contents.set n (J.marked b u) } := by
  obtain ⟨hc, ho, hs⟩ := J.after_same g z K
  have op : (J.after g z K).opened = s.kept.opened := ho.trans k.2.1
  have sg : (J.after g z K).signed = (J.i, tk, J.c, o) :: s.kept.signed := hs.trans k.2.2.2
  obtain ⟨lt, ge⟩ := List.getElem?_eq_some_iff.1 he
  have cts : (a.entries.set n (J.noted g e z)).map (·.ct) = a.entries.map (·.ct) := by
    rw [List.map_set, show (J.noted g e z).ct = (a.entries.map (·.ct))[n]'(by simpa using lt) by simp [ge, Job.noted],
      List.set_getElem_self]
  have y := x.more J.i l [.answer J.c.ssid (given J.p z)] (K := { J.after g z K with sent := s.kept.sent }) hl
    (hc.trans k.1) op rfl fun _ m => by simp [sg, m]
  refine { y with
    length := by simpa [later] using x.length
    once := by simpa only [later, cts] using x.once
    cover := fun h ct m => by simpa only [later, cts] using y.cover h ct m
    sent := fun ct j h w => ?_
    none := fun n => by simp [after, hG] at n
    both := fun G' hG' m e' b' he' hb' => ?_ }
  · by_cases q : ct = J.c.ssid ∧ h = J.i
    · exact ⟨tk, J.c, o, by simp [after, sg, q.2], q.1.symm⟩
    · refine y.sent ct j h ?_
      by_cases c : ct = J.c.ssid
      · have n : h ≠ J.i := fun v => q ⟨c, v⟩
        simp only [after, c, J.after_here, k.2.2.1] at w ⊢
        revert w; cases z j <;> simp [Job.put, update_of_ne n]
      · simpa only [after, J.after_away g z K c, k.2.2.1] using w
  · obtain rfl : G = G' := Option.some.inj (hG.symm.trans hG')
    by_cases q : n = m
    · subst q
      simp only [later, List.getElem?_set_self lt, Option.some.injEq] at he'
      simp only [List.getElem?_set_self (x.length ▸ lt), Option.some.injEq] at hb'
      subst he' hb'
      exact r.both_after k hz l lk rfl
    · simp only [later, List.getElem?_set_ne q] at he' hb'
      have ne : e'.ct ≠ J.c.ssid := fun c => q <| by
        obtain ⟨lt', ge'⟩ := List.getElem?_eq_some_iff.1 he'
        exact (List.Nodup.getElem_inj_iff x.once (hi := by simpa using lt) (hj := by simpa using lt')).1
          (by simp [ge, ge', c, r.ct])
      exact (x.both G hG m e' b' he' hb').apart op (fun j => (J.after_away g z K ne j).trans (by rw [k.2.2.1]))
        (fun _ m => by simp [after, sg, m]) (fun _ => List.mem_append_right _) rfl
end Rime.BoundSessions.Share.Box
