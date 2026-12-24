import Rime.BoundSessions.Proof.Sessions.ShareBoxCalls
import Rime.BoundSessions.Proof.Sessions.ShareBoxOpen
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {s : State ρ W} {a : Above ρ W} {t : BS ρ W} {G : Group (Gs ρ W)}
  {i : Fin ρ.n} {c : Session ρ W} {n : ℕ} {es : List (Entry ρ W)} {bs : List (Sums.Content ρ W)} {e : Entry ρ W} {b : Sums.Content ρ W}
def others (g : Table ρ W) (G : Group (Gs ρ W)) (i : Fin ρ.n) (c : Session ρ W) (e : Entry ρ W) (h : Fin ρ.n) : Wraps ρ :=
  if h ∈ c.S.1.erase i then (if h ∈ W.C then g (.pad G.gid h (c.commits h)) else e.pads h) else 0
theorem sum_full (hi : i ∈ c.S.1) (hC : i ∉ W.C) (mine : Wraps ρ) {c' : Session ρ W} (hS : c'.S = c.S) (hc : ∀ k ∈ c'.S.1, c'.commits k = c.commits k) :
    ∑ h, full g G { e with pads := update e.pads i mine } c' h = ∑ h, others g G i c e h + mine := by
  have (h : Fin ρ.n) : full g G { e with pads := update e.pads i mine } c' h = others g G i c e h + if h = i then mine else 0 := by
    unfold full others
    by_cases k : h = i
    · subst k; simp [hS, hi, hC]
    · by_cases m : h ∈ c.S.1
      · rw [hc h (hS ▸ m)]; simp [hS, m, k]
      · simp [hS, m, k]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
theorem tie_bind (tie : Tie g s a t) (hG : s.base.group = some G) (good : Good s i c) (r : Found g G s a t i c n es bs e b)
    (hi : i ∈ c.S.1) (hC : i ∉ W.C) {K : Kept ρ W} (grown : Grown g s.kept K) (l : ℕ × ℕ) {k k' : Link ρ W} (hk : strip k' = strip k)
    (tok : Tok ρ) (msg : Bytes) (p : Option (Fin ρ.K → Option Pick))
    (hp : p = if ∀ h ∈ b.honest, (update b.x i (some tok.x) h).isSome then
      some (picksAt g.f G c (∑ h, others g G i c e h + (tok.sw - highs G.A tok.x))) else none) :
    Tie g (after s i l k [.bind c.S c.ssid msg] { K with
        cells := update K.cells ((G.gid, i), tok.sd) (some (tok.cm, tok.sw - highs G.A tok.x)), opened := (i, tok, c) :: K.opened })
      (later a { a with cells := update a.cells ((G.gid, i), tok.sd) (some (tok.cm, tok.sw - highs G.A tok.x))
                        entries := es.set n { e with pads := update e.pads i (tok.sw - highs G.A tok.x) } } i l k' [.bind c.S c.ssid msg])
      { t with contents := bs.set n { b with x := update b.x i (some tok.x), picks := p } } := by
  obtain ⟨cells, sent, opened, signed⟩ := grown.fields
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.1 r.entry
  have cts : (es.set n { e with pads := update e.pads i (tok.sw - highs G.A tok.x) }).map (·.ct) = es.map (·.ct) := by
    rw [List.map_set]; exact List.ext_getElem (by simp) fun m _ _ => by
      rw [List.getElem_set]; split_ifs with h; exacts [by subst h; simp [he], rfl]
  have unsent (k h) : ¬ (s.kept.sent (c.ssid, k) h).isSome := fun m => good.unsigned h (tie.sent _ _ _ m)
  refine { tie with
    log := congrArg _ tie.log
    cells := by simp only [after, later, tie.cells, cells]
    links := fun y => ?_
    length := by simp only [later, List.length_set, r.length]
    once := cts ▸ r.once
    cover := ?_
    sent := fun ct k h m => (tie.sent ct k h (sent ▸ m)).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => And.imp_left (signed ▸ id)
    none := fun h => by cases hG.symm.trans h
    both := fun G' hG' m e' b' he' hb' => ?_ }
  · by_cases h : y = (i, l)
    · simp only [after, later, h, update_self, hk]
    · simp only [after, later, update_of_ne h, tie.links]
  · rintro h ct ⟨a', c', o, rfl⟩
    refine cts ▸ (List.mem_cons.1 o).elim (fun o => ?_) fun o => r.cover _ (tie.cover h _ ⟨a', c', opened ▸ o, rfl⟩)
    cases o; exact List.mem_map.2 ⟨e, he ▸ List.getElem_mem hn, r.ct⟩
  obtain rfl : G = G' := Option.some.inj (hG.symm.trans hG')
  simp only [later] at he'
  by_cases hm : m = n
  · subst hm
    rw [List.getElem?_set_self hn, Option.some.injEq] at he'
    rw [List.getElem?_set_self (r.length ▸ hn), Option.some.injEq] at hb'
    subst he' hb'
    have old {h a' c'} (o : (h, a', c') ∈ K.opened) (ec : c'.ssid = e.ct) : (h, a', c') ∈ s.kept.opened ∧ c'.ssid = c.ssid ∧ h ≠ i :=
      ⟨opened ▸ o, ec.trans r.ct, fun x => good.first ⟨a', c', x ▸ opened ▸ o, ec.trans r.ct⟩⟩
    refine ⟨fun h a' c' o ec => ?_, fun h m => ?_, ⟨i, tok, c, List.mem_cons_self, r.ct.symm⟩, fun q hq => ?_, fun hq => ?_,
      fun m => by simp [r.spoilt] at m, fun h m => by simp [r.flags] at m, fun h k => ?_, fun h k z v m => ?_,
      fun h f m => by simp [r.flags] at m⟩
    · rcases List.mem_cons.1 o with o | o
      · cases o; exact ⟨r.S, r.mu, update_self .., update_self ..⟩
      · obtain ⟨o, ec, ne⟩ := old o ec
        obtain ⟨hS, hmu, -⟩ := good.same h a' c' o ec
        simp only [update_of_ne ne]
        exact ⟨r.S.trans hS.symm, r.mu.trans hmu.symm, r.opened h a' c' o ec⟩
    · by_cases x : h = i
      · exact ⟨tok, c, x ▸ List.mem_cons_self, r.ct.symm⟩
      · obtain ⟨a', c', o, ec⟩ := r.bound h (by simpa only [update_of_ne x] using m)
        exact ⟨a', c', List.mem_cons_of_mem _ (opened ▸ o), ec.trans r.ct.symm⟩
    · subst hp
      simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hq
      refine ⟨hq.1, fun h a' c' o ec => ?_⟩
      rcases List.mem_cons.1 o with o | o
      · cases o; rw [sum_full hi hC _ rfl fun _ _ => rfl, hq.2]
      · obtain ⟨o, ec, -⟩ := old o ec
        obtain ⟨hS, hmu, hs, hc⟩ := good.same h a' c' o ec
        rw [sum_full hi hC _ hS hc, ← hq.2]; unfold picksAt; rw [hmu, hs]
    · subst hp
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_forall] at hq
      obtain ⟨h, m, x⟩ := hq
      exact ⟨h, m, Option.not_isSome_iff_eq_none.1 x⟩
    · simp only [after, sent, r.ct, unsent, r.flags]; simp
    · exact absurd (by simp only [after, sent, r.ct] at m; rw [m]; rfl) (unsent k h)
  · rw [List.getElem?_set_ne (Ne.symm hm)] at he' hb'
    have x := r.others m hm e' b' he' hb'
    have ne : e'.ct ≠ c.ssid := fun h => by
      obtain ⟨hm', he'⟩ := List.getElem?_eq_some_iff.1 he'
      refine hm ((List.Nodup.getElem_inj_iff r.once (hi := by simpa using hm') (hj := by simpa using hn)).1 ?_)
      simp only [List.getElem_map, he', he, h, r.ct]
    have old {h a' c'} (o : (h, a', c') ∈ (i, tok, c) :: K.opened) (ec : c'.ssid = e'.ct) : (h, a', c') ∈ s.kept.opened :=
      (List.mem_cons.1 o).elim (fun o => by cases o; exact absurd ec.symm ne) fun o => opened ▸ o
    have up {h ct} : Opened s.kept h ct → Opened { K with opened := (i, tok, c) :: K.opened } h ct :=
      fun ⟨a', c', o, ec⟩ => ⟨a', c', List.mem_cons_of_mem _ (opened ▸ o), ec⟩
    have up' {h ct} : Signed s.kept h ct → Signed K h ct := fun ⟨a', c', o, m, ec⟩ => ⟨a', c', o, signed ▸ m, ec⟩
    exact ⟨fun h a' c' o ec => x.opened h a' c' (old o ec) ec, fun h m => up (x.bound h m), x.made.imp fun _ => up,
      fun q hq => ⟨(x.picks q hq).1, fun h a' c' o ec => (x.picks q hq).2 h a' c' (old o ec) ec⟩, x.waiting,
      fun m => (x.spoilt m).imp fun _ => up', fun h m => up' (x.flags h m), sent ▸ x.sent, sent ▸ x.value,
      fun h f hf k fk q hq y hy => (x.give h f hf k fk q hq y hy).imp fun _ m => ⟨List.mem_append_right _ m.1, m.2⟩⟩
end Rime.BoundSessions.Share.Box
