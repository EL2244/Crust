import Model.TR.IdB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
attribute [local irreducible] unifT valV readLong form syms
variable {c : Cx} {u : VU} {W : World} {v : VSt} {τ : Table Bytes Y} {L : List LSt} {h n t : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common} {k : Key} {x : Reply} {e : Id → Vec} {w : Vec}

noncomputable def sentW (c : Cx) (W : World) (h n : Nat) (P : Proc) (cs : List Common) (w : Vec) (nm : Tn) (y : Id → Vec) : World :=
  W.put h { P with cs := some cs, sent := w } ((P.at c.W n (cs, none)).mkTags nm y)
section
variable (U : Up W h n ns P (some cs))
include U
theorem post_kg (hk : P.hd.kind = .keygen) : ctrl c.W c.cap c.E false W (.reply h x) = keygenPost c.W c.E W h P n ns cs x := by
  simp only [ctrl, U.here, U.dead, U.run, U.cs, hk]
theorem post_b (hk : P.hd.kind = .batch) : ctrl c.W c.cap c.E false W (.reply h x) = batchPost c.W W h P n cs x := by
  simp only [ctrl, U.here, U.dead, U.run, U.cs, hk]
theorem does_seed (hk : P.hd.kind = .keygen) (l : cs.length = 22) (ok : x.com.sum.Len (2865, 2865) ∧ x.com.word = .none)
    (hw : w = form c.E (u.1.out n P.i) (u.1.key n P.i).sec .seed) :
    Does c u W (.reply h x) (.out (.msg { ent := w })) (sentW c W h n P (cs ++ [x.com]) w .omega fun _ => w) := fun d => by
  unfold Steps; rw [post_kg U hk]; unfold keygenPost; dsimp only
  rw [if_pos l, if_neg (not_not_intro ok)]
  exact (Ph.form c.E c.cap d _ _ _ _ _ _ _).trans (by rw [← hw]; exact Eqv.refl _)
theorem does_tz (hk : P.hd.kind = .keygen) (l : cs.length = 23)
    (ok : (P.at c.W n (cs, none)).echo W.tags .omega P.sent (12, 0) TieOk x = .ok e)
    (hw : w = form c.E (u.1.out n P.i) (u.1.key n P.i).sec (.tz (rhoOf (valV (P.at c.W n (cs, none)).G x.com.ents (12, 0)).p) (cs.getD 22 .nil).sum)) :
    Does c u W (.reply h x) (.out (.msg { ent := w }))
      (sentW c W h n P (cs ++ [x.com]) w .Tz (syms (P.at c.W n (cs, none)).f w)) := fun d => by
  unfold Steps; rw [post_kg U hk]; unfold keygenPost; dsimp only
  rw [if_neg (by omega), if_pos l, ok]
  exact (Ph.form c.E c.cap d _ _ _ _ _ _ _).trans (by rw [← hw]; exact Eqv.refl _)
theorem does_tee (hk : P.hd.kind = .keygen) (l : cs.length = 24) (ok : (P.at c.W n (cs, none)).spread W.tags .Tz P.sent x = .ok e)
    {y : Vec} (hy : y = form c.E (u.1.out n P.i) (u.1.key n P.i).sec (.tee (tieOf (cs.getD 23 .nil).word)))
    (hw : w = ⟨y.p, (valV (P.at c.W n (cs, none)).G e (0, groups (P.at c.W n (cs, none)).f 1536)).q ++ y.q⟩) :
    Does c u W (.reply h x) (.out (.msg { ent := w })) (sentW c W h n P (cs ++ [x.com]) w .T fun _ => w) := fun d => by
  unfold Steps; rw [post_kg U hk]; unfold keygenPost; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos l, ok]
  exact (Ph.form c.E c.cap d _ _ _ _ _ _ _).trans (by rw [hw, hy]; exact Eqv.refl _)
theorem steps_writeK {d : Dist Om} (hk : P.hd.kind = .keygen) (l : cs.length = 25) {a : At} (ha : a = P.at c.W n (cs, none))
    (ok : a.echo W.tags .T P.sent (51, groups a.f 1536 + 49) (· = .none) x = .ok e)
    (kt : KeyTie ⟨(valV a.G e (51, groups a.f 1536 + 49)).p,
      (valV a.G e (51, groups a.f 1536 + 49)).q.drop (groups a.f 1536)⟩ (cs.getD 22 .nil).sum (tieOf (cs.getD 23 .nil).word))
    (hy : k = ⟨rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p, moveT (c.E.xa (rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p))
      (readLong ptQ a.f a.G (fun j => (e j).q) 1536) (dOf (cs.getD 22 .nil).sum)⟩)
    (hd : W.disk P.p = none) :
    Steps c d W (v, τ, L) (.reply h x) (.out (.msg {})) (wroteW c W h n ns P (cs ++ [x.com]) k)
      (wroteV v n P (cs.getD 22 .nil).sum, τ, L) := fun f => by
  subst ha
  rw [post_kg U hk]; unfold keygenPost; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos l, ok]; dsimp only [onOk]
  rw [if_neg (not_not_intro kt), write_run hd, E_pure, hy]
theorem does_loaded (hk : P.hd.kind = .batch) (l : cs.length = (c.W.par P.hd).k + 7)
    (ok : (P.at c.W n (cs, none)).spread W.tags .load P.sent x = .ok e)
    (hw : w = valV (P.at c.W n (cs, none)).G e (groups (P.at c.W n (cs, none)).f 2816, groups (P.at c.W n (cs, none)).f (1536 * P.hd.K))) :
    Does c u W (.reply h x) (.out (.msg { ent := w })) (sentW c W h n P (cs ++ [x.com]) w .loaded fun _ => w) := fun d => by
  unfold Steps; rw [post_b U hk]; unfold batchPost; dsimp only
  rw [if_pos l, ok, hw]; exact Eqv.refl _
theorem does_ready (hk : P.hd.kind = .batch) (l : cs.length = (c.W.par P.hd).k + 8) {a : At} (ha : a = P.at c.W n (cs, none))
    (ok : a.echo W.tags .loaded P.sent (groups a.f 2816, groups a.f (1536 * P.hd.K)) (· = .none) x = .ok e) :
    Does c u W (.reply h x) (.out .quiet) (W.put h { P with
      cs := some (cs ++ [x.com]), st := readLong ptP a.f a.G (fun j => (e j).p) 2816
      wh := readLong ptQ a.f a.G (fun j => (e j).q) (1536 * P.hd.K), unused := (c.W.par P.hd).codes cs }) := fun d => by
  subst ha
  unfold Steps; rw [post_b U hk]; unfold batchPost; dsimp only
  rw [if_neg (by omega), if_pos l, ok]; exact Eqv.refl _
theorem does_last (hk : P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ 26 ≤ cs.length)) {d : Disk} (hd : W.disk P.p = some d)
    (ok : (P.at c.W n (cs, none)).echo W.tags .stored P.sent (0, 0) (· = .none) x = .ok e) :
    Does c u W (.reply h x) (.report ⟨P.p.1, d.name, d.key, d.old⟩)
      { W.put h { P with dead := true } with mark := upd W.mark P.p true } := fun g => by
  have a : ctrl c.W c.cap c.E false W (.reply h x) = lastEcho c.W W h P n cs x := by
    rcases hk with hk | ⟨hk, l⟩
    · simp only [ctrl, U.here, U.dead, U.run, U.cs, hk]
    · rw [post_kg U hk]; unfold keygenPost; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold Steps; rw [a]; unfold lastEcho; rw [ok]; simp only [onOk, hd]; exact Eqv.refl _
end

end E2E.TR
