import Adaptive.Many
import Adaptive.ManyLogB
/-! Each line begun of the model has its entry in the list of the game. -/
namespace Threshold.Moulin.Log
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w w' : World Lang.Store} {s s' : Shadow} {t t' : RWorld K} {b b' : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {u L : Lim} {l l' : Reqs}

/-- The input of a request with the items I and the string M'. -/
def Reads (inp M : Bytes) (I : List Nat) (M' : Bytes) : Prop :=
  M' = inp.take 32 ++ M ∧ (inp.take 32).length = 32 ∧ I = codesOf (inp.drop 32) ∧ IsBytes inp ∧ inp.length % 2 = 0
def Noted (w : World Lang.Store) (l : Reqs) (s : Shadow) (t : RWorld K) (hd : E2E.Head) (rid : Y) (i : Place) (I : List Nat) (M' : Bytes) : Prop :=
  ∃ (h : Nat) (Q : Proc Lang.Store) (j : Nat × Face) (rp : RProc K) (inp M : Bytes) (c : Call), w.procs[h]? = some Q ∧ s.ix.getD h none = some j ∧
    t.procs[j.1]? = some rp ∧ rp.hd = hd ∧ rp.i = i ∧ rp.rid = some rid ∧ Q.calls.find? (·.e = .first) = some c ∧
    (Q.who, Q.req inp, M) ∈ l ∧ Reads inp M I M' ∧ Tie Q.task.msg hd
def Inv (w : World Lang.Store) (l : Reqs) (s : Shadow) (t : RWorld K) : Prop :=
  Faces s ∧ ∀ hd rid i th I M', .begun hd rid i th I M' ∈ t.log → Noted w l s t hd rid i I M'
theorem Noted.mono {hd rid i I M'} (a : Noted w l s t hd rid i I M') (h1 : Grown w w') (h2 : Held s s') (h3 : Stays t t') (h4 : l ⊆ l') :
    Noted w' l' s' t' hd rid i I M' := by
  obtain ⟨h, Q, j, rp, inp, M, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨Q', b1, b2, b3, b4⟩ := h1 h Q a1
  obtain ⟨f, c1⟩ := h2.2 h j a2
  obtain ⟨rp', d1, d2, d3, d4⟩ := h3 _ rp a3
  have e : Q'.req inp = Q.req inp := by simp only [Proc.req, b2, b3, a7, find_prefix b4 a7]
  exact ⟨h, Q', (j.1, f), rp', inp, M, c, b1, c1, d1, d2.trans a4, d3.trans a5, d4 _ a6, find_prefix b4 a7, by rw [b2, e]; exact h4 a8, a9, b3 ▸ a10⟩

theorem fresh_line (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (F : Faces s) (c : Cmd XQ)
    (hu : (u.add c).le L) {a : Threshold.Ans} (g1 : Gives Ω (stepP code W E pad w c) (a, w'))
    (g2 : Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) t b) (((a, s'), t'), b'))
    {hd rid i th I M'} (v : .begun hd rid i th I M' ∈ t'.log) : .begun hd rid i th I M' ∈ t.log ∨ Noted w (begins w c w') s t hd rid i I M' := by
  by_cases hc : ∀ n e inp msg, c ≠ .call n e inp msg
  · exact .inl (play_mute (mute_red c hc) g2 ▸ v)
  obtain ⟨n, e, inp, msg, rfl⟩ : ∃ n e inp msg, c = .call n e inp msg :=
    Classical.byContradiction fun z => hc fun n e inp msg y => z ⟨n, e, inp, msg, y⟩
  have sp : s.w.procs[n]? = w.procs[n]?.map blankP := by rw [h.shadow.2.2.2, List.getElem?_map]
  cases hQ : w.procs[n]? with
  | none =>
    simp only [red, sp, hQ, Option.map_none] at g2
    cases g2; exact .inl v
  | some Q =>
  rw [hQ, Option.map_some] at sp
  by_cases he : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
  case neg =>
    simp only [red, sp, if_neg he] at g2
    cases g2; exact .inl v
  obtain ⟨-, hA⟩ := hR.call W hW _ _ (tied Ω hE hp) e he inp.nat msg.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
  obtain ⟨put, e1⟩ : ∃ put, stepP code W E pad w (.call n e inp msg) =
      onto (askE E pad) (w.run (codeMachine code) Q ⟨e, 0, inp.nat, msg.nat, []⟩ [] put) := ⟨_, by simp only [stepP, step, hQ, if_pos he]; rfl⟩
  rw [e1] at g1
  rw [red_call sp he] at g2
  unfold Lang.marks at hA
  have ev : Gives Ω (onto (askE E pad) ((code e).events [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []])) _ :=
    gives_onto (gives_askE Ω E pad) (Lang.events_gives ..)
  generalize Lang.trace (oracleOf Ω E pad) (code e) [Q.store.1, Q.store.2, inp.nat, msg.nat, [], []] = z at hA ev
  obtain ⟨ans, t₁, b₁, p1, p2⟩ := play_bind g2
  rw [play_mute (mute_seen ..) p2] at v
  obtain ⟨hon, k⟩ := h.procs n Q hQ
  split at k
  · rw [k.1] at p1
    cases p1; exact .inl v
  · next P₀ hP =>
    obtain ⟨j, k1, k⟩ := k
    have A := hA _ k.rep
    obtain ⟨t₂, b₂, m1, m, -, -⟩ := model_call (L := L) h hQ hP k hu.1 hu.2.2.2 e inp.nat msg.nat
    rw [k1] at p1
    cases (show Gives Ω (playR codec L (setup W hW) E (give (cmds (setup W hW) j.2 (party Q.who) j.1 e inp.nat msg.nat)) t b) _ by
      simpa [blankP] using p1).unique m1
    refine ((m.log _ fun _ _ h => by cases h).1 v).symm.imp id fun q => ?_
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := begun_call e inp.nat msg.nat q k.inv
    obtain ⟨r1, r2, r3⟩ := begun_codes q (q1.imp_right (·.1))
    obtain ⟨-, a2, -, a4, -⟩ := st_after_keeps (o := opsOf Ω E) Q.calls P₀ k.started.inv
    have kb := k.started.kind.2.1 (a2 ▸ q5)
    have wi := k.started.who.2
    rw [if_neg (by rw [kb]; decide), k.started.who.1] at wi
    obtain ⟨rp, x1, bx⟩ := k.box
    obtain ⟨c, c1, -⟩ := k.rid _ r2
    have fc := k.face.resolve_right fun y => by rw [stuck_call k.inv y.1] at q; cases q
    have rep := A.reply
    rw [replies_noLeak] at rep
    have loud : ∃ o ∈ replies z, o.1 ≠ [] := ⟨_, by rw [rep]; exact List.mem_singleton.2 rfl, by
      split
      · exact fun v => q6 (List.append_eq_nil_iff.1 v).2
      · exact q6⟩
    have more : w'.begun.length ≠ w.begun.length := by
      unfold World.run at g1
      rw [st_onto_map'] at g1
      cases g1.unique (ev.map _)
      dsimp only
      rw [if_pos ⟨q1.imp_right fun v => ⟨v.1, fun y => v.2 (by rw [a4, wi]; exact asked_mask (by rw [asked_take]; exact y))⟩, kb,
        loud⟩]
      simp
    refine ⟨n, Q, j, rp, inp.nat, msg.nat, c, hQ, k1, x1, bx.same.2.1.trans q3.symm, bx.same.2.2.2.1.trans q4.symm,
      bx.same.2.2.2.2.2.2.1.trans r2, c1, by simp only [begins, if_neg more, hQ]; exact List.mem_cons_self,
      ⟨q2.1, q2.2, r1, st_isBytes_nat _, r3⟩, ?_⟩
    have := F n _ j sp k1 kb
    rw [fc] at this
    exact q3 ▸ this
theorem Inv.step (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (x : Inv w l s t) (c : Cmd XQ)
    (hu : (u.add c).le L) {a : Threshold.Ans} (g1 : Gives Ω (stepP code W E pad w c) (a, w'))
    (g2 : Gives Ω (playR codec L (setup W hW) E (red code room W (setup W hW) E pad s c) t b) (((a, s'), t'), b')) :
    Inv w' (begins w c w' ++ l) s' t' := by
  have H : Held s s' := play_all (red_held (by rw [h.size.2.1, h.shadow.2.2.2, List.length_map]) (fun p e hon y => by
    rw [(h.made p e hon (h.shadow.1 ▸ y)).2.1]; exact Kem.length_ek _) x.1 c) g2
  exact ⟨H.1, fun hd rid i th I M' v => (fresh_line hR hE hp h x.1 c hu g1 g2 v).elim
    (fun y => (x.2 _ _ _ _ _ _ y).mono (step_grown c g1) H (play_stays g2) (List.subset_append_right ..))
    fun y => y.mono (step_grown c g1) H (play_stays g2) (List.subset_append_left ..)⟩
end Threshold.Moulin.Log
