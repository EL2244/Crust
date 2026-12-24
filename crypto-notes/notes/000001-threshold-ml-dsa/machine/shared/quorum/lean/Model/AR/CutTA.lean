import Model.AR.SimX
import Model.AR.Twin
import Model.PA.Open1
/-! The message of a record follows from streams, blocks and share. -/
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {P : RProc K} {u : Msg} {ρ : Rec K} {kn : Strm}
attribute [local irreducible] keygen keygenShape form valV syms Par.out Par.send Par.conv

abbrev ctV (U : Setup) (P : RProc K) (kn : Strm) (ω : Om) : View := view (alone (U.par P.hd) P.i).C ω P.i ⟨fun _ => true, kn, .nil⟩
theorem tm_seq {R : Par} {i : Id} (ω ω' : Om) (J J' : Join) (e : J.known = J'.known) :
    SEq R i (view (alone R i).C ω i J).s (view (alone R i).C ω' i J').s := fun l a b q =>
  have h1 := view_alone ω J l a b q
  have h2 := view_alone ω' J' l a b q
  ⟨h1.1.trans (e ▸ h2.1.symm), h1.2.trans (e ▸ h2.2.symm)⟩
theorem tm_get {cs : List Common} {cm : Common} {n : Nat} (h : n < cs.length) : (cs ++ [cm]).getD n .nil = cs.getD n .nil := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem tm_last {cs : List Common} {cm : Common} {n : Nat} (h : cs.length = n) : (cs ++ [cm]).getD n .nil = cm := by
  rw [List.getD_eq_getElem?_getD, ← h, List.getElem?_concat_length]; rfl
def CtPost (c : Cx) (P : RProc K) (kn : Strm) : Prop := ∀ cs, P.cs = some cs →
  (∀ ω, P.out = (c.U.par P.hd).out (ctV c.U P kn ω) P.i (P.t.tr P.i)) ∧
  (P.hd.kind = .keygen → cs.length = 24 → P.sent =
    form c.E P.out P.share.sec (.tz (rhoOf (valV (P.at c.U).G (cs.getD 23 .nil).ents (12, 0)).p) (cs.getD 22 .nil).sum)) ∧
  (P.hd.kind = .batch → cs.length = (c.U.par P.hd).k + 7 → P.sent = form c.E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K))
/-- The step that fixes the outputs. -/
theorem tm_pass {y sum rc th wd ok sd ω o cs fst} (h : Core c s x P u ρ) (g : Took c x P ρ.rid y sum rc th wd ok sd ω)
    (hm : (stepOf c P ω (inner P y rc wd ok)).1 = .pass o cs fst) (hS : P.hd.kind = .batch → P.i ∈ (c.U.par P.hd).S)
    (f : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) kn) :
    (∀ ω', o = (c.U.par P.hd).out (ctV c.U P kn ω') P.i ((stepOf c P ω (inner P y rc wd ok)).2.tr P.i)) ∧
      fst = (c.U.par P.hd).conv (ctV c.U P kn ω) P.i o ∧ cs.length = (c.U.par P.hd).stop P.i ∧ (c.U.par P.hd).keeps P.i ∧
      cs.length = (P.t.tr P.i).length + 1 := by
  obtain ⟨J, _, a2, _, af, _, _, a5, _⟩ := h.pr.step g (by rw [hm]; nofun) (by rw [hm]; nofun)
  rw [a5] at hm ⊢
  obtain ⟨e1, e2, kp, e4, e5, e3⟩ := emit_pass hm
  have ek : J.known = kn := af.fn rfl f
  refine ⟨fun ω' => ?_, ?_, by rw [← e2, e1, List.length_map], kp, by rw [e1]; simp⟩
  · rw [e3, e4]; dsimp only; rw [tw_upd]; exact out_congr h.static.ok hS (tm_seq _ _ _ _ ek) _
  · rw [e5]; exact conv_congr h.static.ok h.static.place (tm_seq ω ω J ⟨_, kn, .nil⟩ ek) ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩ _
theorem tm_post (h : Core c s x P u ρ) : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) kn → CtPost c P kn := by
  have hh := h.holder
  induction h with
  | first _ id _ _ _ _ _ _ Q hQ => subst hQ; exact fun _ cs e => by rw [show _ = none from id.2.2.2.1] at e; cases e
  | run _ g _ Q hQ => subst hQ; exact fun _ cs e => by rw [show _ = none from g.pre] at e; cases e
  | @pass P m₀ ρ₀ r sum rc th wd ok sd ω o cs fst sk v h0 g hm hk hv Q hQ =>
    subst hQ; intro f cs' e; cases e
    obtain ⟨a, _, l, _⟩ := tm_pass h0 g hm (fun k => hh k nofun) f
    refine ⟨a, fun k q => ?_, fun k _ => ?_⟩
    · rw [tw_stop_keygen (R := c.U.par P.hd) k] at l; omega
    · rw [if_neg (by rw [show P.hd.kind = .batch from k]; decide)] at hv; exact hv.2
  | seed h0 hk hc hl _ _ _ _ _ Q hQ ih =>
    subst hQ; intro f cs' e; cases e
    exact ⟨(ih h0.holder f _ hc).1, fun _ q => by simp [hl] at q, fun k => (nomatch hk.symm.trans k)⟩
  | tz h0 hk hc hl _ eo e1 _ Q hQ ih =>
    subst hQ; intro f cs' e; cases e
    refine ⟨(ih h0.holder f _ hc).1, fun _ _ => ?_, fun k => (nomatch hk.symm.trans k)⟩
    rw [tm_last hl, tm_get (by omega), e1, (PA.echo_ok eo.2.2).1]; rfl
  | tee h0 hk hc hl _ _ _ Q hQ ih =>
    subst hQ; intro f cs' e; cases e
    exact ⟨(ih h0.holder f _ hc).1, fun _ q => by simp [hl] at q, fun k => (nomatch hk.symm.trans k)⟩
  | @loaded P _ _ _ _ _ _ cs _ _ _ _ h0 hk hc hl _ _ _ Q hQ ih =>
    subst hQ; intro f cs' e; cases e
    refine ⟨(ih h0.holder f _ hc).1, fun k => (nomatch hk.symm.trans k), fun _ q => ?_⟩
    have q : _ = (c.U.par P.hd).k + 7 := q
    simp [hl] at q
  | storedK h0 hk hc hl _ _ _ Q hQ ih =>
    subst hQ; intro f cs' e; cases e
    exact ⟨(ih h0.holder f _ hc).1, fun _ q => by simp [hl] at q, fun k => (nomatch hk.symm.trans k)⟩
  | storedR h0 g hm hk _ _ Q hQ =>
    subst hQ; intro f cs' e; cases e
    exact ⟨(tm_pass h0 g hm (fun k => hh k nofun) f).1, fun k => (nomatch hk.symm.trans k),
      fun k => (nomatch hk.symm.trans k)⟩

def CtStand (x : SB K) (l : List (GK K × Sl)) (bs : List Big) : Prop :=
  bs.length = l.length ∧ ∀ (a : Nat) e v, l[a]? = some e → bs[a]? = some v → look x.1.priv e.1 = some v
theorem tm_drawn {rid th r wd d ω} (q : Drawn x.1 P rid th r wd (some d) ω) : P.hd.kind = .keygen ∧
    x.1.name d = .der (x.1.name P.sv) (.seed th P.i 0) ∧ ∃ z, look x.1.priv (x.1.name d, .wide) = some z ∧ ω = omOf [z] := by
  unfold Drawn at q; split at q
  · rename_i k; obtain ⟨_, z, a, _, b, e, f⟩ := q; cases a; exact ⟨k.1, b, z, e, f⟩
  · cases q.1
theorem tm_one {d : Nat} {z : Big} (e : ρ.seed = some d) (q : look x.1.priv (x.1.name d, .wide) = some z) : CtStand x (blocksOf x.1 ρ) [z] := by
  unfold blocksOf planB; rw [e, if_pos nofun]
  exact ⟨rfl, fun a _ _ h h' => by cases a <;> cases h <;> cases h'; exact q⟩
theorem tm_none (e : ρ.seed = none) (q : ρ.P.cs ≠ none) : CtStand x (blocksOf x.1 ρ) [] := by
  unfold blocksOf; rw [if_neg fun n => n e, if_neg q]; exact ⟨rfl, fun _ _ _ h => nomatch h⟩
theorem tm_wide (h : Core c s x P u ρ) {d} (e : ρ.seed = some d) : P.hd.kind = .keygen ∧
    (∃ th, x.1.name d = .der (x.1.name P.sv) (.seed th P.i 0)) ∧ ∃ z, look x.1.priv (x.1.name d, .wide) = some z := by
  cases h with
  | run _ t _ _ hQ | pass _ t _ _ _ _ hQ =>
    subst hQ; dsimp only at e; obtain ⟨a, b, z, f, _⟩ := tm_drawn (e ▸ t.drawn); exact ⟨a, ⟨_, b⟩, z, f⟩
  | _ => cases e
theorem tm_pre (h : Core c s x P u ρ) (r3 : 3 ≤ P.round) (hc : P.cs = none) (f : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) kn) :
    ∃ bs, CtStand x (blocksOf x.1 ρ) bs ∧ msgOf c.U c.E ρ (ctV c.U P kn (omOf bs)) P.share = { u with seeds := [] } := by
  obtain ⟨J, _, _, _, j4, j5⟩ := h.pr.join
  obtain ⟨eu, di⟩ := j5 hc
  have go : ∀ ω, (P.hd.kind = .batch → P.ω = ω) → msgOf c.U c.E ρ (ctV c.U P kn ω) P.share = { u with seeds := [] } := fun ω e => by
    unfold msgOf; rw [h.pr.entry]; dsimp only [eraseP]; rw [hc, alone_send, eu]; dsimp only
    rw [send_congr h.static.ok h.static.place (tm_seq ω P.ω _ J (f.fn rfl j4)) P.share _ fun k _ => by
      rw [e k]; exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩]
  cases sd : ρ.seed with
  | some d => obtain ⟨k, _, z, q⟩ := tm_wide h sd; exact ⟨_, tm_one sd q, go _ fun k' => by rw [k] at k'; cases k'⟩
  | none =>
    have eb : blocksOf x.1 ρ = planD x.1 P ρ.rid := by
      unfold blocksOf; rw [if_neg fun n => n sd, h.pr.entry, if_pos (show (eraseP P).cs = none from hc)]; rfl
    rw [eb]
    by_cases k : P.hd.kind = .batch
    · obtain ⟨bs, eo, l, w⟩ := di k fun n => by have := h.pr.round; rw [csOf_none hc, n] at this; simp at this; omega
      refine ⟨bs, ⟨by simp [planD, l], fun a e v h1 h2 => ?_⟩, go _ fun _ => eo⟩
      unfold planD at h1
      rw [List.getElem?_map, List.getElem?_zipIdx] at h1
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 ht
      simp only [Nat.zero_add]; exact w a d v hd h2
    · obtain ⟨P0, _, _, _, _, _, se, st, _⟩ := h.pr.root
      have l := se.1
      rw [if_neg fun q => k (st.2.1 ▸ q.1)] at l
      refine ⟨[], ⟨by simp [planD, l], fun _ _ _ _ q => nomatch q⟩, go _ fun k' => absurd k' k⟩
theorem tm_msg (h : Core c s x P u ρ) (r3 : 3 ≤ P.round) (f : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) kn) :
    ∃ bs, CtStand x (blocksOf x.1 ρ) bs ∧ msgOf c.U c.E ρ (ctV c.U P kn (omOf bs)) P.share = { u with seeds := [] } := by
  by_cases hc : P.cs = none
  · exact tm_pre h r3 hc f
  obtain ⟨cs', ec⟩ := Option.ne_none_iff_exists'.1 hc
  have ou := (tm_post h f cs' ec).1
  have hh := h.holder
  cases h with
  | first _ id _ _ _ _ _ _ _ hQ => subst hQ; exact absurd id.2.2.2.1 hc
  | run _ g _ _ hQ => subst hQ; exact absurd g.pre hc
  | @pass P m₀ ρ₀ r sum rc th wd ok sd ω o cs fst sk v h0 g hm hk hv _ hQ =>
    subst hQ
    obtain ⟨_, e5, l, kp, l'⟩ := tm_pass h0 g hm (fun k => hh k nofun) f
    have dr := g.drawn
    by_cases k : P.hd.kind = .keygen
    · rw [tw_stop_keygen (R := c.U.par P.hd) k] at l
      unfold Drawn at dr; rw [if_pos ⟨k, by omega⟩] at dr
      obtain ⟨d, z, rfl, _, _, q, rfl⟩ := dr
      refine ⟨[z], tm_one rfl q, ?_⟩
      rw [if_pos k] at hv
      unfold msgOf; dsimp only [eraseP, next] at ou ⊢
      rw [alone_out, ← ou, if_neg (by rw [k]; decide), if_pos l, if_pos k, hv.2, e5, alone_conv]
    · have kb : P.hd.kind = .batch := by revert k hk; cases P.hd.kind <;> simp
      unfold Drawn at dr; rw [if_neg fun q => k q.1] at dr
      refine ⟨[], tm_none dr.1 nofun, ?_⟩
      rw [if_neg k] at hv
      unfold msgOf; dsimp only [eraseP, next] at ou ⊢
      rw [alone_out, ← ou, if_pos kb, if_pos (show cs.length = (alone (c.U.par P.hd) P.i).k + 7 from l.trans ((tw_stop_ba (R := c.U.par P.hd) kb P.i).1 kp)), if_neg k, hv.2]
  | seed h0 hk _ hl _ _ _ _ _ _ hQ =>
    subst hQ
    refine ⟨[], tm_none rfl nofun, ?_⟩
    unfold msgOf; dsimp only [eraseP, next] at ou ⊢
    rw [alone_out, ← ou, if_neg (by rw [hk]; decide), if_neg (by simp [hl]), if_pos (by simp [hl])]
  | tz h0 hk _ hl _ eo e1 _ _ hQ =>
    subst hQ
    refine ⟨[], tm_none rfl nofun, ?_⟩
    unfold msgOf; dsimp only [eraseP, next] at ou ⊢
    rw [alone_out, ← ou, if_neg (by rw [hk]; decide), if_neg (by simp [hl]), if_neg (by simp [hl]), if_pos (by simp [hl]),
      tm_last hl, tm_get (by omega), e1, (PA.echo_ok eo.2.2).1]; rfl
  | tee h0 hk hc0 hl _ sp _ _ hQ =>
    subst hQ
    refine ⟨[], tm_none rfl nofun, ?_⟩
    unfold msgOf; dsimp only [eraseP, next] at ou ⊢
    rw [alone_out, ← ou, if_neg (by rw [hk]; decide), if_neg (by simp [hl]), if_neg (by simp [hl]), if_neg (by simp [hl]),
      tm_get (by omega), tm_get (by omega), (PA.judge_ok sp.2.2).2.1, (tm_post h0 f _ hc0).2.1 hk hl]; rfl
  | @loaded P _ _ _ _ _ _ cs _ _ _ _ h0 hk hc0 hl _ sp _ _ hQ =>
    subst hQ
    refine ⟨[], tm_none rfl nofun, ?_⟩
    unfold msgOf; dsimp only [eraseP, next] at ou ⊢
    rw [alone_out, ← ou, if_pos hk, if_neg (fun q => by have q : _ = (c.U.par P.hd).k + 7 := q; simp [hl] at q),
      (PA.judge_ok sp.2.2).2.1, (tm_post h0 f _ hc0).2.2 hk hl]; rfl
  | storedK _ _ _ _ _ _ _ _ hQ => subst hQ; exact ⟨[], tm_none rfl nofun, rfl⟩
  | storedR _ _ _ _ _ _ _ hQ => subst hQ; exact ⟨[], tm_none rfl nofun, rfl⟩

end E2E.AR
