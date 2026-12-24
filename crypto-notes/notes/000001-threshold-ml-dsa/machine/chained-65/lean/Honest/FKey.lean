import Honest.FConv
/-! An honest key generation. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}

/-- After m replies the parties have sent the entries e with tags on y, and hold cs and the outputs O. -/
def At (o : Ops) (U : Setup) (C : Crew) (m : Nat) (T : Place → Text) (cs : List Common) (O : Place → Sec) (e : Place → Vec) (nm : Tn)
    (y : Place → Place → Vec) : Prop :=
  Step o U C m T ∧ ∀ j ∈ grp (U.par C.hd), let Q := (session o U C m).P j
    (T j).m.ent = e j ∧ (T j).tags = tagsFor o U Q Q.th nm (y j) ∧ Q.cs = some cs ∧ Q.sent = e j ∧ Q.out = O j
theorem reply_keygen {n th j P} (s : PartySlot o U C n th j P) (hk : C.hd.kind = .keygen) {cs} (hc : P.cs = some cs) (x : RReply) (sum : Bytes) (rc : List Y) :
    reply o U P x sum rc = Spec.keygen o U P (C.rid o U) cs x sum rc := by
  unfold Spec.reply; rw [s.rid, hc, s.hd]; simp only [hk]
def z0 : Sec := Vec.nil.sec
theorem fit_z0 (f : Nat) (G : List Place) : FitS f G (fun _ => z0) z0 := ⟨fun _ => Fit.const _ _ _ _, fun _ => Fit.const _ _ _ _⟩
theorem nokey {E : Env} {z z' : Sec} (h : z = z') (b : Sec) : form E z b .seed = form E z' z0 .seed ∧
    (∀ ρ d, form E z b (.tz ρ d) = form E z' z0 (.tz ρ d)) ∧ ∀ V, form E z b (.tee V) = form E z' z0 (.tee V) := h ▸ PB.form_nokey E z b z0
def tieV (o : Ops) (rid : Y) (sd : List FP) : List (List Int) :=
  (List.range 49).map fun l => tab 2816 fun n => (((o.ro (.pub (.tie rid sd l))).byte n % 16 : Nat) : Int) - 8

section
variable (g : C.Good o U) (hk : C.hd.kind = .keygen) {O : Place → Sec} {a : Sec} (fit : FitS (dg (U.par C.hd)) (grp (U.par C.hd)) O a)
include g hk
theorem kg_vals : inner (U.par C.hd) = 22 ∧ rounds (U.par C.hd) = 28 ∧ dg (U.par C.hd) = (U.par C.hd).f ∧ grp (U.par C.hd) = (U.par C.hd).S ∧
    post (U.par C.hd) 1 = (.echo, 12, 0) ∧ post (U.par C.hd) 2 = (.spread, 0, 1536) ∧
    post (U.par C.hd) 3 = (.echo, 51, groups (dg (U.par C.hd)) 1536 + 49) ∧ post (U.par C.hd) 4 = (.echo, 0, 0) ∧ post (U.par C.hd) 0 = (.sum, 2865, 2865) := by
  have k : (U.par C.hd).kind = .keygen := hk
  have e : dg (U.par C.hd) = (U.par C.hd).f := by unfold dg; rw [if_neg (by rw [k]; decide)]
  refine ⟨(inner_vals g.sound.1.1).1 k, by unfold rounds; rw [k], e, by unfold grp; rw [if_neg (by rw [k]; decide)], ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [e]; unfold post; rw [k]; rfl) | (unfold post; rw [k]; rfl)
/-- Round 24. -/
theorem kg24 {T cs} (h : Step o U C 23 T) (hl : cs.length = 22) (hc : ∀ j ∈ grp (U.par C.hd), ((session o U C 23).P j).cs = some cs ∧ ((session o U C 23).P j).out = O j) :
    ∃ T' c, c.sum = sumV (grp (U.par C.hd)) (2865, 2865) (fun i => (T i).m.sum) ∧
      At o U C 24 T' (cs ++ [c]) O (fun j => form o.E (O j) z0 .seed) .omega fun j _ => form o.E (O j) z0 .seed := by
  obtain ⟨i22, r28, -, -, p1, -, -, -, p0⟩ := kg_vals g hk
  let c : Common := { postCom (grp (U.par C.hd)) (.sum, 2865, 2865) fun i => (T i).m with aux := [(C.got o U 23 T 0).2.2] }
  obtain ⟨T', s, q⟩ := go_step g (m := 23) (by omega) (by omega) h (fun j hj => (hc j hj).1) (by omega) (c := c) (v := fun j => form o.E (O j) z0 .seed)
    (nm := .omega) (y := fun j _ => form o.E (O j) z0 .seed) (by rw [i22]; exact p1) (by decide) (fun j _ => PB.form_len _ _ _ .seed (fun _ _ _ e => by cases e))
    fun j hj => by
      intro P z th P'
      have st := h.at g (by omega) hj
      have c1 := (got_parts (T := T) g (m := 23) (by omega) hj).1
      rw [i22, p0] at c1
      rw [reply_keygen st hk (hc j hj).1]
      unfold Spec.keygen; simp only []
      rw [if_neg (by omega), receive_ok g (by omega) h ((post_speaks g (by omega) j).2.2 hj), if_pos hl, c1,
        if_neg (fun z => z ⟨sumV_len _ (2865, 2865) _, rfl, fun _ _ => by simp [postCom]⟩),
        (nokey (hc j hj).2 _).1]
      rfl
  exact ⟨T', c, rfl, s, fun j hj => ⟨(q j hj).1, (q j hj).2.1, (q j hj).2.2.1, (q j hj).2.2.2.1, (q j hj).2.2.2.2.1.trans (hc j hj).2⟩⟩
include fit
/-- Round 25. -/
theorem kg25 {T cs} (hl : cs.length = 23) (h : At o U C 24 T cs O (fun j => form o.E (O j) z0 .seed) .omega fun j _ => form o.E (O j) z0 .seed) :
    let sd := (form o.E a z0 .seed).p; let w := What.tz (rhoOf sd) (cs.getD 22 .nil).sum
    ∃ T' c, c.word = .tie (tieV o (C.rid o U) sd) ∧ (valV (grp (U.par C.hd)) c.ents (12, 0)).p = sd ∧
      At o U C 25 T' (cs ++ [c]) O (fun j => form o.E (O j) z0 w) .Tz fun j => syms (dg (U.par C.hd)) (form o.E (O j) z0 w) := by
  intro sd w
  obtain ⟨i22, r28, -, -, p1, p2, -⟩ := kg_vals g hk
  have fv := fitVec_form o.E fit (fit_z0 _ _) .seed rfl
  have ln : ∀ z, (form o.E z z0 .seed).Len (12, 0) := fun z => PB.form_len _ _ _ .seed fun _ _ _ e => by cases e
  have val : ∀ e : Place → Vec, (∀ j ∈ grp (U.par C.hd), e j = form o.E (O j) z0 .seed) → (valV (grp (U.par C.hd)) e (12, 0)).p = sd := fun e he => by
    rw [fitVec_val (grp_ok g.sound.1.1) (fitVec_congr fv he) (ln a)]
  let c : Common := { postCom (grp (U.par C.hd)) (.echo, 12, 0) fun i => (T i).m with aux := [(C.got o U 24 T 0).2.2], word := .tie (tieV o (C.rid o U) sd) }
  obtain ⟨T', s, q⟩ := go_step g (m := 24) (by omega) (by omega) h.1 (fun j hj => (h.2 j hj).2.2.1) (by omega) (c := c) (v := fun j => form o.E (O j) z0 w)
    (nm := .Tz) (y := fun j => syms (dg (U.par C.hd)) (form o.E (O j) z0 w)) (by rw [i22]; exact p2) (by decide)
    (fun j _ => PB.form_len _ _ _ (.tz _ _) (fun _ _ _ e => by cases e)) fun j hj => by
      intro P z th P'
      have st := h.1.at g (by omega) hj
      have c1 := (got_parts (T := T) g (m := 24) (by omega) hj).1
      rw [i22, p1] at c1
      rw [reply_keygen st hk (h.2 j hj).2.2.1]
      unfold Spec.keygen; simp only []
      rw [if_neg (by omega), receive_ok g (by omega) h.1 ((post_speaks g (by omega) j).2.2 hj), if_neg (by omega), if_pos hl,
        show P.sent = _ from (h.2 j hj).2.2.2.1,
        echo_ok g (by omega) h.1 (by rw [i22]; exact p1) (fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, ln _⟩) fv hj,
        st.at.1, st.at.2.1, val _ fun i hi => if_pos hi, c1, (nokey (h.2 j hj).2.2.2.2 _).2.1]
      rfl
  exact ⟨T', c, rfl, val _ fun i hi => (if_pos ⟨rfl, hi⟩).trans (h.2 i hi).1, s,
    fun j hj => ⟨(q j hj).1, (q j hj).2.1, (q j hj).2.2.1, (q j hj).2.2.2.1, (q j hj).2.2.2.2.1.trans (h.2 j hj).2.2.2.2⟩⟩
/-- The entry of round 27. -/
def teeEnt (o : Ops) (f : Nat) (wv : Vec) (V : List (List Int)) (z : Sec) (j : Place) : Vec :=
  ⟨(form o.E z z0 (.tee V)).p, (syms f wv j).q ++ (form o.E z z0 (.tee V)).q⟩
/-- Round 26. -/
theorem kg26 {T cs ρ d} (hl : cs.length = 24) (h : At o U C 25 T cs O (fun j => form o.E (O j) z0 (.tz ρ d)) .Tz
      fun j => syms (dg (U.par C.hd)) (form o.E (O j) z0 (.tz ρ d))) :
    let e := fun j => teeEnt o (dg (U.par C.hd)) (form o.E a z0 (.tz ρ d)) (tieOf (cs.getD 23 .nil).word) (O j) j
    ∃ T' c, At o U C 26 T' (cs ++ [c]) O e .T fun j _ => e j := by
  intro e
  obtain ⟨i22, r28, -, -, -, p2, p3, -⟩ := kg_vals g hk
  have fv := fitVec_form o.E fit (fit_z0 _ _) (.tz ρ d) rfl
  have ln : ∀ z, (form o.E z z0 (.tz ρ d)).Len (0, 1536) := fun z => PB.form_len _ _ _ (.tz ρ d) fun _ _ _ e => by cases e
  have sl : ∀ j, (syms (dg (U.par C.hd)) (form o.E a z0 (.tz ρ d)) j).Len (0, groups (dg (U.par C.hd)) 1536) := fun j => by
    have := syms_len (dg (U.par C.hd)) (ln a) j; rwa [show groups (dg (U.par C.hd)) (0, 1536).1 = 0 from groups_zero _] at this
  let c : Common := { postCom (grp (U.par C.hd)) (.spread, 0, 1536) fun i => (T i).m with aux := [(C.got o U 25 T 0).2.2] }
  obtain ⟨T', s, q⟩ := go_step g (m := 25) (by omega) (by omega) h.1 (fun j hj => (h.2 j hj).2.2.1) (by omega) (c := c) (v := e)
    (nm := .T) (y := fun j _ => e j) (x := .echo) (len := (51, groups (dg (U.par C.hd)) 1536 + 49)) (by rw [i22]; exact p3) (by decide)
    (fun j _ => by
      have t := PB.form_len o.E (O j) z0 (.tee (tieOf (cs.getD 23 .nil).word)) fun _ _ _ e => by cases e
      exact ⟨t.1, by show (_ ++ _ : List Fq).length = _; rw [List.length_append, (sl j).2, t.2]; rfl⟩) fun j hj => by
      intro P z th P'
      have st := h.1.at g (by omega) hj
      have c1 := (got_parts (T := T) g (m := 25) (by omega) hj).1
      rw [i22, p2] at c1
      rw [reply_keygen st hk (h.2 j hj).2.2.1]
      unfold Spec.keygen; simp only []
      rw [if_neg (by omega), receive_ok g (by omega) h.1 ((post_speaks g (by omega) j).2.2 hj), if_neg (by omega), if_neg (by omega), if_pos hl,
        show P.sent = _ from (h.2 j hj).2.2.2.1]
      refine (spread_ok g (by omega) h.1 (by rw [i22]; exact p2) (fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, ln _⟩) fv (ln a) hj _).elim fun e' he => he.2.trans ?_
      simp only []
      rw [st.at.1, st.at.2.1, fitVec_val (grp_ok g.sound.1.1) he.1 (sl j), c1, (nokey (h.2 j hj).2.2.2.2 _).2.2]
      rfl
  exact ⟨T', c, s, fun j hj => ⟨(q j hj).1, (q j hj).2.1, (q j hj).2.2.1, (q j hj).2.2.2.1, (q j hj).2.2.2.2.1.trans (h.2 j hj).2.2.2.2⟩⟩
/-- Round 27: the parties write if Tie holds on the true values, and else end. -/
theorem kg27 {T cs ρ d V} (hl : cs.length = 25) (h : let e := fun j => teeEnt o (dg (U.par C.hd)) (form o.E a z0 (.tz ρ d)) V (O j) j
      At o U C 26 T cs O e .T fun j _ => e j) (hV : tieOf (cs.getD 23 .nil).word = V) (hd : (cs.getD 22 .nil).sum = d)
    (hρ : rhoOf (valV (grp (U.par C.hd)) (cs.getD 23 .nil).ents (12, 0)).p = ρ) : ∃ c, ∀ j ∈ grp (U.par C.hd),
    let P := (session o U C 26).P j; let s := session o U C 27
    if KeyTie (form o.E a z0 (.tee V)) d V then (s.out j, s.P j, s.file j) =
      write o U { P with cs := some (cs ++ [c]), th := s.rs.th } ⟨ρ, moveT (o.E.xa ρ) (form o.E a z0 (.tz ρ d)).q (dOf d)⟩ d
    else s.P j = { P with dead := true } := by
  obtain ⟨i22, r28, -, -, -, -, p3, -⟩ := kg_vals g hk
  have gr := grp_ok g.sound.1.1
  have lw : (form o.E a z0 (.tz ρ d)).Len (0, 1536) := PB.form_len _ _ _ (.tz ρ d) fun _ _ _ e => by cases e
  have lt : ∀ z, (form o.E z z0 (.tee V)).Len (51, 49) := fun z => PB.form_len _ _ _ (.tee V) fun _ _ _ e => by cases e
  generalize form o.E a z0 (.tz ρ d) = wv at h lw ⊢
  have sl : ∀ j, (syms (dg (U.par C.hd)) wv j).Len (0, groups (dg (U.par C.hd)) 1536) := fun j => by
    have := syms_len (dg (U.par C.hd)) lw j; rwa [show groups (dg (U.par C.hd)) (0, 1536).1 = 0 from groups_zero _] at this
  obtain ⟨u, fu, lu⟩ := syms_fit (G := grp (U.par C.hd)) (f := dg (U.par C.hd)) wv
  rw [lw.1, lw.2, show groups (dg (U.par C.hd)) (0, 1536).1 = 0 from groups_zero _] at lu
  have fa := fitVec_append (n' := (0, 0)) fu (fitVec_form o.E fit (fit_z0 _ _) (.tee V) rfl) (fun i _ => sl i) lu
  have up : u.p = [] := List.eq_nil_of_length_eq_zero lu.1
  have fe : FitVec (dg (U.par C.hd)) (grp (U.par C.hd)) (fun j => teeEnt o (dg (U.par C.hd)) wv V (O j) j)
      ⟨(form o.E a z0 (.tee V)).p, u.q ++ (form o.E a z0 (.tee V)).q⟩ := by
    rw [up, List.nil_append] at fa
    exact fitVec_congr fa fun j _ => by unfold teeEnt; rw [List.eq_nil_of_length_eq_zero (sl j).1, List.nil_append]
  have le : ∀ j, (teeEnt o (dg (U.par C.hd)) wv V (O j) j).Len (51, groups (dg (U.par C.hd)) 1536 + 49) := fun j =>
    ⟨(lt _).1, by show (_ ++ _ : List Fq).length = _; rw [List.length_append, (sl j).2, (lt _).2]⟩
  refine ⟨bare { postCom (grp (U.par C.hd)) (.echo, 51, groups (dg (U.par C.hd)) 1536 + 49) fun i => (T i).m with aux := [(C.got o U 26 T 0).2.2] }, fun j hj => ?_⟩
  intro P s
  have st := h.1.at g (by omega) hj
  obtain ⟨a1, a2, a3, a4, -, -, -, c1, -⟩ := post_round g (m := 26) (by omega) (by omega) h.1 hj (h.2 j hj).2.2.1 (Or.inr (by omega))
  rw [i22, p3] at c1
  have r : reply o U P (C.got o U 26 T j).1 (C.got o U 26 T j).2.1 (C.got o U 26 T j).2.2 = if ¬ KeyTie (form o.E a z0 (.tee V)) d V then refuse P else
      write o U { P with cs := some (cs ++ [bare { postCom (grp (U.par C.hd)) (.echo, 51, groups (dg (U.par C.hd)) 1536 + 49) fun i => (T i).m with
        aux := [(C.got o U 26 T 0).2.2] }]), th := (C.next o U 26 T).th } ⟨ρ, moveT (o.E.xa ρ) wv.q (dOf d)⟩ d := by
    rw [reply_keygen st hk (h.2 j hj).2.2.1]
    unfold Spec.keygen; simp only []
    rw [if_neg (by omega), receive_ok g (by omega) h.1 ((post_speaks g (by omega) j).2.2 hj), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show P.sent = _ from (h.2 j hj).2.2.2.1, st.at.1, st.at.2.1,
      echo_ok g (by omega) h.1 (by rw [i22]; exact p3) (fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, le i⟩) fe hj]
    have v := fitVec_val gr (fitVec_congr fe (e' := fun i => if i ∈ grp (U.par C.hd) then teeEnt o (dg (U.par C.hd)) wv V (O i) i else .nil) fun i hi => if_pos hi)
      (len := (51, groups (dg (U.par C.hd)) 1536 + 49)) ⟨(lt a).1, by show (_ ++ _ : List Fq).length = _; rw [List.length_append, lu.2, (lt a).2]⟩
    have rd := readQ_syms gr wv (e := fun j => (if j ∈ grp (U.par C.hd) then teeEnt o (dg (U.par C.hd)) wv V (O j) j else .nil).q)
      fun i hi => ⟨_, by rw [if_pos hi]; rfl⟩
    rw [lw.2] at rd
    simp only []
    rw [v, rd, hV, hd, hρ, c1, show (u.q ++ (form o.E a z0 (.tee V)).q).drop (groups (dg (U.par C.hd)) 1536) = (form o.E a z0 (.tee V)).q from
      List.drop_left' lu.2]
    rfl
  show if _ then ((session o U C (26 + 1)).out j, (session o U C (26 + 1)).P j, (session o U C (26 + 1)).file j) = write o U { P with cs := _, th := (session o U C (26 + 1)).rs.th } _ _
    else (session o U C (26 + 1)).P j = _
  rw [a1, a2, a3, a4]
  split
  · next t => rw [show reply o U ((session o U C 26).P j) _ _ _ = _ from r, if_neg fun z => z t]; rfl
  · next t => rw [show reply o U ((session o U C 26).P j) _ _ _ = _ from r, if_pos t]; rfl
end
theorem dead_stays {m : Nat} {j : Place} (h : ((session o U C m).P j).dead = true) : (session o U C (m + 1)).P j = (session o U C m).P j := by
  have e : ∀ (c : Prop) [Decidable c] e b, (if c then call o U ((session o U C m).P j) e b [] else still ((session o U C m).P j)).2.1 = (session o U C m).P j := by
    intro c _ e b
    split
    · unfold call; simp only []; rw [if_pos h]; rfl
    · rfl
  exact e _ _ _
theorem getD_app {α : Type} {l : List α} {n : Nat} (h : n < l.length) (r : List α) (z : α) : (l ++ r).getD n z = l.getD n z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_last {α : Type} {l : List α} {n : Nat} (h : l.length = n) (c z : α) : (l ++ [c]).getD n z = c := by
  subst h; simp [List.getD_eq_getElem?_getD]

theorem keygen_ok (eng : TrueK) : Keygen := by
  intro o U C snd hk kh nm R s x kem few kt nw
  have ok : R.Ok := snd.1.1
  have hk' : R.kind = .keygen := hk
  have nN : R.N = [] := ok.N_nil (by rw [hk']; decide) (keygen_k hk').1
  have kp : ∀ i j, j ∈ R.S → j ≠ i → j ∈ keyPlaces R i := fun i j hj ne => by
    unfold keyPlaces; rw [hk']; exact List.mem_filter.2 ⟨hj, by simpa using ne⟩
  have g : C.Good o U := ⟨snd, fun e => (by rw [hk] at e; cases e), fun i _ j hj ne hn => absurd (kp i j (by
    have : j ∈ R.S ++ R.N := hj
    rwa [nN, List.append_nil] at this) ne) hn, kem⟩
  obtain ⟨i22, r28, ef, eS, -, -, -, p4, p0⟩ := kg_vals g hk
  obtain ⟨dn, fit0, sh, hx, hg, h0, h1⟩ := done_keygen eng g hk few
  generalize val (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) = a at fit0 hx hg h0 h1
  obtain ⟨P, hP⟩ := dn.pick
  have dcs := dn.cs; have drid := dn.rid
  rw [i22] at hP dcs drid
  have l22 : (session o U C 23).rs.cs.length = 22 := by rw [dcs]; exact cs_len ..
  generalize (session o U C (22 + 1)).rs.cs = cs at hP l22
  have eO : ∀ i ∈ R.S, (P i).out = shr (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) i := fun i hi => by
    rw [(hP i (eS ▸ hi)).2.2.1]
    have st : (U.par C.hd).stop i = 22 := by
      unfold Par.stop; rw [if_neg (by rw [show (U.par C.hd).kind = _ from hk]; decide), if_neg fun z => (keygen_k hk').1 z.1, (keygen_k hk').2]
    unfold shr Par.out; rw [st]; simp only [show (U.par C.hd).kind = .keygen from hk]; rfl
  have fitS : FitS R.f R.S (fun i => (P i).out) a :=
    ⟨fun n => (fit0.1 n).congr fun i hi => by simp only [eO i hi], fun n => (fit0.2 n).congr fun i hi => by simp only [eO i hi]⟩
  have fit : FitS (dg (U.par C.hd)) (grp (U.par C.hd)) (fun i => (P i).out) a := by rw [ef, eS]; exact fitS
  let first := fun i => R.conv (vw (C.om o U) i) i (P i).out
  let T0 : Place → Text := fun i => if i ∈ grp (U.par C.hd) then ⟨[], { sum := first i }, []⟩ else {}
  have t0 : ∀ i ∈ grp (U.par C.hd), T0 i = ⟨[], { sum := first i }, []⟩ := fun i hi => if_pos hi
  obtain ⟨s23, q23⟩ := step_emit g (n := 23) (by omega) drid (T := T0) (P := fun i => { P i with sent := first i }) (fl := fun _ => none)
    (fun i hi => if_neg hi) fun i hi => by
      obtain ⟨st, -, -, -, e⟩ := hP i hi
      have st' : PartySlot o U C 23 (session o U C 23).rs.th i { P i with sent := first i } :=
        ⟨st.hd, st.name, st.me, st.party, st.rid, st.pk, st.sv, st.share, st.alive, st.round, st.th, st.phases⟩
      unfold Spec.passed at e; rw [show (P i).hd.kind = .keygen by rw [st.hd]; exact hk] at e
      rw [t0 i hi, i22, p0]
      exact ⟨st', congrArg (·.1) e, congrArg (·.2.1) e, fits_sum _ (conv_len hk' ..) i⟩
  obtain ⟨T1, c1, e1, a24⟩ := kg24 g hk (O := fun i => (P i).out) s23 l22 fun j hj => by
    obtain ⟨sk, e⟩ := q23 j hj; rw [e]; exact ⟨(hP j hj).2.1, rfl⟩
  obtain ⟨T2, c2, w2, v2, a25⟩ := kg25 g hk fit (by simp [l22]) a24
  rw [getD_last l22] at a25
  obtain ⟨T3, c3, a26⟩ := kg26 g hk fit (by simp [l22]) a25
  have g23 : (cs ++ [c1] ++ [c2]).getD 23 .nil = c2 := getD_last (by simp [l22]) _ _
  have g23' : (cs ++ [c1] ++ [c2] ++ [c3]).getD 23 .nil = c2 := by rw [getD_app (by simp [l22]), g23]
  have g22' : (cs ++ [c1] ++ [c2] ++ [c3]).getD 22 .nil = c1 := by rw [getD_app (by simp [l22]), getD_app (by simp [l22]), getD_last l22]
  rw [g23] at a26
  obtain ⟨c4, k27⟩ := kg27 g hk fit (by simp [l22]) a26 (by rw [g23']) (by rw [g22']) (by rw [g23', v2])
  generalize rhoOf (form o.E a z0 .seed).p = ρ at a26 k27
  -- the write, if Tie holds
  have wr := fun (t : KeyTie (form o.E a z0 (.tee (tieOf c2.word))) c1.sum (tieOf c2.word)) j hj =>
    write_step g (n := 27) (by omega) (by omega) (rid_keep g 26) (by rw [i22]; exact p4) (cs := cs ++ [c1] ++ [c2] ++ [c3] ++ [c4])
      (P := fun j => { (session o U C 26).P j with cs := some (cs ++ [c1] ++ [c2] ++ [c3] ++ [c4]), th := (session o U C 27).rs.th })
      (Or.inr ⟨hk, by simp [l22], rfl⟩) (fun j hj => by
        have st := a26.1.at g (by omega) hj
        have := k27 j hj; simp only [] at this; rw [if_pos t] at this
        exact ⟨⟨st.hd, st.name, st.me, st.party, st.rid, st.pk, st.sv, st.share, st.alive, st.round, rfl, st.phases⟩, rfl, this⟩) (j := j) hj
  have h0S : R.S.headD 0 ∈ grp (U.par C.hd) := by
    rw [eS]; have := ok.S_len
    cases e : R.S with
    | nil => rw [e] at this; simp at this
    | cons b l => exact List.mem_cons_self
  have hV : tieOf (((s.P (R.S.headD 0)).cs.getD []).getD 23 .nil).word = tieOf c2.word := by
    by_cases t : KeyTie (form o.E a z0 (.tee (tieOf c2.word))) c1.sum (tieOf c2.word)
    · rw [show (s.P _).cs = _ from (wr t _ h0S).2.2, Option.getD_some, getD_app (by simp [l22]), g23']
    · have := k27 _ h0S; simp only [] at this; rw [if_neg t] at this
      rw [show s.P _ = _ from dead_stays (m := 27) (by rw [this]), this]
      show tieOf ((((session o U C 26).P _).cs.getD []).getD 23 .nil).word = _
      rw [(a26.2 _ h0S).2.2.1, Option.getD_some, g23']
  have eW : ∀ n, wides o R.S (session o U C 23).P n = (R.S.map fun i => Par.wide (vw (C.om o U) i) n).sum := fun n => by
    unfold wides; congr 1
    refine List.map_congr_left fun i hi => ?_
    have st := s23.at g (by omega) (eS ▸ hi)
    unfold Par.wide; rw [vw_blk, st.sv, st.th]; unfold Crew.blocks; simp only [hk]
  obtain ⟨dp, dq⟩ := conv_sum ok hk' (C.om o U) fitS
  have ed : c1.sum = sumV R.S (2865, 2865) first := by
    rw [e1, eS]; unfold sumV; congr 2 <;> funext n <;> exact lsum_congr fun i hi => by simp only [t0 i (eS ▸ hi)]
  rw [← ed] at dp dq
  unfold Wraps at nw; simp only [hV, eW] at nw
  obtain ⟨t, cv, mv⟩ := tie_ok o.E (b := z0) (V := tieOf c2.word) sh kt hx h0 h1 dp dq
    (fun n hn => Nat.le_of_not_lt fun z => nw (Or.inl ⟨n, hn, z⟩)) (fun l hl => Nat.le_of_not_lt fun z => nw (Or.inr ⟨l, hl, z⟩))
  have W := wr t
  rw [mv, eS] at W
  have o26 : ∀ i ∈ R.S, ((session o U C 26).P i).out = (P i).out := fun i hi => (a26.2 i (eS ▸ hi)).2.2.2.2
  have sf := PB.stored_fit .keygen fitS c1.sum
  rw [stored_key hx hg cv] at sf
  refine ⟨(session o U C 27).rs.th, ⟨ρ, tOf (o.E.xa ρ) x⟩, ⟨sh, kt, by dsimp only,
    fun i => ⟨(session o U C 27).rs.th, ⟨ρ, tOf (o.E.xa ρ) x⟩, E2E.stored .keygen (P i).out c1.sum, C.pk o U i⟩, by simp only []; exact sf, fun i hi => ⟨?_, rfl, rfl, by simp only []; exact PB.stored_len .keygen _ _,
      fun j hj ne => ⟨pk_symm g (List.mem_append_left _ hi) (List.mem_append_left _ hj) ne, pk_new g (List.mem_append_left _ hi) (kp i j hj ne)⟩⟩⟩, fun i hi => ?_⟩
  · show (session o U C (27 + 1)).file i = _
    rw [(W i hi).2.1, hk]; simp only [o26 i hi]; rfl
  · show (session o U C (27 + 1)).out i = _
    rw [(W i hi).1, nm]; unfold partyAt; rw [dif_pos (ok.S_old i hi)]
end
end Threshold.Moulin.Hon
