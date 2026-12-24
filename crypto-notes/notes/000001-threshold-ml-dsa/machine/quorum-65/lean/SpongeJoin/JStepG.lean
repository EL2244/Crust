import Moulin.JStepG
import SpongeJoin.JStepF
/-! What depends on ML-KEM or on the pad in Moulin/JStepG, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

theorem red_start {U : Setup} {p : Id} {e : Entry} {other : Num} {x y : Nat} {inp coins : Octets} {ek : Bytes} {z : Bytes × Bytes}
    (h1 : s.w.ek p = some ek) (h2 : s.w.input W p e other inp.nat = some z) (hon : Honest W p) :
    red code room W U E pad s (.start p e other x y inp coins) = (askH (255 :: comDescrAt W s.w p e other)).bind fun v =>
      let k := accepted room W U s.w p e other x y inp.nat coins.nat z.1 (num (bytesOf v))
      (give (k.toList.flatMap fun t => (if e = .batch then [] else [.okRun (party p) (grant t)]) ++
          [.task (party p) t.1 t.2 (num (coins.nat.drop 64)) (yAt coins.nat 0)])).bind fun a =>
        (onto (askR E pad) (erased (code e) (.replicate x 0) inp.nat (ek ++ z.1) y (s.w.secret p ++ z.2).length coins.length
          (if k.isSome then shown e a else []))).map fun l =>
          (.seen l, { s with
            w := { s.w with procs := s.w.procs ++ [⟨p, ⟨e, other, inp.nat, ek ++ z.1, coins.nat⟩, [], [], lastPub l (.replicate x 0), y⟩] }
            ix := s.ix ++ [k.map fun t => (s.cnt, { hd := t.1, name := t.2, i := if e = .join then newId (party p).2 else oldId (party p).2
                                                    keyed := keyPlaces (U.par t.1) (if e = .join then newId (party p).2 else oldId (party p).2) })]
            cnt := s.cnt + k.toList.length }) := by
  simp only [red, h1, h2, if_pos hon]
theorem Rel.octs {U : Setup} {R} (h : Rel U E W Ω R w s t b gs fs u) (d : Num) (j : Nat) : Octs 1184 (ekD w (.replicate 1184 0) d j) := by
  unfold ekD
  cases q : w.ek (d, j) with
  | none => exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
  | some e =>
    by_cases c : Honest W (d, j)
    · rw [Option.getD_some, (h.made _ e c q).2.1]; exact ⟨Kem.Ora.length_ek _, Kem.Ora.ek_bytes _⟩
    · exact (h.claimed _ c).1 e q

theorem follows_start (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Tuned Ω E pad) {b₀ : BK}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b₀ gs fs u) (p e other x y inp coins)
    (hu : (u.add (.start p e other x y inp coins)).le L) : Follows code room Rep W hW E pad Ω w s t b₀ u L (.start p e other x y inp coins) := by
  have si := st_input_blank (W := W) (p := p) (e := e) (other := other) (inp := inp.nat) h.shadow.1 h.shadow.2.2.1
  cases h1 : w.ek p with
  | none => exact follows_idle h (by simp only [stepP, step, h1, onto]) (by simp only [red, h.shadow.1, h1])
  | some ek =>
  cases h2 : w.input W p e other inp.nat with
  | none => exact follows_idle h (by simp only [stepP, step, h1, h2, onto]) (by simp only [red, h.shadow.1, h1, si, h2, Option.map_none])
  | some z =>
  rw [h2, Option.map_some] at si
  by_cases hon : Honest W p
  case neg => exact follows_idle h (by simp only [stepP, step, h1, h2, if_neg hon, onto]) (by simp only [red, h.shadow.1, h1, si, if_neg hon])
  obtain ⟨b, q1, q2, q3⟩ := st_askH_box (L := L) (U := setup W hW) (E := E) (t := t) h.good (255 :: comDescrAt W s.w p e other)
  replace h := h.grows q2 q3 ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  generalize hv : num (bytesOf (Ω (.h (255 :: comDescrAt W s.w p e other))).y) = v
  have bv : bound (opsOf Ω E) (if e = .leave then comDescrOf W other (ekD w (.replicate 1184 0) other)
      else comDescrOf W p.1 (ekD w (.replicate 1184 0) p.1)) = v := by rw [← hv, comDescrAt, h.shadow.1]; rfl
  obtain ⟨own, rfl, sec⟩ := h.made p ek hon h1
  obtain ⟨file, f0, f1, f2, f3, f4, f5⟩ := st_input_given (.replicate 1184 0) hW hon h.files.1 h2
  have pv := st_party_val hW hon.1
  have fk : ∀ v, file = some v → FileOk W (party p) v ∧ bytesOf v.name = inp.nat.take 64 := fun v a =>
    ⟨(h.files.2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some (f1 v a).1)).1).2, by
      have q := List.find?_some (f1 v a).1
      exact of_decide_eq_true q⟩
  have me : ekD w (.replicate 1184 0) p.1 p.2 = (keysOf (Ω (.key (party p)))).1 := by unfold ekD; rw [h1, Option.getD_some]
  have st := hR.start W hW _ _ (tied Ω hE hp) (near Ω hp) p.1 other (party p).2 e _ _ _ _ file z x y inp.nat coins.nat (pv ▸ hon.1)
    (st_octs_y (Ω (.key (party p))).y) (st_octs_y (Ω (.hedge (party p))).y) (pv ▸ me) (fun j _ => h.octs p.1 j) (fun j _ => h.octs other j) fk f0
    (st_isBytes_nat _) (st_isBytes_nat _)
  simp only [pv, me, bv] at st
  have tk : taskOf e p.2 p.1 other (W p.1) (W other) (if e = .batch ∨ e = .leave then readFile z.1 else none) inp.nat v =
      taskOf e p.2 p.1 other (W p.1) (W other) file inp.nat v := by
    cases file with
    | none => rw [if_neg fun a => nomatch f2.2 a]
    | some v => obtain ⟨r, a⟩ := (f1 v rfl).2; rw [if_pos (f2.1 rfl), a, st_task_read (fk v rfl).1]
  have e1 : stepP code W E pad w (.start p e other x y inp coins) = onto (askE E pad) (w.run (codeMachine code)
      ⟨p, ⟨e, other, inp.nat, (keysOf (Ω (.key (party p)))).1 ++ z.1, coins.nat⟩, [], [], .replicate x 0, .replicate y 0⟩
      ⟨e, other, inp.nat, (keysOf (Ω (.key (party p)))).1 ++ z.1, coins.nat⟩ (w.secret p ++ z.2)
      fun v _ => w.procs ++ [⟨p, ⟨e, other, inp.nat, (keysOf (Ω (.key (party p)))).1 ++ z.1, coins.nat⟩, [], [], v⟩]) := by
    simp only [stepP, step, h1, h2, if_pos hon]; rfl
  have lp : (s.w.secret p ++ List.replicate z.2.length 0).length = (w.secret p ++ z.2).length := by rw [h.shadow.2.1]; simp
  have lc : coins.nat.length = coins.length := List.length_map _
  have sl := stored_len (O := oracleOf Ω E pad) (hR.checked e).2.1 (.replicate x 0, .replicate y 0)
    [inp.nat, (keysOf (Ω (.key (party p)))).1 ++ z.1, w.secret p ++ z.2, coins.nat]
  rw [List.length_replicate] at sl
  have cg : u.g + (if e = .keygen then 1 else 0) ≤ (u.add (.start p e other x y inp coins)).g := by cases e <;> simp [Lim.add, Cmd.isKeygen]
  have idle : accepted room W (setup W hW) s.w p e other x y inp.nat coins.nat z.1 v = none →
      Idle (Rep W (setup W hW) (opsOf Ω E)) (.replicate x 0, .replicate y 0) (Lang.marks (oracleOf Ω E pad) (code e)
        [.replicate x 0, .replicate y 0, inp.nat, (keysOf (Ω (.key (party p)))).1 ++ z.1, w.secret p ++ z.2, coins.nat]) →
      Follows code room Rep W hW E pad Ω w s t b₀ u L (.start p e other x y inp coins) := fun a I => by
    obtain ⟨g1, b₂, g2, g3, g4⟩ := st_both (L := L) (U := setup W hW) (t := t) (ws := []) hR e _ _ _ _ _ _ I.fault (by rw [I.shown]; exact List.nil_prefix) h.good
    unfold Lang.marks at I
    obtain ⟨w', r1, r2, r3, r4, r5, r6, r7, -⟩ := st_run_gives (w := w) (P := ⟨p, ⟨e, other, inp.nat, _, coins.nat⟩, [], [], .replicate x 0, .replicate y 0⟩)
      (c := ⟨e, other, inp.nat, _, coins.nat⟩) _ g1 (fault_noLeak I.fault) (orderly_noLeak I.order) h.flag
    rw [← replies_noLeak, I.reply] at r4
    rw [List.length_replicate, ← lp, lc] at g2
    refine ⟨_, w', _, t, b₂, gs ++ [none], fs, e1 ▸ r1,
      by
        rw [red_start (h.shadow.1 ▸ h1) si hon]; refine st_play_bind q1 ?_; rw [hv]; dsimp only; rw [a]
        exact st_play_bind rfl (st_play_map g2 _), ?_⟩
    refine h.push (l := []) ⟨r2, r3, r4, r5, r6, r7⟩ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩ ⟨(List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        g3.ext g3.keys g4 hon nofun ⟨rfl, stored_noLeak _ ▸ I.next, stored_noLeak _ ▸ I.born⟩
        ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, fun q => g3.cnt ▸ Nat.le_trans (h.counts.2.2.2.2.1 q) (Nat.le_add_right ..), cg⟩
    simp only [blankP, lastPub, sl]; rw [← stored_see (code := code) _ (.replicate x 0, .replicate y 0)]
  rw [show keyGen (bytesOf (Ω (.key (party p))).y) = keysOf (Ω (.key (party p))) from rfl, ← sec] at st
  cases ht : taskOf e p.2 p.1 other (W p.1) (W other) file inp.nat v with
  | none => rw [ht] at st; exact idle (by rw [accepted, tk, ht]; rfl) st
  | some k =>
  rw [ht] at st
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := st_admit h hon (st_isBytes_nat _) ht (fun v a => (f1 v a).1) f2 f3 f4 f5
  have even : ∀ j ∈ keyPlaces ((setup W hW).par k.1) (if e = .join then newId (party p).2 else oldId (party p).2),
      keyAt e (fun j => (s.w.ek (p.1, j)).getD []) (fun j => (s.w.ek (other, j)).getD []) j =
        keyAt e (ekD w (.replicate 1184 0) p.1) (ekD w (.replicate 1184 0) other) j := fun j a => by
    obtain ⟨q, -, -, -, q4⟩ := a6 j a
    rw [h.shadow.1]; exact Option.some.inj ((q4 []).symm.trans (q4 _))
  dsimp only at st
  rw [show ((p.1.val, (party p).2) : Party) = party p from rfl] at st
  by_cases c : coins.nat.length = 72 ∧ room (setup W hW) k.1 x y ∧ ∀ j ∈ keyPlaces ((setup W hW).par k.1)
      (if e = .join then newId (party p).2 else oldId (party p).2),
      keyTaken (keyAt e (ekD w (.replicate 1184 0) p.1) (ekD w (.replicate 1184 0) other) j)
  case neg =>
    rw [if_neg c] at st
    refine idle ?_ st
    rw [accepted, tk, ht, Option.filter_some, if_neg fun v => c ?_]
    obtain ⟨v1, v2, v3⟩ := of_decide_eq_true v
    exact ⟨v1, v2, fun j a => even j a ▸ v3 j a⟩
  rw [if_pos c] at st
  have acc : accepted room W (setup W hW) s.w p e other x y inp.nat coins.nat z.1 v = some k := by
    rw [accepted, tk, ht, Option.filter_some, if_pos (decide_eq_true ⟨c.1, c.2.1, fun j a => (even j a).symm ▸ c.2.2 j a⟩)]
  have kd := st_task_kind ht
  have pl : (if k.1.kind = .reshare ∧ (party p).1 = k.1.newDesc then newId (party p).2 else oldId (party p).2) =
      if e = .join then newId (party p).2 else oldId (party p).2 := by simp only [a4]
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := h.counts
  obtain ⟨u1, -, u3, -⟩ := hu
  simp only [Lim.add, Cmd.isCall, Cmd.isKeyRun] at u1 u3
  obtain ⟨t', b₁, rp, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hello_box (L := L) (E := E) (U := setup W hW) (t := t) (b := b) (p := party p)
    (hd := k.1) (name := k.2) (num (coins.nat.drop 64)) (yAt coins.nat 0) (keyAt e (ekD w (.replicate 1184 0) p.1) (ekD w (.replicate 1184 0) other))
    file h.good (by rw [show (party p).1 = p.1.val from rfl, st_com_at, cmtOf, pv]; exact ⟨hon.1, decide_eq_false (pv.symm ▸ hon.2)⟩) a1 ⟨a2, a3, fun _ => rfl⟩ own
    (fun j a => by
      rw [pl] at a
      obtain ⟨q, q1, q2, q3, q4⟩ := a6 j a
      rw [q2]
      split
      · next v => rw [(h.claimed q (q3.1 v)).2 q1, q4, Option.filter_some, if_pos (keyTaken_check (c.2.2 j a))]
      · next v =>
        obtain ⟨v1, v2, -⟩ := h.made q _ (Classical.not_not.1 fun n => v (q3.2 n)) (q4 (.replicate 1184 0))
        exact ⟨_, by rw [v1, v2]⟩)
    a5 (by omega) (fun a q => by have := n5 q; rw [if_neg fun v => a (kd.2.1.2 v)] at u3; omega)
  obtain ⟨g1, b₂, g2, g3, g4⟩ := st_both (L := L) (U := setup W hW) (t := t') hR e _ _ _ _ _ _ st.fault st.shown m5
  unfold Lang.marks at st
  obtain ⟨w', r1, r2, r3, r4, r5, r6, r7, -⟩ := st_run_gives (w := w) (P := ⟨p, ⟨e, other, inp.nat, _, coins.nat⟩, [], [], .replicate x 0, .replicate y 0⟩)
    (c := ⟨e, other, inp.nat, _, coins.nat⟩) _ g1 (fault_noLeak st.fault) (orderly_noLeak st.order) h.flag
  rw [← replies_noLeak, st.reply] at r4
  rw [List.length_replicate, ← lp, lc] at g2
  dsimp only at g2
  simp only [kd.2.1] at m1 m4
  refine ⟨_, w', _, t', b₂, gs ++ [some (hello (opsOf Ω E) (setup W hW) (party p) k.1 k.2 (num (coins.nat.drop 64)) (yAt coins.nat 0)
      (keysOf (Ω (.key (party p)))).1 (keysOf (Ω (.key (party p)))).2 (bytesOf (Ω (.hedge (party p))).y)
      (keyAt e (ekD w (.replicate 1184 0) p.1) (ekD w (.replicate 1184 0) other)) file).2], fs, e1 ▸ r1,
    by
      rw [red_start (h.shadow.1 ▸ h1) si hon]; refine st_play_bind q1 ?_; rw [hv]; dsimp only; rw [acc]
      simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.isSome_some, if_true]
      exact st_play_bind m1 (st_play_map g2 _), ?_⟩
  refine h.push (l := [rp]) ⟨r2, r3, r4, r5, r6, r7⟩ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩ ⟨m6, m9.1, m9.2.2.1, m9.2.2.2.1, m9.2.1, m9.2.2.2.2⟩
      (m2.trans g3.ext) (g3.keys.trans m3) g4 hon (fun v a => by cases a; rfl) ⟨_, rfl,
        ⟨⟨⟨file, v, ht, fun kg => ?_, fun v a => ⟨(fk v a).2, (fk v a).1.key, ?_⟩⟩, ⟨rfl, ?_⟩, ⟨st_isBytes_nat _, c.1, st_isBytes_nat _⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, m8,
          (m10 _ rfl rfl).stay g3.ext⟩, stored_noLeak _ ▸ st.next, m8, ⟨rp, by rw [m6, ← h.size.2.2]; exact List.getElem?_concat_length, m7.stay g3.ext⟩,
          trivial, .inl ?_, nofun, fun _ _ => rfl, nofun, fun pk _ v => ?_, nofun, ⟨List.prefix_refl _, List.Subset.refl _⟩, trivial⟩⟩
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun q => ?_, cg⟩
  · simp only [blankP, lastPub, sl]; rw [← stored_see (code := code) _ (.replicate x 0, .replicate y 0)]
  · have kg : e = .keygen := kg
    subst kg
    simp only [given, Option.some.injEq] at f0
    show v = num (bytesOf (Ω (.h (255 :: (_ ++ z.1).drop 1185))).y)
    rw [← bv, ← f0, show 1185 = 1184 + 1 from rfl, ← List.drop_drop,
      List.drop_left' (show (keysOf (Ω (.key (party p)))).1.length = 1184 from Kem.Ora.length_ek _)]
    rfl
  · obtain ⟨r, v⟩ := (f1 v a).2
    show ((_ ++ z.1).drop 1248).take 1952 = _
    rw [v, filePub, show 1248 = 1184 + 64 from rfl, ← List.drop_drop, List.drop_left' (show (keysOf (Ω (.key (party p)))).1.length = 1184 from Kem.Ora.length_ek _)]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_bytesOf _), List.take_left' (Orc.pk_facts _).1]
  · simp only [hello, decide_eq_true_eq]; exact pl
  · have := m8.keyed
    simp only [face, after, List.foldl_nil]
    rw [this]
    simp only [hello, decide_eq_true_eq, pl]; rfl
  · rcases st.born pk (by rw [stored_noLeak]; exact v) with v | ⟨_, _, _, _, v, -⟩
    · cases x <;> simp [List.replicate_succ] at v
    · cases v
  · have := m4 q; have := n5 q
    rw [g3.cnt]; simp only [Lim.add, Cmd.isKeyRun]; omega
end Threshold.Moulin.Ora
