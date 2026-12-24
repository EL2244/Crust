import Moulin.JStepB
/-! Queries, set-ups, claimed keys and clones. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}

/-- A command that both sides refuse. -/
theorem follows_idle (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) {c : Cmd XQ}
    (h1 : stepP code W E pad w c = .ret (.seen [], w)) (h2 : red code room W (setup W hW) E pad s c = .ret (.seen [], s)) :
    Follows code room Rep W hW E pad Ω w s t b u L c :=
  ⟨.seen [], w, s, t, b, gs, fs, by rw [h1]; rfl, by rw [h2]; rfl, h.grows (.refl b) h.good (u.le_add c)⟩
theorem st_upd_eq {α β : Type} [DecidableEq α] (g : α → β) (a : α) (x : β) : E2E.upd g a x a = x := if_pos rfl
theorem st_upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a y : α} (x : β) (h : y ≠ a) : E2E.upd g a x y = g y := if_neg h
theorem st_made {σ : Type} {a b c d : Bytes} {r} (h : replies ([.reveal a, .reveal b, .reply c d] : List (Ev σ)) = r) :
    (r.headD ([], [])).1 = c ∧ (r.headD ([], [])).2 = d := h ▸ ⟨rfl, rfl⟩
theorem st_length_secretOf (x y : Big) : (secretOf (keysOf x).2 (bytesOf y.y)).length = 1248 := by
  simp [secretOf, keysOf, Kem.length_dk (length_bytesOf x.y), length_bytesOf]
theorem st_ek_box (g : Good Ω b) (p : Party) (c : b.2.nk < L.k) : ∃ b', Gives Ω ((rctrl (setup W hW) L.cap E L.n false t (.ek p)).via
    (boxP codec L.k L.r) b) ((.ek (keysOf (Ω (.key p))).1, t), b') ∧ Ext b b' ∧ Good Ω b' ∧ b'.2.keys p = some (keysOf (Ω (.key p))) ∧
    b'.2.nk ≤ b.2.nk + 1 ∧ b'.1.cnt = b.1.cnt := by
  cases hk : b.2.keys p with
  | some x =>
    cases g.keys p x hk
    refine ⟨b, ?_, .refl b, g, hk, Nat.le_succ _, rfl⟩
    simp only [rctrl, RWorld.wake, rstep, getEk, Prog.map, Prog.bind, Prog.via, boxP, keyP, hk]; rfl
  | none =>
    refine ⟨(b.1, { b.2 with keys := E2E.upd b.2.keys p (some (keysOf (Ω (.key p)))), nk := b.2.nk + 1 }), ?_,
      ⟨List.prefix_refl _, fun _ _ a => a, fun q x a => ?_⟩, ⟨g.ro, fun q x a => ?_⟩, st_upd_eq .., Nat.le_refl _, rfl⟩
    · simp only [rctrl, RWorld.wake, rstep, getEk, Prog.map, Prog.bind, Prog.via, boxP, keyP, hk, if_neg (Nat.not_le.2 c)]; rfl
    · exact (st_upd_ne _ _ fun z => by rw [z, hk] at a; cases a).trans a
    · by_cases z : q = p
      · subst z; exact Option.some.inj (a.symm.trans (st_upd_eq ..))
      · exact g.keys q x ((st_upd_ne _ _ z).symm.trans a)

section
variable (hR : Refines code room Rep) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u)
include h
theorem follows_xof (p : XQ) : Follows code room Rep W hW E pad Ω w s t b u L (.xof p) := by
  obtain ⟨b', h1, h2, h3⟩ := st_askR_box (L := L) (U := setup W hW) (E := E) (pad := pad) (t := t) h.good p
  exact ⟨.y (oracleOf Ω E pad p), w, s, t, b', gs, fs, (gives_askE Ω E pad p).bind rfl, st_play_map h1 _, h.grows h2 h3 (u.le_add _)⟩
theorem follows_claim (p : Id) (ek : Octets) : Follows code room Rep W hW E pad Ω w s t b u L (.claim p ek) := by
  by_cases c : ¬ Honest W p ∧ w.ek p = none ∧ ek.length = 1184
  case neg => exact follows_idle h (by simp only [stepP, step, if_neg c]; rfl) (by simp only [red, h.shadow.1, if_neg c])
  have key : ∃ t', Gives Ω (playR codec L (setup W hW) E (give (if p.2 < (W p.1).N then [.setEk (party p) ek.nat] else [])) t b)
      ((.quiet, t'), b) ∧ t' = { t with eks := t'.eks } ∧ (p.2 < (W p.1).N → t'.eks (party p) = (some ek.nat).filter Kem.checkKey) ∧
      ∀ q : Id, q.2 < (W q.1).N → q ≠ p → t'.eks (party q) = t.eks (party q) := by
    by_cases m : p.2 < (W p.1).N
    · have n : t.eks (party p) = none := by rw [(h.claimed p c.1).2 m, c.2.1]; rfl
      rw [if_pos m]
      refine ⟨if K.ok ek.nat ∧ t.eks (party p) = none then { t with eks := E2E.upd t.eks (party p) (some ek.nat) } else t,
        st_play_ask (a := .quiet) rfl rfl, by split <;> rfl, fun _ => ?_, fun q hq ne => ?_⟩
      · by_cases k : Kem.checkKey ek.nat = true
        · rw [if_pos ⟨k, n⟩, Option.filter_some, if_pos k]; exact st_upd_eq ..
        · rw [if_neg fun z => k z.1, Option.filter_some, if_neg k]; exact n
      · split
        · exact st_upd_ne _ _ fun z => ne (st_party_inj hW hq m z)
        · rfl
    · rw [if_neg m]; exact ⟨t, rfl, rfl, fun z => absurd z m, fun _ _ _ => rfl⟩
  obtain ⟨t', k1, k2, k3, k4⟩ := key
  refine ⟨.seen [], { w with ek := E2E.upd w.ek p (some ek.nat) }, { s with w := { s.w with ek := E2E.upd s.w.ek p (some ek.nat) } }, t', b,
    gs, fs, by simp only [stepP, step, if_pos c]; rfl, by simp only [red]; rw [if_pos (h.shadow.1 ▸ c)]; exact st_play_map k1 _,
    h.keep ⟨rfl, rfl, rfl, h.flag⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨by rw [h.shadow.1], h.shadow.2.1⟩ (by rw [k2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (.refl b) h.good (fun q e a y => h.made q e a ((st_upd_ne _ _ fun z : q = p => c.1 (z ▸ a)).symm.trans y)) (fun q a => ?_)
      ⟨Nat.le_add_right .., h.counts.2.2.2.1, h.counts.2.2.2.2.1, Nat.le_add_right ..⟩⟩
  by_cases z : q = p
  · subst z
    refine ⟨fun e y => ?_, fun m => (k3 m).trans (congrArg _ (st_upd_eq ..).symm)⟩
    cases (st_upd_eq w.ek q (some ek.nat)).symm.trans y
    exact ⟨by rw [Octets.nat, List.length_map]; exact c.2.2, fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact v.isLt⟩
  · exact ⟨fun e y => (h.claimed q a).1 e ((st_upd_ne _ _ z).symm.trans y),
      fun m => (k4 q m z).trans (((h.claimed q a).2 m).trans (congrArg _ (st_upd_ne _ _ z).symm))⟩
theorem follows_copy (n : Nat) (kg : Bool) (hu : (u.add (.copy n kg)).le L) : Follows code room Rep W hW E pad Ω w s t b u L (.copy n kg) := by
  have sp : s.w.procs[n]? = w.procs[n]?.map blankP := by rw [h.shadow.2.2.2, List.getElem?_map]
  cases hQ : w.procs[n]? with
  | none => exact follows_idle h (by simp only [stepP, step, hQ, onto, Option.toList, List.filter_nil, List.append_nil]) (by simp only [red, sp, hQ, Option.map_none])
  | some Q =>
    by_cases c : (decide (Q.task.e = .keygen) == kg) = true
    case neg =>
      exact follows_idle h (by simp only [stepP, step, hQ, onto, Option.toList, List.filter_cons, if_neg c, List.filter_nil, List.append_nil])
        (by simp only [red, sp, hQ, Option.map_some]; exact if_neg c)
    have cg : u.g + (if Q.task.e = .keygen then 1 else 0) ≤ (u.add (.copy n kg)).g := by
      cases kg <;> simp_all [Lim.add, Cmd.isKeygen]
    have e1 : stepP code W E pad w (.copy n kg) = .ret (.seen [], { w with procs := w.procs ++ [Q] }) := by
      simp only [stepP, step, hQ, onto, Option.toList, List.filter_cons, if_pos c, List.filter_nil]
    have c' : (decide ((blankP Q).task.e = .keygen) == kg) = true := c
    obtain ⟨hon, k⟩ := h.procs n Q hQ
    split at k
    · refine ⟨.seen [], { w with procs := w.procs ++ [Q] }, { s with w := { s.w with procs := s.w.procs ++ [blankP Q] }, ix := s.ix ++ [none] }, t, b, gs ++ [none], fs,
        by rw [e1]; rfl, by simp only [red, sp, hQ, Option.map_some]; rw [if_pos c', k.1]; rfl,
        h.push (l := []) ⟨rfl, rfl, rfl, rfl, fun _ a => a, h.flag⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          ⟨(List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.refl b) rfl h.good hon nofun ⟨rfl, k.2⟩
          ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, h.counts.2.2.2.2.1, cg⟩⟩
    · next P _ =>
      obtain ⟨x, k1, k2⟩ := k
      obtain ⟨rp, k3, -⟩ := k2.box
      have np : ¬ L.n ≤ t.procs.length := by have := h.counts.1; have := hu.1; simp only [Lim.add, Cmd.isCall] at this; omega
      refine ⟨.seen [], { w with procs := w.procs ++ [Q] },
        { s with w := { s.w with procs := s.w.procs ++ [blankP Q] }, ix := s.ix ++ [some (s.cnt, x.2)], cnt := s.cnt + 1 },
        { t with procs := t.procs ++ [rp], idle := t.procs.length :: t.idle }, b, gs ++ [some P], fs, by rw [e1]; rfl, ?_,
        h.push (l := [rp]) ⟨rfl, rfl, rfl, rfl, fun _ a => a, h.flag⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (.refl b) rfl h.good hon (fun y e => by cases e; rfl)
          ⟨_, rfl, k2.stay (.refl b) (by rw [k3, ← h.size.2.2]; exact List.getElem?_concat_length) (fun _ a => a) (fun _ _ _ a => a)
            (fun _ a => a) fun _ a => a⟩ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, h.counts.2.2.2.2.1, cg⟩⟩
      simp only [red, sp, hQ, Option.map_some]
      rw [if_pos c', k1]
      have g : Gives Ω (playR codec L (setup W hW) E (give [.copy x.1]) t b)
          ((.quiet, { t with procs := t.procs ++ [rp], idle := t.procs.length :: t.idle }), b) :=
        st_play_ask (a := .quiet) (by simp only [rctrl, RWorld.wake, rstep, k3, np, if_false]; rfl) rfl
      exact st_play_map g _
include hR
theorem follows_make (p : Id) (hu : (u.add (.make p)).le L) : Follows code room Rep W hW E pad Ω w s t b u L (.make p) := by
  by_cases c : Honest W p ∧ w.ek p = none
  case neg => exact follows_idle h (by simp only [stepP, if_neg c]) (by simp only [red, h.shadow.1, if_neg c])
  have nk : b.2.nk < L.k := by have := h.counts.2.2.2.1; have := hu.2.1; simp only [Lim.add, Cmd.isMake] at this; omega
  obtain ⟨b₁, k1, k2, k3, k4, k5, k6⟩ := st_ek_box (W := W) (hW := hW) (E := E) (t := t) h.good (party p) nk
  have lc : (bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y).length = 128 := by simp [length_bytesOf]
  have m := hR.make (oracleOf Ω E pad) _ ⟨lc, fun x hx => (List.mem_append.1 hx).elim (Pf.bytesOf_lt _ x) (Pf.bytesOf_lt _ x)⟩
  simp only [List.take_left' (length_bytesOf _), List.drop_left' (length_bytesOf _)] at m
  obtain ⟨g1, b₂, g2, g3, g4⟩ := st_both (L := L) (U := setup W hW) (t := t) (ws := [(keysOf (Ω (.key (party p)))).1.drop 1152, (keysOf (Ω (.key (party p)))).1])
    hR .make [] [] [] [] [] _ (by rw [m]; simp) (by rw [m]; exact List.prefix_refl _) k3
  rw [lc] at g2
  have rp := replies_noLeak (Lang.trace (oracleOf Ω E pad) (code .make) [[], [], [], [], [], bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y])
  have nf := any_fault (fault_noLeak (t := Lang.trace (oracleOf Ω E pad) (code .make)
    [[], [], [], [], [], bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y]) (by unfold Lang.marks at m; rw [m]; simp))
  have od := orderly_noLeak (t := Lang.trace (oracleOf Ω E pad) (code .make)
    [[], [], [], [], [], bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y]) (by unfold Lang.marks at m; rw [m]; simp [orderly])
  unfold Lang.marks at m; rw [m] at rp
  refine ⟨_, _, _, t, b₂, gs, fs, by simp only [stepP, if_pos c]; exact g1.map _,
    by simp only [red]; rw [if_pos (h.shadow.1 ▸ c)]; refine st_play_ask k1 ?_; dsimp only; exact st_play_map g2 _, ?_⟩
  rw [(st_made rp).1, (st_made rp).2]
  refine h.keep ⟨rfl, rfl, rfl, by simp only [h.flag, nf, od, not_true_eq_false, decide_false]; rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨by rw [h.shadow.1]; rfl, fun q => ?_⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (k2.trans g3.ext) g4 (fun q e a y => ?_) (fun q a => ?_)
    ⟨Nat.le_add_right .., by rw [g3.keys]; have := h.counts.2.2.2.1; simp only [Lim.add, Cmd.isMake]; omega,
      fun q => by rw [g3.cnt, k6]; exact h.counts.2.2.2.2.1 q, Nat.le_add_right ..⟩
  · by_cases z : q = p
    · subst z; exact (st_upd_eq ..).trans (congrArg (List.replicate · 0) ((congrArg List.length (st_upd_eq ..)).trans (st_length_secretOf ..)).symm)
    · exact (st_upd_ne _ _ z).trans ((h.shadow.2.1 q).trans (congrArg (fun v : Bytes => List.replicate v.length 0) (st_upd_ne _ _ z).symm))
  · by_cases z : q = p
    · subst z; exact ⟨g3.ext.keys _ _ k4, Option.some.inj (y.symm.trans (st_upd_eq ..)), st_upd_eq ..⟩
    · obtain ⟨a1, a2, a3⟩ := h.made q e a ((st_upd_ne _ _ z).symm.trans y)
      exact ⟨(k2.trans g3.ext).keys _ _ a1, a2, (st_upd_ne _ _ z).trans a3⟩
  · have z : q ≠ p := fun z => a (z ▸ c.1)
    exact ⟨fun e y => (h.claimed q a).1 e ((st_upd_ne _ _ z).symm.trans y), fun m => ((h.claimed q a).2 m).trans (congrArg _ (st_upd_ne _ _ z).symm)⟩
end
end Threshold.Moulin
