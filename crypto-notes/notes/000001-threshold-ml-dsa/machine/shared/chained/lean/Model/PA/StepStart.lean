import Model.PA.Mono
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}

theorem legal_join (I : Inv U E s h cap) (hP : s.procs[t]? = some P)
    (hn : s.runs[n]? = some ⟨P.hd, P.name, ns⟩) (ho : ¬ ∃ R, AtRun s n P.i R) (link known) :
    Legal E h cap (.join n P.i link known (srcOf U P)) := by
  have F := I.1.procs t P hP
  obtain ⟨p1, p2, p3⟩ := F.st.place
  refine ⟨I.general.1, I.general.2.1, I.general.2.2, U.par P.hd, I.1.par hn, p1, p2, ?_, ?_⟩
  · rintro src ⟨l, k, a, hj⟩
    obtain ⟨P', x, _⟩ := I.1.calls _ hj
    exact ho ⟨P', x⟩
  · by_cases old : (P.hd.kind ≠ .keygen ∧ P.i.val < 128) ∧ P.i ∈ (U.par P.hd).S
    · rw [if_neg (fun c => c.elim old.1.1 fun c => c old.2), srcOf, if_pos old]
      obtain ⟨⟨l1, _, dk, l3, l4, l5⟩, l6⟩ := F.st.loads old.1.1 old.1.2
      obtain ⟨m, j, d, st⟩ := I.1.disk _ _ l3
      obtain ⟨a, hs⟩ := id st
      obtain ⟨dk', r, c, d1, _, d3, d4, d5, _, d6, _⟩ : DiskFact U E s h m j P.p dk.key d := I.1.calls _ hs
      rw [l3] at d1
      have e := Option.some.inj d1
      subst e
      have hk := I.1.heads r (List.mem_of_getElem? d3)
      refine ⟨P.p, m, j, dk.key, d, U.par r.hd, rfl, st, I.1.par d3, ?_, ?_, fun m' k' d' par => ?_⟩
      · exact follows F.st.head hk (d6.imp (fun z => ⟨z.1, l1.symm.trans z.2.1⟩) fun z => ⟨z.1, l1.symm.trans z.2.1⟩)
      · rw [l6]
        rcases d6 with z | z
        · rw [z.2.2.1]; exact down_old z.1 _
        · rw [z.2.2.1]; exact down_new z.1 _
      · obtain ⟨_, q2, j', p', dk', ⟨dk'', r', c', e1, _, e3, e4, e5, _⟩, q4, q5⟩ := I.1.parent hn par
        rw [q4] at e1
        have e := Option.some.inj e1
        subst e
        have en : Name.at r'.hd r'.name r'.ns c' = Name.at r.hd r.name r.ns c := by rw [← e4, ← d4, q5, l4]
        injection en with n1 n2 n3 n4
        have er : r' = r := by cases r; cases r'; simp_all
        subst er n4
        have lt := (List.getElem?_eq_some_iff.1 d3)
        have lt' := (List.getElem?_eq_some_iff.1 e3)
        obtain ⟨u, hu⟩ := lt
        obtain ⟨u', hu'⟩ := lt'
        refine ⟨(List.getElem_inj I.1.nodup).1 (hu'.trans hu.symm), ?_, e5.trans d5.symm⟩
        exact Option.some.inj ((show some k' = P.hd.kh from q2.symm).trans l5)
    · rw [if_pos, srcOf, if_neg old]
      by_cases hk : P.hd.kind = .keygen
      · exact .inl hk
      · exact .inr fun c => old ⟨⟨hk, p3.1 c⟩, c⟩

theorem safe_join (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = none)
    (hn : s.runs[n]? = some ⟨P.hd, P.name, ns⟩) (ho : ¬ ∃ R, AtRun s n P.i R) (link known) :
    Safe E cap (askOut (.join n P.i link known (srcOf U P)) fun o =>
      (.ret (.out o, s.put t { P with run := some (n, ns), link := link }) : CP)) h (Keeps U E cap) := by
  refine ⟨legal_join I hP hn ho link known, fun a ha => ?_⟩
  have F := I.1.procs t P hP
  have hc := F.idle hr
  cases a with
  | out o =>
    refine ⟨I.1.put (P' := { P with run := some (n, ns), link := link }) hP
      ⟨rfl, rfl, rfl, rfl, fun x e => (by rw [hr] at e; cases e), (PLe.refl P).cs, (PLe.refl P).ph⟩ (ext_cons ha) rfl rfl
      (pars_other fun _ e => by cases e) (fun _ x => x) (fun _ _ x => x) (fun g => ⟨?_, fun _ x => .inl x, fun x hx => ?_,
        fun _ _ _ _ _ x => (List.mem_cons.1 x).elim (fun e => by cases e) .inl, fun _ x => .inl x, fun _ _ x => .inl x⟩)
      (.inr fun _ _ e => by cases e; exact ho),
      I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩
    · have G := g.static F.st
      refine ⟨⟨G.head, G.lt, G.hon, G.key, G.role⟩, fun e => (by cases e), F.nophase, fun n' ns' e => ?_⟩
      cases e
      have here := List.getElem?_set_self (a := { P with run := some (n, ns), link := link }) (List.getElem?_eq_some_iff.1 hP).1
      exact ⟨hn, ⟨⟨_, t, ns, here, rfl, rfl⟩, fun u Q ns' a b c => (set_cases a).elim (·.1) fun z => absurd ⟨Q, u, ns', z.2, b, c⟩ ho⟩,
        ⟨link, known, .out o, List.mem_cons_self⟩, fun c e => by rw [show _ = P.cs from rfl, hc] at e; cases e⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine .inr ⟨{ P with run := some (n, ns), link := link }, ⟨t, ns, ?_, rfl, rfl⟩, rfl⟩
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1
      · exact .inl hx
  | y => exact safe_fail
  | vec => exact safe_fail
  | bit => exact safe_fail
  | bytes => exact safe_fail

theorem inv_new (I : Inv U E s h cap) {r : Rid} (hk : HeadOk U r.hd) (hr : r ∉ s.runs) (a : VA) :
    Inv U E { s with runs := s.runs ++ [r] } ((.new (U.par r.hd), a) :: h) cap := by
  have g : Grow s h { s with runs := s.runs ++ [r] } ((.new (U.par r.hd), a) :: h) :=
    ⟨ext_cons trivial, List.prefix_append _ _, fun _ x => x, fun _ _ x => x, fun _ P x => ⟨P, x, PLe.refl P⟩,
      fun _ Q _ _ a b => .inl ⟨Q, a, b, rfl⟩⟩
  refine ⟨I.1.step g (by rw [pars_new, I.1.pars, List.map_append]; rfl) ?_ (fun r' x => ?_) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ x => (List.mem_cons.1 x).elim (fun e => .inr (by subst e; trivial)) .inl)
    (fun _ _ _ _ _ x => (List.mem_cons.1 x).elim (fun e => by cases e) .inl) (fun _ x => .inl x) fun _ _ x => .inl x,
    I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩
  · exact List.nodup_append.2 ⟨I.1.nodup, by simp, fun x hx y hy e => hr (by rw [← List.mem_singleton.1 hy, ← e]; exact hx)⟩
  · rcases List.mem_append.1 x with x | x
    · exact .inl x
    · exact .inr (List.mem_singleton.1 x ▸ hk)

theorem idxOf?_some {l : List Rid} {r : Rid} {n : Nat} (x : l.idxOf? r = some n) : l[n]? = some r := by
  obtain ⟨a, b, _⟩ := List.idxOf?_eq_some_iff.1 x
  rw [List.getElem?_eq_getElem a, b]

theorem safe_first (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = none) (ns intact known) :
    Safe E cap (firstReply U cap s t P ns intact known) h (Keeps U E cap) := by
  unfold firstReply
  dsimp only
  split
  · exact safe_refuse I hP none
  next ho =>
    split
    next n hn =>
      exact safe_join I hP hr (idxOf?_some hn)
        (fun ⟨R, u, ns', a, b, c⟩ => ho ⟨R, List.mem_of_getElem? a, c, n, ns', b, idxOf?_some hn⟩) _ known
    next hn =>
      split
      · exact safe_fail
      · have F := I.1.procs t P hP
        refine ⟨⟨I.general.1, I.general.2.1, I.general.2.2, par_ok F.st.head⟩, fun a _ => ?_⟩
        have J := inv_new (r := ⟨P.hd, P.name, ns⟩) I F.st.head (List.idxOf?_eq_none_iff.1 hn) a
        exact safe_join J hP hr (by simp) (fun ⟨R, u, ns', a, b, _⟩ =>
          Nat.lt_irrefl _ (List.getElem?_eq_some_iff.1 ((I.1.procs u R a).run _ _ b).1).1) _ known

theorem safe_peek (I : Inv U E s h cap) (hn : n < s.runs.length) (i link known) :
    Safe E cap (askOut (.peek n i link known) fun o => (.ret (.out o, s) : CP)) h (Keeps U E cap) := by
  refine ⟨⟨I.general.1, I.general.2.1, I.general.2.2, I.1.len ▸ hn⟩, fun a ha => ?_⟩
  cases a with
  | out o => exact ⟨I.1.call ha (fun _ => nofun) (fun _ _ _ => nofun) trivial,
      I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩
  | y => exact safe_fail
  | vec => exact safe_fail
  | bit => exact safe_fail
  | bytes => exact safe_fail
theorem safe_preview (I : Inv U E s h cap) (r : Rid) (i link known) :
    Safe E cap (preview U cap s r i link known) h (Keeps U E cap) := by
  unfold preview
  dsimp only
  split
  · exact I
  next ho =>
    have ho : HeadOk U r.hd := Classical.not_not.1 ho
    split
    next n hn => exact safe_peek I (List.getElem?_eq_some_iff.1 (idxOf?_some hn)).1 i link known
    next hn =>
      split
      · exact safe_fail
      · refine ⟨⟨I.general.1, I.general.2.1, I.general.2.2, par_ok ho⟩, fun a _ => ?_⟩
        exact safe_peek (inv_new I ho (List.idxOf?_eq_none_iff.1 hn) a) (by simp) i link known

theorem inv_task (I : Inv U E s h cap) {p hd name ok} (h1 : p.2.val < (U.com p.1).N) (h2 : (U.com p.1).cor p.2 = false)
    (h3 : Admit U s p hd name) :
    let P : Proc := { p := p, hd := hd, name := name, key := hd.kh,
                      i := if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2 }
    Inv U E { s with procs := s.procs ++ [P], okRun := ok } h cap := by
  intro P
  have hk := headOk_of_admit h3
  have g : Grow s h { s with procs := s.procs ++ [P], okRun := ok } h :=
    ⟨Ext.refl h, List.prefix_refl _, fun _ x => x, fun _ _ x => x, fun u Q x =>
      ⟨Q, by show (s.procs ++ [P])[u]? = _; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 x).1, x], PLe.refl Q⟩,
      fun u Q _ _ x b => by
        have x : (s.procs ++ [P])[u]? = some Q := x
        by_cases hu : u < s.procs.length
        · rw [List.getElem?_append_left hu] at x; exact .inl ⟨Q, x, b, rfl⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hu)] at x
          have e : Q = P := List.mem_singleton.1 (List.mem_of_getElem? x)
          subst e; cases b⟩
  refine ⟨I.1.step g I.1.pars I.1.nodup (fun _ x => .inl x) (fun u Q x => ?_) (fun _ x => .inl x) (fun _ x => .inl x)
    (fun _ _ _ _ _ x => .inl x) (fun _ x => .inl x) fun _ _ x => .inl x, I.2.same rfl rfl rfl⟩
  have x : (s.procs ++ [P])[u]? = some Q := x
  by_cases hu : u < s.procs.length
  · rw [List.getElem?_append_left hu] at x; exact .inl x
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hu)] at x
    have e : Q = P := List.mem_singleton.1 (List.mem_of_getElem? x)
    subst e
    refine .inr ⟨g.static ⟨hk, h1, h2, rfl, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ _ e => by cases e⟩
    have h4 := h3.2.2.2
    have h5 := hk.2.2.2.2.2
    show (hd.kind = .keygen ∧ p.1 = hd.desc ∧ (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = oldId p.2) ∨
      (hd.kind ≠ .keygen ∧ Loads s p hd name ∧ (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = oldId p.2) ∨
      (hd.kind = .reshare ∧ p.1 = hd.newDesc ∧ (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = newId p.2)
    cases hkd : hd.kind with
    | keygen => rw [hkd] at h4; exact .inl ⟨rfl, h4.1, if_neg fun c => by cases c.1⟩
    | batch => rw [hkd] at h4; exact .inr (.inl ⟨by decide, h4.1, if_neg fun c => by cases c.1⟩)
    | reshare =>
      rw [hkd] at h4
      rcases h4.2.2 with y | y
      · exact .inr (.inl ⟨by decide, y, if_neg fun c => h5 hkd (y.1.symm.trans c.2)⟩)
      · exact .inr (.inr ⟨rfl, y.1, if_pos ⟨rfl, y.1⟩⟩)

end E2E.PA
