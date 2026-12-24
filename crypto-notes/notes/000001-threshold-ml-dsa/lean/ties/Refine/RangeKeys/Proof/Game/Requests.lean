import Refine.RangeKeys.Proof.Game.Match
/-! # Each request has one reply on both sides -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

variable {κ : Fin Y.U} {l : Fin Y.n} {m : Model Y} {s : State Y} {L : Hall Y Local} {R : Fresh Y}

theorem call_turn (c : Ask) (pub) : c.call (turn T a κ l R) l pub = c.call R l pub := by cases c <;> rfl
theorem Noted.eks {g : Group} {W : World (frame Y g)} {t x} (h : Noted W κ l m t x) (e) : Noted W κ l m { t with eks := e } x :=
  ⟨h.stored, h.echoed, h.links, h.asked, h.signer⟩
theorem apart_eks (h : Apart (s.notes κ)) (e) : Apart (update (s.notes κ) l { s.notes κ l with eks := e }) := by
  have : ∀ j, (update (s.notes κ) l { s.notes κ l with eks := e } j).hashed = (s.notes κ j).hashed := fun j => by
    by_cases c : j = l
    · subst c; rw [update_self]
    · rw [update_of_ne c]
  simpa only [Apart, this] using h
/-- The pool, the names and the party's own keys change. -/
theorem Rel.pool' (r : Rel T a k s L m) (hl : l ∉ Y.C) {P N e sec snd tr} (hP : ∀ e ∈ P, ProcGood (groupOf a k) e.2 ∧
      (e.2 = .gone ∨ ∃ x, e.2 = .greeted x ∧ x.me.val = e.1.val + 1)) :
    Rel T a k ⟨⟨s.hall.proc, P, N⟩, update s.notes κ (update (s.notes κ) l { s.notes κ l with eks := e }), sec, snd, s.broke, tr⟩
      ⟨L.proc, P.map fun e => (e.1, e.2.read), N⟩ m := by
  obtain ⟨bad, old⟩ := r.honest
  have := r.put hl old (.refl (F := frame Y (groupOf a k)) m) (bad' := bad) (fun _ _ _ => rfl) (sec := sec) (snd := snd) (tr := tr)
    ⟨(old κ l hl).1, (old κ l hl).2.1, (old κ l hl).2.2.1, (old κ l hl).2.2.2.eks e⟩ (apart_eks (r.apart κ) e)
    (List.Subset.refl _) fun _ => .inl
  simp only [Hall.put, update_eq_self] at this
  exact ⟨this.whole, rfl, rfl, hP, this.apart, this.corrupt, this.vouched, this.honest⟩

theorem gone_read : Proc.gone.read = .gone := rfl
theorem greeted_read (x) : (Proc.greeted x).read = .greeted (greetedOf x) := rfl
theorem joined_read (x) : (Proc.joined x).read = .joined (joinedOf x) := rfl
theorem read_gone {p : Proc} (h : p.read = .gone) : p = .gone := by cases p <;> first | rfl | cases h
theorem read_greeted {p : Proc} {y} (h : p.read = .greeted y) : ∃ x, p = .greeted x ∧ greetedOf x = y := by
  cases p <;> first | exact ⟨_, rfl, Local.greeted.inj h⟩ | cases h
theorem read_joined {p : Proc} {y} (h : p.read = .joined y) : ∃ x, p = .joined x ∧ joinedOf x = y := by
  cases p <;> first | exact ⟨_, rfl, Local.joined.inj h⟩ | cases h
theorem request_hello (rel : Rel T a k s L m) (hl : l ∉ Y.C) : Request T a k s L m κ l .hello R := by
  refine ⟨trivial, fun p' e good => ?_⟩
  have p := plain_tabled T a κ []
  have q := plain_tabled (blank Y) a κ []
  have rd : Proc.idle.read = .idle := rfl
  simp only [Hall.enter, rd, oraclesFor, Ask.call, step, Local.sid, p.hello_eq] at e
  simp only [closes, Hall.enter, rd, serves, acts, oraclesFor, Ask.call, step, Local.sid, p.hello_eq, Hall.Admits, not_true_eq_false,
    if_false, show (groupOf a k).a = a from rfl, q.hello_eq, turn]
  have wait : ∀ z ∈ s.hall.pool ++ [(l, p')], ProcGood (groupOf a k) z.2 ∧ (z.2 = .gone ∨ ∃ x, z.2 = .greeted x ∧ x.me.val = z.1.val + 1) :=
    fun z hz => (List.mem_append.1 hz).elim (rel.waiting z) fun hz => by
    rw [List.mem_singleton.1 hz]
    refine ⟨good, ?_⟩
    cases h : hello (based Y a) (groupOf a k) (l.val + 1) (List.ofFn R.1) (bytes (Y.lasting l).val) <;> rw [h] at e
    · exact .inl (read_gone e)
    · obtain ⟨x, e1, e2⟩ := read_greeted e
      refine .inr ⟨x, e1, (congrArg (·.me) e2).trans ?_⟩
      unfold hello at h; split at h
      · cases h
      · obtain ⟨_, -, h⟩ := bind_ok h; cases h; rfl
  have r := fun sec snd => rel.pool' (κ := κ) hl (N := s.hall.names) (e := (s.notes κ l).eks) (sec := sec) (snd := snd) (tr := s.tried) wait
  generalize next Local.greeted _ = y at e ⊢
  refine tail .hello (y.2, nothing) ?_ fun z hz => by
    obtain ⟨_, -, hz⟩ := Option.mem_bind_iff.1 hz
    obtain ⟨_, -, hz⟩ := Option.mem_bind_iff.1 hz
    cases hz
  have e1 : (s.notes κ l).after (tabled (based Y a) T κ []) (groupOf a k) (List.ofFn R.1) (bytes (Y.lasting l).val)
    (streamsOf T a κ l R) .idle .hello p'.read y.2 = s.notes κ l := rfl
  simp only [Hall.leave, rel.pool, rel.names, ← e] at e1 ⊢
  simp only [List.map_append, List.map_singleton] at r
  exact r _ _

theorem join_sign {O : Oracles} (p : Plain Y a O) {g : Group} {x : Greeted} {pub sh τ lives seed lasting rnd y r} {sec : Dig}
    (h : x.join O g ⟨Y.no, pub, .ofFn sec⟩ sh τ lives seed lasting rnd = .ok (y, r)) :
    ∃ d, r.drop (r.length - 81) = Nilas.formatted (label "range-keys/join") d := by
  unfold Greeted.join at h
  dsimp only at h
  split_ifs at h
  obtain ⟨σ, hσ, h⟩ := bind_ok h
  cases h
  simp only [Identity.sign, p.sign, based, List.length_ofFn, if_true] at hσ
  split_ifs at hσ <;> cases hσ
  refine ⟨_, List.drop_left' ?_⟩
  have : (label "range-keys/join").length = 15 := by decide
  simp only [List.length_append, Nilas.formatted, nilas_le, le_length, this, joinDig, dig_length, List.length_cons, List.length_nil]
  omega
theorem request_join (h : Ready T a k grp) (rel : Rel T a k s L m) (hl : l ∉ Y.C) (j τ lives) :
    Request T a k s L m κ l (.join j τ lives) R := by
  obtain ⟨Lp, Lq, Ln⟩ := L
  obtain rfl : Ln = s.hall.names := rel.names
  obtain rfl : Lq = s.hall.pool.map fun e => (e.1, e.2.read) := rel.pool
  generalize hL : (⟨Lp, s.hall.pool.map fun e => (e.1, e.2.read), s.hall.names⟩ : Hall Y Local) = L at rel ⊢
  obtain ⟨bad, old⟩ := rel.honest
  obtain ⟨g0, pl, bl, nt⟩ := old κ l hl
  have idle : L.proc κ l = .idle ↔ (s.hall.proc κ l).read = .idle := bl.idle
  have en : L.enter id .idle .gone κ l (.join j τ lives) = (s.hall.enter Proc.read .idle .gone κ l (.join j τ lives)).read := by
    simp only [Hall.enter, id, idle, rel.pool, List.getElem?_map]
    split
    · cases s.hall.pool[j]? with
      | none => rfl
      | some e => by_cases c : e.1 = l <;> simp [c, Option.filter, Proc.read]
    · rfl
  have ex : (∃ e ∈ L.pool[j]?, e.1 = l) ↔ ∃ e ∈ s.hall.pool[j]?, e.1 = l := by
    rw [rel.pool, List.getElem?_map]; cases s.hall.pool[j]? <;> simp
  -- leaving with a process that has not joined
  have quit : ∀ e sec snd, Rel T a k ⟨s.hall.leave Proc.read .gone κ l .gone (.join j τ lives), update s.notes κ
      (update (s.notes κ) l { s.notes κ l with eks := e }), sec, snd, s.broke, s.tried⟩ (L.leave id .gone κ l .gone (.join j τ lives)) m := fun e sec snd => by
    simp only [Hall.leave, id, idle, ex, gone_read]
    split
    · have := rel.pool' (κ := κ) hl (P := s.hall.pool.set j (l, .gone)) (N := s.hall.names) (e := e) (sec := sec) (snd := snd) (tr := s.tried) fun z hz =>
        (List.mem_or_eq_of_mem_set hz).elim (rel.waiting z) fun e => e ▸ ⟨trivial, .inl rfl⟩
      subst hL; rw [List.map_set] at this; exact this
    · subst hL; exact rel.pool' (κ := κ) hl (N := s.hall.names) (e := e) (sec := sec) (snd := snd) rel.waiting
  have kind : s.hall.enter Proc.read .idle .gone κ l (.join j τ lives) = .gone ∨ ((s.hall.proc κ l).read = .idle ∧
      (∃ e ∈ s.hall.pool[j]?, e.1 = l) ∧ ∃ x, s.hall.enter Proc.read .idle .gone κ l (.join j τ lives) = .greeted x ∧
        GreetedGood (groupOf a k) x ∧ x.me.val = l.val + 1) := by
    simp only [Hall.enter]
    split
    · cases e : s.hall.pool[j]? with
      | none => exact .inl rfl
      | some z =>
        by_cases c : z.1 = l
        · obtain ⟨a1, a2 | ⟨x, a2, a3⟩⟩ := rel.waiting z (List.mem_of_getElem? e)
          · exact .inl (by simp [Option.filter, c, a2])
          · exact .inr ⟨‹_›, ⟨z, rfl, c⟩, x, by simp [Option.filter, c, a2], by rwa [a2] at a1, c ▸ a3⟩
        · exact .inl (by simp [Option.filter, c])
    · exact .inl rfl
  unfold Request
  rw [en]
  obtain e | ⟨id0, has, x, e, good, me⟩ := kind <;> rw [e]
  · refine ⟨trivial, fun p' e' _ => ?_⟩
    obtain rfl := read_gone e'
    simp only [closes, gone_read, serves, acts, Ask.call, step, served_ret, Hall.Admits, not_true_eq_false, if_false, Notes.after]
    exact tail (.join j τ lives) (none, nothing) (quit ..) nofun
  refine ⟨good, fun p' e' good' => ?_⟩
  have p := plain_tabled T a κ []
  have q := plain_tabled (blank Y) a κ []
  simp only [greeted_read, oraclesFor, Ask.call, step, Local.sid, p.join_eq] at e'
  simp only [closes, greeted_read, served_ret, serves, acts, oraclesFor, Ask.call, step, Local.sid, p.join_eq, show (groupOf a k).a = a from rfl,
    q.join_eq, turn]
  cases hj : Greeted.join (based Y a) (groupOf a k) (greetedOf x) _ _ _ _ _ _ _ with
  | error c =>
    rw [hj] at e'
    obtain rfl := read_gone e'
    simp only [next, gone_read, Hall.Admits, not_true_eq_false, if_false, Notes.after]
    exact tail (.join j τ lives) (some (.error c), nothing) (quit ..) nofun
  | ok y =>
    rw [hj] at e'
    obtain ⟨y, r⟩ := y
    obtain ⟨z, rfl, rfl⟩ := read_joined e'
    simp only [next, joined_read]
    show Coupled _ _ _ (Common.fixed _ (if ¬ s.hall.Admits κ (.join j τ lives) (.joined (joinedOf z)) then _ else _))
      (served T a k (if ¬ L.Admits κ (.join j τ lives) (.joined (joinedOf z)) then _ else _) m)
    have same : L.Admits κ (.join j τ lives) (.joined (joinedOf z)) ↔ s.hall.Admits κ (.join j τ lives) (.joined (joinedOf z)) := by
      simp only [Hall.Admits, rel.names]
    by_cases ad : s.hall.Admits κ (.join j τ lives) (.joined (joinedOf z))
    swap
    · rw [if_pos ad, if_pos (mt same.1 ad), served_pure]; exact .pure (.inr ⟨rfl, rel⟩)
    rw [if_neg (not_not.2 ad), if_neg (not_not.2 (same.2 ad))]
    refine tail (.join j τ lives) (some (.ok r), nothing) ?_ fun w hw => ⟨quit .., hl, .inr fun pk t e => ?_⟩
    · rw [id0] at pl nt
      have facts : (joinedOf z).shape = shapeOf Y.sh ∧ (joinedOf z).me = l.val + 1 := by
        unfold Greeted.join at hj; dsimp only at hj; split_ifs at hj
        obtain ⟨_, -, hj⟩ := bind_ok hj
        have := Except.ok.inj hj
        exact ⟨(congrArg (·.1.shape) this).symm, (congrArg (·.1.me) this).symm.trans me⟩
      have r1 := rel.put hl old (.refl (F := frame Y (groupOf a k)) m) (bad' := bad) (fun _ _ _ => rfl) (q := .joined z)
        (y' := .joined (joinedOf z)) ⟨good', ⟨facts.1, facts.2, pl⟩, rfl, ⟨trivial, nt.echoed, nt.links, nt.asked, fun c => nomatch nt.signer c⟩⟩
        (apart_eks (rel.apart κ) (s.notes κ l).eks) (sec := []) (snd := True) (tr := s.tried) (List.Subset.refl _) fun _ => .inl
      have := fun e sec snd => r1.pool' (κ := κ) hl (P := s.hall.pool.set j (l, .gone)) (e := e) (sec := sec) (snd := snd) (tr := s.tried)
        (N := update s.hall.names κ (some (joinedOf z).sid)) fun z hz =>
        (List.mem_or_eq_of_mem_set hz).elim (rel.waiting z) fun e => e ▸ ⟨trivial, .inl rfl⟩
      simp only [Hall.leave, id, idle, ex, joined_read, id0, has, and_self, if_true, Notes.after, Hall.put, rel.names]
      simp only [List.map_set, ← rel.pool, gone_read, update_self, update_idem, Hall.put] at this
      exact this ..
    · obtain ⟨d, hd⟩ := join_sign plain_based hj
      cases hw
      exact (vouches _ (frame_ok h)).2.1 d pk t (hd.symm.trans e)

theorem sid_joined {g} {p : Proc} {z} (h : p.read = .joined z) : z.sid.length = 64 ∧ (ProcGood g p → True) := by
  obtain ⟨x, -, rfl⟩ := read_joined h; exact ⟨by simp [joinedOf], fun _ => trivial⟩
theorem sid_session {p : Proc} : (∀ z, p.read = .dealt z → z.session.sid.length = 64) ∧ ∀ z, p.read = .checked z → z.session.sid.length = 64 := by
  constructor <;> intro z h <;> cases p <;> cases h <;> simp [dealtOf, checkedOf, sessionOf]
theorem request_later (h : Ready T a k grp) (rel : Rel T a k s L m) (hl : l ∉ Y.C) {c : Ask} (h1 : c ≠ .hello)
    (h2 : ∀ j τ x, c ≠ .join j τ x) : Request T a k s L m κ l c R := by
  obtain ⟨bad, old⟩ := rel.honest
  obtain ⟨g0, pl, bl, nt⟩ := old κ l hl
  have hF := frame_ok h
  have en : ∀ {α : Type} (H : Hall Y α) rd i o, H.enter rd i o κ l c = H.proc κ l := fun H rd i o => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  have lv : ∀ {α : Type} (H : Hall Y α) rd o p, H.leave rd o κ l p c = H.put κ l p := fun H rd o p => by
    cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl (h2 _ _ _)
  have ad : ∀ {α : Type} (H : Hall Y α) y, H.Admits κ c y := fun H y => by
    cases c <;> first | trivial | exact absurd rfl (h2 _ _ _)
  unfold Request
  simp only [en, lv, ad, closes, not_true_eq_false, if_false]
  refine ⟨g0, fun p' e' good' => ?_⟩
  generalize hx : (s.hall.proc κ l).read = x at *
  set W : World (frame Y (groupOf a k)) := ⟨T, fun i => (k i).2, bad⟩
  set O := oraclesFor T a k s κ l R x c
  set y := step O (groupOf a k) x (c.call R l (k l).1) with hy
  rw [e']
  by_cases ok : Genuine O (groupOf a k) (s.notes κ) l x c ∧ Apart (update (s.notes κ) l ((s.notes κ l).after O (groupOf a k)
    (List.ofFn R.1) (bytes (Y.lasting l).val) (streamsOf T a κ l R) x c y.1 y.2))
  swap
  · refine tail_unsound _ _ ?_ ?_ _ <;> exact fun k => ok ⟨k.2.1, k.2.2.1⟩
  have p : Plain Y a O := plain_for s κ l R x c
  have noted : ∀ j ∉ Y.C, ∃ z, Noted W κ j m (s.notes κ j) z := fun j hj => ⟨_, (old κ j hj).2.2.2⟩
  by_cases dl : ∃ z req, x = .joined z ∧ c = .deal req
  · obtain ⟨z, req, rfl, rfl⟩ := dl
    obtain ⟨y', m', a1, a2, a3, a4, a5⟩ := deals_yields (s := s) (R := R) h (W := W) rfl hl (sid_joined (g := groupOf a k) hx).1 pl nt req
      (bytes (Y.lasting l).val)
    rw [show L.proc κ l = .joined z from bl, show serves _ κ l _ _ (.joined z) (.deal req) = deals _ κ l _ z (bytes req.val) from rfl,
      served_bind _ a1]
    dsimp only
    rw [show step (oraclesFor T a k s κ l R (.joined z) (.deal req)) (groupOf a k) (.joined z) (.deal _ _ _ _) = y from rfl]
    refine tail' _ ?_ ?_ fun w hw => ?_
    · refine congrArg _ (funext fun j => ?_)
      rcases y.2 with _ | _ | _ <;> rfl
    · exact rel.put hl old a2.1 (fun _ _ _ => rfl) ⟨good', by rw [e']; exact a3, by rw [e']; exact a4, by rw [e']; exact a5⟩ ok.2
        (vouched_sub ..) fun e he => .inl (a2.2 ▸ he)
    obtain ⟨_, -, hw⟩ := Option.mem_bind_iff.1 hw
    obtain ⟨_, -, hw⟩ := Option.mem_bind_iff.1 hw
    cases hw
  have nd : ∀ z r, x = .joined z → c ≠ .deal r := fun z r e e' => dl ⟨z, r, e, e'⟩
  have rd : Reads W κ O x.sid := reads_for h W rfl s κ l R x c
  have fair := fair_of (R := R) (pub := (k l).1) h (W := W) rfl hl (fun z e => (sid_joined (g := groupOf a k) (hx.trans e)).1)
    (fun z e => sid_session.1 z (hx.trans e)) pl noted nt.stored (rel.apart κ) ok.1 ok.2
  obtain ⟨m', mv, after, ⟨rq, kn⟩, told⟩ := follows hF hl pl rd fair
  obtain ⟨y', a1, a2⟩ := mirrors h.ok hF hl (c := c.call R l (k l).1) (fun z r _ _ _ e e' => by
      cases c <;> cases e'; exact nd z _ e rfl) pl bl p rd (fun i hi i1 i2 se n ⟨z, req, e1, e2⟩ => by
      subst e1
      cases c <;> cases e2
      have n := h.ok.size
      have ci : (⟨i - 1, by omega⟩ : Fin Y.n) ∈ Y.C := not_not.1 fun b => hi (by
        have := (honest_iff _).2 b; rwa [Nat.sub_add_cancel i1] at this)
      simp only [O, oraclesFor, Local.sid]
      rw [receiver_stream _ _ (sid_session.1 z hx) (by omega), dif_pos (by omega), (rel.corrupt κ _ ci).1]
      simp only [stream, vals, tabled, if_neg (show label "range-keys/stream" ≠ label "range-keys/draw" by decide)]; rfl)
    (fun z req e1 e2 len i hi hon e3 => by
      subst e1
      cases c <;> cases e2
      have rng := List.mem_range'_1.1 hi
      obtain ⟨j, rfl⟩ : ∃ j : Fin Y.n, i = j.val + 1 := ⟨⟨i - 1, by have : (groupOf a k).n = Y.n := rfl; omega⟩, by simp only; omega⟩
      rcases genuine_verdict h (sid_session.1 z hx) pl noted len ok.1 j ((honest_iff j).1 hon) with e | ⟨-, _, _, e⟩ <;>
        cases e.symm.trans e3) after mv.le kn told
  have nt' := noted_step (R := R) (pub := (k l).1) (seed := List.ofFn R.1) (lasting := bytes (Y.lasting l).val)
    (st := streamsOf T a κ l R) hF nd (fun z e => sid_session.2 z (hx.trans e)) nt pl p mv.le after rq
  have sv : serves (groupOf a k) κ l (turn T a κ l R) (k l).1 (L.proc κ l) c =
      (fun y => (y.1, y.2, nothing)) <$> acts (groupOf a k) κ l (L.proc κ l) (c.call R l (k l).1) := by
    rw [← call_turn (T := T) (a := a) (κ := κ)]
    unfold serves; split
    · rename_i z req e
      cases x <;> first | exact absurd rfl (nd _ _ rfl) | (obtain ⟨_, -, b⟩ := bl; cases b.symm.trans e) | cases (Eq.symm bl).trans e
    · rfl
  rw [sv, served_bind _ (a1.map _)]
  have hb : ∀ κ' l', ¬ (κ' = κ ∧ l' = l) → (W.after κ l x y.1).bad κ' l' = bad κ' l' := fun κ' l' n => by
    unfold World.after; split
    · by_cases b : κ' = κ
      · subst b; simp only [update_self]; exact update_of_ne (fun e => n ⟨rfl, e⟩) ..
      · exact congrFun (update_of_ne b ..) _
    · rfl
  have eW : W.after κ l x y.1 = ⟨T, fun i => (k i).2, (W.after κ l x y.1).bad⟩ := by unfold World.after; split <;> rfl
  have vouch : ∀ z req r, x = .opened z → c = .vouch req → y.2 = some (.ok r) →
      (∃ u, y.1 = .signer u) ∧ m'.1.vouched = (l, r) :: m.1.vouched := fun z req r e1 e2 hr => by
    subst e1 e2
    obtain ⟨u, hu⟩ : ∃ u, y.1 = .signer u := by
      revert hr; exact next_cases (P := fun y => y.2 = some (.ok r) → ∃ u, y.1 = .signer u) (fun _ => nofun) fun u _ _ _ => ⟨u, rfl⟩
    change match y.2 with | some (.ok reply) => Said W κ l m O m' reply _ _ y.1 | _ => _ at told
    rw [hr, hu] at told
    obtain ⟨-, key, -, a3, a4⟩ := told
    simp only [p.sign, based, List.length_ofFn, if_true] at a4
    split_ifs at a4
    cases a4; exact ⟨⟨u, hu⟩, a3⟩
  have vo : ∀ e ∈ m'.1.vouched, e ∈ m.1.vouched ∨ e.1 = l ∧ e.2 ∈ ((s.notes κ l).after O (groupOf a k) (List.ofFn R.1)
      (bytes (Y.lasting l).val) (streamsOf T a κ l R) x c y.1 y.2).vouched := fun e he => by
    change match y.2 with | some (.ok reply) => Said W κ l m O m' reply _ _ y.1 | _ => _ at told
    split at told
    · rename_i r hr
      by_cases b : ∃ z, x = .opened z
      · obtain ⟨z, rfl⟩ := b
        obtain ⟨req, rfl⟩ : ∃ req, c = .vouch req := by cases c <;> first | exact ⟨_, rfl⟩ | cases hr
        obtain ⟨⟨u, hu⟩, b⟩ := vouch z req r rfl rfl hr
        rw [b] at he
        exact (List.mem_cons.1 he).symm.imp id fun e' => by rw [e', hu, hr]; exact ⟨rfl, List.mem_cons_self ..⟩
      · exact .inl (said_vouched told (fun z e => b ⟨z, e⟩) ▸ he)
    · exact .inl (silent_vouched told ▸ he)
  dsimp only
  rw [eW] at after a2 nt'
  refine tail' _ ?_ ?_ fun w hw => ?_
  · refine congrArg _ (funext fun j => ?_)
    split
    · rename_i e; cases x <;> first | exact absurd rfl (nd _ _ rfl) | cases e
    · rfl
  · exact rel.put hl old mv hb ⟨good', by rw [e']; exact after, by rw [e']; exact a2, by rw [e']; exact nt'⟩ ok.2 (vouched_sub ..) vo
  obtain ⟨r, hr, hw⟩ := Option.mem_bind_iff.1 hw
  obtain ⟨r', hr', hw⟩ := Option.mem_bind_iff.1 hw
  obtain ⟨req, rfl⟩ : ∃ req, c = .vouch req := by
    cases c <;> first | exact ⟨_, rfl⟩ | exact absurd rfl (h2 _ _ _) | cases hw
  cases hw
  obtain rfl : r = .ok r' := by cases r <;> cases hr'; rfl
  have hr : y.2 = some (.ok r') := hr
  obtain ⟨z, rfl⟩ : ∃ z, x = .opened z := by cases x <;> first | exact ⟨_, rfl⟩ | cases hr
  obtain ⟨⟨u, hu⟩, b⟩ := vouch z req r' rfl rfl hr
  refine ⟨rel.put hl old mv hb ⟨trivial, trivial, rfl, trivial, nt'.echoed, nt'.links, nt'.asked, fun b => ?_⟩ ok.2 (vouched_sub ..) vo,
    hl, .inl (b ▸ List.mem_cons_self ..)⟩
  rw [hu, hr] at b; exact nomatch nt.signer b

end Refine.RangeKeys.Code
