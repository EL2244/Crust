import Coordinator.CJudge
import Coordinator.CWalk
import Coordinator.CRest
/-! From the programs to the statement on disputes. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Fields Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {R : Option SP → Lang.Store → Prop} {p : Plaint} {c : Case} {J : Coordinator} {RepJ : Option (Case × DisputeCoord) → Lang.Store → Prop} {z : Stage Unit} {y : Hall}

/-- What holds at the end of the play with a case. -/
structure Ended (o : Ops) (W : Num → Com) (fs : List (Id × File)) (p : Plaint) (c : Case) (y : Hall) : Prop where
  told : Told o c ((List.range (W p.d).N).filter fun k => Honest W (p.d, k)) y
  held : ∀ F, Bar o c (fun k => ansAt o W fs (p.d, k)) (W p.d) p.d F → Held o c (fun k => ansAt o W fs (p.d, k)) (W p.d) p.d F y
  made : ∀ b dg, Made o c p.ans.nat b dg → p.ans.nat ≠ [] → c.i < (W p.d).N ∧ ¬ Honest W (p.d, c.i) → y.D.notes = some b ∧ y.D.dg = dg
theorem play_ends (hR : Refines code room Rep) (hS : Sits J RepJ) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (B : Player Unit) : Always (oracleOf Ω E pad) (fun z =>
      (∃ c y, c.Reads p.inp.nat p.file.nat ∧ CTie RepJ c z y ∧ Ended (opsOf Ω E) W fs p c y) ∨
        (¬ ∃ c : Case, c.Reads p.inp.nat p.file.nat) ∧ CDead RepJ z ∧ ∀ l ∈ z.good, Honest W (p.d, l)) (playJ code J W p w B) := by
  have T := tied Ω hE hp
  have N : (W p.d).N ≤ 128 := (hW _).2.2.2.1
  obtain ⟨o1, o2⟩ := hS.open (oracleOf Ω E pad) _ _ (st_isBytes_nat p.inp) (st_isBytes_nat p.file)
  by_cases ex : ∃ c : Case, c.Reads p.inp.nat p.file.nat
  case neg =>
    obtain ⟨x, r, g⟩ := run_gives (s := startJ W p w) (o2 ex)
    refine .bind (.of_gives g (.map ((Always.via (I := fun z => CDead RepJ z ∧ ∀ l ∈ z.good, Honest W (p.d, l)) (fun z v k =>
      sit_of (p := fun z => CDead RepJ z ∧ ∀ l ∈ z.good, Honest W (p.d, l)) ((cdead_move hS T N k.1 v).mono fun _ e =>
        ⟨⟨e.1, fun l a => k.2 l (e.2 a)⟩, fun q => absurd (by rcases k.1.eqs.2.2 with u | u <;> simp [u]) q⟩)) _ _ ?_).mono fun _ k => .inr ⟨ex, k⟩)))
    exact ⟨⟨r, fun _ => rfl, h.flag, .inl ⟨rfl, rfl⟩⟩, fun l a => of_dec (List.mem_filter.1 a).2⟩
  obtain ⟨c, rd⟩ := ex
  obtain ⟨x, r, g⟩ := run_gives (s := startJ W p w) (o1 c rd)
  have mv := fun {z y} => ctie_move (c := c) (s := z) (t := y) (hon := fun k => Honest W (p.d, k)) (serve := serveJ code W p w)
    (ans := fun k => ansAt (opsOf Ω E) W fs (p.d, k)) hS T N fun k a ba e => by
      obtain ⟨g1, g2⟩ := hearAt_gives hR hE hp h (p.d, k) (a := a.tail) fun v m => ba v (List.mem_of_mem_tail m)
      have g3 := g1.map fun x => (x.1, (), x.2.2 || decide (a.head? ≠ some 13))
      rw [decide_eq_false (not_not_intro e)] at g3
      unfold serveJ
      rw [decide_eq_false (not_not_intro e)]
      exact ⟨g3, g2⟩
  replace mv := fun {z y G} (k : CTie RepJ c z y) (a : Told (opsOf Ω E) c G y) v => sit_of (p := fun u => CTie RepJ c u _)
    ((mv k v).mono fun _ k' => ⟨k', fun q => k'.eqs.2.2.1 ▸ a.stays (k.eqs.2.2.1 ▸ q) v⟩)
  have all := Always.via (I := fun z => ∃ y, CTie RepJ c z y ∧ Ended (opsOf Ω E) W fs p c y) (fun z v ⟨y, k, e⟩ => (mv k e.told v).mono fun _ k' =>
    ⟨_, k', (e.told.move v).1, fun F B => (e.held F B).move B e.told.form v, fun b dg a1 a2 a3 =>
      have q := e.made b dg a1 a2 a3
      have q' := (e.told.move v).2 (q.1 ▸ nofun)
      ⟨q'.1.trans q.1, q'.2.trans q.2⟩⟩) B
  have k0 : CTie RepJ c { startJ W p w with phaseCoord := x } { good := _ } := ⟨r, ⟨rfl, rfl, rfl, rfl, h.flag⟩, nofun⟩
  refine .bind (.of_gives g (.map (Always.mono (p := fun r => ∃ y, CTie RepJ c r.2 y ∧ Ended (opsOf Ω E) W fs p c y) ?_
    fun _ ⟨y, k⟩ => .inl ⟨c, y, rd, k⟩)))
  have go : ∀ (l : List Move) z y, CTie RepJ c z y → Told (opsOf Ω E) c (startJ W p w).good y → (∀ F, Bar (opsOf Ω E) c (fun k => ansAt (opsOf Ω E) W fs (p.d, k))
      (W p.d) p.d F → Held (opsOf Ω E) c (fun k => ansAt (opsOf Ω E) W fs (p.d, k)) (W p.d) p.d F y) →
      (∀ b dg, Made (opsOf Ω E) c p.ans.nat b dg → p.ans.nat ≠ [] → c.i < (W p.d).N ∧ ¬ Honest W (p.d, c.i) →
        let u := l.foldl (Hall.move (opsOf Ω E) c (fun k => ansAt (opsOf Ω E) W fs (p.d, k)) (W p.d).N fun k => Honest W (p.d, k)) y
        u.D.notes = some b ∧ u.D.dg = dg) →
      Always (oracleOf Ω E pad) (fun r => ∃ y, CTie RepJ c r.2 y ∧ Ended (opsOf Ω E) W fs p c y) ((l.foldr (fun x k => .ask x fun _ => k) B : Player Unit).via
        (sit (fun _ => codeMachine code) J W w p.d Lang.Proc.events) z) := fun l => by
    induction l with
    | nil => exact fun z y k a b d => all z ⟨y, k, a, b, d⟩
    | cons v l ih => exact fun z y k a b d => .bind ((mv k a v).mono fun _ k' => ih _ _ k' (a.move v).1 (fun F B => (b F B).move B a.form v) d)
  refine go _ _ _ k0 .init (fun _ _ => .init) fun b dg a1 a2 a3 => ?_
  rw [Plaint.lead, if_neg fun e => a2 (by rw [e]; rfl), (reads_facts (W := W) rd).2.2.1]
  exact lead_made (hon := fun k => Honest W (p.d, k)) rd.2.2.2.2.2.1 a1 a2 a3
theorem dead_wins (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (ex : ¬ ∃ c : Case, c.Reads p.inp.nat p.file.nat) (k : CDead RepJ z) {o v dg}
    (hv : v = true → Shown o W fs p.d p.st) :
    ¬ LostJ W p w z v (ansAt o W fs (p.d, p.i) p.first) (z.good.countP fun l => ansAt o W fs (p.d, l) (p.ask W dg l) = [0]) := by
  have far : ∀ n, z.told.getD (4 + n) 0 = 0 := fun n => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rcases k.eqs.2.2 with e | e <;> simp [e] <;> omega)]; rfl
  rintro (a | ⟨a, a'⟩ | ⟨-, g1, g2, ⟨n, -, a⟩ | ⟨-, ⟨n, -, a, -⟩ | ⟨-, a | a | ⟨-, -, a⟩⟩⟩⟩)
  · rw [k.eqs.2.1] at a; cases a
  · exact k.eqs.2.2.elim (fun e => by rw [e.1, e.2, if_pos (· rfl)] at a; cases a) fun e => a' (by rw [e]; decide)
  · exact a (far n)
  · exact a ((congrArg (z.told.getD · 0) (by omega)).trans (far (128 + n)))
  · exact ex (case_of h ⟨g1, g2⟩ (.inl a.2.1))
  · exact a.1 (by rcases k.eqs.2.2 with e | e <;> simp [e])
  · split at a
    · next r =>
      obtain ⟨l, -, e⟩ := List.countP_pos_iff.1 (Nat.zero_lt_of_lt a.2)
      exact ex (case_of h ⟨g1, g2⟩ (.inr (.inr ⟨r, l, dg, of_dec e⟩)))
    · exact ex (case_of h ⟨g1, g2⟩ (.inr (.inl ⟨hv a.2.2.1, a.2.2.2⟩)))
theorem case_wins (h : Rel (setup W hW) E W Ω R w s t b gs fs u) {O o} (T : Tied O o) (rd : c.Reads p.inp.nat p.file.nat) (k : CTie RepJ c z y)
    (e : Ended o W fs p c y) {v} (hv : v = true → Shown o W fs p.d p.st) (lost : LostJ W p w z v (ansAt o W fs (p.d, p.i) p.first)
      (z.good.countP fun l => ansAt o W fs (p.d, l) (p.ask W (Lang.stream O .cshake (p.rowd W) 64) l) = [0])) : ¬ w.NoGood W ∧ Headed W p ∧
      (Filed o (fun k => ansAt o W fs (p.d, k)) (W p.d) p.d c.name (fun k => fileAt fs (p.d, k) (bytesOf c.name)) →
        Slip o c (fun k => fileAt fs (p.d, k) (bytesOf c.name)) y.D) := by
  obtain ⟨-, k2, k3, k4, k5⟩ := k.eqs
  obtain ⟨t1, t2, t3⟩ := e.told.facts
  obtain ⟨r1, -, r3, r4, -, r6, r7, r8⟩ := reads_facts (W := W) rd
  have N : (W p.d).N ≤ 128 := (hW _).2.2.2.1
  unfold LostJ Stage.Names Stage.Late at lost
  rw [k2, k3, k4, k5, r3] at lost
  obtain ⟨nb, g1, g2, a⟩ := (lost.resolve_left nofun).resolve_left fun a => a.2 (t2 (by simpa only [r4] using a.1))
  refine ⟨nb, ⟨g1, g2⟩, fun F => Classical.byContradiction fun no => ?_⟩
  have B : Bar o c _ _ _ _ := ⟨F, ⟨_, _, rd⟩, r8 ⟨g1, g2⟩⟩
  have H := e.held _ B
  have hi := B.facts.2.1
  rcases a with ⟨n, a1, a2⟩ | ⟨a0, a⟩
  · exact no (H.safe.named n a1.1 a1.2 ((t1 n (Nat.lt_of_lt_of_le a1.1 N)).1 a2))
  have M : Many (W p.d) (fun k => fileAt fs (p.d, k) (bytesOf c.name)) y.good :=
    ⟨(List.nodup_range.sublist List.filter_sublist).sublist e.told.good, a0.1, fun l m => by have := a0.2 l m; rwa [input_eq h, r1, Option.isSome_map] at this⟩
  have G := H.fair _ M fun _ => id
  have tr : ∀ st x, c.st = some st → v = true → fileAt fs (p.d, st.j.val) (bytesOf c.name) = some x → Fits o (x.pk st.i) st := fun st x es ev f => by
    obtain ⟨-, b1, b2, -, b4, -⟩ := B.facts.2.2.2 st es
    obtain ⟨x', f', g⟩ := ((r6 st es).2.1 ▸ hv ev).at b1 b2
    cases (b4 ▸ f').symm.trans f; exact g
  rcases a with ⟨n, a1, a2, a3⟩ | ⟨ov, a⟩
  · obtain ⟨st, x, es, rfl, f, g⟩ := G.late n a1 ((t1 n (Nat.lt_of_lt_of_le (M.hon B a1).choose_spec.2.1 N)).2 a2)
    exact g (tr st x es (a3 (r6 st es).1.symm) f)
  obtain ⟨s4, md, t4⟩ := t3 ov
  have i8 := t4 c.i (by omega)
  rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · rw [(List.cons.inj (r7.trans (dial_text rfl))).2] at a2
    exact a3 (md.2 ((G.made a1 a2 (by omega)).resolve_right (by omega)))
  · obtain ⟨st, es⟩ := Option.ne_none_iff_exists'.1 fun n => a2 (r4.2 n)
    obtain ⟨b0, -, -, -, -, -, b6, -⟩ := B.facts.2.2.2 st es
    have j8 := t4 st.j.val (by omega)
    rw [(r6 st es).1] at a3
    exact a3 ((e.told.form.fin s4 (md.1 a1)).imp i8.1 fun q => (b0 _ ▸ q.2 (by rw [es]; nofun)).imp j8.1 j8.2)
  have big : 3 ≤ (W p.d).N := by have := hW p.d; unfold Com.Fit Com.least at this; omega
  have ne : ∀ n, p.ans.length = (n + 1) * ((W p.d).N - 1) → p.ans.nat ≠ [] := fun n q w => by
    have := congrArg List.length w; rw [rd_len, q, Nat.succ_mul] at this; simp only [List.length_nil] at this; omega
  split at a3
  · next r =>
    have ln : p.ans.length = 96 * (c.N - 1) := B.par.2 ▸ a3.1
    obtain ⟨n1, n2⟩ := e.made _ _ (.inr ⟨r4.1 r, (rd_len _).trans ln, rfl, rfl⟩) (ne 95 a3.1) ⟨hi, a1⟩
    refine Nat.not_le.2 a3.2 (Nat.le_trans (Nat.le_of_eq (congrArg (List.countP · _) (funext fun l => ?_)))
      (few_deny B e.told H M s4 (n1 ▸ nofun) (a2 ∘ i8.1) (r4.1 r) fun q => a1 (M.hon B q).choose_spec.2))
    rw [rowd_eq T rd B.par.2 ln, Plaint.ask, r1, r3, DisputeCoord.note, n1, n2, Option.getD_some, cut, cut, List.drop_drop, B.par.2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · next r =>
    obtain ⟨st, es⟩ := Option.ne_none_iff_exists'.1 fun n => r (r4.2 n)
    obtain ⟨n1, -⟩ := e.made _ _ (.inl ⟨st, es, (rd_len _).trans (B.par.2 ▸ a3.1), rfl, rfl⟩) (ne 31 a3.1) ⟨hi, a1⟩
    rw [(r6 st es).1] at a3
    obtain ⟨x, f, -⟩ := M.hon B a3.2.1
    exact not_true B e.told H M s4 (n1 ▸ nofun) (a2 ∘ i8.1) no es a3.2.1 f (tr st x es a3.2.2.1 f)
theorem judges_of (hR : Refines code room Rep) (hS : Sits J RepJ) : Judges code J (reduceT tailJ evJ code room) := by
  refine bounded_of hR (core := coreJ code J) (bad := fun _ _ _ x => x.1) (ghost := ghostJ) ⟨coreJ_eq, coreJ_cost hR.cost_le hS.cost,
    fun W c w x _ => ghostJ_few W c w x, tailJ_short, tailJ_rare, fun W hW E pad Ω L hE hp p w s t b gs fs u h => ?_⟩
  obtain ⟨v0, b', g, ext, k⟩ := rows_gives (L := L) h p.d (yAt p.file.nat 0)
  refine ⟨v0, t, b', g, ext, id, fun B => .bind ((play_ends hR hS hE hp h B).mono fun z e => ?_)⟩
  have N : (W p.d).N ≤ 128 := (hW _).2.2.2.1
  obtain ⟨v, hv, gv⟩ := rest_gives (p := p) hR hE hp h z fun l m => Nat.lt_of_lt_of_le (m := (W p.d).N) (e.elim
    (fun ⟨_, _, _, a, c⟩ => List.mem_range.1 (List.mem_filter.1 (c.told.good.subset (a.eqs.2.1 ▸ m))).1) fun a => (a.2.2 l m).1) (by omega)
  refine .of_gives gv fun lost => ?_
  rcases e with ⟨c, y, rd, a, e⟩ | ⟨ex, a, -⟩
  case inr => exact absurd (of_dec lost) (dead_wins h ex a hv)
  obtain ⟨nb, hd, sl⟩ := case_wins h (tied Ω hE hp) rd a e hv (of_dec lost)
  rcases k with k | k | k
  · exact .inr (.inr ⟨nb, k⟩)
  · exact .inr (.inl k)
  rw [(reads_facts (W := W) rd).2.1] at k
  obtain ⟨x, st, f, es, ft, pr, na⟩ := sl k
  rw [show y.D.key = _ from hS.key _ _ a.phaseCoord] at ft
  exact .inl (ghostJ_clash h rd hd es f ft.1 pr fun q => na (q ▸ ft.2))
end Threshold.Moulin.Out.C
