import Steps.SideJoin
import Steps.OutJoin
import MoulinBinary.BatchCoordAll
/-! The proofs of MoulinBinary/BatchCoordStep, OutTable and BatchCoordAll, for calls that follow the relation. -/
namespace Threshold.Moulin.Out.Free
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On Moulin.Free
variable {ι ι' ε α : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {J : BatchCoord} {x : Runner} {w : World Store}
  {U : Callee ι Entry} {V : Callee ι' ε}
section
variable (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hU hB hT
theorem world_keeps (m : Machine XQ Store) (P : Proc Store) (k : Moulin.Call) (priv : Bytes) (put : Store → Bool → List (Proc Store)) {p : Prop}
    (h : p → (∃ y, m = roams code U y ∧ y.Ok B code) ∧ On.Short w ∧ k.e ≠ .make ∧ (Upto (2 ^ 31) P.store.1 ∧ Upto (2 ^ 31) P.store.2) ∧
      Upto (2 ^ 31) k.inp ∧ Upto (2 ^ 32) k.msg ∧ Upto (2 ^ 32) priv ∧ Upto (2 ^ 31) k.coins ∧
      ∀ (s : Store) a, Upto (2 ^ 31) s.1 ∧ Upto (2 ^ 31) s.2 → ∀ x ∈ put s a, Upto (2 ^ 31) x.store.1 ∧ Upto (2 ^ 31) x.store.2) :
    Keeps O w p (w.run m P k priv put) (w.run (prog code) P k priv put) := by
  have g : Gives O ((prog code).exec k.e P.store ⟨k.inp, k.msg, priv, k.coins⟩)
    (trace O (opened (code k.e)) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]) := events_gives ..
  refine ⟨_, _, g.map _, fun f => by simp only [f, Bool.true_or], fun z => ?_⟩
  obtain ⟨⟨y, rfl, hH⟩, hw, hm, s1, s3, s4, s5, s6, hp⟩ := h z
  obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := k.e) (by omega) s1.1 s1.2 s3 s4 s5 s6
  have hc := holds_by hU (hB _) (hH k.e [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]) O k.e
    (six_upto (Nat.le_refl _) ⟨s1.1.mono (by decide), s1.2.mono (by decide)⟩ (s3.mono (by decide)) s4 s5
    (s6.mono (by decide))) fun c => absurd c hm
  generalize trace O (opened (code k.e)) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins] = t at *
  refine ⟨⟨hw.ek, hw.secret, fun x hx => ?_, hp _ _ (kept_upto s1 m1)⟩, by rw [reply_see]; exact heard_upto fun o m => (m2 o m).1, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      have := m2 o (List.mem_filter.1 ho).1
      exact ⟨⟨List.length_take_le .., fun v hv => this.1.2 v (List.mem_of_mem_take hv)⟩, this.2⟩
    · exact hw.files x hx
  by_cases hn : Ev.fault ∈ t
  · exact .inl (by simp only [List.any_eq_true.2 ⟨_, hn, (rfl : (Ev.fault : Ev Store).isFault = true)⟩, Bool.or_true, Bool.true_or])
  obtain ⟨u, g1, -, e⟩ := hc hn
  obtain ⟨a, b, d, f⟩ := same_marks e hn
  have g3 : Gives O ((roams code U y).exec k.e P.store ⟨k.inp, k.msg, priv, k.coins⟩) (settle P.store u) := g1.map _
  refine .inr ⟨.seen ((settle P.store u).map (see (roams code U y))), ?_, by
    rw [show see (roams code U y) = see (prog code) from funext fun v => by cases v <;> rfl, reply_see, reply_see, (same_end e).1]⟩
  rw [← a, ← b, ← d, ← f]
  exact g3.map _
theorem step_keeps (hW : ∀ d, (W d).Fit) (m : Machine XQ Store) (hb : m.blank = (prog code).blank) {p : Prop}
    (hm : p → ∃ y, m = roams code U y ∧ y.Ok B code) {c : Cmd XQ} (hc : Plain p c) :
    Keeps O w (p ∧ On.Short w) (step m W w c) (step (prog code) W w c) := by
  have pass : Keeps O w (p ∧ On.Short w) (.ret (.seen [], w)) (.ret (.seen [], w)) := ⟨_, _, rfl, id, fun z => ⟨z.2, .nil, .inr ⟨_, rfl, rfl⟩⟩⟩
  cases c with
  | start q e other a b inp coins =>
    simp only [step, hb]
    split
    case h_2 => exact pass
    next ek y h1 h2 =>
    split
    case isFalse => exact pass
    next ho =>
    refine world_keeps hU hB hT _ _ _ _ _ fun ⟨z, hw⟩ => ?_
    obtain ⟨i1, i2, i3⟩ := hw.input hW ho h2
    obtain ⟨c1, c2, c3, c4⟩ := hc z
    exact ⟨hm z, hw, i1, ⟨.zeros (Nat.le_of_lt c1), .zeros (Nat.le_of_lt c2)⟩, .nat c3, ((hw.ek _ _ h1).append i2).mono (by decide),
      ((hw.secret q).append i3).mono (by decide), .nat c4, fun s _ u v k => (List.mem_append.1 k).elim (hw.procs v) fun k => List.mem_singleton.1 k ▸ u⟩
  | call n e inp msg =>
    simp only [step]
    split
    case h_2 => exact pass
    next P h1 =>
    split
    case isFalse => exact pass
    next he =>
    refine world_keeps hU hB hT _ _ _ _ _ fun ⟨z, hw⟩ => ⟨hm z, hw, fun c => by simp only at c; subst c; simp at he, hw.procs P (List.mem_of_getElem? h1),
      .nat (hc z).1, (Upto.nat (hc z).2).mono (by decide), .nil, .nil, fun s _ u v k => (List.mem_or_eq_of_mem_set k).elim (hw.procs v) fun k => ?_⟩
    rw [k]
    split <;> exact u
  | _ => exact hc.elim
theorem along_keeps (hW : ∀ d, (W d).Fit) (m : Machine XQ Store) (hb : m.blank = (prog code).blank) {p : Prop}
    (hm : p → ∃ y, m = roams code U y ∧ y.Ok B code) (w : World Store) {cs : List (Cmd XQ)} (hc : ∀ c ∈ cs, Plain p c) :
    ∃ as w', Gives O (along (fun e => opened (code e)) W w cs) (as, w') ∧ (w.flag = true → w'.flag = true) ∧ as.length = cs.length ∧
      (p → On.Short w → On.Short w' ∧ (∀ a ∈ as, Upto (2 ^ 32) a) ∧ (w'.flag = true ∨ Gives O (along code W w cs m) (as, w'))) := by
  have k : ∀ (cs : List (Cmd XQ)) (y : List Bytes × World Store), (∀ c ∈ cs, Plain p c) → ∃ v, Gives O (cs.foldlM (fun x c =>
      (step (prog code) W x.2 c).map fun r => (x.1 ++ [reply r.1], r.2)) y) v ∧ (y.2.flag = true → v.2.flag = true) ∧
      v.1.length = y.1.length + cs.length ∧ (p → On.Short y.2 → (∀ a ∈ y.1, Upto (2 ^ 32) a) → On.Short v.2 ∧ (∀ a ∈ v.1, Upto (2 ^ 32) a) ∧
        (v.2.flag = true ∨ Gives O (cs.foldlM (fun x c => (step m W x.2 c).map fun r => (x.1 ++ [reply r.1], r.2)) y) v)) := fun cs => by
    induction cs with
    | nil => exact fun y _ => ⟨y, rfl, id, rfl, fun _ a b => ⟨a, b, .inr rfl⟩⟩
    | cons c cs ih =>
      intro y hc
      obtain ⟨a, w', g, f, t⟩ := step_keeps (O := O) (w := y.2) hU hB hT hW m hb hm (hc c List.mem_cons_self)
      obtain ⟨v, g', f', n, t'⟩ := ih (y.1 ++ [reply a], w') fun c h => hc c (List.mem_cons_of_mem _ h)
      refine ⟨v, (g.map _).bind g', fun e => f' (f e), by rw [n, List.length_append, List.length_cons, List.length_cons, List.length_nil]; omega, fun z s u => ?_⟩
      obtain ⟨t1, t2, t3⟩ := t ⟨z, s⟩
      obtain ⟨u1, u2, u3⟩ := t' z t1 fun b h => (List.mem_append.1 h).elim (u b) fun h => List.mem_singleton.1 h ▸ t2
      exact ⟨u1, u2, t3.elim (fun e => .inl (f' e)) fun ⟨a', e1, e2⟩ => u3.imp_right fun e => (e1.map _).bind (e2 ▸ e)⟩
  obtain ⟨v, g, f, n, t⟩ := k cs ([], w) hc
  exact ⟨v.1, v.2, g, f, n.trans (Nat.zero_add _), fun z s => t z s nofun⟩
end
theorem echoes_of (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) {X : Nat → Picks ι Entry} (hX : ∀ j, (X j).Ok B code)
    (hw : On.Short w) : Echoes O W w (fun j => roams code U (X j)) fun _ => prog code := fun p a => by
  unfold answerOn
  cases e : w.input W p .batch 0 a with
  | none => exact ⟨_, rfl, fun _ => .inr rfl⟩
  | some x =>
    refine ⟨_, (events_gives O _ _).map _, fun u => ?_⟩
    refine (like_of (O := O) hU (hB _) (hX p.2 .hear [[], [], a, x.1, x.2, []]) (e := .hear) nofun ([], []) (a := a) (b := x.1) (c := x.2) (d := []) (by
      simp only [List.forall_mem_cons]
      exact ⟨.nil, .nil, u, (hw.file e).1.mono (by decide), (hw.file e).2.mono (by decide), .nil, nofun⟩)).imp decide_eq_true fun ⟨v, g, e1, _, e3⟩ => ?_
    have := g.map fun l => (heard l, (), decide (wrong l))
    rwa [e1, e3] at this
theorem again_apes (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (m : Nat → Machine XQ Store) (c : Roll) (k : Nat) :
    ∃ a, Gives O (c.again (fun e => opened (code e)) W w k) a ∧ ((∀ j, ∃ z, m j = roams code U z ∧ z.Ok B code) ∧ On.Short w ∧ Curt w →
      a.2 = true ∨ Gives O (c.again code W w k m) a ∧ ∀ y ∈ a.1, y < 256) := by
  unfold Roll.again
  split
  case h_2 => exact ⟨_, rfl, fun _ => .inr ⟨rfl, nofun⟩⟩
  next P Q h1 h2 =>
  split
  case isFalse => exact ⟨_, rfl, fun _ => .inr ⟨rfl, nofun⟩⟩
  generalize hi : (Q.calls.getLast?.map (·.inp)).getD [] = i
  refine ⟨_, (events_gives O _ _).map _, fun ⟨hm, s, u⟩ => ?_⟩
  obtain ⟨_, -, p⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 h2
  have b : Upto (2 ^ 31) i := by
    rw [← hi]
    cases e : Q.calls.getLast? with
    | none => exact .nil
    | some y => exact u Q (List.mem_of_getElem? q) y (List.mem_of_getLast? e)
  obtain ⟨z, e, ok⟩ := hm k
  rw [e]
  refine (exec_apes (O := O) hU hB hT ok (e := .step) nofun (s.procs P (List.mem_of_getElem? p)) b .nil .nil).imp decide_eq_true
    fun ⟨⟨v, g, e1, e2, e3⟩, u1, _⟩ => ⟨?_, ?_⟩
  · have := g.map fun l => (if stored l = some Q.store then heard l else [], decide (wrong l))
    rwa [e1, e2, e3] at this
  · dsimp only
    split
    · exact u1.2
    · nofun
section
attribute [local irreducible] answerOn Threshold.hash Copies.kept
theorem tables_on (hU : Plays B code U) (hV : Plays D phaseEntry V) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) {red} (g : Tables (fun e => opened (code e)) red) : Tabled B code D phaseEntry U V (reduceOn tr noCopies red) := by
  refine bounded_on hU hB hT hV hD hN _ g (fun O W c w X _ P _ hw hX _ hs _ => ?_) fun O W c w _ f => ?_
  · obtain ⟨b, u, -, v⟩ := misheld_apes (c := c) (echoes_of (O := O) (W := W) hU hB hX hw) P (halt P)
    rw [gives_under u]
    rcases v (hs _ List.mem_cons_self) fun k q => hs _ (List.mem_cons_of_mem _ (List.mem_map_of_mem q)) with e | e
    · rw [e, ind_true]; exact le_one _
    · exact le_of_eq' (gives_under e _)
  · obtain ⟨b, u, v, -⟩ := misheld_apes (c := c) (echoes_text (O := O) (W := W) (w := w) (code := code)) (.ret []) (.ret [])
    rw [gives_under u, v f, ind_true]
end
attribute [local irreducible] Record.ledger Stage.look Stage.run Roll.again along Line.same Line.opens Threshold.hash List.replicate
theorem list_covers (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (m : Nat → Machine XQ Store) (rd) (c : Roll) (y : List Nat) :
    Covers O w.flag (Runs O x J ∧ ((∀ j, ∃ z, m j = roams code U z ∧ z.Ok B code) ∧ On.Short w ∧ Curt w) ∧
    (∀ v ∈ c.raw.strings, Upto (2 ^ 31) v.nat) ∧ ∀ k, ((rd y).2 k).1.length ≤ 2 ^ 24)
    (misread code J rd W c w (.ret y) m x) (misread (fun e => opened (code e)) J rd W c w (.ret y)) := by
  generalize hH : (holders c.raw.1.nat).take 128 = H
  have lH : H.length ≤ 128 := hH ▸ List.length_take_le ..
  obtain ⟨us, m2, m3, m4⟩ := apes_mapM (O := O) (p := (∀ j, ∃ z, m j = roams code U z ∧ z.Ok B code) ∧ On.Short w ∧ Curt w) (q := fun a => ∀ y ∈ a, y < 256)
    (f := fun k => if Honest W (c.d, H.getD k 128) then c.again code W w k m else pure (((rd y).2 k).2.nat, false))
    (f' := fun k => if Honest W (c.d, H.getD k 128) then c.again (fun e => opened (code e)) W w k else pure (((rd y).2 k).2.nat, false)) (fun k => by
      split
      · exact again_apes hU hB hT m c k
      · exact ⟨_, rfl, fun _ => .inr ⟨rfl, st_isBytes_nat _⟩⟩) (List.range H.length)
  obtain ⟨s, g, -, t⟩ := raw_ledger O x J c.raw
  obtain ⟨v, g', f', t'⟩ := look_tracks O x s J.list (le 2 (rd y).1) ((List.range H.length).flatMap fun k => ((rd y).2 k).1.nat)
    ((us.map (·.1)).flatMap fun a => E2E.tab 64 fun t => a.getD (64 * (H.length - 1) + 0 + t) 0)
    ((us.map (·.1)).flatMap fun a => E2E.tab 9 fun t => a.getD (64 * (H.length - 1) + (64 + (9 * ((rd y).1 % 2 ^ 16) - 6 * (((rd y).1 % 2 ^ 16) / 23765))) + t) 0)
  subst hH
  refine ⟨_, m2.bind (g.bind (g'.bind rfl)), fun f => decide_eq_true (.inl (f ▸ List.mem_cons_self)), fun ⟨a, b, d, e⟩ => ?_⟩
  have k := t ⟨a, d⟩
  by_cases n : v.2 = true
  · exact .inl (decide_eq_true (.inr (.inl n)))
  refine (m4 b).imp (fun u => decide_eq_true (.inl (List.mem_cons_of_mem _ u))) fun ⟨m1, m5⟩ => ?_
  have l : (us.map (·.1)).length ≤ 128 := by rwa [List.length_map, m3, List.length_range]
  exact m1.bind ((k.2.resolve_left fun e => n (f' e)).bind (((t' (a _ (by simp)) k.1 ⟨by rw [length_le]; decide, le_lt _ _⟩
    (flat_upto (by rwa [List.length_range]) (Nat.le_refl _) fun j _ => .nat (e j))
    (flat_upto l (by decide) fun u m => tab_upto (Nat.le_refl 64) fun _ => getD_byte (m5 u m) _)
    (flat_upto l (by decide) fun u m => tab_upto (Nat.le_refl 9) fun _ => getD_byte (m5 u m) _)).resolve_left n).bind rfl))
theorem line_covers (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hW : ∀ d, (W d).Fit) (m : Machine XQ Store)
    (hb : m.blank = (prog code).blank) (rd) (c y : List Nat) : Covers O w.flag (((∃ z, m = roams code U z ∧ z.Ok B code) ∧ (rd y).Short) ∧
    Runs O x J ∧ On.Short w) (framed code J rd W c w (.ret y) m x) (framed (fun e => opened (code e)) J rd W c w (.ret y)) := by
  generalize hl : rd y = l
  have al := fun w cs => @along_keeps _ B code tr W O U hU hB hT hW m hb ((∃ z, m = roams code U z ∧ z.Ok B code) ∧ l.Short) (·.1) w cs
  obtain ⟨as, w', a1, a2, -, a3⟩ := al w (.start l.p .batch 0 l.a l.b l.task l.coins :: (l.ys.take 20).zipIdx.map fun y : Octets × Nat =>
      .call w.procs.length (if y.2 = 0 then .first else .step) y.1 []) fun q h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact fun z => ⟨z.2.1, z.2.2.1, z.2.2.2 _ (by simp), z.2.2.2 _ (by simp)⟩
    · obtain ⟨u, h', rfl⟩ := List.mem_map.1 h
      have := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx h')
      exact fun z => ⟨z.2.2.2 _ (by simp [this]), Nat.zero_le _⟩
  obtain ⟨hand, w₁, b1, b2, b0, b3⟩ := al w' [.call w.procs.length .handed l.hand []] fun q h =>
    List.mem_singleton.1 h ▸ fun z => ⟨z.2.2.2 _ (by simp), Nat.zero_le _⟩
  obtain ⟨told, w₂, c1, -, c0, c3⟩ := al w' [.call w.procs.length .close [] []] fun q h => List.mem_singleton.1 h ▸ fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨s, d1, -, d3⟩ := ledger_tracks O x J
    ⟨l.task.nat, ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1.take 8812 ++ [(l.junk (2 ^ 25)).val], l.xs.map (·.nat), l.junk⟩
  generalize hn : (l.ys.take 20).length = n
  generalize hi : (as.getD 1 []).drop ((as.getD 1 []).length - l.bound W) = binds
  obtain ⟨v₀, e1, e2, e3⟩ := look_tracks O x s J.form (as.getD n []) [l.k % 256, 0] l.tags.nat (if l.kept then binds else [])
  obtain ⟨v₁, f1, -, f3⟩ := look_tracks O x s J.form hand.flatten [l.k % 256, 1] [] []
  obtain ⟨v₂, g1, -, g3⟩ := look_tracks O x s J.load (l.zs.getD 18 []).nat (l.k % 256 :: (l.sums.getD 20 []).nat) (as.getD n []) l.sym.nat
  obtain ⟨v₃, h1, -, h3⟩ := run_tracks O x (blank l.a (.replicate l.b 0)) J.tell told.flatten (l.k % 256 :: l.shut.nat) s.phaseCoord.1 binds
  let F := fun (e : Runner) (z : (Bytes × Stage Unit) × Stage Unit) u =>
    let K := fun t : Bytes × Stage Unit => (l.same J W t.2 (u + 2) (as.getD (u + 1) []) e).bind fun y => Prog.ret ((z.1.1 ++ y.1, y.2), t.2)
    if u = 0 then (Prog.ret z.1).bind K else (z.1.2.run J.step (l.zs.getD u []).nat [] [] [] e).bind K
  obtain ⟨v₄, i1, i2, i3⟩ := fold_tracks (O := O) (F := F x) (F' := F Lang.Proc.events) (π := (·.1.2)) (q := fun z => Roomy z.1.2 ∧ Roomy z.2)
    (p := fun _ => Runs O x J ∧ l.Short ∧ ∀ a ∈ as, Upto (2 ^ 32) a) (fun z u => by
      have sm : l.Short → ∀ y ∈ l.sums, y.length ≤ 2 ^ 31 := fun a y h => a.2.2 y (by simp [h])
      simp only [F]
      split
      · obtain ⟨r, p1, p2, p3⟩ := same_tracks O x J W l z.1.2 (u + 2) (as.getD (u + 1) [])
        exact ⟨_, p1.bind rfl, p2, fun a b => have k := p3 ⟨b.1 _ (by simp), a.1, sm b.2.1, getD_upto b.2.2⟩
          ⟨⟨k.1, a.1⟩, k.2.imp_right (·.bind rfl)⟩⟩
      · obtain ⟨t, q1, q2, q3⟩ := run_tracks O x z.1.2 J.step (l.zs.getD u []).nat [] [] []
        obtain ⟨r, p1, p2, p3⟩ := same_tracks O x J W l t.2 (u + 2) (as.getD (u + 1) [])
        exact ⟨_, q1.bind (p1.bind rfl), fun f => p2 (q2 f), fun a b =>
          have j := q3 ⟨b.1 _ (by simp), a.1, (nat_upto fun y h => b.2.1.2.2 y (by simp [h])).mono (by decide), .nil, .nil, .nil⟩
          have k := p3 ⟨b.1 _ (by simp), j.1, sm b.2.1, getD_upto b.2.2⟩
          ⟨⟨k.1, j.1⟩, j.2.elim (fun f => .inl (p2 f)) fun f => k.2.imp_right fun e => f.bind (e.bind rfl)⟩⟩) (List.range (min n 16)) (v₃, v₃.2)
  obtain ⟨u₀, j1, -, j3⟩ := look_tracks O x s J.form l.fake.nat [l.k % 256, 0] l.tags.nat (if l.kept then binds else [])
  obtain ⟨u₁, k1, -, k3⟩ := same_tracks O x J W l v₄.2 (n + 1) l.fake.nat
  obtain ⟨o₀, l0⟩ := opens_gives (O := O) l (E2E.RO.sumOf (E2E.tab l.g fun u => Terms.cut l.shut.nat (64 * u) 64))
    (Terms.cut ((w'.procs[w.procs.length]?.map (·.store.1)).getD []) 9216 64) (told.flatten.drop (128 * l.g)) 1
  obtain ⟨o₁, l1⟩ := opens_gives (O := O) l (l.sums.getD (n + 1) []).nat (Terms.cut ((w'.procs[w.procs.length]?.map (·.store.1)).getD []) 9280 64)
    (l.core W (n + 1) (as.getD n [])) 0
  subst hl hn hi
  refine ⟨_, a1.bind (b1.bind (c1.bind (d1.bind (e1.bind (f1.bind (g1.bind (h1.bind (i1.bind (j1.bind (k1.bind (l0.bind (l1.bind
    ((Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind rfl)))))))))))))), fun f => decide_eq_true (.inl ⟨_, .head _, b2 (a2 f)⟩), fun ⟨z, r, hw⟩ => ?_⟩
  by_cases n : ∃ t ∈ [w₁.flag, w₂.flag, v₀.2, v₁.2, v₂.2, u₀.2, v₄.1.2.flag, u₁.2.flag], t = true
  · exact .inl (decide_eq_true (.inl n))
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or] at n
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := n
  have oc : ∀ v ∈ [(rd y).task, (rd y).coins, (rd y).hand, (rd y).tags, (rd y).shut, (rd y).sym, (rd y).fake], Upto (2 ^ 31) v.nat := fun v h =>
    .nat (z.2.2.2 v (by simp only [List.mem_append, h, true_or]))
  have ow := fun v h => (oc v h).mono (show 2 ^ 31 ≤ 2 ^ 32 by decide)
  have kb : (rd y).k % 256 < 256 := Nat.mod_lt _ (by decide)
  have two : ∀ t, t < 256 → Upto (2 ^ 32) [(rd y).k % 256, t] := fun t h => (Upto.cons kb (one_upto h)).mono (by decide)
  have sm : ∀ v ∈ (rd y).sums, v.length ≤ 2 ^ 31 := fun v h => z.2.2.2 v (by simp [h])
  obtain ⟨a4, a5, a6⟩ := a3 z hw
  obtain ⟨-, b5, b6⟩ := b3 z a4
  obtain ⟨-, c5, c6⟩ := c3 z a4
  have bi := sub_upto (getD_upto (n := 1) a5) (List.drop_sublist ((as.getD 1 []).length - (rd y).bound W) _)
  obtain ⟨d4, d5⟩ := d3 ⟨r _ (by simp), r _ (by simp), ow _ (by simp), (Upto.append (n := 8813) (sub_upto (by
      cases e : w.input W (rd y).p .batch 0 (rd y).task.nat with
      | none => exact .nil
      | some v => exact (hw.file e).1) (List.take_sublist ..)) (one_upto (Fin.isLt _))).mono (by decide), fun v h =>
    let ⟨u, p, e⟩ := List.mem_map.1 (List.mem_of_mem_take h); e ▸ (Upto.nat (z.2.2.2 u (by simp [p]))).mono (by decide)⟩
  obtain ⟨h4, h5⟩ := h3 ⟨r _ (by simp), blank_roomy (by have := z.2.1; omega) (.zeros (by have := z.2.2.1; omega)),
    (Upto.flatten c5).mono (by rw [c0]; simp), (Upto.cons kb (oc _ (by simp))).mono (by decide), d4.1, bi⟩
  obtain ⟨i4, i5⟩ := i3 ⟨h4, h4⟩ fun _ _ => ⟨r, z.2, a5⟩
  exact .inr ((a6.resolve_left fun e => n1 (b2 e)).bind ((b6.resolve_left n1).bind ((c6.resolve_left n2).bind ((d5.resolve_left fun e => n3 (e2 e)).bind
    (((e3 (r _ (by simp)) d4 (getD_upto a5) (two 0 (by decide)) (ow _ (by simp)) (by split; exact bi; exact .nil)).resolve_left n3).bind
    (((f3 (r _ (by simp)) d4 ((Upto.flatten b5).mono (by rw [b0]; simp)) (two 1 (by decide)) .nil .nil).resolve_left n4).bind
    (((g3 (r _ (by simp)) d4 ((nat_upto fun v h => z.2.2.2 v (by simp [h])).mono (by decide)) ((Upto.cons kb (nat_upto sm)).mono (by decide))
      (getD_upto a5) (ow _ (by simp))).resolve_left n5).bind ((h5.resolve_left fun e => n7 (i2 e)).bind ((i5.resolve_left n7).bind
    (((j3 (r _ (by simp)) d4 (ow _ (by simp)) (two 0 (by decide)) (ow _ (by simp)) (by split; exact bi; exact .nil)).resolve_left n6).bind
    (((k3 ⟨r _ (by simp), i4.2, sm, ow _ (by simp)⟩).2.resolve_left n8).bind (l0.bind (l1.bind
    ((Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind rfl)))))))))))))))
attribute [local irreducible] framed misread unsheeted in
theorem batchCoord_on (hU : Plays B code U) (hV : Plays D phaseEntry V) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [J.open, J.note, J.sheet, J.form, J.load, J.list, J.tell, J.step, J.same], ∃ e, phaseEntry e = p)
    (a : Docket) {r₁ r₂ r₃ r₄} (g1 : Tables (fun e => opened (code e)) r₁) (g2 : Agrees (fun e => opened (code e)) J r₂)
    (g3 : Lines (fun e => opened (code e)) J r₃) (g4 : Lists (fun e => opened (code e)) J r₄) :
    ViaBatchCoord B code D phaseEntry U V J (reduceOn tr noCopies r₁) (reduceOn tr (noRaw, a) r₂) (reduceOn tr [] r₃) (reduceOn tr ⟨0, noRaw, []⟩ r₄) := by
  have rs : ∀ {O x}, (∀ e, Mimic O x (phaseEntry e)) → Runs O x J := fun h p m => (hE p m).elim fun e q => q ▸ h e
  refine ⟨tables_on hU hV hB hT hD hN g1,
    bounded_on hU hB hT hV hD hN _ g2 (fun O W c w X x P _ _ _ hx hs _ => (sheet_covers c P _).le ⟨rs hx, hs⟩)
      fun O W c w _ f => (sheet_covers (x := Lang.Proc.events) c (.ret []) _).one f,
    fun rd hr => bounded_on hU hB hT hV hD hN _ (g3 rd) (fun O W c w X x P hW hw hX hx _ _ => ?_)
      fun O W c w hW f => (line_covers (x := Lang.Proc.events) hU hB hT hW (prog code) rfl rd c []).one f,
    fun rd hr => bounded_asked hU hB hT hV hD hN _ (g4 rd) (fun O W c w X x P _ hw hX hx hs _ => ?_)
      fun O W c w _ f => (list_covers (x := Lang.Proc.events) hU hB hT (fun _ => prog code) rd c []).one f⟩
  · rw [framed_ask, framed_ask (P := halt P)]
    exact ask_le (fun y => (line_covers hU hB hT hW (roams code U (X 0)) rfl rd c y).le ⟨⟨⟨_, rfl, hX 0⟩, hr y⟩, rs hx, hw⟩) P
  · rw [misread_ask, misread_ask (P := halt P)]
    exact ask_le (fun y => (list_covers hU hB hT _ rd c y).le ⟨rs hx, ⟨fun j => ⟨_, rfl, hX j⟩, hw⟩, hs, hr y⟩) P
end Threshold.Moulin.Out.Free
