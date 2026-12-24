import MoulinBinary.BatchCoordStep
import MoulinBinary.OutTable
/-! The tests in a batch on machine code. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
variable {ι ι' ε α : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {J : BatchCoord} {x : Runner} {w : World Store}

/-- T' gives a result that is true if f is; under p, T gives it too, or it is true. -/
def Covers (O : Oracle) (f : Bool) (p : Prop) (T T' : Orc Bool) : Prop := ∃ b, Gives O T' b ∧ (f = true → b = true) ∧ (p → b = true ∨ Gives O T b)
theorem Covers.le {f p T T'} (h : Covers O f p T T') (z : p) : (Orc.under O T).E ind ≤ (Orc.under O T').E ind := by
  obtain ⟨b, g, -, t⟩ := h
  rw [gives_under g]
  rcases t z with e | e
  · rw [e, ind_true]; exact le_one _
  · rw [gives_under e]
theorem Covers.one {f p T T'} (h : Covers O f p T T') (z : f = true) : 1 ≤ (Orc.under O T').E ind :=
  let ⟨_, g, t, _⟩ := h; by rw [gives_under g, t z, ind_true]
theorem ask_halt (P : Player Unit) : (halt P).ask = P.ask := by
  unfold Player.ask
  refine congrArg (Prog.map _) ?_
  induction P with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask m k ih => cases m <;> first | exact congrArg (Prog.ask _) (funext fun _ => ih _) | exact ih _
theorem ask_le {K K' : List Nat → Orc Bool} (h : ∀ y, (Orc.under O (K y)).E ind ≤ (Orc.under O (K' y)).E ind) (P : Player Unit) :
    (Orc.under O (P.ask.bind K)).E ind ≤ (Orc.under O ((halt P).ask.bind K')).E ind := by
  rw [ask_halt, under_bind, under_bind]
  exact E_mono _ h
def Runs (O : Oracle) (x : Runner) (J : BatchCoord) : Prop := ∀ p ∈ [J.open, J.note, J.sheet, J.form, J.load, J.list, J.tell, J.step, J.same], Mimic O x p
theorem raw_ledger (O : Oracle) (x : Runner) (J : BatchCoord) (c : Raw) :
    Tracks O false (Runs O x J ∧ ∀ v ∈ c.strings, Upto (2 ^ 31) v.nat) (c.record.ledger J x) (c.record.ledger J) id :=
  let ⟨s, g, f, t⟩ := ledger_tracks O x J c.record
  ⟨s, g, f, fun ⟨a, b⟩ => t ⟨a _ (by simp), a _ (by simp), (b _ (.head _)).mono (by decide), (b _ (.tail _ (.head _))).mono (by decide), fun _ m =>
    let ⟨v, u, e⟩ := List.mem_map.1 (List.mem_of_mem_take m); e ▸ (b v (.tail _ (.tail _ u))).mono (by decide)⟩⟩
theorem flat_upto {β : Type} {l : List β} {f : β → Bytes} {n : Nat} (hl : l.length ≤ 128) (hn : n ≤ 2 ^ 24) (h : ∀ b ∈ l, Upto n (f b)) :
    Upto (2 ^ 32) (l.flatMap f) := by
  rw [List.flatMap_def]
  refine (Upto.flatten (n := n) fun y m => let ⟨b, u, e⟩ := List.mem_map.1 m; e ▸ h b u).mono ?_
  rw [List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul hl hn) (by decide)
theorem getD_byte {a : Bytes} (h : ∀ y ∈ a, y < 256) (n : Nat) : a.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : a[n]? with
  | none => decide
  | some y => exact h y (List.mem_of_getElem? e)
theorem again_apes (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (m : Nat → Machine XQ Store) (c : Roll) (k : Nat) :
    ∃ a, Gives O (c.again (fun e => opened (code e)) W w k) a ∧ ((∀ j, ∃ z, m j = roving B code z ∧ z.Ok B code) ∧ Short w ∧ Curt w →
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
  refine (exec_apes (O := O) hB hT ok (e := .step) nofun (s.procs P (List.mem_of_getElem? p)) b .nil .nil).imp decide_eq_true
    fun ⟨⟨v, g, e1, e2, e3⟩, u1, _⟩ => ⟨?_, ?_⟩
  · have := g.map fun l => (if stored l = some Q.store then heard l else [], decide (wrong l))
    rwa [e1, e2, e3] at this
  · dsimp only
    split
    · exact u1.2
    · nofun
theorem apes_mapM {β γ : Type} {f f' : β → Orc (γ × Bool)} {p : Prop} {q : γ → Prop}
    (h : ∀ b, ∃ a, Gives O (f' b) a ∧ (p → a.2 = true ∨ Gives O (f b) a ∧ q a.1)) (l : List β) : ∃ r, Gives O (l.mapM f') r ∧ r.length = l.length ∧
      (p → true ∈ r.map (·.2) ∨ Gives O (l.mapM f) r ∧ ∀ a ∈ r.map (·.1), q a) := by
  obtain ⟨g, k⟩ := axiomOfChoice h
  refine ⟨l.map g, gives_mapM _ fun b _ => (k b).1, List.length_map .., fun z => Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  have e := fun b (m : b ∈ l) => ((k b).2 z).resolve_left fun e => n (List.mem_map.2 ⟨_, List.mem_map_of_mem m, e⟩)
  refine ⟨gives_mapM _ fun b m => (e b m).1, fun a m => ?_⟩
  obtain ⟨_, u, rfl⟩ := List.mem_map.1 m
  obtain ⟨b, v, rfl⟩ := List.mem_map.1 u
  exact (e b v).2
attribute [local irreducible] Record.ledger Stage.look Stage.run Roll.again along Line.same Line.opens Threshold.hash List.replicate
theorem sheet_covers (c : Raw × Docket) (P P' : Player Unit) : Covers O w.flag (Runs O x J ∧ ∀ v ∈ c.2.req :: c.1.strings, Upto (2 ^ 31) v.nat)
    (unsheeted J W c w P x) (unsheeted J W c w P') := by
  obtain ⟨s, g, -, t⟩ := raw_ledger O x J c.1
  obtain ⟨v, g', f', t'⟩ := look_tracks O x s J.sheet c.2.req.nat [] [] []
  refine ⟨_, g.bind (g'.bind rfl), fun f => decide_eq_true (.inl f), fun ⟨a, b⟩ => ?_⟩
  have k := t ⟨a, fun y m => b y (.tail _ m)⟩
  by_cases n : v.2 = true
  · exact .inl (decide_eq_true (.inr (.inl n)))
  exact .inr ((k.2.resolve_left fun e => n (f' e)).bind
    (((t' (a _ (by simp)) k.1 ((b _ (.head _)).mono (by decide)) .nil .nil .nil).resolve_left n).bind rfl))
theorem list_covers (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (m : Nat → Machine XQ Store) (rd) (c : Roll) (y : List Nat) :
    Covers O w.flag (Runs O x J ∧ ((∀ j, ∃ z, m j = roving B code z ∧ z.Ok B code) ∧ Short w ∧ Curt w) ∧
    (∀ v ∈ c.raw.strings, Upto (2 ^ 31) v.nat) ∧ ∀ k, ((rd y).2 k).1.length ≤ 2 ^ 24)
    (misread code J rd W c w (.ret y) m x) (misread (fun e => opened (code e)) J rd W c w (.ret y)) := by
  generalize hH : (holders c.raw.1.nat).take 128 = H
  have lH : H.length ≤ 128 := hH ▸ List.length_take_le ..
  obtain ⟨us, m2, m3, m4⟩ := apes_mapM (O := O) (p := (∀ j, ∃ z, m j = roving B code z ∧ z.Ok B code) ∧ Short w ∧ Curt w) (q := fun a => ∀ y ∈ a, y < 256)
    (f := fun k => if Honest W (c.d, H.getD k 128) then c.again code W w k m else pure (((rd y).2 k).2.nat, false))
    (f' := fun k => if Honest W (c.d, H.getD k 128) then c.again (fun e => opened (code e)) W w k else pure (((rd y).2 k).2.nat, false)) (fun k => by
      split
      · exact again_apes hB hT m c k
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
theorem opens_gives (l : Line) (a b c t) : ∃ v, Gives O (l.opens a b c t) v := by unfold Line.opens; exact ⟨_, (Lang.hash_gives ..).map _⟩
theorem line_covers (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hW : ∀ d, (W d).Fit) (m : Machine XQ Store)
    (hb : m.blank = (prog code).blank) (rd) (c y : List Nat) : Covers O w.flag (((∃ z, m = roving B code z ∧ z.Ok B code) ∧ (rd y).Short) ∧
    Runs O x J ∧ Short w) (framed code J rd W c w (.ret y) m x) (framed (fun e => opened (code e)) J rd W c w (.ret y)) := by
  generalize hl : rd y = l
  have al := fun w cs => @along_keeps _ B code tr W O hB hT hW m hb ((∃ z, m = roving B code z ∧ z.Ok B code) ∧ l.Short) (·.1) w cs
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
theorem framed_ask (rd c P m) : framed code J rd W c w P m x = P.ask.bind fun y => framed code J rd W c w (.ret y) m x := rfl
theorem misread_ask (rd c P m) : misread code J rd W c w P m x = P.ask.bind fun y => misread code J rd W c w (.ret y) m x := rfl
def noRaw : Raw := ([], [], [], fun _ => 0)
attribute [local irreducible] framed misread unsheeted in
theorem batchCoord_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [J.open, J.note, J.sheet, J.form, J.load, J.list, J.tell, J.step, J.same], ∃ e, phaseEntry e = p)
    (a : Docket) {r₁ r₂ r₃ r₄} (g1 : Tables (fun e => opened (code e)) r₁) (g2 : Agrees (fun e => opened (code e)) J r₂)
    (g3 : Lines (fun e => opened (code e)) J r₃) (g4 : Lists (fun e => opened (code e)) J r₄) :
    BatchCoordOn B code D phaseEntry J (reduceOn tr noCopies r₁) (reduceOn tr (noRaw, a) r₂) (reduceOn tr [] r₃) (reduceOn tr ⟨0, noRaw, []⟩ r₄) := by
  have runs : ∀ {O x}, (∀ e, Mimic O x (phaseEntry e)) → Runs O x J := fun h p m => (hE p m).elim fun e q => q ▸ h e
  refine ⟨tables_on hB hT hD hN g1,
    bounded_on hB hT hD hN _ g2 (fun O W c w X x P _ _ _ hx hs _ => (sheet_covers c P _).le ⟨runs hx, hs⟩)
      fun O W c w _ f => (sheet_covers (x := Lang.Proc.events) c (.ret []) _).one f,
    fun rd hr => bounded_on hB hT hD hN _ (g3 rd) (fun O W c w X x P hW hw hX hx _ _ => ?_)
      fun O W c w hW f => (line_covers (x := Lang.Proc.events) hB hT hW (prog code) rfl rd c []).one f,
    fun rd hr => bounded_asked hB hT hD hN _ (g4 rd) (fun O W c w X x P _ hw hX hx hs _ => ?_)
      fun O W c w _ f => (list_covers (x := Lang.Proc.events) hB hT (fun _ => prog code) rd c []).one f⟩
  · rw [framed_ask, framed_ask (P := halt P)]
    exact ask_le (fun y => (line_covers hB hT hW (roving B code (X 0)) rfl rd c y).le ⟨⟨⟨_, rfl, hX 0⟩, hr y⟩, runs hx, hw⟩) P
  · rw [misread_ask, misread_ask (P := halt P)]
    exact ask_le (fun y => (list_covers hB hT _ rd c y).le ⟨runs hx, ⟨fun j => ⟨_, rfl, hX j⟩, hw⟩, hs, hr y⟩) P
end Threshold.Moulin.Out
