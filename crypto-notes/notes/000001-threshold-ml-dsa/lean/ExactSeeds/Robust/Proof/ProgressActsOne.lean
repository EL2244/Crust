import ExactSeeds.Robust.Proof.ProgressActsTake
/-! Progress: single acts of an honest party. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Setup.Taking
variable {Y : Scene} {m : Y.X.Mem} {w w' : Desk Y} {u v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ}
  {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {list : Option (Y.G.H → Y.G.Shown)} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
theorem own_reply {au} (a : Asks (.reply j au n e root list) w z w') : w'.own j = ownOf w'.m w'.st w'.tl (w.L.opened j) j := by
  rw [Desk.own, a.2.1, note_reply]
theorem reply_goes (h : Holding n u list j (w.own j)) (au : u.au = true → ¬ u.Reveals Y.X.t) (t : Y.X.Takes u e y)
    (c : Y.T (.chain (u.round + 1) u.g e) = some y) (ns : (Y.X.next u e y).step Y.X.t ≠ .stop)
    (rt : (Y.X.next u e y).Reveals Y.X.t → root ≠ none ∧ ¬ u.Reveals Y.X.t) (may : MaySpeak (Y.X.next u e y) j (w.own j))
    (a : Asks (.reply j u.au n e root list) w z w') : ∃ p, Took n u (Y.X.next u e y) (w.own j) p ∧
      Speaks n (Y.X.next u e y) (root.getD y.1) z j p (w'.own j) ∧ ∀ r b, u.key = .inl r → (Y.X.next u e y).step Y.X.t = .release b →
        Sent Y.X.C w.st r [] → (r.msg, assemble Y.X.A Y.X.t ((Y.X.next u e y).seen b).tops ((Y.X.next u e y).seen b).ct
          ((Y.X.next u e y).seen b).c (modq (w.st.values.nonce (r.name b)) + scale ((Y.X.next u e y).seen b).c (modq Y.s.1))) ∈ w'.st.given := by
  obtain ⟨tl₁, b, b', p⟩ := reply_path (o := w.L.opened j) h a.1
  rw [if_neg fun k => au k.2 k.1] at p
  have may' {m st} : MaySpeak (Y.X.next u e y) j (ownOf m st tl₁ (w.L.opened j) j) :=
    ⟨fun q => b' (rt q).2 ▸ may.1 q, fun x q => ⟨(b _).2 (may.2 x q).1, (may.2 x q).2⟩⟩
  rw [own_reply a]
  rcases k : u.key with r | l
  · obtain ⟨last, st₁, live, f, ru, lv, ad, gv, -⟩ := rule_fold (tl := tl₁) h.grown k t (h.run r k)
    have p := takes_run k t c (fun q => (rt q).1) f p
    dsimp only at p
    rw [if_neg ns] at p
    obtain ⟨e₁, s⟩ := speaks_path may' p
    have lt := (List.getElem?_eq_some_iff.1 (h.run r k)).1
    refine ⟨_, ?_, s, fun r' b k' q s => ?_⟩
    · refine ⟨⟨fun _ => rfl, rfl, rfl, b, (congrArg List.length ru).trans (List.length_set ..), ad⟩, fun q => by rw [b' q]; rfl,
        fun r' k' => ?_⟩
      cases k.symm.trans k'
      exact ⟨live, (congrArg (·[n]?) ru).trans (List.getElem?_set_self lt), lv⟩
    · cases k'
      exact e₁ ▸ gv b q s
  · obtain ⟨e₁, s⟩ := speaks_path may' (takes_audit (au_iff.2 ⟨l, k⟩) t c (fun q => (rt q).1) p)
    refine ⟨_, ?_, s, nofun⟩
    exact ⟨⟨fun _ => rfl, rfl, rfl, b, rfl, rfl⟩, fun q => by rw [b' q]; rfl, fun r' k' => by cases k.symm.trans k'⟩
theorem reply_stops (h : Holding n u list j (w.own j)) (k : u.key = .inl r) (one : r.attempts.length = 1) (t : Y.X.Takes u e y)
    (c : Y.T (.chain (u.round + 1) u.g e) = some y) (ns : (Y.X.next u e y).step Y.X.t = .stop) {s} (q : Y.X.Shuts u e y s)
    (a : Asks (.reply j u.au n e root list) w z w') : Still (w.own j) (w'.own j) ∧ (w'.own j).ended = s :: (w.own j).ended ∧
      s.1 ∈ (w'.own j).party.refused := by
  obtain ⟨tl₁, b, b', p⟩ := reply_path (o := w.L.opened j) h a.1
  rw [if_neg fun q => by simp [au_false k] at q] at p
  obtain ⟨last, st₁, live, f, ru, lv, ad, -, rf⟩ := rule_fold (tl := tl₁) h.grown k t (h.run r k)
  have p := takes_run k t c (fun ⟨_, _, _, q⟩ => by cases ns.symm.trans q) f p
  dsimp only at p
  rw [if_pos ns] at p
  obtain ⟨r', a₀, k', lt, en, ref, rfl⟩ := q
  cases k.symm.trans k'
  obtain rfl : a₀ = 0 := by omega
  rw [own_reply a]
  obtain ⟨-, e₁, e₂, e₃⟩ : z = _ ∧ w'.m = _ ∧ w'.st = _ ∧ w'.tl = _ := by simpa only [Prod.mk.injEq] using path_pure.1 p
  rw [e₁, e₂, e₃]
  refine ⟨⟨fun au => put_length au, rfl, rfl, b, (congrArg List.length ru).trans (List.length_set ..), ad⟩, ?_, rf 0 lt en ref⟩
  simp only [Mem.put, update_self, one, List.range_one, List.filter_cons, en, ref, and_self, decide_true, if_true, List.filter_nil]
  rfl
theorem reply_passed (h : Holding n u list j (w.own j)) (au : u.au = true) (q : u.Reveals Y.X.t)
    (a : Asks (.reply j u.au n e root list) w z w') : Still (w.own j) (w'.own j) ∧ (w.own j).opened.getD n [] ⊆ w'.L.passed := by
  obtain ⟨tl₁, b, b', p⟩ := reply_path (o := w.L.opened j) h a.1
  rw [if_pos ⟨q, au⟩] at p
  rw [own_reply a]
  obtain ⟨e₀, e₁, e₂, e₃⟩ : z = _ ∧ w'.m = _ ∧ w'.st = _ ∧ w'.tl = _ := by simpa only [Prod.mk.injEq] using path_pure.1 p
  rw [e₁, e₂, e₃, a.2.1, e₀, au]
  exact ⟨⟨put_length, rfl, rfl, b, rfl, rfl⟩, List.subset_append_left ..⟩
theorem reply_fails (h : ((w.own j).tasks u.au)[n]? = some (some u)) (q : u.Reveals Y.X.t) {s} (wt : Waits u j (w.own j) E s)
    (no : ¬ ∀ c ∈ s.frame.rings, ∑ l ∈ s.frame.P, (E l).1 c = 0) (a : Asks (.reply j u.au n e root (some E)) w z w') :
    Still (w.own j) (w'.own j) := by
  have p := a.1
  simp only [real, front, show (w.m.tasks u.au j)[n]? = some (some u) from h] at p
  obtain ⟨⟨ok, st₁, tl₁⟩, hp, p'⟩ := path_bind.1 ((congrArg (Path Y.T · _) (if_pos q)).mp p)
  obtain ⟨e₁, b, c⟩ := test_path (o := w.L.opened j) wt hp
  subst e₁
  have s := closes_path (o := w.L.opened j) ((congrArg (Path Y.T · _) (if_pos (show ok ≠ some True from fun k => no (c.1 k).2))).mp p')
  rw [own_reply a]
  exact ⟨s.tasks, s.trail, rfl, fun g => (s.seat g).trans (b g), s.runs, s.audits⟩
theorem tasks_add {au} : (fun au' => (m.add au j).tasks au' j) = update (fun au' => m.tasks au' j) au (m.tasks au j ++ [none]) := by
  funext au'
  by_cases q : au' = au
  · subst q; simp [Mem.add]
  · simp [Mem.add, q]
theorem start_act {l g} (hj : j ∉ Y.X.C) (may : MayStart w.st j r)
    (caps : r.attempts.length ≤ Y.G.most ∧ r.gates.length ≤ Y.G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16)
    (c : Y.T (.name (w.m.naming r l)) = some g) (a : Asks (.start j r l) w z w') :
    Speaks ((w.own j).tasks false).length (w.m.first r l g) g z j { w.own j with
      tasks := update (w.own j).tasks false ((w.own j).tasks false ++ [none]), party := startAt (w.own j).party r } (w'.own j) := by
  have p := a.1
  simp only [real, front, if_pos caps] at p
  have e : (side Y).rules (.start j r) (w.st, w.tl) = pure (.done, Start.began w.st j r (Start.Fires Y.X.C w.st j r), w.tl) := by
    change (fun r => (r.1, r.2, w.tl)) <$> memory (G := Y.G) Y.ρ Y.cap (fun y => pure (Y.H y)) Y.a Y.s (.start j r) w.st = _
    rw [Start.memory_start ⟨hj, may⟩, map_pure]
  rw [e, pure_bind] at p
  obtain ⟨g', hg, p⟩ := path_bind.1 p
  obtain rfl : g' = g := Option.some.inj ((path_call.1 hg).symm.trans c)
  have top : (w.m.first r l g').step Y.X.t = .top := rfl
  have may' : MaySpeak (w.m.first r l g') j (ownOf (w.m.add false j) (Start.began w.st j r (Start.Fires Y.X.C w.st j r)) w.tl (w.L.opened j) j) := by
    refine ⟨fun ⟨_, _, _, q⟩ => ?_, fun x q => ?_⟩
    · cases top.symm.trans q
    · simp [Sight.check, top] at q
  obtain ⟨-, s⟩ := speaks_path may' p
  rw [ownOf, tasks_add, show (Start.began w.st j r _).party j = startAt (w.st.party j) r from update_self ..] at s
  rw [show w'.own j = ownOf w'.m w'.st w'.tl (w.L.opened j) j by rw [Desk.own, a.2.1]; rfl]
  exact s
theorem audit_act {a₀ : Name} {s : Y.X.Shut} {g} (hj : j ∉ Y.X.C) (f : (w.own j).ended.find? (·.1.name = a₀) = some s)
    (may : (w.own j).party.MayAudit [s.1]) (c : Y.T (.audit [(s.2.2.tag, s.2.1)]) = some g)
    (sp : MaySpeak (auditing Y.X.t s [] g) j (w.own j)) (a : Asks (.audit j [a₀]) w z w') :
    Speaks ((w.own j).tasks true).length (auditing Y.X.t s [] g) g.1 z j { w.own j with
      tasks := update (w.own j).tasks true ((w.own j).tasks true ++ [none]), party := auditAt (w.own j).party [s.1]
      opened := (w.own j).opened ++ [[a₀]] } (w'.own j) := by
  have p := a.1
  have f' : (w.m.ended j).find? (·.1.name = a₀) = some s := f
  simp only [real, front, List.mapM_cons, List.mapM_nil, f', Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons,
    List.map_nil] at p
  have e : (side Y).rules (.audit j [s.1]) (w.st, w.tl) = pure (.done, put w.st j (auditAt (w.st.party j) [s.1]), w.tl) := by
    change (fun r => (r.1, r.2, w.tl)) <$> memory (G := Y.G) Y.ρ Y.cap (fun y => pure (Y.H y)) Y.a Y.s (.audit j [s.1]) w.st = _
    rw [Start.memory_audit ⟨hj, may⟩, map_pure]
  rw [e, pure_bind] at p
  obtain ⟨g', hg, p⟩ := path_bind.1 p
  obtain rfl : g' = g := Option.some.inj ((path_call.1 hg).symm.trans c)
  obtain ⟨-, k⟩ := speaks_path (o := w.L.opened j ++ [[a₀]]) sp p
  have o : w'.L.opened j = w.L.opened j ++ [[a₀]] := by
    rw [a.2.1]
    by_cases q : (auditing Y.X.t s [] g').Reveals Y.X.t
    · obtain ⟨_, _, -, rfl, -⟩ := k.reveal q
      exact update_self ..
    · obtain ⟨_, _, rfl, -⟩ := k.send q
      exact update_self ..
  rw [ownOf, tasks_add, show (put w.st j _).party j = auditAt (w.st.party j) [s.1] from update_self ..] at k
  rw [show w'.own j = ownOf w'.m w'.st w'.tl (w.L.opened j ++ [[a₀]]) j by rw [Desk.own, o]]
  exact k
end ExactSeeds.Robust.Proof.Progress
