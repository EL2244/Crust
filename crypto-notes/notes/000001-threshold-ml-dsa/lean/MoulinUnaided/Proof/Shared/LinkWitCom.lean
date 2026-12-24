import MoulinUnaided.Proof.Shared.LinkWitOpen
open Common MoulinUnaided.Engine.Witness MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open Common (ofCoins Two)
open MoulinUnaided.Whole.SeedLayer (Taking lower)
open MoulinUnaided.Whole.CrsLayer (Block Tell)
open MoulinUnaided.Whole.LatticeCommit (seenOf ComKeys)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α α' β : Type} {W : Keyed F α} {K : Taking F.numbered α'} (ρ : Moulin.Engine.Rules G)
  (OK : (z : W.K.Z) → W.K.V z) (OK' : (z : K.Z) → K.V z) (OG : Moulin.Engine.Point G → Moulin.Engine.Val G) (b₀ : Block) (s : Moulin.Engine.Crs G) (D : Finset (Fin 256))
  (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (gate : ℕ → ℕ) (P : W.K.σ → K.σ → Prop)

structure Pair : Prop where
  base : ∀ x z z' r z₁, F.outer x → P z z' → Walk OK (W.K.answer x z) (r, z₁) →
    ∃ z₁', Walk OK' (K.answer (x, none) z') (r, z₁') ∧ P z₁ z₁'
  enter : ∀ v e z z' y z₁, P z z' → Walk OK (W.K.enter v e z) (y, z₁) →
    ∃ z₁', Walk OK' (K.enter (v, 0) { e with t := e.t.at 0 } z') (y, z₁') ∧ P z₁ z₁'
  keys : ∀ b, b₀.keys (G := G) b = 0
  plain : ∀ t, t.Ok → (ρ.lay t).Fits t ∧ ∃ n, Plain t (ρ.lay t) n
  name : ∀ d, name (dig d).near = name d.near
structure Beside (ts : List (Moulin.Engine.Task G)) (u : Notes G) (w : Moulin.Engine.World G) (z : W.K.σ) (v : Ledger G) (z' : K.σ) : Prop where
  notes : v.notes = notes u
  post : P z z'
  sound : Sound D gate w.runs v ts
abbrev old (x : Moulin.Engine.Act (face F)) (u : Notes G) := Whole.LatticeCommit.layer name ρ.nb 0 (fun j => Whole.LatticeCommit.pledges ((0 : ComKeys G) j)) x u
abbrev new (x : Moulin.Engine.Act (upper F.numbered)) (v : Ledger G) := Whole.CrsLayer.layer (X := Unit) D name gate ρ.nb Whole.CrsLayer.pledges x v
def Ends (p : Whole.CrsLayer.Telling F.numbered (ComKeys G) Unit (β × Ledger G)) (v : Ledger G) (w : Moulin.Engine.World G) (z' : K.σ) (y : β)
    (ts : List (Moulin.Engine.Task G)) (u₁ : Notes G) (t : Moulin.Engine.World G × W.K.σ) : Prop := ∃ v₁ z₁',
  Says ρ OK' OG b₀ D p (ground D (world w) z') (y, v₁) (ground D (world t.1) z₁') ∧ Beside D gate P ts u₁ t.1 t.2 v₁ z₁' ∧
    v.gates <+: v₁.gates
variable {ρ OK OK' OG b₀ s D name gate P} (H : Pair ρ OK OK' b₀ name P) {ts : List (Moulin.Engine.Task G)} {u u₁ : Notes G} {w : Moulin.Engine.World G}
  {z : W.K.σ} {v : Ledger G} {z' : K.σ} (B : Beside D gate P ts u w z v z') {t : Moulin.Engine.World G × W.K.σ} {c : ℕ}
include B
theorem go_both {r held off y}
    (h2 : ∀ a ∈ w.runs[c]?, a.wait.bind (·.1) = some .two → a.party ∈ a.dg.1.old →
      v.totals.lookup c = some (∑ j ∈ a.dg.1.old, piece (r.aux j)))
    (h4 : ∀ a ∈ w.runs[c]?, a.wait.bind (·.1) = some .four → (w.fours.lookup a.dg.near).isSome)
    (h : Tells W ρ s OK OG (call (Whole.LatticeCommit.Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
      (fun z => ((y, z.1), z.2)) <$> Whole.LatticeCommit.opens c u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (call (Whole.CrsLayer.Tell.move (.reply c r held off)) >>= fun y : Moulin.Engine.Seen G =>
      (fun z => ((y, z.1), z.2)) <$> Whole.CrsLayer.opens c v) v w z' y ts u₁ t := by
  obtain ⟨y₀, ⟨w₁, z₁⟩, h1, h3⟩ := under_bind.1 h
  obtain ⟨⟨l, u'⟩, h5, e⟩ := under_map.1 h3
  cases e
  obtain ⟨e, R⟩ := (goes_reply h4).1 (told h1)
  dsimp only at e R
  subst e
  have mv := (goes_reply (K := K) (O := OK') (ρ := ρ.numbered) (s := noStr) (s₀ := noStr) (z := z') fun a ha hw => by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 (get_world ▸ ha)
    rw [show (run b).dg = dig b.dg from rfl, dig_near, show (world w).fours = w.fours.map (Prod.map dig id) from rfl, lookup_dig]
    exact h4 b hb hw).2 ⟨rfl, R.world⟩
  suffices (∀ a ∈ w₁.runs[c]?, ∀ n ∈ a.wait.bind (·.1), (v.notes.kept.lookup (c, number n)).isSome) ∧
      ∀ v', Opened w₁ c v v' → Sound D gate w₁.runs v' ts by
    obtain ⟨rfl, v', p, e, o⟩ := opens_both (OK' := OK') (b₀ := b₀) (D := D) (z' := z') B.notes this.1 h5
    exact ⟨v', z', (say (x := .reply c r held off) mv).bind (p.map _), ⟨e, B.post, this.2 v' o⟩, (o.2.1 True fun _ _ _ => trivial).same.2.1 ▸ List.prefix_rfl⟩
  have stop {a a' : Moulin.Engine.Run G} (ha : w.runs[c]? = some a) {e k} (hw : a.wait = some (e, k)) (e1 : a'.party = a.party) (e2 : a'.dg.1 = a.dg.1)
      (e3 : a'.kept = a.kept) {q : Halt G} (hq : q = .inl none ∨ ∃ g, Enter.Hops (k g).run q) (e4 : q ≠ .inl none → a'.dg.2 = r :: a.dg.2) :
      (∀ b ∈ (put w c a' q).runs[c]?, ∀ n ∈ b.wait.bind (·.1), (v.notes.kept.lookup (c, number n)).isSome) ∧
      ∀ v', Opened (put w c a' q) c v v' → Sound D gate (put w c a' q).runs v' ts := by
    have f := B.sound.runs c a ha
    obtain ⟨hk, es, o1, o2, o3, o4, o5⟩ := f.live e k hw
    obtain ⟨Post, ob⟩ : ∃ Post, Stop.Obeys (a'.party ∈ a'.dg.1.old) q es Post := by
      rw [e1, e2]
      rcases hq with rfl | ⟨g, hq⟩
      exacts [⟨fun _ _ => True, nofun⟩, (o1 g).imp fun _ h => h.hops hq]
    have at' : (put w c a' q).runs[c]? = some (land a' q) := put_runs w q ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
    have head (n) (hn : n ∈ (land a' q).wait.bind (·.1)) : ∃ es', es = some n :: es' := by
      rcases q with (_ | _) | ⟨m, k'⟩
      exacts [(nomatch hn), (nomatch hn), ob.imp fun _ h => h.1.trans (congrArg (· :: _) hn)]
    refine ⟨fun b hb n hn => ?_, fun v' o => ?_⟩
    · cases at'.symm.trans hb
      obtain ⟨_, rfl⟩ := head n hn
      exact o3 n List.mem_cons_self
    have nr := o.2.1 a.Leads fun b hb hl => by
      cases at'.symm.trans hb
      rwa [Moulin.Engine.Run.Leads, (land_seat q).1, (land_seat q).2, e1, e2] at hl
    rw [put_runs]
    refine B.sound.set ha hk ((land_seat q).1.trans e1) ((congrArg Prod.fst (land_seat q).2).trans e2)
      (fine_land (e3.trans hk) ob o2 (fun e' es' ee n hn => ?_) (fun ho => ?_) (fun _ => ?_) fun ne ho => ?_) nr
    · rw [o.2.2.1 _ fun b hb n' hn' eq => ?_]
      · exact o3 n (ee ▸ List.mem_cons_of_mem _ hn)
      cases at'.symm.trans hb
      obtain ⟨_, e'⟩ := head n' hn'
      cases ee.symm.trans e'
      rw [ee, Once, List.filterMap_cons_some (by rfl)] at o2
      exact (List.nodup_cons.1 o2).1 (List.mem_filterMap.2 ⟨_, hn, congrArg some eq⟩)
    · rw [e1, e2] at ho
      rw [o.1]
      exact (o4 ho).elim .inl fun x => x.imp_left fun x : e = some .two => by rw [h2 a ha (by rw [hw, ← x]; rfl) ho]; rfl
    · obtain ⟨x, p1, p2, p3⟩ := f.ring (.inl (by rw [hw]; rfl))
      exact ⟨x, e2 ▸ source_grows (nr.same.2.1 ▸ List.prefix_rfl) p1, p2, nr.same.1 ▸ p3⟩
    · rw [e1, e2] at ho
      rw [e4 ne, e2, o.1]
      rcases o5 ho with ⟨_ | ⟨_, l⟩, l', x, n3, no⟩ | ⟨no, i, n3, x⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj x
        exact .inr ⟨no, 0, by omega, r, rfl, h2 a ha (by rw [hw]; rfl) ho⟩
      · exact .inl ⟨l, l', (List.cons.inj x).2, n3, no⟩
      · exact .inr ⟨fun y => no (List.mem_cons_of_mem _ y), i + 1, by rw [List.length_cons] at n3; omega, x⟩
  rcases R with ⟨R, -, rfl⟩ | ⟨a, ha, e, k, hw, ⟨-, -, rfl⟩ | ⟨-, q, hq, -, rfl⟩⟩
  · exact ⟨fun a ha n hn => (by rw [R a ha] at hn; cases hn), fun v' o => o.2.2.2 R ▸ B.sound⟩
  · exact stop ha hw rfl rfl rfl (.inl rfl) (absurd rfl)
  · exact stop (a' := next w a e r off) ha hw rfl rfl rfl (.inr ⟨_, hq⟩) fun _ => rfl
theorem drop_both {y} (h : Tells W ρ s OK OG ((fun _ => ((none, []), u)) <$> call (Whole.LatticeCommit.Tell.move (.audit c))) (w, z)
      ((y : Moulin.Engine.Seen G × List ℕ), u₁) t) :
    Ends ρ OK' OG b₀ D gate P ((fun _ => ((none, []), v)) <$> call (Whole.CrsLayer.Tell.move (.audit c))) v w z' y ts u₁ t := by
  obtain ⟨_, h1, e⟩ := under_map.1 h
  cases e
  obtain ⟨e1, e2⟩ := goes_audit (told h1)
  obtain ⟨x, p⟩ := audit_world (K := K) (O := OK') (ρ := ρ.numbered) (s := noStr) (s₀ := noStr) (w := w) (z := z') (c := c)
  refine ⟨v, z', e1 ▸ (say (x := .audit c) p).map _, ⟨B.notes, e2 ▸ B.post, ?_⟩, List.prefix_rfl⟩
  rw [e1, dropped]
  generalize hf : w.runs[c]?.filter _ = o
  rcases o with _ | a
  · exact B.sound
  obtain ⟨ha, hk⟩ := Option.filter_eq_some_iff.1 hf
  have hk : a.kept = none := Option.isNone_iff_eq_none.1 hk
  rw [Option.elim_some, put_runs]
  exact B.sound.set ha hk rfl rfl ⟨nofun, fun x => (B.sound.runs c a ha).ring (.inr (.inr (by simpa [land, hk] using x))),
    by simp [land, hk], by simp [land, hk]⟩ .refl
include H
theorem reply_both {r held off y} (h : Tells W ρ s OK OG (old ρ name (.move (.reply c r held off)) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (new ρ D name gate (.move (.reply c r held off)) v) v w z' y ts u₁ t := by
  simp only [old, Whole.LatticeCommit.layer] at h
  obtain ⟨_, _, h1, h3⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := told_look h1
  have sn : (seenOf (world w))[c]? = (seenOf w)[c]?.map _ := seen_world ▸ List.getElem?_map ..
  have sw : (seenOf w)[c]? = w.runs[c]?.map _ := List.getElem?_map ..
  have up {p q} (e : ∀ {y v₁ t}, Says ρ OK' OG b₀ D p (ground D (world w) z') (y, v₁) t → Says ρ OK' OG b₀ D q (ground D (world w) z') (y, v₁) t)
      (h : Ends ρ OK' OG b₀ D gate P p v w z' y ts u₁ t) : Ends ρ OK' OG b₀ D gate P q v w z' y ts u₁ t :=
    let ⟨v₁, z₁, a, b⟩ := h; ⟨v₁, z₁, e a, b⟩
  simp only [new, Whole.CrsLayer.layer]
  rcases ha : w.runs[c]? with _ | a <;> rw [ha] at sw <;> rw [sw] at sn <;> simp only [sw, Option.map_some, Option.map_none] at h3 sn
  · exact up (fun p => say_look.bind (by simp only [sn]; exact p)) (go_both B (by simp [ha]) (by simp [ha]) h3)
  have made : v.notes.made = u.made := by rw [B.notes]; rfl
  split at h3
  · exact up (fun p => say_look.bind (by simp only [sn]; rw [if_pos (by rw [made]; assumption)]; exact p)) (drop_both B h3)
  rename_i first
  rcases hn : a.wait.bind (·.1) with _ | n <;> simp only [hn] at h3 sn
  · exact up (fun p => say_look.bind (by simp only [sn]; rw [if_neg (by rw [made]; exact first)]; exact p))
      (go_both B (fun b hb x => by cases ha.symm.trans hb; cases hn.symm.trans x) (fun b hb x => by cases ha.symm.trans hb; cases hn.symm.trans x) h3)
  obtain ⟨⟨e, k⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 hn
  obtain ⟨x, -, -, hr⟩ := (B.sound.runs c a ha).ring (.inl (by rw [hw]; rfl))
  have pass : v.notes.Passes (if n = .four then 0 else 0) a.party n (dig a.dg) r ↔ u.Passes 0 a.party n a.dg r := by
    rw [ite_self, B.notes, passes_notes]
  split at h3
  swap
  · exact up (fun p => say_look.bind (by
      simp only [sn, hr]; rw [if_neg (by rw [made]; exact first), if_neg (mt pass.1 ‹_›)]; exact p)) (drop_both B h3)
  have ps := pass.2 ‹_›
  split at h3
  swap
  · rename_i no
    exact up (fun p => say_look.bind (by
        simp only [sn, hr]
        rw [if_neg (by rw [made]; exact first), if_pos ps, if_neg (by rwa [show (dig a.dg).1.old = _ from at_old _])]; exact p))
      (go_both B (fun b hb _ x => by cases ha.symm.trans hb; exact absurd (.inr x) no)
        (fun b hb x => by cases ha.symm.trans hb; cases hn.symm.trans x; exact absurd (.inl rfl) no) h3)
  rename_i yes
  obtain ⟨_, _, h5, h6⟩ := under_bind.1 h3
  obtain ⟨_, h7, e⟩ := walk_map.1 (under_call.1 h5)
  cases e
  obtain rfl := walk_call.1 h7
  obtain ⟨_, _, h8, h9⟩ := under_bind.1 h6
  cases walk_pure.1 (under_call.1 h8)
  let m := ∑ i ∈ n.pieces a.dg.1, piece (r.aux i)
  let v' : Ledger G := if n = .two then { v with totals := (c, m) :: v.totals } else v
  have nr : Near c a.Leads v v' := by
    dsimp only [v']
    split
    exacts [⟨fun _ _ _ => rfl, fun c' ne => by rw [List.lookup_cons, beq_false_of_ne ne], ⟨rfl, rfl, rfl⟩, fun _ => .inl⟩, .refl]
  have nt : v'.notes = v.notes := by dsimp only [v']; split <;> rfl
  have tt (x : (v.totals.lookup c).isSome ∨ n = .two) : (v'.totals.lookup c).isSome := by
    dsimp only [v']
    split
    exacts [by simp, x.resolve_right ‹_›]
  have f := B.sound.runs c a ha
  have hk := (f.live _ _ hw).1
  have S : Sound D gate w.runs v' ts := by
    have := B.sound.set (a' := a) ha hk rfl rfl ⟨fun e k x => (f.live e k x).imp_right fun ⟨es, o1, o2, o3, o4, o5⟩ =>
      ⟨es, o1, o2, nt ▸ o3, fun ho => (o4 ho).imp_left fun x => tt (.inl x), fun ho => (o5 ho).imp_right fun y => by
        cases hw.symm.trans x
        rwa [show v' = v from if_neg fun z : n = .two => y.1 (z ▸ List.mem_cons_self)]⟩, fun x => (f.ring x).imp fun _ ⟨p1, p2, p3⟩ =>
      ⟨source_grows (nr.same.2.1 ▸ List.prefix_rfl) p1, p2, nr.same.1 ▸ p3⟩, fun x => by simp [hk] at x, fun x => by simp [hk] at x⟩ nr
    rwa [← (List.getElem?_eq_some_iff.1 ha).2, List.set_getElem_self] at this
  obtain ⟨v₁, z₁, p, q1, q2⟩ := go_both (OK' := OK') (b₀ := b₀) (w := w.fix n a.dg (OG (name a.dg.near, n, m))) (v := v') (z' := z')
    ⟨nt ▸ B.notes, B.post, S⟩ (fun b hb x _ => by cases ha.symm.trans hb; cases hn.symm.trans x; simp [v', m, Moulin.Engine.Echo.pieces])
    (fun b hb x => by cases ha.symm.trans hb; cases hn.symm.trans x; simp [Moulin.Engine.World.fix]) h9
  refine ⟨v₁, z₁, say_look.bind ?_, q1, nr.same.2.1 ▸ q2⟩
  simp only [sn, hr]
  rw [if_neg (by rw [made]; exact first), if_pos ps, if_pos (by rwa [show (dig a.dg).1.old = _ from at_old _]), H.name,
    show n.pieces (dig a.dg).1 = _ from pieces_at _]
  refine (Under.call ((Walk.call (O := low OK' OG b₀) (.inl (.inl _))).map _)).bind ((Under.call (.pure _)).bind ?_)
  rw [← fix_world] at p
  exact p
end MoulinUnaided.Engine.Shared.Carry
