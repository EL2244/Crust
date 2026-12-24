import Model.AB.Eng
import Model.AB.HistR
/-! One run under a step. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass lawK passOf passed_cons joined_cons stored_cons formed_cons upd2_self upd2_ne supp_zero)
attribute [local irreducible] LR.go unifT form stored

variable {g g' : VH} {v v' : VSt} {n : Nat} {r m : VS} {x : RunIn} {law : LR → List Common → Dist New}
/-- m follows r by a step that is no pass, or by corruptions. -/
structure Pre (r m : VS) : Prop where
  R : ∃ pl n, m.1.R = more pl n r.1.R
  cs : m.1.cs = r.1.cs
  O : m.2.O = r.2.O ∧ m.2.W = r.2.W
  md : (m.1.md = r.1.md ∧ m.2.κ = r.2.κ ∧ (r.1.R.kind = .reshare → r.1.md = none → ∀ i, (m.1.t.tr i).length < 2)) ∨
    (r.1.R.kind = .reshare ∧ r.1.md = none ∧ m.1.md.isSome ∧ r.1.All)
theorem RunOk.pre (H : RunOk g v n r) : Pre r r := ⟨⟨[], 0, (more_nil _ _).symm⟩, rfl, ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, H.short⟩⟩
theorem RunOk.frame (H : RunOk g v n r) (P : Pre r m) (mono : ∀ i s, g.Joined n i s → g'.Joined n i s)
    (join : ∀ i, (m.1.t.join i).isSome → (r.1.t.join i).isSome ∨ ∃ s, g'.Joined n i s)
    (key : ∀ i s, g'.Joined n i s → m.2.key i = v'.key n i) (pas : ∀ i cs, g'.Passed n i cs ↔ g.Passed n i cs) (out : v'.out n = v.out n)
    (sp : ∀ i p k d, g.Stored n i p k d → ∃ cs, g.Passed n i cs)
    (sto : ∀ i p k d, g'.Stored n i p k d → (g.Stored n i p k d ∧ v'.disk p = v.disk p) ∨
      m.1.md = some false ∨ v'.disk p = stored m.1.R.kind (outV m i) d) : RunOk g' v' n m := by
  obtain ⟨⟨pl, u, e⟩, ec, ⟨eO, eW⟩, md⟩ := P
  have ek : m.1.R.kind = r.1.R.kind := by rw [e]; rfl
  have eN : m.1.R.N = r.1.R.N := by rw [e]; rfl
  have eS : m.1.R.S = r.1.R.S := by rw [e]; rfl
  have ef : m.1.R.f' = r.1.R.f' := by rw [e]; rfl
  have eK : m.1.R.k = r.1.R.k := by rw [e]; rfl
  have eo : outV m = outV r := by funext i; unfold outV; rw [ek, eO, eW]
  have hon : ∀ i ∈ m.1.R.hon m.1.R.places, i ∈ r.1.R.hon r.1.R.places := fun i a => by rw [e] at a; exact hon_more a
  have up : ∀ {i}, (∃ s, g.Joined n i s) → ∃ s, g'.Joined n i s := fun ⟨s, a⟩ => ⟨s, mono _ s a⟩
  have old : ∀ {i cs}, g.Passed n i cs → m.1.md = r.1.md ∧ m.2.κ = r.2.κ := fun p => md.elim (fun a => ⟨a.1, a.2.1⟩) fun a => by
    rcases (H.pass _ _ p).2.2 with b | ⟨_, b⟩
    · rw [a.2.1] at b; cases b
    · rw [if_pos a.1] at b
      have := H.md.2 a.1 b.1; rw [a.2.1] at this; cases this
  refine ⟨fun i a => (join i a).elim (fun b => up (H.join i b)) id, key, fun a i b => ?_, ?_, fun a b => ?_,
    fun a => let ⟨i, cs, b⟩ := H.cs (ec ▸ a); ⟨i, cs, (pas i cs).2 b⟩, fun i cs a => ?_, fun i => by rw [eW, ek]; exact H.low i,
    fun i p k d a => ?_⟩
  · rcases md with c | c
    · exact up (H.all (by rwa [ec, c.1] at a) i (hon i b))
    · exact up (H.join i (c.2.2.2 i (hon i b)))
  · rw [ek, ec]
    rcases md with c | c
    · rw [c.1]; exact H.md
    · exact ⟨fun a => absurd c.1 a, fun a b => by have := H.md.2 a b; rw [c.2.1] at this; cases this⟩
  · rcases md with c | c
    · exact c.2.2 (ek ▸ a) (c.1 ▸ b)
    · have := c.2.2.1; rw [b] at this; cases this
  · have p := (pas i cs).1 a
    obtain ⟨b, c, d⟩ := H.pass i cs p
    rw [ek, eN, eS, ef, eK, eo, eO, ec, out, (old p).1, (old p).2]
    exact ⟨b, up c, d⟩
  · rcases sto i p k d a with ⟨b, c⟩ | b
    · obtain ⟨cs, q⟩ := sp i p k d b
      rw [c, ek, eo, (old q).1]; exact H.store i p k d b
    · exact b

theorem load_snd : (load r x).2 = { r.2 with key := (load r x).2.key } := by
  cases x <;> first | rfl | (simp only [load]; split <;> rfl)
/-- The plain part of a step. -/
theorem act_pre {y} (h : (actV law r x).Supp y) : ∃ o m, Pre r m ∧ m.1.R = r.1.R ∧ m.2.key = (load r x).2.key ∧
    (∀ i, (m.1.t.join i).isSome → (r.1.t.join i).isSome ∨ ∃ J, x = .join i J) ∧
    (r.1.R.kind ≠ .reshare → r.1.md = none → o = (r.1.go (fun _ => .nil) x).1) ∧
    ((¬ IsPass o ∧ y = (o, m)) ∨ ∃ a cs f i z, o = .pass a cs f ∧ x = .reply i z ∧ (passV law m i a cs f).Supp y) := by
  unfold actV at h
  split at h
  · exact (supp_zero h).elim
  rename_i c
  dsimp only at h
  have l1 : (load r x).1 = r.1 := load_fst
  have l2 := load_snd (r := r) (x := x)
  have mc := mode_cases (load r x) x
  generalize load r x = l at h l1 l2 mc
  generalize mode l x = s at h mc
  have t : s.1.t = r.1.t ∧ s.1.R = r.1.R ∧ s.1.cs = r.1.cs ∧ s.2.key = l.2.key ∧ s.2.O = r.2.O ∧ s.2.W = r.2.W := by
    rw [← l1]
    have : l.2.O = r.2.O ∧ l.2.W = r.2.W := by rw [l2]; exact ⟨rfl, rfl⟩
    rcases mc with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl, this⟩
  have ge := go_eq (b := s.1) (u := keys s) (x := x)
  have same : ¬ r.1.Turn x → s = l := fun nt => mc.elim (·.2) fun a => absurd (l1 ▸ a.1) nt
  have nil : ¬ r.1.Turn x → r.1.md = none → s.1.go (keys s) x = r.1.go (fun _ => .nil) x := fun nt e => by
    rw [same nt, show keys l = fun _ => .nil by funext j; unfold keys; rw [l1, e], l1]
  refine ⟨(s.1.go (keys s) x).1, ((s.1.go (keys s) x).2, s.2), ⟨⟨[], 0, ?_⟩, ?_, ⟨t.2.2.2.2.1, t.2.2.2.2.2⟩, ?_⟩, ?_, t.2.2.2.1,
    fun i a => t.1 ▸ go_join a, fun a b => by rw [nil (fun c => a c.1) b], ?_⟩
  · rw [more_nil]; dsimp only; rw [ge]; exact t.2.1
  · dsimp only; rw [ge]; exact t.2.2.1
  · have em : (s.1.go (keys s) x).2.md = s.1.md := by rw [ge]
    dsimp only; rw [em]
    by_cases nt : r.1.Turn x
    · refine .inr ⟨nt.1, nt.2.1, ?_, byContradiction fun a => c ⟨nt, a⟩⟩
      rcases mc with ⟨a, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact absurd (l1 ▸ nt) a
      · rfl
      · rfl
    · refine .inl ⟨by rw [same nt, l1], by rw [same nt, l2], fun a b i => ?_⟩
      rw [nil nt b]; exact Nat.lt_of_not_le fun z => nt ⟨a, b, i, z⟩
  · dsimp only; rw [ge]; exact t.2.1
  · split at h
    · rename_i a cs f e
      obtain ⟨i, z, rfl, _⟩ := go_pass e
      exact .inr ⟨a, cs, f, i, z, e, rfl, h⟩
    · rename_i np
      exact .inl ⟨fun ⟨a, cs, f, e⟩ => np a cs f e, supp_pure h⟩

theorem mem_side {i} (a : i ∈ m.1.side) : i ∈ (if m.1.R.kind = .reshare then m.1.R.N else m.1.R.S) ∧ i ∈ m.1.R.hon m.1.R.places := by
  obtain ⟨b, c⟩ := PE.mem_hon.1 a
  refine ⟨b, PE.mem_hon.2 ⟨?_, c⟩⟩
  split at b
  · exact List.mem_append_right _ b
  · exact List.mem_append_left _ b
/-- The state m' after the pass of i on cs with the output o. -/
theorem RunOk.passed {m' : VS} {i o cs f z} (H : RunOk g v n m) (sp : ∀ i p k d, g.Stored n i p k d → ∃ cs, g.Passed n i cs)
    (al : m.1.All) (si : i ∈ m.1.side) (e : m'.1.R = m.1.R ∧ m'.1.t = m.1.t ∧ m'.1.md = m.1.md ∧ m'.2.key = m.2.key)
    (old : m' = m ∨ ¬ ∃ i cs, g.Passed n i cs) (md : m.1.R.kind = .reshare → m'.1.cs.isSome → m.1.md = some true)
    (low : ∀ i, (∀ u, u < pv → (m'.2.W i).p u = 0) ∧ (∀ u, (m'.2.W i).q u = 0) ∧ (m.1.R.kind ≠ .batch → m'.2.W i = .zero))
    (now : m.1.md = some false ∨ o = outV m' i ∧ if m.1.R.kind = .reshare then m'.1.cs.isSome ∧
      FitS m.1.R.f' news' (fun c => (stored .reshare (m'.2.O c) (cs.getD 2 .nil).sum).sec) m'.2.κ else m'.1.cs = some (cs.take (m.1.R.k + 6))) :
    RunOk ((.reply n i z, .out (.pass Vec.nil.sec cs f)) :: g) { v with out := upd2 v.out n i o } n m' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have up : ∀ {j}, (∃ s, g.Joined n j s) → ∃ s, VH.Joined ((.reply n i z, .out (.pass Vec.nil.sec cs f)) :: g) n j s :=
    fun ⟨s, a⟩ => ⟨s, joined_cons.2 (.inr a)⟩
  refine ⟨fun j a => up (H.join j (e2 ▸ a)), fun j s a => e4 ▸ H.key j s ((joined_cons.1 a).resolve_left fun ⟨_, _, c⟩ => nomatch c),
    fun _ j a => up (H.join j (al j (e1 ▸ a))), by rw [e1, e3]; exact ⟨H.md.1, md⟩, by rw [e1, e2, e3]; exact H.short,
    fun _ => ⟨i, cs, passed_cons.2 (.inl ⟨_, _, _, rfl, rfl⟩)⟩, fun j c a => ?_, by rw [e1]; exact low, fun j p k d a => ?_⟩
  · rcases passed_cons.1 a with ⟨_, _, _, b, d⟩ | b
    · cases b; cases d
      rw [e1, e3]
      exact ⟨(mem_side si).1, up (H.join _ (al _ (mem_side si).2)), now.imp_right fun w => ⟨(upd2_self ..).trans w.1, w.2⟩⟩
    · obtain rfl := old.resolve_right fun w => w ⟨j, c, b⟩
      obtain ⟨b1, b2, b3⟩ := H.pass j c b
      refine ⟨b1, up b2, now.elim .inl fun w => b3.imp_right fun u => ⟨?_, u.2⟩⟩
      by_cases q : j = i
      · subst q; exact (upd2_self ..).trans w.1
      · exact (upd2_ne _ _ fun c => q c.2).trans u.1
  · have a := (stored_cons.1 a).resolve_left nofun
    obtain rfl := old.resolve_right fun w => w ⟨j, sp j p k d a⟩
    exact H.store j p k d a
theorem fixed_low (c d u i) : (∀ a, a < pv → ((fixed m c d u).2.W i).p a = 0) ∧ (∀ a, ((fixed m c d u).2.W i).q a = 0) ∧
    (m.1.R.kind ≠ .batch → (fixed m c d u).2.W i = .zero) := by
  simp only [fixed]
  split
  · rename_i k
    refine ⟨fun a l => ?_, fun a => ?_, fun z => absurd k z⟩
    · have z : ∀ s G, privAt s G i a = 0 := fun s G => by unfold privAt; exact if_pos l
      simp only [Sec.add, LR.own, Par.priv, z, ite_self]; grind
    · simp only [Sec.add, LR.own, Par.priv]; grind
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem RunOk.pass_step {i a cs f y} (H : RunOk g v n m) (sp : ∀ i p k d, g.Stored n i p k d → ∃ cs, g.Passed n i cs)
    (h : (passV law m i a cs f).Supp y) (z) : ∃ o f', y.1 = .pass o cs f' ∧ y.2.1.R = m.1.R ∧
      (m.1.R.kind ≠ .reshare → (∃ c, g.Passed n i c) → o = v.out n i) ∧
      RunOk ((.reply n i z, .out (.pass Vec.nil.sec cs f')) :: g) { v with out := upd2 v.out n i o } n y.2 := by
  unfold passV at h
  dsimp only at h
  split at h
  · exact (supp_zero h).elim
  rename_i c
  obtain ⟨al, si⟩ := Classical.not_not.1 c
  have none : m.1.md ≠ some false → ¬ m.1.cs.isSome → ¬ ∃ i cs, g.Passed n i cs := fun b d ⟨j, c, p⟩ => by
    have := ((H.pass j c p).2.2.resolve_left b).2
    split at this
    · exact d this.1
    · rw [this] at d; exact d rfl
  split at h
  · rename_i k
    split at h
    · rename_i b
      rw [supp_pure h]
      exact ⟨a, f, rfl, rfl, fun z => absurd k z, H.passed sp al si ⟨rfl, rfl, rfl, rfl⟩ (.inl rfl) H.md.2 H.low (.inl b)⟩
    split at h
    · exact (supp_zero h).elim
    rename_i b1 b2
    have t : m.1.md = some true := by
      cases e : m.1.md with
      | none => exact absurd e b2
      | some b => cases b; exact absurd e b1; rfl
    obtain ⟨s', h1, h2⟩ := supp_bind h
    split at h2
    case isFalse => exact (supp_zero h2).elim
    rename_i ft
    rw [supp_pure h2]
    split at h1
    · rename_i q
      obtain rfl := supp_pure h1
      exact ⟨_, f, rfl, rfl, fun z => absurd k z, H.passed sp al si ⟨rfl, rfl, rfl, rfl⟩ (.inl rfl) H.md.2 H.low
        (.inr ⟨(if_pos k).symm, by rw [if_pos k]; exact ⟨q, ft⟩⟩)⟩
    · rename_i q
      obtain ⟨u, -, rfl⟩ := supp_map h1
      exact ⟨_, f, rfl, rfl, fun z => absurd k z, H.passed sp al si ⟨rfl, rfl, rfl, rfl⟩ (.inr (none b1 q)) (fun _ _ => t) H.low
        (.inr ⟨(if_pos k).symm, by rw [if_pos k]; exact ⟨rfl, ft⟩⟩)⟩
  · rename_i k
    have b : m.1.md ≠ some false := by rw [H.md.1 k]; nofun
    obtain ⟨s', h1, rfl⟩ := supp_map h
    split at h1
    · rename_i c0 q
      split at h1
      case isFalse => exact (supp_zero h1).elim
      rename_i w
      obtain rfl := supp_pure h1
      exact ⟨_, _, rfl, rfl, fun _ ⟨c, p⟩ => ((((H.pass i c p).2.2.resolve_left b).1).trans (if_neg k)).symm,
        H.passed sp al si ⟨rfl, rfl, rfl, rfl⟩ (.inl rfl) H.md.2 H.low (.inr ⟨(if_neg k).symm, by rw [if_neg k, q, w]⟩)⟩
    · rename_i q
      have nn := none b (by rw [q]; nofun)
      split at h1
      case isFalse => exact (supp_zero h1).elim
      obtain ⟨d, -, h1⟩ := supp_bind h1
      obtain ⟨u, -, rfl⟩ := supp_map h1
      exact ⟨_, _, rfl, rfl, fun _ p => absurd ⟨i, p⟩ nn, H.passed sp al si ⟨rfl, rfl, rfl, rfl⟩ (.inr nn) (fun z => absurd z k)
        (fixed_low _ _ _) (.inr ⟨(if_neg k).symm, by rw [if_neg k]; rfl⟩)⟩

end E2E.AB
