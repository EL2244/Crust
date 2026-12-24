import Coordinator.CRead
/-! The calls after a dispute, and keys with one fingerprint. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Fields Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)}
  {R : Option SP → Lang.Store → Prop} {p : Plaint} {c : Case} {o : Ops}

theorem cs_flat (b : Bytes) : ∀ g, (tab g fun v => cut b (64 * v) 64).flatten = b.take (64 * g)
  | 0 => rfl
  | g + 1 => by rw [JPf.tab_snoc, List.flatten_append, cs_flat b g, Nat.mul_succ, List.take_add]; simp [cut]
theorem cs_take {b : Bytes} (h : IsBytes b) (n : Nat) : IsBytes (b.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem cs_getD (b : Octets) (n : Nat) : b.nat.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : b.nat[n]? with
  | none => decide
  | some v => exact st_isBytes_nat b v (List.mem_of_getElem? e)
theorem rowd_eq {O : Lang.Oracle} (T : Tied O o) (h : c.Reads p.inp.nat p.file.nat) (e : c.N = (W p.d).N) (l : p.ans.length = 96 * (c.N - 1)) :
    Lang.stream O .cshake (p.rowd W) 64 = bytesOf (pubH o (.rowd c.name (pl c.i) (tab (c.N - 1) fun v => cut p.ans.nat (64 * v) 64))) := by
  obtain ⟨a1, -, a3, -⟩ := reads_facts (W := W) h
  have k : Wf (.pub (.rowd c.name (pl c.i) (tab (c.N - 1) fun v => cut p.ans.nat (64 * v) 64))) := fun z hz => by
    obtain ⟨v, m, rfl⟩ := List.mem_map.1 hz
    have := List.mem_range.1 m
    exact ⟨by rw [cut, List.length_take, List.length_drop, Octets.nat, List.length_map]; omega, Hon.ib_cut (st_isBytes_nat _) _ _⟩
  rw [pubH, ← JPf.Tied.y T k rfl, Plaint.rowd, a1, a3, ← e]
  refine congrArg (fun z => Lang.stream O .cshake z 64) ?_
  simp only [input, encPub, cs_flat, pl_val (Nat.lt_of_lt_of_le h.2.2.2.2.2.1 h.2.2.2.2.1), List.cons_append, List.nil_append,
    show Moulin.le 2 0 = [0, 0] from rfl]
theorem rest_gives (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω R w s t b gs fs u)
    (z : Stage Unit) (hz : ∀ l ∈ z.good, l < 256) : ∃ v, (v = true → Shown (opsOf Ω E) W fs p.d p.st) ∧ Gives (oracleOf Ω E pad) (restJ code W p w z)
      (decide (LostJ W p w z v (ansAt (opsOf Ω E) W fs (p.d, p.i) p.first) (z.good.countP fun l =>
        ansAt (opsOf Ω E) W fs (p.d, l) (p.ask W (Lang.stream (oracleOf Ω E pad) .cshake (p.rowd W) 64) l) = [0])), z.phaseCoord.1) := by
  have bn : IsBytes p.name := cs_take (st_isBytes_nat _) _
  have bi : p.i < 256 := cs_getD ..
  obtain ⟨v, g1, k⟩ := shows_gives hR hE hp h p.d (z := p.st) (cs_take (st_isBytes_nat _) _)
  have g2 := (hearAt_gives hR hE hp h (p.d, p.i) (a := p.first) (Hon.ib_app bn (Hon.ib_cons bi (by
    split
    · exact Hon.ib_cons (by decide) Hon.ib_nil
    · exact Hon.ib_cons (by decide) (st_isBytes_nat _))))).1
  have g3 := Lang.hash_gives (oracleOf Ω E pad) .cshake (p.rowd W) 64
  have bd := Lang.stream_lt (oracleOf Ω E pad) .cshake (p.rowd W) 64
  generalize Lang.stream (oracleOf Ω E pad) .cshake (p.rowd W) 64 = dg at g3 bd ⊢
  have g4 := Orc.gives_mapM z.good fun l hl => (hearAt_gives hR hE hp h (p.d, l) (a := p.ask W dg l) (Hon.ib_app (Hon.ib_app (Hon.ib_app bn
    (Hon.ib_cons (hz l hl) (Hon.ib_cons (by decide) (Hon.ib_cons bi (Hon.ib_cons (hz l hl) Hon.ib_nil))))) bd) (Hon.ib_cut (st_isBytes_nat _) _ _))).1
  have g := g4.map fun no => (decide (LostJ W p w z v (ansAt (opsOf Ω E) W fs (p.d, p.i) p.first) (no.countP (·.1 = [0]))), z.phaseCoord.1)
  rw [List.countP_map] at g
  exact ⟨v, k, g1.bind (g2.bind (g3.bind g))⟩
/-- Two keys with one fingerprint clash. -/
theorem ghostJ_clash (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (r : c.Reads p.inp.nat p.file.nat) (g : Headed W p) {st x} {y : Bool × Bytes}
    (e : c.st = some st) (f : fileAt fs (p.d, c.i) (bytesOf c.name) = some x) (a : Printed (opsOf Ω E) (cut y.2 192 64) st)
    (a' : Printed (opsOf Ω E) (x.pk st.j) st) (ne : cut y.2 192 64 ≠ x.pk st.j) : Clash Ω (asks Ω (ghostJ W p w y)) := by
  obtain ⟨a1, a2, a3, a4, -, a6, -, a8⟩ := reads_facts (W := W) r
  have n1 : ¬ p.inp.length = 1 := fun z => nomatch e.symm.trans (a4.1 z)
  obtain ⟨-, -, -, -, hN, li, q⟩ := r
  rw [e] at q
  obtain ⟨-, -, -, q1, q2, q3, q4, -⟩ := q
  have ei : p.inp.nat.getD 65 0 = st.i.val := by rw [q2, ← a3, Plaint.i, if_neg n1]
  have ej : p.inp.nat.getD 66 0 = st.j.val := by
    have := (a6 st e).1
    rw [Plaint.j, List.getD_eq_getElem?_getD] at this
    rw [List.getD_eq_getElem?_getD]
    cases z : p.inp.nat[66]? with
    | none => rw [z] at this; exact absurd this (by show 128 ≠ _; omega)
    | some v => rw [z] at this; exact this
  obtain ⟨hon, ok, -⟩ := fileAt_ok h f
  have ef : fileAt fs (p.d, c.i) p.file.nat = some x := by
    rw [← f, fileAt, fileAt, ← a1, Plaint.name, List.take_take, Nat.min_self]
  have ek : keyTo (fileSec W (party (p.d, c.i)) x) st.j.val = x.pk st.j :=
    keyTo_file ok (l := ⟨st.j.val, by omega⟩) ((comAt_val W p.d).symm ▸ (a8 g).2 ▸ q3) fun z =>
      q4 (Fin.ext (((congrArg Fin.val z).trans (st_party_val hW hon.1)).trans q2.symm))
  unfold ghostJ
  simp only [ei, ej, a2, show ∀ j : Place, Fin.ofNat 256 j.val = j from pl_self]
  rw [q2, input_eq h, ef, Option.map_some, Option.getD_some, ek, ← q1]
  unfold Printed Spec.runHash derive at a a'
  generalize cut y.2 192 64 = k at a ne ⊢
  generalize x.pk st.j = k' at a' ne ⊢
  obtain ⟨Ω', u1, u2⟩ := asks_then Ω ([k, k'].map fun k => .ro (.key k (.run st.name (lo st.i st.j) (hi st.i st.j)))) _ _
  rw [u2]
  obtain ⟨_, -, u3⟩ := asks_then Ω ([k, k'].map fun k => .ro (.key ((Ω' (.ro (.key k (.run st.name (lo st.i st.j) (hi st.i st.j))))).take 64)
    (.rkHash st.name (lo st.i st.j) (hi st.i st.j)))) (fun _ => .ret ()) _
  rw [u3]
  simp only [List.map_cons, List.map_nil] at u1 ⊢
  rw [u1 _ (.inl List.mem_cons_self), u1 _ (.inl (List.mem_cons_of_mem _ List.mem_cons_self))]
  by_cases z : (Ω (.ro (.key k (.run st.name (lo st.i st.j) (hi st.i st.j))))).take 64 =
      (Ω (.ro (.key k' (.run st.name (lo st.i st.j) (hi st.i st.j))))).take 64
  · exact ⟨_, List.mem_cons_self, .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun v => ne (by injection v with v; injection v),
      .inl z⟩⟩
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, .inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
      fun v => z (by injection v with v; injection v), .inl (a.symm.trans a')⟩⟩
end Threshold.Moulin.Out.C
