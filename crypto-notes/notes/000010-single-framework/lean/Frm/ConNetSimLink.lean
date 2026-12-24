import Frm.ConNetSimFront
namespace Frm.Con
open Classical Lean.Grind Frm.Sig
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY} {early : Bool} {P : Pol Pt} {f : V → Y}
  {F : Front Pt In Y} {kk : Sess Pt In → Pt → X} {pre : Nat → V} {gv : List Pt} {ap : List (Appr Pt In)}
  {i : Pt} {s : Sess Pt In} {L : Pt → Nat} {st : Sess Pt In → Pt → Stage Pt Y} {kc : Sess Pt In → Pt → X}

/-- A step of party i in s that keeps every own number keeps the genuine lists. -/
theorem gen_keep {F' : Front Pt In Y} {g} (e : ∀ s' j, F'.st s' j = if s' = s ∧ j = i then g else F.st s' j)
    (o : g.own i = (F.st s i).own i) (s' L') : F'.Genuine P s' L' ↔ F.Genuine P s' L' := by
  have : ∀ j, (F'.st s' j).own j = (F.st s' j).own j := fun j => by
    rw [e]; split
    · next x => rw [x.1, x.2]; exact o
    · rfl
  simp only [Front.Genuine, this]
/-- Party i moves to a stage g before the opening, and cr does not move. -/
theorem LI.quiet (h : LI P f F kk pre st kc) {F' : Front Pt In Y} {g} (e : ∀ s' j, F'.st s' j = if s' = s ∧ j = i then g else F.st s' j)
    (g0 : g.opn = false) (c0 : (F.st s i).opn = false) (ln : F.cs.length ≤ F'.cs.length)
    (gn : ∀ s' j L', (F.st s' j).lst = some L' → F'.Genuine P s' L' → F.Genuine P s' L') : LI P f F' kk pre st kc := by
  refine ⟨fun s' j L' a b c => ?_, fun s' j L' a c => ?_, fun s' j L' a => ?_, fun s' L' => (h.one s' L').imp id
    fun ⟨d, a, b⟩ => ⟨d, a, fun j hj => ⟨(b j hj).1, Nat.lt_of_lt_of_le (b j hj).2 ln⟩⟩⟩
  · rw [e] at a b; split at b
    · rw [g0] at b; cases b
    · next x => rw [if_neg x] at a; exact h.op _ _ _ a b (gn _ _ _ a c)
  · rw [e] at a; split at a
    · rw [a] at g0; cases g0
    · exact h.sh _ _ _ a (gn _ j _ (by rw [a]; rfl) c)
  · have := h.back _ _ _ a
    rw [e, if_neg fun x => by rw [x.1, x.2, c0] at this; cases this]; exact this
theorem LI.begin (h : LI P f F kk pre st kc) (hf : FI S early P f F kk pre gv ap) (c0 : F.st s i = .idle) :
    LI P f (F.begin i s) kk pre st kc := by
  have e : ∀ s' j, (F.begin i s).st s' j = if s' = s ∧ j = i then .com () F.cs.length else F.st s' j := st_to F i s _
  refine h.quiet e rfl (by rw [c0]; rfl) (by simp [Front.begin]) fun s' j L' a c j' hj => ?_
  have := c j' hj
  rw [e] at this; split at this
  · have l := (hf.lab _ _ _ a).lt (hon_mem.1 hj).1
    have : F.cs.length = L' j' := Option.some.inj this
    omega
  · exact this
theorem LI.list (h : LI P f F kk pre st kc) (c0 : F.st s i = .com () (L i)) : LI P f (F.list i s L) kk pre st kc := by
  have e : ∀ s' j, (F.list i s L).st s' j = if s' = s ∧ j = i then .listed () L else F.st s' j := st_to F i s _
  exact h.quiet e rfl (by rw [c0]; rfl) (Nat.le_refl _) fun s' j L' _ c => (gen_keep e (by rw [c0]; rfl) s' L').1 c
theorem LI.fake (h : LI P f F kk pre st kc) (c0 : F.st s i = .listed () L) (c : ¬ F.Genuine P s L) (y : Y) (k : X) :
    LI P f (F.show i s L y) (put kk s (put (kk s) i k)) pre st kc := by
  have e : ∀ s' j, (F.show i s L y).st s' j = if s' = s ∧ j = i then .shown () L else F.st s' j := st_to F i s _
  have gk := gen_keep (P := P) e (by rw [c0]; rfl)
  refine ⟨fun s' j L' a b g => ?_, fun s' j L' a g => ?_, fun s' j L' a => ?_, fun s' L' => (h.one s' L').imp id
    fun ⟨d, a, b⟩ => ⟨d, a, fun j hj => ⟨(b j hj).1, by simpa [Front.show] using (b j hj).2⟩⟩⟩
  · rw [e] at a b; split at a
    · next x => cases a; exact absurd (x.1 ▸ (gk _ _).1 g) c
    · next x => rw [if_neg x] at b; rw [put2, if_neg x]; exact h.op _ _ _ a b ((gk _ _).1 g)
  · rw [e] at a; split at a
    · next x => cases a; exact absurd (x.1 ▸ (gk _ _).1 g) c
    · exact h.sh _ _ _ a ((gk _ _).1 g)
  · rw [e]; split
    · rfl
    · exact h.back _ _ _ a
/-- All honest members begin the session of cr for s and L and take the extracted list. -/
theorem LI.setup (h : LI P f F kk pre st kc) (lb : F.Labels s L) {st' : Sess Pt In → Pt → Stage Pt Y}
    (e : ∀ s' j, st' s' j = if s' = sub s L ∧ j ∈ hon P s.2.1 ∧ (st s' j = .idle ∨ st s' j = .com) then .listed fun j => f (pre (L j))
      else st s' j) :
    LI P f F kk pre st' kc ∧ ∃ d, ∀ j ∈ hon P s.2.1, (st' (sub s L) j).list = some d := by
  have keep : ∀ s' j, (st s' j).list ≠ none → st' s' j = st s' j := fun s' j a => by
    rw [e, if_neg fun x => a (by rcases x.2.2 with y | y <;> rw [y] <;> rfl)]
  have ko : ∀ s' j, (st s' j).open = true → st' s' j = st s' j := fun s' j a => keep s' j (by cases z : st s' j <;> simp_all [Stage.open, Stage.list])
  have one : ∀ s' L', sub s' L' = sub s L → ∃ d, (∀ j ∈ hon P s'.2.1, (st' (sub s' L') j).list = some d) ∧
      ∀ j ∈ bad P s'.2.1, d j = f (pre (L' j)) ∧ L' j < F.cs.length := fun s' L' z => by
    rcases h.one s' L' with a | ⟨d, a, b⟩
    · obtain ⟨rfl, w⟩ := sub_inj z
      refine ⟨fun j => f (pre (L j)), fun j hj => by rw [e, if_pos ⟨z, hj, .inl (a j hj)⟩]; rfl, fun j hj => ?_⟩
      rw [w j (bad_mem.1 hj).1]; exact ⟨rfl, lb.lt (bad_mem.1 hj).1⟩
    · exact ⟨d, fun j hj => by rw [keep _ _ (by rw [a j hj]; nofun)]; exact a j hj, b⟩
  refine ⟨⟨fun s' j L' a b g => ?_, fun s' j L' a g => ?_, fun s' j L' a => h.back s' j L' ?_, fun s' L' => ?_⟩,
    let ⟨d, a, _⟩ := one s L rfl; ⟨d, a⟩⟩
  · have := h.op _ _ _ a b g; rw [ko _ _ this.1]; exact this
  · obtain ⟨d, z⟩ := h.sh _ _ _ a g; exact ⟨d, by rw [ko _ _ (by rw [z]; rfl)]; exact z⟩
  · rw [e] at a; split at a
    · cases a
    · exact a
  · by_cases z : sub s' L' = sub s L
    · exact .inr (one s' L' z)
    · simp only [e, z, false_and, if_false]; exact h.one s' L'
/-- Party i moves to an open stage g with the list L, and cr moves it to the open stage g' with the same list of images. -/
theorem LI.loud (h : LI P f F kk pre st kc) {F' : Front Pt In Y} {g g' kk' kc' st'}
    (e : ∀ s' j, F'.st s' j = if s' = s ∧ j = i then g else F.st s' j) (o : g.own i = (F.st s i).own i) (gl : g.lst = some L)
    (go : g.opn = true) (ln : F'.cs.length = F.cs.length)
    (e' : ∀ s' j, st' s' j = if s' = sub s L ∧ j = i then g' else st s' j) (o' : g'.open = true) (l' : g'.list = (st (sub s L) i).list)
    (n' : g'.list ≠ none) (sh : g = .shown () L → ∃ d, g' = .shown d) (k0 : kc' (sub s L) i = kk' s i)
    (k1 : ∀ s' j, ¬ (s' = s ∧ j = i) → kk' s' j = kk s' j) (k2 : ∀ s' j, ¬ (s' = sub s L ∧ j = i) → kc' s' j = kc s' j) :
    LI P f F' kk' pre st' kc' := by
  have gk := gen_keep (P := P) e o
  have ne : ∀ {s' j L'}, ¬ (s' = s ∧ j = i) → ¬ (sub s' L' = sub s L ∧ j = i) := fun x y => x ⟨(sub_inj y.1).1, y.2⟩
  refine ⟨fun s' j L' a b c => ?_, fun s' j L' a c => ?_, fun s' j L' a => ?_, fun s' L' => ?_⟩
  · rw [e] at a b; split at a
    · next x => rw [gl] at a; cases a; rw [x.1, x.2, e', if_pos ⟨rfl, rfl⟩]; exact ⟨o', k0⟩
    · next x => rw [if_neg x] at b; rw [e', if_neg (ne x), k1 _ _ x, k2 _ _ (ne x)]; exact h.op _ _ _ a b ((gk _ _).1 c)
  · rw [e] at a; split at a
    · next x => rw [a] at gl; cases gl; rw [x.1, x.2, e', if_pos ⟨rfl, rfl⟩]; exact sh a
    · next x => rw [e', if_neg (ne x)]; exact h.sh _ _ _ a ((gk _ _).1 c)
  · rw [e]; split
    · exact go
    · next x => rw [e', if_neg (ne x)] at a; exact h.back _ _ _ a
  · have ls : ∀ j, (st' (sub s' L') j).list = (st (sub s' L') j).list := fun j => by
      rw [e']; split
      · next x => rw [x.1, x.2]; exact l'
      · rfl
    rcases h.one s' L' with a | ⟨d, a, b⟩
    · refine .inl fun j hj => ?_
      rw [e', if_neg fun x => n' (by rw [l', ← x.1, ← x.2, a j hj]; rfl)]; exact a j hj
    · exact .inr ⟨d, fun j hj => (ls j).trans (a j hj), ln ▸ b⟩

end Frm.Con
