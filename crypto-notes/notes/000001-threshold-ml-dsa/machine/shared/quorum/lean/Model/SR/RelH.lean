import Model.SR.RelB
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

/-- The value that st names under the key n is fixed, and is not tau. -/
def Differs (x : SB K) (n : KN K) (st : Claim) : Prop := isVal n = false → ∃ z : Big, match st.ty with
  | .view y w => st.tau ≠ z.take 64 ∧
      ((∃ u, look x.1.priv (n, .vtag st.j st.i y w) = some u ∧ ans x.1 (.val (u.take 64)) (.thash y st.j st.i) = some z) ∨
       (.der n (.vtag st.j st.i y w) ∈ x.1.names ∧ look x.1.priv (.der n (.vtag st.j st.i y w), .thash y st.j st.i) = some z))
  | .echo th nm v => st.tau ≠ z.take 32 ∧ seenAt x.1 n (.echo nm st.j st.i th v) = some z
  | .run rid => st.tau ≠ z.take 192 ∧
      look x.1.priv (.der n (.run rid (lo st.i st.j) (hi st.i st.j)), .rkHash rid (lo st.i st.j) (hi st.i st.j)) = some z
  | .term rid p h v => readTen st.tau ≠ termIn z st.i st.j p h v ∧ look x.1.priv (n, .late rid (lo st.i st.j) (hi st.i st.j) false) = some z
/-- A note on an honest party rests on a claim that it has made, or on a row. -/
def Rests (c : Cx) (s : RWorld K) (x : SB K) (cx : Y) (who : Id) : Prop :=
  ∃ d name dg, Hs x (.ctx d name dg) cx ∧ ∀ w : Fin 128, oldId w = who → (c.U.com d).bad w = false →
    (∃ D ∈ s.disk (d, w), ∃ st, D.name = name ∧ Hs x (.claim st) dg ∧ D.pk st.j < x.1.names.length ∧ Differs x (x.1.name (D.pk st.j)) st) ∨
    ∃ nm me fps, Hs x (.rowd nm me fps) dg
/-- Tags under the name acc: notes, and tickets on false terms. -/
def Noted (c : Cx) (s : RWorld K) (x : SB K) (k : KN K) (i j : Id) (th : Y) (v : Vec) : Prop :=
  (∃ who, (.echo .acc i j th v : KCall K) = noteCall th i j who ∧ Rests c s x th who) ∨
  ∃ l p h ys z, (.echo .acc i j th v : KCall K) = ticketCall th i l p h ys ∧ p < 32 ∧ h < 3 ∧
    look x.1.priv (k, .late th (lo i l) (hi i l) false) = some z ∧ ys.tail ≠ termIn z i l p h (ys.headD 0)
theorem Noted.mono {c : Cx} {s s' : RWorld K} {x y : SB K} {k i j th v} (h : Noted c s x k i j th v)
    (e : ∀ p, ∀ d ∈ s.disk p, d ∈ s'.disk p) (g : Grow x y) : Noted c s' y k i j th v := by
  have hs : ∀ {q a}, Hs x q a → Hs y q a := fun ⟨z, a, b⟩ => ⟨z, g.ro _ _ a, b⟩
  obtain ⟨l, nm⟩ := g.names
  rcases h with ⟨who, a, d, name, dg, b, f⟩ | ⟨l, p, h, ys, z, a, b, c, d, f⟩
  · refine .inl ⟨who, a, d, name, dg, hs b, fun w u t => (f w u t).imp ?_ fun ⟨_, _, _, r⟩ => ⟨_, _, _, hs r⟩⟩
    rintro ⟨D, m, st, r1, r2, r3, r4⟩
    have q : y.1.name (D.pk st.j) = x.1.name (D.pk st.j) := by
      simp only [ISt.name, nm, List.getD_eq_getElem?_getD, List.getElem?_append_left r3]
    refine ⟨D, e _ _ m, st, r1, hs r2, by rw [nm, List.length_append]; omega, fun o => ?_⟩
    rw [q] at o ⊢
    obtain ⟨z, r⟩ := r4 o
    refine ⟨z, ?_⟩
    revert r; split <;> intro r
    · exact ⟨r.1, r.2.imp (fun ⟨u, a, b⟩ => ⟨u, g.priv _ _ a, (g.ans _ _ _ b).1⟩)
        fun ⟨a, b⟩ => ⟨by rw [nm]; exact List.mem_append_left _ a, g.priv _ _ b⟩⟩
    · exact ⟨r.1, g.early _ _ _ rfl o r.2⟩
    · exact ⟨r.1, g.priv _ _ r.2⟩
    · exact ⟨r.1, g.priv _ _ r.2⟩
  · exact .inr ⟨l, p, h, ys, z, a, b, c, g.priv _ _ d, f⟩

end E2E.SR
