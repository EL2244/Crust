import Model.AB.Truth
/-! The link after an entry or a string. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
open E2E.PB.Rf (Sure Ext Kept kept_sub covers_mono formed_cases at_some at_none same_msg rows_snd flatP_len map_some_inj)
namespace Fm
structure PhL (σ : SE) (hu he : VH) (p : StH) : Prop where
  phs : ∀ φ ∈ p.phs, ∃ n, σ.blk n = some φ.b ∧ PhAt he φ n
  one : ∀ (u u' : Nat) φ φ', p.phs[u]? = some φ → p.phs[u']? = some φ' → φ.b = φ'.b → φ.I = φ'.I → u = u'
  cov : ∀ n b, σ.blk n = some b → ∀ i w v, hu.Formed n i w v → Covers [n] p n b v w
  msgs : p.msgs = (p.phs.map (·.M)).reverse
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ τ' : Tb} {hu he : VH} {p : StH}
theorem fc {g : VH} {x : VQ × VA} {n i w v} (a : g.Formed n i w v) : VH.Formed (x :: g) n i w v := List.mem_cons_of_mem _ a
theorem PhL.self (A : At c h s σ z τ) : PhL σ (flat h) (flat h) z.1.h := ⟨A.f.phs, A.f.one, A.f.cov, A.f.msgs⟩
theorem PhL.next (A : At c h s σ z τ) (x : VQ × VA) : PhL σ (flat h) (x :: flat h) z.1.h :=
  ⟨fun φ m => let ⟨n, a, ⟨i, v, b⟩, d⟩ := A.f.phs φ m
    ⟨n, a, ⟨i, v, fc b⟩, fun y e => let ⟨i, st, L, v, f, q⟩ := d y e; ⟨i, st, L, v, fc f, q⟩⟩, A.f.one, A.f.cov, A.f.msgs⟩
theorem PhL.phAt (L : PhL σ hu he p) (A : At c h s σ z τ) {n b φ} (bk : σ.blk n = some b) (m : φ ∈ p.phs) (e : φ.b = b) : PhAt he φ n := by
  obtain ⟨n', a, d⟩ := L.phs φ m
  cases (A.r.blk n b bk).2.2 n' (e ▸ a)
  exact d
theorem PhL.has (L : PhL σ hu he p) {b I q} (a : HasPh p b I q) : ∃ φ u, p.at b I = some (φ, u) ∧ q φ := by
  obtain ⟨φ, m, e1, e2, e3⟩ := a
  cases q : p.at b I with
  | none => exact absurd e2 (at_none q φ m e1)
  | some y =>
    obtain ⟨φ', u'⟩ := y
    obtain ⟨u, hu⟩ := List.getElem?_of_mem m
    obtain ⟨a1, a2, a3⟩ := at_some q
    cases L.one _ _ _ _ a1 hu (a2.trans e1.symm) (a3.trans e2.symm)
    cases Option.some.inj (a1.symm.trans hu)
    exact ⟨_, _, rfl, e3⟩
theorem PhL.set (L : PhL σ hu he p) {n u φ y} (a : p.phs[u]? = some φ) (bk : σ.blk n = some φ.b) (q : PhAt he { φ with y := some y } n) :
    PhL σ hu he { p with phs := p.phs.set u { φ with y := some y } } := by
  have lt := (List.getElem?_eq_some_iff.1 a).1
  have lk : ∀ (t : Nat) χ, (p.phs.set u { φ with y := some y })[t]? = some χ → ∃ χ', p.phs[t]? = some χ' ∧ χ.b = χ'.b ∧ χ.I = χ'.I :=
    fun t χ e => by
      by_cases q : u = t
      · subst q; rw [List.getElem?_set_self lt] at e; cases e; exact ⟨φ, a, rfl, rfl⟩
      · rw [List.getElem?_set_ne q] at e; exact ⟨χ, e, rfl, rfl⟩
  have kp : Kept p { p with phs := p.phs.set u { φ with y := some y } } := fun χ m => by
    obtain ⟨t, ht⟩ := List.getElem?_of_mem m
    by_cases q : u = t
    · subst q; cases Option.some.inj (ht.symm.trans a); exact ⟨_, List.mem_set lt _, rfl, rfl, fun _ => nofun⟩
    · exact ⟨χ, List.mem_of_getElem? ((List.getElem?_set_ne q).trans ht), rfl, rfl, id⟩
  refine ⟨fun χ m => (List.mem_or_eq_of_mem_set m).elim (L.phs χ) fun e => ⟨n, e ▸ bk, e ▸ q⟩, fun t t' χ χ' d d' e e' => ?_,
    fun n' b d i w v f => covers_mono (L.cov n' b d i w v f) (fun _ m => m) kp fun _ m => m, ?_⟩
  · obtain ⟨_, y1, y2, y3⟩ := lk t χ d
    obtain ⟨_, z1, z2, z3⟩ := lk t' χ' d'
    exact L.one t t' _ _ y1 z1 (y2.symm.trans (e.trans z2)) (y3.symm.trans (e'.trans z3))
  · show p.msgs = ((p.phs.set u _).map (·.M)).reverse
    rw [L.msgs, List.map_set]
    congr 1
    refine List.ext_getElem? fun t => ?_
    by_cases q : u = t
    · subst q; rw [List.getElem?_set_self (by simpa using lt), List.getElem?_map, a]; rfl
    · rw [List.getElem?_set_ne q]
theorem PhL.push (L : PhL σ hu he p) {n b I M} (bk : σ.blk n = some b) (new : ∀ φ ∈ p.phs, φ.b = b → φ.I ≠ I) (q : ∃ i v, he.Formed n i (.psi I M) v) :
    PhL σ hu he { p with phs := p.phs ++ [{ b := b, I := I, M := M }], msgs := M :: p.msgs } := by
  refine ⟨fun φ m => ?_, fun u u' φ φ' a a' d d' => ?_, fun n' b' a i' w v' f => covers_mono (L.cov n' b' a i' w v' f) (fun _ m => m)
    (kept_sub fun _ m => List.mem_append_left _ m) fun _ m => m, by simp [L.msgs]⟩
  · rcases List.mem_append.1 m with m | m
    · exact L.phs φ m
    · cases List.mem_singleton.1 m
      exact ⟨n, bk, q, nofun⟩
  · have key : ∀ (u : Nat) (φ : PhH), (p.phs ++ [({ b := b, I := I, M := M } : PhH)])[u]? = some φ →
        p.phs[u]? = some φ ∨ (u = p.phs.length ∧ φ.b = b ∧ φ.I = I) := fun u φ a => by
      by_cases q : u < p.phs.length
      · exact .inl (by rwa [List.getElem?_append_left q] at a)
      · rw [List.getElem?_append_right (by omega)] at a
        have := (List.getElem?_eq_some_iff.1 a).1
        simp only [List.length_singleton] at this
        rw [show u - p.phs.length = 0 by omega] at a
        cases a; exact .inr ⟨by omega, rfl, rfl⟩
    rcases key u φ a with r | r <;> rcases key u' φ' a' with r' | r'
    · exact L.one u u' φ φ' r r' d d'
    · exact absurd (d'.trans r'.2.2) (new φ (List.mem_of_getElem? r) (d.trans r'.2.1))
    · exact absurd (d'.symm.trans r.2.2) (new φ' (List.mem_of_getElem? r') (d.symm.trans r.2.1))
    · omega

def CovK (e : Option (Nat → Fq)) (t : Bool) : What → Prop | .tz .. => e ≠ none | .tee _ => t = true | _ => True
def Cov (σ : SE) (e : Option (Nat → Fq)) (t : Bool) (p : StH) (n : Nat) (v : Vec) (w : What) : Prop :=
  n ∈ σ.lin → CovK e t w ∧ ∀ b, σ.blk n = some b → Covers [n] p n b v w
theorem link_of (A : At c h s σ z τ) {q a M e t} {y : StS} (hq : (∃ n i w, q = .form n i w) ∨ ∃ n i I x, q = .encResp n i I x) (ext : Ext τ τ')
    (he : e = σ.e ∨ σ.e = none ∧ ∃ n ∈ σ.lin, ∃ i ρ d v, VH.Formed ((q, a) :: flat h) n i (.tz ρ d) v ∧ e = some (shiftOf σ.vq d))
    (ht : (t = σ.tied ∧ y.tie = z.1.tie) ∨ t = true ∧ ∃ n ∈ σ.lin, ∃ i V v, VH.Formed ((q, a) :: flat h) n i (.tee V) v ∧ y.tie = some V)
    (hy : y.shs = z.1.shs ∧ y.C = z.1.C ∧ y.rd = z.1.rd ∧ y.h.bats = z.1.h.bats ∧ y.h.kr.w = z.1.h.kr.w)
    (kr : if s.nk ≤ c.j then y.h.kr = {} else ∃ w, y.h.kr = ⟨some w, e, t⟩) (P : PhL σ (flat h) ((q, a) :: flat h) y.h)
    (hc : ∀ n i w v, VH.Formed ((q, a) :: flat h) n i w v → (flat h).Formed n i w v ∨ Cov σ e t y.h n v w) :
    Link c.E c.k c.j ((.q q M, .a a) :: h, s) ({ σ with e := e, tied := t }, (y, z.2)) τ' := by
  refine ⟨A.r.frame A.hs (.inr hq) (he.elim .inr fun x => .inl x.1) hy, show LinkF c.j ((q, a) :: flat h) s _ _ τ' from
    ⟨A.f.out, fun x m => ?_, fun b u m => ?_, kr, fun x n hn i ρ d v f => ?_, fun x ex => ?_, ?_, P.phs, P.one,
      fun n b bk i w v f => (hc _ _ _ _ f).elim (P.cov n b bk i w v) fun r => (r (A.r.blk n b bk).1).2 b bk, P.msgs⟩⟩
  · rcases List.mem_cons.1 m with rfl | m
    · rcases hq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact id
    · exact A.f.live x m
  · rcases List.mem_cons.1 m with r | m
    · rcases hq with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases r
    · exact ext _ _ (A.f.tbl b u m)
  · have x : e = none := x
    exact (hc _ _ _ _ f).elim (A.f.ten (he.elim (fun r => r ▸ x) (·.1)) n hn i ρ d v) fun r => (r hn).1 x
  · have ex : e = some x := ex
    rcases he with r | ⟨-, n, hn, i, ρ, d, v, f, r⟩
    · obtain ⟨n, hn, i, ρ, d, v, f, r'⟩ := A.f.tes x (r ▸ ex)
      exact ⟨n, hn, i, ρ, d, v, fc f, r'⟩
    · exact ⟨n, hn, i, ρ, d, v, f, Option.some.inj (ex.symm.trans r)⟩
  · show if t = true then ∃ n ∈ σ.lin, ∃ i V v, VH.Formed _ n i (.tee V) v ∧ y.tie = some V else ∀ n ∈ σ.lin, ∀ i V v, ¬ VH.Formed _ n i (.tee V) v
    have o := A.f.tie
    rcases ht with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · split
      · next b => rw [if_pos b] at o; obtain ⟨n, hn, i, V, v, f, u⟩ := o; exact ⟨n, hn, i, V, v, fc f, r.trans u⟩
      · next b => rw [if_neg b] at o; exact fun n hn i V v f => (hc _ _ _ _ f).elim (o n hn i V v) fun r => b (r hn).1
    · exact r
theorem cov_form {g : VH} {n i w v e t} (a : Cov σ e t p n v w) (n' i' w' v') (f : VH.Formed ((.form n i w, .vec v) :: g) n' i' w' v') :
    g.Formed n' i' w' v' ∨ Cov σ e t p n' v' w' := by
  rcases formed_cases f with ⟨rfl, rfl, rfl⟩ | f
  · exact .inr a
  · exact .inl f
/-- An entry that moves the phases only. -/
theorem link_form (A : At c h s σ z τ) {n i w v M} (ext : Ext τ τ') (e : p.bats = z.1.h.bats ∧ p.kr = z.1.h.kr)
    (P : PhL σ (flat h) ((.form n i w, .vec v) :: flat h) p) (a : Cov σ σ.e σ.tied p n v w) :
    Link c.E c.k c.j ((.q (.form n i w) M, .a (.vec v)) :: h, s) (σ, ({ z.1 with h := p }, z.2)) τ' :=
  link_of A (y := { z.1 with h := p }) (.inl ⟨_, _, _, rfl⟩) ext (.inl rfl) (.inl ⟨rfl, rfl⟩) ⟨rfl, rfl, rfl, e.1, congrArg (·.w) e.2⟩
    (by show if _ then p.kr = _ else ∃ w, p.kr = _; rw [e.2]; exact A.f.kr) P (cov_form a)
theorem link_encResp (A : At c h s σ z τ) {n i I x a M} (ext : Ext τ τ') :
    Link c.E c.k c.j ((.q (.encResp n i I x) M, .a a) :: h, s) (σ, z) τ' :=
  link_of A (y := z.1) (.inr ⟨_, _, _, _, rfl⟩) ext (.inl rfl) (.inl ⟨rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ A.f.kr (PhL.next A _) fun _ _ _ _ f => by
    rcases List.mem_cons.1 f with e | e
    · cases e
    · exact .inl e
end Fm

end E2E.AB
