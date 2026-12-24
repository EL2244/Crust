import Model.AW.EnDef
import Model.PF2.BlkAt
/-! Runs on tables, and what all steps keep. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab pickPts wShift selOf
variable {α β : Type}

theorem Ran.mono {τ ρ : Tb} (e : Ext τ ρ) {a : α} {T} (h : Ran τ a T) : Ran ρ a T := by
  induction T with
  | ret b => exact h
  | ask x c ih => obtain ⟨y, p, q⟩ := h; exact ⟨y, e x y p, ih y q⟩
  | coin d c ih => obtain ⟨b, q⟩ := h; exact ⟨b, ih b q⟩
theorem lz_supp {τ : Tb} {x r} (h : (lz τ x).Supp r) : Ext τ r.2 ∧ look r.2 x = some r.1 := by
  unfold lz lazy at h; split at h
  · next y e => rw [supp_pure h]; exact ⟨fun _ _ => id, e⟩
  · next e =>
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨fun z v q => ?_, if_pos rfl⟩
    show (if x = z then _ else _) = _
    rw [if_neg fun w => by rw [← w, e] at q; cases q]; exact q
theorem ran_supp {T : Prog Bytes Y α} : ∀ {τ r}, (T.run lz τ).Supp r → Ext τ r.2 ∧ Ran r.2 r.1 T := by
  induction T with
  | ret b => intro τ r h; rw [supp_pure h]; exact ⟨fun _ _ => id, rfl⟩
  | ask x c ih =>
    intro τ r h
    obtain ⟨y, p, q⟩ := supp_bind h
    have a := lz_supp p; have b := ih _ q
    exact ⟨fun z v w => b.1 z v (a.1 z v w), y.1, b.1 _ _ a.2, b.2⟩
  | coin d c ih => intro τ r h; obtain ⟨y, -, q⟩ := supp_bind h; exact ⟨(ih _ q).1, y, (ih _ q).2⟩
/-- No coin, and no point of Lk. -/
def Plain : Prog Bytes Y α → Prop
  | .ret _ => True
  | .ask x c => ¬ Lk x ∧ ∀ y, Plain (c y)
  | .coin .. => False
theorem Plain.off {T : Prog Bytes Y α} (h : Plain T) : Off T := by
  induction T with
  | ret a => trivial
  | ask x c ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d c ih => exact h.elim
theorem Plain.bind {T : Prog Bytes Y α} (h : Plain T) {f : α → Prog Bytes Y β} (e : ∀ a, Plain (f a)) : Plain (T.bind f) := by
  induction T with
  | ret a => exact e a
  | ask x c ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d c ih => exact h.elim
theorem Plain.uniq {T : Prog Bytes Y α} (h : Plain T) {τ a b} (p : Ran τ a T) (q : Ran τ b T) : a = b := by
  induction T with
  | ret c => exact p.symm.trans q
  | ask x c ih => obtain ⟨y, p1, p2⟩ := p; obtain ⟨z, q1, q2⟩ := q; cases p1.symm.trans q1; exact ih y (h.2 y) p2 q2
  | coin d c ih => exact h.elim
theorem plain_all : ∀ {l : List Bytes}, (∀ x ∈ l, ¬ Lk x) → Plain (askAll l)
  | [], _ => trivial
  | x :: l, h => by
    unfold askAll
    exact ⟨h x List.mem_cons_self, fun _ => (plain_all fun z m => h z (List.mem_cons_of_mem _ m)).bind fun _ => trivial⟩
theorem plain_seed (E A μ ψ) : ∀ l, Plain (pickSeed E A μ ψ l)
  | [] => trivial
  | x :: l => by
    unfold pickSeed
    exact ⟨g_off _ _, fun _ => (plain_all fun z m q => Bk.pickPts_len _ _ _ z m q.1).bind fun _ => (plain_seed E A μ ψ l).bind fun _ => trivial⟩
theorem plain_pick (E k) (c : Cx) (sh M I) : Plain (c.pick E k sh M I) :=
  have a := Bk.asks_mu (k.key E sh) M
  ⟨fun q => a.1 q.1, fun y => ⟨fun q => (a.2 y).1 q.1, fun _ => plain_seed ..⟩⟩
theorem off_le {T : Prog Bytes Y α} (h : Off T) {f g : α × Tb → Rat} (one : ∀ x, f x ≤ 1) {τ ρ : Tb} (c : ∀ x, ¬ Lk x → look τ x = look ρ x)
    (e : ∀ a τ' ρ', Ext ρ ρ' → Ran ρ' a T → (∀ x, ¬ Lk x → look τ' x = look ρ' x) → (∀ x, Lk x → look τ' x = look τ x) → f (a, τ') ≤ g (a, ρ')) :
    (T.run lz τ).E f ≤ (T.run lz ρ).E g := by
  rw [E_congr_supp (d := T.run lz ρ) (g := fun x => if Ext ρ x.2 ∧ Ran x.2 x.1 T then g x else 1) fun x hx => (if_pos (ran_supp hx)).symm]
  refine h.le _ _ τ ρ c fun a τ' ρ' p q => ?_
  split
  · next w => exact e a τ' ρ' w.1 w.2 p q
  · exact one _

variable {N : Nat} {E : Env} {k : FKey} {u : Us N} {lt : Lt N} {τ ρ τ' ρ' : Tb} {s s' : SE} {r r' : StS}
theorem lift_get (r : StS) (b : Nat) : (lift lt r).h.bats[b]? = (r.h.bats[b]?).map fun B => onT B (ltAt lt b) := List.getElem?_mapIdx
theorem cx_bat (r : StS) (b) : (cx k u r b).map (·.bat) =
    (r.h.bats[b]?).bind fun B => (r.rd b).map fun x => ⟨pubB B.f B.H fun _ => 0, x.1, x.2.1, x.2.2⟩ := by
  unfold cx; cases r.h.bats[b]? <;> cases r.rd b <;> rfl
theorem cx_keep {b c} (e : cx k u r b = some c) (h1 : r'.h.bats[b]? = r.h.bats[b]?) (h2 : r'.rd b = r.rd b) (h3 : r'.shs[c.m]? = r.shs[c.m]?)
    (h4 : r'.h.kr.w = r.h.kr.w) : cx k u r' b = some c := by
  obtain ⟨a, p, q⟩ := cx_some.1 e
  refine cx_some.2 ⟨h1.trans a, h2.trans p, q.trans ?_⟩
  simp only [StS.full, StS.tru, hidS, h3, h4]
theorem Rel.pairs_eq (h : Rel E k u lt τ s r ρ) (c : ∀ b c, cx k u r b = some c → cx k u r' b = some c)
    (d : ∀ x y, look s.dat x = some y → look s'.dat x = some y) (rd : ∀ b, s'.rd b = (cx k u r' b).map (·.bat)) :
    ∀ e ∈ s.shut, pairs k u lt s' r' e = pairs k u lt s r e := fun e m => by
  obtain ⟨-, x, y, p, q, -⟩ := h.shut e m
  simp only [pairs, p, q, c _ _ p, d _ _ q, SE.key, SE.prv, rd, h.rd]
theorem Rel.tabs (h : Rel E k u lt τ s r ρ) (lk : ∀ x, Lk x → look τ' x = look τ x) (c : ∀ b c, cx k u r b = some c → cx k u r' b = some c)
    (d : ∀ x y, look s.dat x = some y → look s'.dat x = some y) (rd : ∀ b, s'.rd b = (cx k u r' b).map (·.bat)) :
    On τ' (s.shut.flatMap (pairs k u lt s' r')) s.tb ∧ ∀ e ∈ s.shut, e.1.2.2.2 < 8 ∧ ∃ c y, cx k u r' e.1.1 = some c ∧
      look s'.dat (e.1.1, e.1.2.1) = some y ∧ (∀ x ∈ y.L, x.1 < 200) ∧ e.2.length = ((c.txt k lt y e.1).length + 63) / 64 := by
  rw [Al.flatE (h.pairs_eq c d rd)]
  exact ⟨⟨h.on.1, fun x q => (lk x q).trans (h.on.2 x q)⟩, fun e m => let ⟨a, x, y, p, q, w⟩ := h.shut e m; ⟨a, x, y, c _ _ p, d _ _ q, w⟩⟩
/-- A step that leaves phases and strings alone. -/
theorem Rel.next (h : Rel E k u lt τ s r ρ) (e1 : s'.shut = s.shut) (e2 : s'.tb = s.tb) (e3 : s'.dat = s.dat) (e4 : r'.h.phs = r.h.phs)
    (c : ∀ b c, cx k u r b = some c → cx k u r' b = some c) (e : ∀ sh, r.h.kr.e = some sh → r'.h.kr.e = some sh)
    (bats : s'.bats = r'.h.bats.map fun B => pubB B.f B.H fun _ => 0) (rd : ∀ b, s'.rd b = (cx k u r' b).map (·.bat))
    (ok : ∀ b x, r'.rd b = some x → x.1 < r'.shs.length ∧ ∃ B, r'.h.bats[b]? = some B ∧ x.2.2.Ok B) (w : r'.shs ≠ [] → r'.h.kr.w.isSome)
    (C : s'.C = r'.C ∧ s'.ns = r'.shs.length) (f1 : ∀ B ∈ r'.h.bats, 1 ≤ B.f) : Rel E k u lt τ s' r' ρ := by
  have t := h.tabs (τ' := τ) (s' := s') (fun _ _ => rfl) c (fun _ _ q => e3 ▸ q) rd
  have a : ∀ b I, r'.h.at b I = r.h.at b I := fun b I => by unfold StH.at; rw [e4]
  refine ⟨h.off, e1 ▸ e2 ▸ t.1, bats, rd, ok, w, C, e4 ▸ h.shape, fun b I q => e3 ▸ h.new b I (a b I ▸ q), fun b I φ v cs p q => ?_, e1 ▸ t.2, f1⟩
  obtain ⟨x, sh, o, d1, d2, d3, d4⟩ := h.dat b I φ v cs (a b I ▸ p) q
  exact ⟨x, sh, o, c _ _ d1, e3 ▸ d2, e _ d3, d4⟩
theorem Rel.ext (h : Rel E k u lt τ s r ρ) (e : Ext ρ ρ') (off : ∀ x, ¬ Lk x → look τ' x = look ρ' x) (lk : ∀ x, Lk x → look τ' x = look τ x) :
    Rel E k u lt τ' s r ρ' :=
  ⟨off, ⟨h.on.1, fun x q => (lk x q).trans (h.on.2 x q)⟩, h.bats, h.rd, h.ok, h.w, h.C, h.shape, h.new, fun b I φ v cs p q =>
    let ⟨x, sh, o, d1, d2, d3, d4, d5⟩ := h.dat b I φ v cs p q; ⟨x, sh, o, d1, d2, d3, d4.mono e, d5⟩, h.shut, h.f1⟩
theorem kr_supp {z : KSt} {q x} (h : (k.kr E z q).Supp x) : x.2.w.isSome ∧ (z.w.isSome → x.2.w = z.w) ∧ ∀ sh, z.e = some sh → x.2.e = some sh := by
  have no : ∀ {y : KA × KSt}, ¬ (Dist.zero : Dist _).Supp y := fun ⟨_, m, _⟩ => nomatch m
  cases q with
  | first =>
    simp only [FKey.kr] at h; split at h
    · exact (no h).elim
    · next c => obtain ⟨w, -, rfl⟩ := supp_map h; exact ⟨rfl, fun a => absurd a c, fun _ => id⟩
  | shift e =>
    simp only [FKey.kr] at h; split at h
    · next c => rw [supp_pure h]; exact ⟨c.1, fun _ => rfl, fun _ a => by rw [a] at c; cases c.2⟩
    · exact (no h).elim
  | tie V =>
    simp only [FKey.kr] at h; split at h
    · next w c =>
      split at h
      · exact (no h).elim
      · rw [supp_pure h]; exact ⟨by simp [c], fun _ => rfl, fun _ => id⟩
    · exact (no h).elim

end E2E.AW.En
