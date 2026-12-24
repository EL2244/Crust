import Model.AW.Walk
import Model.AW.Data
import Model.AW.Tidy
import Model.PF2.Flat
import Model.PB.TrKeep
import Model.PW.TopA
/-! The walk through calls of funL, and what eta knows of its state. -/
namespace E2E.AW.Ro
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab Rare batchDraw muProg form phNo
set_option exponentiation.threshold 600
variable {N : Nat} {α β : Type}

/-- The program can end with this value. -/
def Can : Prog Bytes Y α → α → Prop
  | .ret a, x => x = a
  | .ask _ k, x => ∃ y, Can (k y) x
  | .coin d k, x => ∃ b, d.Supp b ∧ Can (k b) x
theorem can_of {σ : Type} {st : Step σ Bytes Y} {T : Prog Bytes Y α} : ∀ {t r}, (T.run st t).Supp r → Can T r.1 := by
  induction T with
  | ret a => intro t r h; rw [supp_pure h]; rfl
  | ask q k ih => intro t r h; obtain ⟨y, -, h⟩ := supp_bind h; exact ⟨_, ih _ h⟩
  | coin d k ih => intro t r h; obtain ⟨y, a, h⟩ := supp_bind h; exact ⟨y, a, ih _ h⟩
theorem Can.bind {T : Prog Bytes Y α} {f : α → Prog Bytes Y β} {x} (h : Can (T.bind f) x) : ∃ a, Can T a ∧ Can (f a) x := by
  induction T with
  | ret a => exact ⟨a, rfl, h⟩
  | ask q k ih => obtain ⟨y, h⟩ := h; obtain ⟨a, b, c⟩ := ih y h; exact ⟨a, ⟨y, b⟩, c⟩
  | coin d k ih => obtain ⟨y, e, h⟩ := h; obtain ⟨a, b, c⟩ := ih y h; exact ⟨a, ⟨y, e, b⟩, c⟩
theorem Can.map {T : Prog Bytes Y α} {f : α → β} {x} (h : Can (T.map f) x) : ∃ a, Can T a ∧ x = f a := h.bind
theorem Can.fail {x : α} (h : Can Prog.fail x) : False := let ⟨b, _⟩ := h; b.elim
theorem can_pick {E A μ ψ} : ∀ {l o}, Can (pickSeed E A μ ψ l) o → o.length = l.length
  | [], _, h => by cases h; rfl
  | x :: l, o, h => by
    unfold pickSeed at h
    replace h := Can.bind h; obtain ⟨_, -, h⟩ := h; replace h := Can.bind h; obtain ⟨_, -, h⟩ := h; replace h := Can.map h; obtain ⟨a, h, rfl⟩ := h
    exact congrArg (· + 1) (can_pick h)
section
variable (E : Env) (k : FKey) (n : Nat) (u : Us N)
def Go (P : α → StS → Lg N → Nat → Prop) : EP N α → StS → Lg N → Nat → Prop
  | .ret a, r, L, M => P a r L M
  | .ask (.inl q) f, r, L, M => ∀ a r', Can (funL E k n u r q) (a, r') → Go P (f (.inl a)) r' L M
  | .ask (.inr q) f, r, L, M => Rare (unifT (Lt N)) L q.1.1 (q.1.2 * (1 / 2 ^ 339)) ∧ q.1.2 ≤ M ∧ ∀ a, Go P (f (.inr a)) r (q.2 :: L) (M - q.1.2)
  | .coin d f, r, L, M => ∀ b, d.Supp b → Go P (f b) r L M
variable {E k n u}
theorem Go.bind {P : α → StS → Lg N → Nat → Prop} {Q : β → StS → Lg N → Nat → Prop} {T : EP N α} {f : α → EP N β}
    (e : ∀ a r L M, P a r L M → Go E k n u Q (f a) r L M) : ∀ {r L M}, Go E k n u P T r L M → Go E k n u Q (T.bind f) r L M := by
  induction T with
  | ret a => exact e a _ _ _
  | ask q g ih => cases q with
    | inl q => exact fun h a r' c => ih _ (h a r' c)
    | inr q => exact fun h => ⟨h.1, h.2.1, fun a => ih _ (h.2.2 a)⟩
  | coin d g ih => exact fun h b hb => ih b (h b hb)
theorem Go.safe {P : α → StS → Lg N → Nat → Prop} {T : EP N α} : ∀ {r L M} τ, Go E k n u P T r L M →
    Safe (unifT (Lt N)) (1 / 2 ^ 339) (T.via (below E k n u) (r, τ)) L M := by
  induction T with
  | ret a => exact fun _ _ => trivial
  | ask q g ih => cases q with
    | inl q => exact fun τ h x c => ih _ _ (h _ _ (can_of c))
    | inr q => exact fun τ h => ⟨h.1, h.2.1, fun a => ih _ _ (h.2.2 a)⟩
  | coin d g ih => exact fun τ h b hb => ih b _ (h b hb)
theorem go_walk {P : α → Lg N → Nat → Prop} {Q : α → StS → Lg N → Nat → Prop} {T : EP N α} {r} (e : ∀ a L M, P a L M → Q a r L M) :
    ∀ {L M}, Walk P T L M → Go E k n u Q T r L M := by
  induction T with
  | ret a => exact e a _ _
  | ask q g ih => cases q with
    | inl q => exact fun h => h.elim
    | inr q => exact fun h => ⟨h.1, h.2.1, fun a => ih _ (h.2.2 a)⟩
  | coin d g ih => exact fun h b hb => ih b (h b hb)
theorem go_fail {P : α → StS → Lg N → Nat → Prop} {r L M} : Go E k n u P Prog.fail r L M := fun b => b.elim
end

def pb (B : HBat) : HBat := pubB B.f B.H fun _ => 0
def PhOk (rd : Nat → Option (Nat × Vec × Views)) (φ : PhH) : Prop := Shape φ.I ∧ (∃ x, rd φ.b = some x ∧ phNo φ.I < min nPh (x.2.2.vt.length / 3)) ∧
  ∀ cs, φ.y = some cs → cs.length = 2 * (nonces φ.I).length
structure Link (N n : Nat) (sb : List HBat) (sC : Nat → List Id) (ns : Nat) (srd : Nat → Option Bat) (dat : Table (Nat × List Nat) Data)
    (bats : List HBat) (shs : List Fam) (C : Nat → List Id) (rd : Nat → Option (Nat × Vec × Views)) (phs : List PhH) : Prop where
  same : sb = bats.map pb ∧ sC = C ∧ ns = shs.length
  bat : (∀ B ∈ bats, 1 ≤ B.f ∧ B.K = 32 ∧ B.H.Nodup ∧ ∀ t c, (B.d.nonceKit t).r c < 16291530649) ∧ bats.length ≤ N ∧ 8 * bats.length ≤ n
  sh : ∀ (m : Nat) F, shs[m]? = some F → (C m).length ≤ F.f ∧ ∀ c ∈ C m, c.val < 128
  rdy : ∀ (b : Nat) x, srd b = some x → ∃ B F, bats[b]? = some B ∧ rd b = some (x.m, x.d, x.V) ∧ x.B = pb B ∧ x.V.Ok B ∧ shs[x.m]? = some F ∧
    B.f = F.f ∧ x.V.C ⊆ C x.m
  ph : ∀ φ ∈ phs, PhOk rd φ ∧ ∀ ψ ∈ phs, ψ.b = φ.b → phNo ψ.I = phNo φ.I → ψ.I = φ.I
  dt : ∀ b I y, look dat (b, I) = some y → (∃ φ ∈ phs, φ.b = b ∧ φ.I = I) ∧
    ∀ x, srd b = some x → ∀ j, j < 3 → sOf y.js j / 3 = j → Fit ptP x.B.f x.B.H (y.x j) (cOf (sOf y.js j))
abbrev Lnk (N n : Nat) (s : SE) (r : StS) : Prop := Link N n s.bats s.C s.ns s.rd s.dat r.h.bats r.shs r.C r.rd r.h.phs
variable {n : Nat} {s : SE} {r : StS}
theorem Lnk.good (h : Lnk N n s r) : Good N s := by
  refine ⟨fun b x e => ?_, fun b x I y e d => ?_⟩
  · obtain ⟨B, F, a1, -, a3, a4, a5, a6, a7⟩ := h.rdy b x e
    have p := h.bat.1 B (List.mem_of_getElem? a1)
    rw [a3, h.same.2.1]
    exact ⟨Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 a1).1 h.bat.2.1, ⟨a4.sets, a4.vt, a4.ins, a4.fit, a4.zero⟩, p.2.2.1, p.1, a7,
      (a6 ▸ (h.sh _ F a5).1 :)⟩
  · obtain ⟨⟨φ, m, rfl, rfl⟩, f⟩ := h.dt b I y d
    obtain ⟨⟨-, ⟨_, -, p⟩, -⟩, q⟩ := h.ph φ m
    refine ⟨Nat.lt_of_lt_of_le p (Nat.min_le_left _ _), fun I' y' d' w => ?_, f x e⟩
    obtain ⟨⟨ψ, m', c, rfl⟩, -⟩ := h.dt _ I' y' d'
    exact q ψ m' c w
theorem get_app {γ : Type} {l : List γ} {i : Nat} {x : γ} (h : l[i]? = some x) (m : List γ) : (l ++ m)[i]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
theorem sum_K : ∀ {l : List HBat}, (∀ B ∈ l, B.K = 32) → ((l.map (·.K)).map (· / 4)).sum = 8 * l.length
  | [], _ => rfl
  | B :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, h B List.mem_cons_self, sum_K fun C m => h C (List.mem_cons_of_mem _ m)]; omega
section
variable {sb sC ns srd dat bats shs C rd phs} (h : Link N n sb sC ns srd dat bats shs C rd phs)
include h
theorem Link.lt {b x} (e : srd b = some x) : x.m < shs.length :=
  let ⟨_, _, _, _, _, _, a, _⟩ := h.rdy b x e; (List.getElem?_eq_some_iff.1 a).1
theorem Link.share {F : Fam} {D : List Id} (a : D.length ≤ F.f ∧ ∀ c ∈ D, c.val < 128) :
    Link N n sb (E2E.upd sC ns D) (ns + 1) srd dat bats (shs ++ [F]) (E2E.upd C shs.length D) rd phs := by
  refine ⟨⟨h.same.1, by rw [h.same.2.1, h.same.2.2], by simp [h.same.2.2]⟩, h.bat, fun m G e => ?_, fun b x e => ?_, h.ph, h.dt⟩
  · rcases Bk.get_snoc e with c | ⟨rfl, rfl⟩
    · simp only [E2E.upd, if_neg (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 c).1)]; exact h.sh m G c
    · simp only [E2E.upd, if_true]; exact a
  · obtain ⟨B, G, a1, a2, a3, a4, a5, a6, a7⟩ := h.rdy b x e
    exact ⟨B, G, a1, a2, a3, a4, get_app a5 _, a6, by simp only [E2E.upd, if_neg (Nat.ne_of_lt (h.lt e))]; exact a7⟩
theorem Link.sample {f H xk d t kr} (a : SampleOk n f 32 kr H (bats.map (·.K)) ∧ bats.length < N) (c : (batchDraw f 32).Supp d) :
    Link N n (sb ++ [pubB f H fun _ => 0]) sC ns srd dat (bats ++ [⟨f, 32, H, xk, d, t⟩]) shs C rd phs := by
  refine ⟨⟨by rw [h.same.1, List.map_append]; rfl, h.same.2⟩, ⟨fun B m => ?_, by simp; omega, ?_⟩, h.sh, fun b x e => ?_, h.ph, h.dt⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.bat.1 B m
    · rw [List.mem_singleton.1 m]; exact ⟨a.1.1, rfl, a.1.2.2.2.2.1, PB.Tr.batch_r c⟩
  · have := a.1.2.2.2.2.2.2
    rw [sum_K fun B m => (h.bat.1 B m).2.1] at this
    simp; omega
  · obtain ⟨B, G, a1, a2⟩ := h.rdy b x e
    exact ⟨B, G, get_app a1 _, a2⟩
theorem Link.ready {b m : Nat} {d V B F} (e1 : bats[b]? = some B) (e2 : shs[m]? = some F) (a : rd b = none ∧ V.Ok B ∧ V.C = C m ∧ B.f = F.f) :
    Link N n sb sC ns (E2E.upd srd b ((sb[b]?).map fun B => ⟨B, m, d, V⟩)) dat bats shs C (E2E.upd rd b (some (m, d, V))) phs := by
  have ne : ∀ φ ∈ phs, φ.b ≠ b := fun φ p z => by obtain ⟨⟨-, ⟨x, c, -⟩, -⟩, -⟩ := h.ph φ p; rw [z, a.1] at c; cases c
  refine ⟨h.same, h.bat, h.sh, fun c x e => ?_, fun φ p => ⟨?_, (h.ph φ p).2⟩, fun c I y e => ⟨(h.dt c I y e).1, fun x q => ?_⟩⟩
  · unfold E2E.upd at e ⊢; split at e
    · next q =>
      subst q
      rw [h.same.1, List.getElem?_map, e1] at e; cases e
      exact ⟨B, F, e1, if_pos rfl, rfl, a.2.1, e2, a.2.2.2, a.2.2.1 ▸ List.Subset.refl _⟩
    · next q => simp only [if_neg q]; exact h.rdy c x e
  · simp only [PhOk, E2E.upd, if_neg (ne φ p)]; exact (h.ph φ p).1
  · obtain ⟨⟨φ, p, rfl, -⟩, f⟩ := h.dt c I y e
    simp only [E2E.upd, if_neg (ne φ p)] at q; exact f x q
theorem Link.corruption {m : Nat} {i : Id} {F} (e : shs[m]? = some F) (a : i.val < 128 ∧ (C m).length < F.f) :
    Link N n sb (E2E.upd sC m (i :: sC m)) ns srd dat bats shs (E2E.upd C m (i :: C m)) rd phs := by
  refine ⟨⟨h.same.1, by rw [h.same.2.1], h.same.2.2⟩, h.bat, fun c G q => ?_, fun b x q => ?_, h.ph, h.dt⟩
  · unfold E2E.upd; split
    · next w => subst w; rw [e] at q; cases q; exact ⟨a.2, fun z p => (List.mem_cons.1 p).elim (· ▸ a.1) ((h.sh c _ e).2 z)⟩
    · exact h.sh c G q
  · obtain ⟨B, G, a1, a2, a3, a4, a5, a6, a7⟩ := h.rdy b x q
    refine ⟨B, G, a1, a2, a3, a4, a5, a6, ?_⟩
    unfold E2E.upd; split
    · next w => exact fun z p => List.mem_cons_of_mem _ (w ▸ a7 p)
    · exact a7
theorem Link.psi {φ : PhH} (a : PhOk rd φ) (c : ∀ ψ ∈ phs, ψ.b = φ.b → ∀ c ∈ φ.I, c ∉ ψ.I) : Link N n sb sC ns srd dat bats shs C rd (phs ++ [φ]) := by
  have ne : ∀ ψ ∈ phs, ψ.b = φ.b → phNo ψ.I ≠ phNo φ.I := fun ψ m e z =>
    c ψ m e _ (Bk.shape_last a.1) (Bk.last_eq (h.ph ψ m).1.1 a.1 z ▸ Bk.shape_last (h.ph ψ m).1.1)
  refine ⟨h.same, h.bat, h.sh, h.rdy, fun x p => ?_, fun b I y e => let ⟨⟨x, p, q⟩, f⟩ := h.dt b I y e; ⟨⟨x, List.mem_append_left _ p, q⟩, f⟩⟩
  simp only [List.mem_append, List.mem_singleton] at p ⊢
  rcases p with p | rfl
  · exact ⟨(h.ph x p).1, fun ψ q e z => q.elim (fun q => (h.ph x p).2 ψ q e z) fun q => absurd (q ▸ z).symm (ne x p (q ▸ e).symm)⟩
  · exact ⟨a, fun ψ q e z => q.elim (fun q => absurd z (ne ψ q e)) fun q => q ▸ rfl⟩
theorem Link.test {φ : PhH} {v : Nat} {cs} (e : phs[v]? = some φ) (l : cs.length = 2 * (nonces φ.I).length) :
    Link N n sb sC ns srd dat bats shs C rd (phs.set v { φ with y := some cs }) := by
  have m := List.mem_of_getElem? e
  have o : ∀ x ∈ phs.set v { φ with y := some cs }, PhOk rd x ∧ ∃ z ∈ phs, z.b = x.b ∧ z.I = x.I := fun x p =>
    (List.mem_or_eq_of_mem_set p).elim (fun p => ⟨(h.ph x p).1, x, p, rfl, rfl⟩) fun p =>
      p ▸ ⟨⟨(h.ph φ m).1.1, (h.ph φ m).1.2.1, fun _ w => Option.some.inj w ▸ l⟩, φ, m, rfl, rfl⟩
  refine ⟨h.same, h.bat, h.sh, h.rdy, fun x p => ⟨(o x p).1, fun ψ q a b => ?_⟩, fun b I y d => ⟨?_, (h.dt b I y d).2⟩⟩
  · obtain ⟨x', p1, p2, p3⟩ := (o x p).2; obtain ⟨ψ', q1, q2, q3⟩ := (o ψ q).2
    rw [← p3, ← q3] at b ⊢; exact (h.ph x' p1).2 ψ' q1 (by rw [p2, q2, a]) b
  · obtain ⟨⟨x, p, q⟩, -⟩ := h.dt b I y d
    obtain ⟨w, p⟩ := List.getElem?_of_mem p
    by_cases c : v = w
    · subst c; rw [e] at p; cases p
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), q⟩
    · exact ⟨x, List.mem_of_getElem? ((List.getElem?_set_ne c).trans p), q⟩
end
theorem look_snoc {X Z : Type} [DecidableEq X] (a : Table X Z) (p : X × Z) (x) : look (a ++ [p]) x = (look a x).or (if p.1 = x then some p.2 else none) := by
  induction a with
  | nil => rfl
  | cons e a ih => simp only [List.cons_append, look]; split <;> simp [ih]
theorem at_get {t : StH} {b I φ v} (h : t.at b I = some (φ, v)) : t.phs[v]? = some φ ∧ φ.b = b ∧ φ.I = I := by
  have p := List.find?_some h
  simp only [decide_eq_true_eq] at p
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), p⟩
variable {E : Env} {k : FKey} {u : Us N} {r' : StS} {a : AS}
theorem job_of {b i w} (c : Can (funL E k n u r (.job b i w)) (a, r')) : ∃ B m d V sh t, r.h.bats[b]? = some B ∧ r.rd b = some (m, d, V) ∧
    Can (workL E k sh r.h b B (r.full k u B.f b m d V) (r.C m) i w) (a, t) ∧ r' = { r with h := t } := by
  simp only [funL, funG] at c
  split at c
  · next B m d V sh e1 e2 _ =>
    split at c
    · replace c := Can.map c; obtain ⟨x, c, e⟩ := c; cases e; exact ⟨B, m, d, V, sh, _, e1, e2, c, rfl⟩
    · exact c.fail.elim
  · exact c.fail.elim
theorem lnk_job (h : Lnk N n s r) {b i w} (c : Can (funL E k n u r (.job b i w)) (a, r')) : Lnk N n s r' := by
  replace c := job_of c; obtain ⟨B, m, d, V, sh, t, e1, e2, c, rfl⟩ := c
  cases w with
  | psi I M =>
    replace c := Can.map c; obtain ⟨x, c, e⟩ := c; cases e
    simp only [work] at c
    split at c <;> split at c
    · cases c; exact h
    · exact c.fail.elim
    · exact c.fail.elim
    · next g => cases c; have g := Classical.not_not.1 g; exact Link.psi h ⟨g.1, ⟨_, e2, g.2.1⟩, nofun⟩ g.2.2.1
  | test I cs =>
    replace c := Can.map c; obtain ⟨x, c, e⟩ := c; cases e
    simp only [work] at c
    split at c
    · next φ v q =>
      replace c := Can.bind c; obtain ⟨_, -, c⟩ := c; replace c := Can.bind c; obtain ⟨o, p, c⟩ := c
      split at c
      · exact c.fail.elim
      · next g =>
        cases c
        obtain ⟨z, g', rfl⟩ := Option.map_eq_some_iff.1 (Classical.not_not.1 g)
        exact Link.test h (at_get q).1 (by rw [flatP_len, mapM_len _ g', can_pick p, (at_get q).2.2]; simp)
    · exact c.fail.elim
  | data I => simp only [workL] at c; split at c; (cases c; exact h); exact c.fail.elim
  | back I g =>
    simp only [workL] at c; split at c
    · split at c; (cases c; exact h); exact c.fail.elim
    · exact c.fail.elim
theorem lnk_data (h : Lnk N n s r) {b i I y} (c : Can (funL E k n u r (.job b i (.data I))) (.data y, r')) :
    Lnk N n { s with dat := s.dat ++ [((b, I), y)] } r' := by
  replace c := job_of c; obtain ⟨B, m, d, V, sh, t, e1, e2, c, rfl⟩ := c
  simp only [workL] at c; split at c
  · next cs q =>
    cases c
    obtain ⟨⟨φ, v⟩, q, w⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨p, rfl, rfl⟩ := at_get q
    refine ⟨h.same, h.bat, h.sh, h.rdy, h.ph, fun b' I' y' e => ?_⟩
    rw [look_snoc, Option.or_eq_some_iff] at e
    rcases e with e | ⟨-, e⟩
    · exact h.dt b' I' y' e
    split at e <;> cases e
    next z =>
    cases z
    refine ⟨⟨φ, List.mem_of_getElem? p, rfl, rfl⟩, fun x e j hj o => ?_⟩
    obtain ⟨B', F, a1, a2, a3, a4, -⟩ := h.rdy _ x e
    obtain ⟨⟨f1, ⟨z, f2, f3⟩, f4⟩, -⟩ := h.ph φ (List.mem_of_getElem? p)
    rw [e1] at a1; rw [e2] at a2 f2; cases a1; cases a2; cases f2
    rw [a3]
    exact data_fit (full_ok a4 u r _ _ _) (h.bat.1 B (List.mem_of_getElem? e1)).2.2.2 _ cs (fun y q => (row_ok a4
      (Nat.lt_of_lt_of_le f3 (Nat.min_le_right _ _)) (Tp.nonces_le f1) (f4 cs w) y q).2.2) hj o
  · exact c.fail.elim

end E2E.AW.Ro
