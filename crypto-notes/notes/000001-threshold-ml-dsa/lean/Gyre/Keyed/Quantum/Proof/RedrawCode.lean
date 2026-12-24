import Gyre.Keyed.Quantum.Proof.RedrawHost
import Gyre.Keyed.Quantum.Proof.Walk
/-! # Honest code in games 2 and 3, as one run under one host

Honest code runs against the ideal service and the tables and keeps the list of its digests. Run on matched tables, it gives equal
answers until a clash, as long as it reads streams only at dealt addresses and signs no header; its answers then meet `AnsQ`. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The list after a read: a digest joins it. -/
def logOf : (x : In p π) → x.Out → Log p π → Log p π
  | .hash y, d, l => (y, d) :: l
  | _, _, l => l
variable (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
/-- The ideal service and the tables, with the book and the list, as one host on the tables. -/
def hostL : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Tabs p π (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr x, s => (fun v => (v, s.1, logOf x v s.2)) <$> look z ν True inlaid m x
theorem inside_hostL (c : Code p π α) (l : Log p π) : inside z ν inlaid m (logged c l) =
    (fun y => ((y.1, y.2.2), y.2.1)) <$> c.serve (hostL z ν inlaid m) (m.book, l) := by
  unfold inside logged
  rw [serve_serve_pair]
  refine serve_swap _ _ (fun x l b => ?_) c l m.book
  rcases x with x | x
  · simp only [use, serve_map, serve_call, Functor.map_map, hostL]
  · cases x <;> simp only [ask, hash, serve_map, serve_call, Functor.map_map, hostL, logOf]
/-- The same, for the law on drawn tables. -/
theorem lawWith_inside (c : Code p π α) (l : Log p π) (U : Part p π) :
    lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U =
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) c ((m.book, l), U)).map fun r => (((r.1, r.2.1.2), r.2.1.1), r.2.2) := by
  rw [inside_hostL, lawWith_map, lawWith_serve_eq, PMF.map_comp]; rfl

/-- What the ideal service gives: a verification of an honest signer passes only on a signed text, and only a signature adds to
the signed texts. -/
def ServPost : (x : Service p.N π) → Book p.N π → x.Reply × Book p.N π → Prop
  | .verify i m _, b, r => r.2 = b ∧ (r.1 → i ∈ p.C ∨ (i, m) ∈ b.signed)
  | .sign i m, b, r => r.2.signed = b.signed ∨ r.2.signed = (i, m) :: b.signed
  | _, b, r => r.2.signed = b.signed
theorem path_service (x : Service p.N π) (b : Book p.N π) :
    Path (fun _ => False) (fun _ _ => True) (ServPost x b)
      (service (Q := Late.In (kinds p π) ⊕ Side p π) (R := Two Late.In.Out Side.Out) p.C True True z x b) := by
  cases x with
  | enrol i vk ek =>
    unfold service serveWith; dsimp only; split
    · exact (Path.closed _).map fun _ _ => rfl
    · rfl
  | sign i m =>
    unfold service serveWith; dsimp only; split
    · exact .inl rfl
    · exact (Path.closed _).map fun _ _ => .inr rfl
  | verify i m sg =>
    refine ⟨rfl, fun h => ?_⟩
    by_cases hi : i ∈ p.C
    · exact .inl hi
    · simp only [hi, if_false] at h; exact .inr (h.2 trivial)
  | link i l =>
    unfold service serveWith; dsimp only; split
    · rfl
    · split <;> rfl
  | decaps l c =>
    unfold service serveWith; dsimp only; split
    · rfl
    · cases uniformKey p.C True z l c <;> rfl

theorem suffix_logOf (y : In p π) (v : y.Out) (l : Log p π) : l <:+ logOf y v l := by
  cases y <;> first | exact List.suffix_refl _ | exact List.suffix_cons _ _
/-- The list only grows. -/
theorem hostL_grows (x : Service p.N π ⊕ In p π) (u : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (under (ro law₂) (hostL z ν inlaid m) x u).support, u.1.2 <:+ r.2.1.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | x
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy; exact List.suffix_refl _
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy; exact suffix_logOf _ _ _
variable (enc : Use × Digest → Bytes)
/-- A header of an honest party is signed only on the digests of its own headers. -/
def SigOk (s : State p π) (l₀ : Log p π) (b : Book p.N π) : Prop :=
  ∀ a ∈ b.signed, a.1 ∉ p.C → ∀ d, a.2 = enc (.header, d) → Heads s l₀ a.1 d
/-- Game 2 (left) and game 3 (right) in a run of honest code: the same book and list, and matched tables. -/
structure InStep (s : State p π) (l₀ : Log p π) (D : Digest → Party p → Prop) (st : Address p → ℕ × (Party p → Rows p Fq))
    (u u' : (Book p.N π × Log p π) × Part p π) : Prop where
  book : u.1.1 = u'.1.1
  log : u.1.2 = u'.1.2
  ext : l₀ <:+ u.1.2
  sig : SigOk enc s l₀ u.1.1
  tab : Match D st u.2 u'.2
variable {enc}
/-- The answer of a read meets `AnsQ`, or it makes a clash with the list. -/
theorem ansQ_or_clash {s : State p π} {l₀ l : Log p π} (hl : l₀ <:+ l) (y : In p π) (v : y.Out) :
    AnsQ enc s l₀ (.inr y) v ∨ Clash (logOf y v l) := by
  cases y
  case hash x =>
    cases x
    case head sid i k =>
      by_cases h : Heads s l₀ i v → Dealt s sid i
      · exact .inl h
      · right
        obtain ⟨⟨x', hx', hp, b', hb', h', -, hm⟩, hnd⟩ := Classical.not_imp.1 h
        refine ⟨(.head sid i k, v), List.mem_cons_self, .inr ⟨(.head b'.sid i h'.1, v), List.mem_cons_of_mem _ (hl.subset hm), ?_, rfl⟩⟩
        intro e
        injection e with e1
        exact hnd ⟨x', hx', hp, by rw [Option.mem_def.1 hb', e1]; rfl⟩
    all_goals exact .inl trivial
  all_goals exact .inl trivial

/-- One call of honest code in games 2 and 3. -/
theorem hostL_couples {m m' : Mem p π} {s : State p π} (hs : m.state = s) (hs' : m'.state = s) (ho : m.opened = m'.opened)
    {D : Digest → Party p → Prop} (hD : ∀ sid i, Dealt s sid i → D sid i) (l₀ : Log p π) (x : Service p.N π ⊕ In p π) (ok : OkQ enc s x)
    {u u' : (Book p.N π × Log p π) × Part p π} (h : InStep enc s l₀ D m'.streams u u') :
    Coupled (fun r r' => (r.1 = r'.1 ∧ AnsQ enc s l₀ x r.1 ∧ InStep enc s l₀ D m'.streams r.2 r'.2) ∨ Clash r.2.1.2) 1 0
      (under (ro law₂) (hostL z ν False m) x u) (under (ro law₂) (hostL z ν True m') x u') := by
  obtain ⟨⟨b, l⟩, U⟩ := u; obtain ⟨⟨b', l'⟩, U'⟩ := u'
  obtain ⟨hbb, hll, hl, hb, hU⟩ := h
  dsimp only at hbb hll hl hb hU
  subst hbb hll
  rcases x with y | y
  · unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((Path.couples (ok := fun _ => False) (Rel := fun V V' => V = U ∧ V' = U')
      (fun _ _ _ f _ => f.elim) (path_service z y b) ⟨rfl, rfl⟩).mono ?_ le_rfl le_rfl)
    rintro ⟨r, V⟩ ⟨r', V'⟩ ⟨e1, hp, rfl, rfl⟩
    dsimp only at e1 hp ⊢
    subst e1
    left
    refine ⟨rfl, ?_, ⟨rfl, rfl, hl, ?_, hU⟩⟩
    · cases y with
      | verify i m sg =>
        intro hr
        rcases hp.2 hr with hi | hm
        · exact .inl hi
        by_cases hi : i ∈ p.C
        · exact .inl hi
        · exact .inr fun d e => hb _ hm hi d e
      | _ => trivial
    · intro a ha hi d e
      change a ∈ r.2.signed at ha
      cases y with
      | verify => rw [hp.1] at ha; exact hb a ha hi d e
      | sign j mm =>
        rcases hp with hp | hp
        · rw [hp] at ha; exact hb a ha hi d e
        · rw [hp] at ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact (ok d e).elim
          · exact hb a ha hi d e
      | _ => rw [hp] at ha; exact hb a ha hi d e
  · unfold under hostL
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((look_couples z ν hs hs' ho hD True y (fun k sid i l e _ => by subst e; exact ok.imp id (hD _ _)) hU).mono ?_ le_rfl le_rfl)
    rintro ⟨v, V⟩ ⟨v', V'⟩ ⟨e1, hV⟩
    dsimp only at e1 hV ⊢
    subst e1
    rcases ansQ_or_clash (enc := enc) (s := s) hl y v with hA | hC
    · exact .inl ⟨rfl, hA, rfl, rfl, hl.trans (suffix_logOf _ _ _), hb, hV⟩
    · exact .inr hC

/-- A run of honest code in games 2 and 3, from matched tables, until a clash. -/
theorem inside_couples {m m' : Mem p π} {s : State p π} (hs : m.state = s) (hs' : m'.state = s) (ho : m.opened = m'.opened)
    (hb : m.book = m'.book) {D : Digest → Party p → Prop} (hD : ∀ sid i, Dealt s sid i → D sid i) (l₀ : Log p π) {post : α → Prop}
    {c : Code p π α} (hc : PathQ enc s l₀ post c) {l : Log p π} {U U' : Part p π} (hl : l₀ <:+ l) (hsig : SigOk enc s l₀ m.book)
    (h : Match D m'.streams U U') :
    Coupled (fun r r' => (r.1 = r'.1 ∧ post r.1.1.1 ∧ SigOk enc s l₀ r.1.2 ∧ l₀ <:+ r.1.1.2 ∧ Match D m'.streams r.2 r'.2) ∨
      Clash r.1.1.2) 1 0
      (lawWith (ro law₂) (inside z ν False m (logged c l)) U) (lawWith (ro law₂) (inside z ν True m' (logged c l)) U') := by
  rw [lawWith_inside, lawWith_inside, ← hb]
  refine Coupled.map ((Path.couples_until (Rel := InStep enc s l₀ D m'.streams) (Bad := fun u => Clash u.1.2) (fun x u u' ok hu => hostL_couples z ν hs hs' ho hD l₀ x ok hu)
    (fun x u hu r hr => hu.suffix (hostL_grows z ν False m x u r hr)) hc
    (s := ((m.book, l), U)) (t := ((m.book, l), U')) (.inl ⟨rfl, rfl, hl, hsig, h⟩)).mono ?_ le_rfl le_rfl)
  rintro ⟨a, ⟨b, l'⟩, V⟩ ⟨a', ⟨b', l''⟩, V'⟩ (⟨e, hp, hB⟩ | hC)
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hB
    dsimp only at e e1 e2 e3 e4 e5 hp ⊢
    subst e e1 e2
    exact .inl ⟨rfl, hp, e4, e3, e5⟩
  · exact .inr hC
end Gyre.Keyed.Typed.Lifted
