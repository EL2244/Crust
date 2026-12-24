import Block.Active.Proof.Apart.Moves
/-! # A reply, with cuts and behind the guard -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {g : Handle G × In G → Γ.Tag × Dealt}
  {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {D : Desk G} {w : Guard G} {c : ℕ} {a : Run G}

variable (Γ) in
def filled (a : Run G) (ns : Party G → ℕ ⊕ ℕ) (r : Common G) : Common G :=
  let r := { r with nonces := if a.dg.2 = [] then ns else r.nonces }
  if a.party ∈ a.dg.1.old then Γ.fill a.dg.1 (bare r) else r
theorem filled_nonces (h : a.dg.2 = []) (ns r) : (filled Γ a ns r).nonces = ns := by
  unfold filled; dsimp only; rw [if_pos h]; split_ifs <;> rfl
def seeding (D : Desk G) (n : ℕ) (a : Run G) (v : Value G) : Desk G :=
  if a.wait.bind (·.1) = some .two ∧ (honest a.dg.1.old).head? = some a.party then a.dg.1.to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, n + 1) (some v.2) } else D
theorem seeding_nonces (n v) : (seeding D n a v).nonces = D.nonces := by
  unfold seeding; split_ifs; exacts [by cases a.dg.1.to <;> rfl, rfl]
def stepped (D : Desk G) (c : ℕ) (a : Run G) (r : Common G) (held : Fin 728 → Cell → Moulin.Fp) (v : Coins G × Coin) (y : Dealt) :
    Code F Γ (Option (Message Γ) × Desk G) := op (.step c r held v y) >>= fun m => m.elim (pure (none, D)) fun m =>
  (fun m => (some m, { D with listed := update D.listed c m.listed })) <$> emit a.party (a.dg.1, r :: a.dg.2) m
def replied (D : Desk G) (n c : ℕ) (a : Run G) (r : Common G) (held : Fin 728 → Cell → Moulin.Fp) (sum : Dealt) (tags : Party G → Γ.Tag) :
    Code F Γ (Option (Message Γ) × Desk G) :=
  if r.aux a.party = D.listed c ∧ #(a.dg.1.old ∪ a.dg.1.new) ≤ 256 then hear a.party a.dg r sum tags (a.wait.bind (·.1)) >>= fun y =>
    y.elim (pure (none, D)) fun y => stepped (seeding D n a y.1) c a r held y.1.1 y.2 else pure (none, D)
theorem reply_eq {σ : Type} {h : (x : Op F ⊕ Prim Γ) → σ → Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × σ)} {z : σ}
    (look : ∀ f : _ → Code F Γ (Option (Message Γ) × Desk G), (op .look >>= f).serve h z = (f (looked b)).serve h z) (r held sum tags) :
    (wire L s.W (.reply c r held sum tags) D).serve h z = (b.1.1.runs[c]?.elim (pure (none, D)) fun a => (D.nonces c).elim (pure (none, D)) fun ns =>
      replied D (earlier ((looked b).take c)) c a (filled Γ a ns r) held sum tags).serve h z := by
  rw [wire, look]
  refine congrArg (Prog.serve h · z) ?_
  have : (looked b)[c]? = b.1.1.runs[c]?.map fun a => (a.party, a.dg, a.wait.bind (·.1)) := List.getElem?_map
  rw [this]
  rcases b.1.1.runs[c]? with _ | a
  · rfl
  rcases D.nonces c with _ | ns
  · rfl
  refine if_congr .rfl (congrArg (hear _ _ _ _ _ _ >>= ·) (funext fun y => ?_)) rfl
  rcases y with _ | y
  · rfl
  exact congrArg (op _ >>= ·) (funext fun m => by cases m <;> rfl)
theorem idle (e : b.1.1.runs[c]? = some a) (h : a.wait = none) (n r held sum tags) :
    (∀ T U, (replied D n c a r held sum tags).serve (codeL ρ s K g) (b, k, T, U) = pure ((none, D), b, k, T, U)) ∧
    (replied D n c a r held sum tags).serve (codeR ρ s K g) (b, k) = pure ((none, D), b, k) := by
  have st {r held v y} : parties (F := F) ρ s (.step c r held v y) b.1.1 = pure (none, b.1.1) := step_idle fun _ x => by cases e.symm.trans x; exact h
  have sd (v) : seeding D n a v = D := if_neg (by simp [h])
  unfold replied
  split_ifs
  swap; · exact ⟨fun _ _ => rfl, rfl⟩
  simp only [h, Option.bind_none, hear, pure_bind, Option.elim_some, sd, stepped]
  exact ⟨fun _ _ => by rw [serve_seq, opL, stepOf, st]; rfl, by rw [serve_seq, opR, stepOf, st]; rfl⟩
theorem afresh_eq {Q Q' σ Y : Type} {R : Q → Type} {R' : Q' → Type} [Fintype Y] [Nonempty Y] (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (z : σ)
    {y} (e : w.runs[c]? = some y) (S : Task G → Finset (Party G)) (l : List Y) :
    (afresh w c S l).serve h z = (·, z) <$> fresh (w.alone c) (((S y.2).erase y.1).sort (· ≤ ·)) l := by
  rw [afresh, e, Option.elim, fresh]
  induction (((S y.2).erase y.1).sort (· ≤ ·)).zip l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mapM_cons, serve_seq, serve_pure, _root_.map_bind, map_pure]
    split_ifs <;> simp only [serve_sample, serve_pure, bind_map_left, pure_bind, ih]
variable (I : Knows D.nonces b.1.1.runs T U w)
include I
/-- With no cut peer, both sides run the same code. -/
theorem reply_plain (e : b.1.1.runs[c]? = some a) {ns} (n : D.nonces c = some ns) (h : ¬ ∃ j, w.alone c j) (m r held sum tags) :
    Link (Along T fun y => if y.isSome then { w with moved := fun k => w.moved k ∨ k = c } else w)
      ((replied D m c a (filled Γ a ns r) held sum tags).serve (codeL ρ s K g) (b, k, T, U))
      ((replied D m c a (filled Γ a ns r) held sum tags).serve (codeR ρ s K g) (b, k)) := by
  have R := I.run c a e
  rcases hw : a.wait with _ | ⟨e₀, f⟩
  · rw [(idle e hw ..).1, (idle e hw ..).2]; exact .pure ⟨rfl, rfl, .rfl, I⟩
  have free : ∀ j ∈ peers a, ¬ Cuts T (a.dg.1, ns) a.party j := fun j m o => h ⟨j, (I.alone e n).2 ⟨m, o⟩⟩
  have name (d : a.dg.2 ≠ []) : nameOf a.dg = (a.dg.1, ns) := by
    obtain ⟨_, n', x⟩ := R.name d
    cases n.symm.trans n'; exact x
  unfold replied
  split_ifs
  swap; · exact .pure ⟨rfl, rfl, .rfl, I⟩
  rw [serve_seq, serve_seq]
  refine Link.bind (P := Keeps b k T U fun y T' => y.isSome → a.dg.2.length = 1 → ∀ j ∈ peers a, j ∉ G.C → T'.read a.party (keyFor (nameOf a.dg) a.party j)) ?_ ?_
  · rw [hw, Option.bind_some]
    by_cases d : a.dg.2 = []
    · rw [show e₀ = none from (R.waits _ _ hw).2.1 (by rw [d]; rfl)]
      exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, fun _ l => by simp [d] at l⟩
    · exact (link_hear (name d ▸ free) _ sum tags e₀).mono fun _ _ ⟨x, b', T', y₁, y₂, y₃, y₄, y⟩ =>
        ⟨x, b', T', y₁, y₂, y₃, y₄, fun i l => y i ((R.waits _ _ hw).1.2 l)⟩
  rintro ⟨_ | y, _⟩ ⟨_, _⟩ ⟨rfl, b₁, T₁, rfl, rfl, hb, q₁, p₁⟩
  · exact .pure ⟨rfl, rfl, q₁.2.1, hb ▸ I.grow q₁⟩
  have e₁ : b₁.1.1.runs[c]? = some a := hb ▸ e
  have fin {T₂ : Sides G} (q : Grow T₁ T₂) {a' z moved} (p d x) (hz : ¬ z → a'.wait = none) (mv) :=
    ((hb ▸ I : Knows D.nonces b₁.1.1.runs T U w).grow (q₁.trans q)).step (U' := U) (b := a') (m := z) (moved := moved) e₁ n
      (fun d => filled_nonces (Γ := Γ) d ns r) p d x hz (fun l j m o => ⟨q.2.2 _ _ (p₁ rfl l j m o), fun u => free j m
        ⟨o, by rw [← name (List.ne_nil_of_length_pos (by omega)), ← (q₁.trans q).1]; exact u⟩⟩) (fun _ => .inl) mv
  dsimp only [Option.elim_some]
  rw [stepped, serve_seq, serve_seq]
  refine (link_op (leaves_step e₁ hw R.waits)).bind ?_
  rintro ⟨_ | u, _⟩ ⟨_, _⟩ ⟨rfl, b₂, rfl, rfl, a', h₁, h₂, h₃, h₄, h₅⟩
  · refine .pure ⟨rfl, rfl, q₁.2.1, ?_⟩
    rw [seeding_nonces, show b₂.1.1.runs = _ from h₁]
    exact fin (z := False) (moved := w.moved) (.refl _) h₂ h₃ h₄ (fun _ => (h₅ rfl).1) (by simp)
  dsimp only [Option.elim_some]
  rw [serve_map, serve_map]
  refine .map ((link_plain (d := (a.dg.1, filled Γ a ns r :: a.dg.2)) (fun j m o => free j m ?_) u).mono ?_)
  · rcases d : a.dg.2 with _ | ⟨x, l⟩
    · rw [d] at o; exact q₁.cuts.1 (filled_nonces (Γ := Γ) d ns r ▸ o)
    · have := name (by simp [d])
      simp only [nameOf, d, List.getLast?_cons_cons] at this o
      exact q₁.cuts.1 (this ▸ o)
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b₃, T₃, rfl, rfl, hb₃, q₃, -⟩
  refine ⟨rfl, rfl, (q₁.trans q₃).2.1, ?_⟩
  show Knows (seeding ..).nonces b₃.1.1.runs _ _ _
  rw [seeding_nonces, hb₃, show b₂.1.1.runs = _ from h₁]
  exact fin (z := True) q₃ h₂ h₃ h₄ (absurd trivial) (by simp)
/-- After its first reply, a run with a cut peer takes no reply. -/
theorem reply_stuck (e : b.1.1.runs[c]? = some a) {ns} (n : D.nonces c = some ns) {j} (h : w.alone c j) (mv : w.moved c) (m r held sum tags) :
    ∃ T', (replied D m c a r held sum tags).serve (codeL ρ s K g) (b, k, T, U) = pure ((none, D), b, k, T', U) ∧ Grow T T' := by
  have R := I.run c a e
  obtain ⟨hj, o⟩ := (I.alone e n).1 h
  rcases hw : a.wait with _ | ⟨e₀, f⟩
  · exact ⟨T, (idle e hw ..).1 T U, .refl _⟩
  have d := (R.moved (by simp [hw])).1 mv
  obtain ⟨_, n', x⟩ := R.name d
  cases n.symm.trans n'
  have one : a.dg.2.length = 1 := by_contra fun l => (R.clear (by have := List.length_pos_iff.2 d; omega) j hj o.1).2 (x ▸ o.2)
  unfold replied
  split_ifs
  swap; · exact ⟨T, rfl, .refl _⟩
  obtain ⟨T', e', q, -⟩ := testedL (ρ := ρ) (s := s) (g := g) (b := b) (k := k) (T := T) (U := U) (i := a.party) (d := a.dg) .one r.aux tags
  refine ⟨T', ?_, q⟩
  rw [hw, Option.bind_some, show e₀ = some .one from (R.waits _ _ hw).1.2 one, hear_eq, LawfulMonad.bind_assoc, serve_seq, e', pure_bind]
  dsimp only
  rw [if_neg fun ok => ok.1 j hj (x ▸ o)]; rfl
/-- The first reply of a run with a cut peer. -/
theorem reply_first (e : b.1.1.runs[c]? = some a) {ns} (n : D.nonces c = some ns) (mv : ¬ w.moved c) (m r held sum tags) :
    Link (Post T) ((replied D m c a (filled Γ a ns r) held sum tags).serve (codeL ρ s K g) (b, k, T, U))
      ((replied D m c a (filled Γ a ns r) held sum tags).serve (codeR ρ s K g) (b, k) >>= fun y => y.1.1.elim
        (pure ((none, w), (y.1.2, y.2.1), y.2.2)) fun u => (fun u => ((some u, { w with moved := fun k => w.moved k ∨ k = c }), (y.1.2, y.2.1), y.2.2)) <$>
          remade (w.alone c) a.party a.dg.1 u) := by
  have R := I.run c a e
  rcases hw : a.wait with _ | ⟨e₀, f⟩
  · rw [(idle e hw ..).1, (idle e hw ..).2]; exact .pure ⟨rfl, rfl, .rfl, I⟩
  have d : a.dg.2 = [] := by_contra fun d => mv ((R.moved (by simp [hw])).2 d)
  have name : nameOf (a.dg.1, filled Γ a ns r :: a.dg.2) = (a.dg.1, ns) := by rw [d]; exact congrArg (a.dg.1, ·) (filled_nonces d ns r)
  unfold replied
  split_ifs
  swap; · exact .pure ⟨rfl, rfl, .rfl, I⟩
  have fin {T₂ : Sides G} (q : Grow T T₂) {U' a' z moved} (p d' x) (hz : ¬ z → a'.wait = none) (u mv) :=
    (I.grow q).step (U' := U') (b := a') (m := z) (moved := moved) e n (fun d => filled_nonces (Γ := Γ) d ns r) p d' x hz
      (fun l => by simp [d] at l) u mv
  rw [hw, Option.bind_some, show e₀ = none from (R.waits _ _ hw).2.1 (by rw [d]; rfl), hear, pure_bind, Option.elim, stepped, serve_seq, serve_seq,
    LawfulMonad.bind_assoc]
  refine (link_op (leaves_step e hw R.waits)).bind ?_
  rintro ⟨_ | u, _⟩ ⟨_, _⟩ ⟨rfl, b₂, rfl, rfl, a', h₁, h₂, h₃, h₄, h₅⟩
  · refine .pure ⟨rfl, rfl, .rfl, ?_⟩
    rw [seeding_nonces, show b₂.1.1.runs = _ from h₁]
    exact fin (z := False) (moved := w.moved) (.refl _) h₂ h₃ h₄ (fun _ => (h₅ rfl).1) (fun _ => .inl) (by simp)
  have := link_emit (ρ := ρ) (s := s) (g := g) (b := b₂) (k := k) (T := T) (U := U) (i := a.party) (d := (a.dg.1, filled Γ a ns r :: a.dg.2))
    (A := w.alone c) (fun j m => by rw [I.alone e n, name]; exact and_iff_right m) (fun x y => I.unused e n mv (y.trans name)) u
  dsimp only [Option.elim_some]
  rw [serve_map, serve_map, bind_map_left]
  refine Link.same (.map (f' := fun y => ((some y.1, { w with moved := fun k => w.moved k ∨ k = c }),
    ({ seeding D m a .none with listed := update (seeding D m a .none).listed c y.1.listed }, y.2.1), y.2.2)) (this.mono ?_)) (.refl _) (.of_eq ?_)
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, b₃, T₃, U₃, rfl, rfl, hb₃, q₃, u₃⟩
    refine ⟨rfl, rfl, q₃.2.1, ?_⟩
    show Knows (seeding ..).nonces b₃.1.1.runs _ _ _
    rw [seeding_nonces, hb₃, show b₂.1.1.runs = _ from h₁]
    exact fin (z := True) q₃ h₂ h₃ h₄ (absurd trivial) (fun y x => (u₃ y x).imp_right fun o => ⟨trivial, o.1, h₃ ▸ o.2⟩) (by simp)
  · rw [_root_.map_bind]
    refine congrArg _ (funext fun y => ?_)
    simp only [Option.elim_some, remade, _root_.map_bind, map_pure]
end MoulinBlock.EngineWire.Apart
