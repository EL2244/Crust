import Cost.Proof.Range.SeedMoves
import Cost.Proof.StepPick
/-! # The layer for seeds and scores as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {k : ℕ} {α β : Type} {v : Val} {c c' : Code} {n m m' j : ℕ}

def notes : Rep (Full.Notes V.G (Y V k)) := fun n u => table asCode (fun y : Fin F.U × Fin F.N => n.points y.1 y.2) u.fst ∧
  table asCode (fun y : Fin F.U × Fin F.N => n.deal y.1 y.2) u.snd.fst ∧ asSet n.scored u.snd.snd
def plain (K : Keying V.G) (P : Fin V.G.f ↪ Party V.G) (tabs : Val → Prop) (t : Val) : Fixed K k := ⟨P, tabs, t, fun _ => True⟩
/-- The table of cells, the rest of the desk, and the notes. -/
def laid (K : Keying V.G) (P : Fin V.G.f ↪ Party V.G) (tabs : Val → Prop) : Rep (Noted V.G (Y V k)) := fun s w => ∃ t rest u, w = pair t (pair rest u) ∧
  desk (plain K P tabs (num 0)) (s.1.shown, s.2) (pair t rest) ∧ notes s.1 u
variable {P : Fin V.G.f ↪ Party V.G} {tabs : Val → Prop} {J : Port (Move V.G ⊕ Draw V.G) (Two Move.Reply (Answer (Y V k)))}
/-- What a move leaves: a reply of `b` bits, the state, and few writes. -/
def Left (K : Keying V.G) (P : Fin V.G.f ↪ Party V.G) (tabs : Val → Prop) [Data α] (b : ℕ) (t : Val) : Rep (α × Noted V.G (Y V k)) := fun r z => both (sized b) (laid K P tabs) r z ∧ True ∧
  (Shape.node (.table (num 0) seeded) (known (num 0))).Writes keyBits t z.snd ((F.N * F.Λ + 1) * 2 ^ 23)
def ends (n : Full.Notes V.G (Y V k)) (r : α × Both V.G (Y V k)) : α × Noted V.G (Y V k) := (r.1, { n with shown := r.2.1 }, r.2.2)
abbrev wrapCode (c : Code) : Code := .comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd))) (.pair (.comp c .fst) .snd)
theorem no_write (t : Val) : (Shape.table (num 0) seeded).Writes keyBits t t 0 := ⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩
/-- On ((an input, the desk), the new notes). -/
theorem wrapped [Data α] {M : StateT (Both V.G (Y V k)) (Low V.G (Y V k)) α} {t rest rest₀ u : Val} {s} {n' : Full.Notes V.G (Y V k)} {b : ℕ}
    (h : Does J (At (plain K P tabs t)) v M asCode c n j) (hj : j ≤ F.N * F.Λ) (hb : ∀ x : α, (code x).size ≤ b) (hd : desk (plain K P tabs (num 0)) s (pair t rest)) (hu : notes n' u) :
    Ex lib 0 J (pair (pair v (pair t rest)) u) (ends n' <$> M s) (Left K P tabs b (pair t rest₀)) (wrapCode c) (n + 30) := ⟨by
  have one := (h s (pair t rest) 0 ⟨hd, no_write t, trivial⟩).out
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib c (pair v (pair t rest))) _) _) _)
  refine (((one.maps (ends n') _).right' _).right' _).mono ?_
  rintro _ _ e ⟨_, ⟨_, ⟨r, z, ⟨⟨p₁, p₂, p₃, -⟩, p₄⟩, rfl, rfl⟩, rfl⟩, rfl⟩
  exact ⟨⟨⟨⟨p₁, p₁ ▸ hb _⟩, _, _, _, rfl, p₂, hu⟩, trivial, (0 + j) * 2 ^ 22, by omega, p₃, trivial⟩, by simp only; omega⟩⟩
theorem refused [Data α] {s : Noted V.G (Y V k)} {w : Val} {b : ℕ} (h : laid K P tabs s w) (hb : 1 ≤ b) (e : run lib c v = pure (w, m)) :
    Ex lib 0 J v (pure ((none : Option α), s)) (Left K P tabs b w) (.pair (.num 0) c) (m + 2) :=
  ex_pure ((((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ z => z = num 0) (.num 0) 1).two (⟨_, _, e, rfl, le_rfl⟩ : Ev lib v () (fun _ z => z = w) c m)).as
    fun _ ⟨_, _, e₁, e₂, e₃⟩ => by subst e₁ e₂ e₃; exact ⟨⟨⟨rfl, hb⟩, h⟩, trivial, 0, by omega, no_write _, trivial⟩).le (by omega))
def hostOf (P : Fin V.G.f ↪ Party V.G) (x : Full.Move V.G (Y V k)) (s : Noted V.G (Y V k)) : Low V.G (Y V k) (x.Reply × Noted V.G (Y V k)) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (Full.plays P x s.1).serve heldBy s.2
theorem host_still (n' : Full.Notes V.G (Y V k)) (p : Full.Lower V.G (Y V k) α) (T) (u) (e : n'.shown = u) :
    (fun y => (y.1.1, y.1.2, y.2)) <$> ((·, n') <$> p).serve heldBy T = ends n' <$> still p (u, T) := by
  subst e; rw [still_run, Common.serve_map, Functor.map_map, Functor.map_map]; rfl
abbrev Pts (V : View F) (k : ℕ) := (Lot V.G → Fin V.G.f → RangeKeys.Op) × (Fin V.G.f → Fin k → Fq)
def pts (y : Fin F.U × Fin F.N) : StateT (Both V.G (Y V k)) (Low V.G (Y V k)) (Pts V k) :=
  each F.Λ (fun b => still (Full.own (.seed (y.1, y.2, b)))) >>= fun σ => (σ, ·) <$> still (Full.own (.mask y.1 y.2))
theorem host_points (κ i) (s : Noted V.G (Y V k)) : hostOf P (.points κ i) s = if s.1.points κ i ≠ none then
    ends s.1 <$> ((fun y => some (pointsOf P y)) <$> pts (κ, i)) (s.1.shown, s.2) else pure (none, s) := by
  simp only [hostOf, Full.plays]
  split_ifs
  · refine .trans ?_ ((host_still s.1 (each F.Λ (fun b => Full.own (.seed (κ, i, b))) >>= fun σ => Full.own (.mask κ i) >>= fun m => pure (some (pointsOf P (σ, m)))) s.2 _ rfl).trans ?_)
    · simp only [_root_.map_bind]; rfl
    · simp only [still_bind, still_each, pts, ← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
  · rfl
theorem host_scores (κ i φ) (s : Noted V.G (Y V k)) : hostOf P (.scores κ i φ) s = (s.1.points κ i).elim (pure (none, s)) fun u => if (κ, i) ∉ s.1.scored then
    ends { s.1 with scored := insert (κ, i) s.1.scored } <$> (pts (κ, i) >>= fun y => (fun t => some (scoresOf P φ u y t)) <$>
      StateT.lift (sample (unif ((Fin k → Fq) × (Fin V.G.f → Fin k → Fq))))) (s.1.shown, s.2) else pure (none, s) := by
  simp only [hostOf, Full.plays]
  cases s.1.points κ i with
  | none => rfl
  | some u =>
    simp only [Option.elim]
    split_ifs
    · rfl
    · refine .trans ?_ ((host_still { s.1 with scored := insert (κ, i) s.1.scored } (each F.Λ (fun b => Full.own (.seed (κ, i, b))) >>= fun σ => Full.own (.mask κ i) >>= fun m =>
        sample (unif ((Fin k → Fq) × (Fin V.G.f → Fin k → Fq))) >>= fun t => pure (some (scoresOf P φ u (σ, m) t))) s.2 _ rfl).trans ?_)
      · simp only [_root_.map_bind]; rfl
      · simp only [still_bind, still_each, still_sample, pts, ← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
def seedsOn (P : Fin V.G.f ↪ Party V.G) (κ : Fin F.U) (l : Party V.G) (s : Noted V.G (Y V k)) (o : Option (Party V.G → Lot V.G → Dealt × Pair × RangeKeys.Op)) (o' : Option (Deal V.G)) :
    Low V.G (Y V k) (Option (Party V.G → Lot V.G → RangeKeys.Op) × Noted V.G (Y V k)) :=
  o.elim (pure (none, s)) fun x => o'.elim (pure (none, s)) fun d => ends s.1 <$> (some <$> lift (sharing P κ l x d)) (s.1.shown, s.2)
theorem host_seeds (κ l) (s : Noted V.G (Y V k)) : hostOf P (.seeds κ l) s =
    call (R := Two Move.Reply (Answer (Y V k))) (.inl (.ask κ l .spares)) >>= fun o => seedsOn P κ l s o (s.1.deal κ l) := by
  simp only [hostOf, Full.plays]
  generalize s.1.deal κ l = o'
  refine congrArg (Prog.ask _) (funext fun o => ?_)
  cases o <;> cases o' <;> try rfl
  rename_i x d
  change _ <$> Prog.serve heldBy ((fun y => (some y.1, { s.1 with shown := y.2 })) <$> sharing P κ l x d s.1.shown) s.2 = ends s.1 <$> ((fun r => (some r.1, r.2)) <$> lift _ _)
  simp only [lift, Common.serve_map, Functor.map_map]; rfl
theorem host_base (x : Move V.G) (s : Noted V.G (Y V k)) : hostOf P (.base x) s =
    (fun y => (y, s.1.see x y, s.2)) <$> call (R := Two Move.Reply (Answer (Y V k))) (.inl x) := rfl
variable [Roomy F]
abbrev noteAt : Code := .comp .snd (.comp .snd .snd)
abbrev deskAt : Code := .pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))
theorem ev_point {s : Noted V.G (Y V k)} {u : Val} {y : Fin F.U × Fin F.N} (h : notes s.1 u) (e : run lib c v = pure (u, m)) (e' : run lib c' v = pure (code y, m')) :
    Ev lib v (s.1.points y.1 y.2) asCode (ap .get (.comp .fst c) c') (m + m' + 1100) :=
  (ev_get (f := fun y : Fin F.U × Fin F.N => s.1.points y.1 y.2) (evAfter (k := m) (rd .fst 1 h.1) e) (⟨_, _, e', ⟨rfl, size_pair y⟩, le_rfl⟩ : Ev lib v y (sized 522) c' m')).le (by omega)
variable (K) in
theorem pointsMove_made (k : ℕ) (hk : k ≤ 16) : Made 14500 fun c => ∀ P tabs J b κ i (s : Noted V.G (Y V k)) w, wide F ≤ b → laid K P tabs s w →
    Ex lib 0 J (pair (code (.points κ i : Full.Move V.G (Y V k))) w) (hostOf P (.points κ i) s) (Left K P tabs b w) c (F.Λ * 2 ^ 29 + 2 ^ 28 + 2 ^ 20) := by
  obtain ⟨N₁, N, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun P tabs J b κ i s w hb ⟨t, rest, u, e, hd, hu⟩ => ?_, ?_⟩
  · have hs : laid K P tabs s w := ⟨t, rest, u, e, hd, hu⟩
    subst e
    have one : Does J (At (plain K P tabs t)) (code (κ, i)) (pts (κ, i) >>= fun y => pure (some (pointsOf P y))) asCode _ _ (0 + 0) :=
      ((both_made K k hk).spec J _ (κ, i)).bind fun y => does_desk fun s w _ h => code_some (evAfter (c' := .pair (.comp .snd .fst) (.comp wtsAt .snd)) (k := 17)
        ((points_made V k hk).spec P y.a _ _ y.ok h.1.2.2.2.2.2.1) rfl)
    rw [bind_pure_comp] at one
    have big (x : Option (Party V.G → (Lot V.G → RangeKeys.Op) × (Fin k → Fq))) : (code x).size ≤ b := (size_some fun f => size_fn (b := F.Λ * 427 + 403) fun j => by
      have : (code (f j).1).size ≤ F.Λ * (426 + 1) + 1 := size_fn fun a => op_size ((f j).1 a)
      have := nums_size (f j).2
      change (code (f j).1).size + (code (f j).2).size + 1 ≤ _; omega).trans (le_trans (by unfold wide; nlinarith) hb)
    rw [host_points]
    exact (ex_if (ev_not (ev_none (ev_point (y := (κ, i)) hu (c := noteAt) (m := 5) rfl (c' := .comp .snd .fst) (m' := 3) rfl)))
      (fun _ => (wrapped one (Nat.zero_le _) big hd hu).after (c' := .pair (.pair (.comp .snd .fst) deskAt) noteAt) (k := 19) rfl)
      fun _ => refused hs (big none) (c := .snd) (m := 1) rfl).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
variable (K) in
theorem scoresMove_made (k : ℕ) (hk : k ≤ 16) (P : Fin V.G.f ↪ Party V.G) : Made 13000 fun c => ∀ tabs J b κ i φ (s : Noted V.G (Y V k)) w, wide F ≤ b → laid K P tabs s w →
    Ex lib 0 J (pair (code (.scores κ i φ : Full.Move V.G (Y V k))) w) (hostOf P (.scores κ i φ) s) (Left K P tabs b w) c (F.Λ * (2 ^ 31 + 2 ^ 30) + 2 ^ 28 + 2 ^ 20) := by
  obtain ⟨N₁, N, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun tabs J b κ i φ s w hb ⟨t, rest, u, e, hd, hu⟩ => ?_, ?_⟩
  · have hs : laid K P tabs s w := ⟨t, rest, u, e, hd, hu⟩
    subst e
    let v := pair (code (.scores κ i φ : Full.Move V.G (Y V k))) (pair t (pair rest u))
    have one (x : Lot V.G → Party V.G → Dealt) : Does J (At (plain K P tabs t)) (pair (code (κ, i)) (pair (code (rowsOf φ)) (code x))) (pts (κ, i) >>= fun y => (fun t => some (scoresOf P φ x y t)) <$>
        StateT.lift (sample (unif ((Fin k → Fq) × (Fin V.G.f → Fin k → Fq))))) asCode _ _ (0 + (0 + 0)) :=
      (((both_made K k hk).spec J _ (κ, i)).up .fst (k := 1) rfl).bind fun y => by
        rw [← bind_pure_comp]
        exact (does_lift fun _ _ _ _ => ex_both ((line_made k (hk.trans (by decide))).spec _ _ J) ((grid_made _ k few (hk.trans (by decide))).spec _ _ J)).bind fun z =>
          does_desk fun s w _ h => code_some (evAfter (c' := .pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.pair (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd .fst)) (.comp wtsAt .snd)))
            (k := 31) ((scores_made V k hk P).spec φ x y.a z.a _ _ _ y.ok z.ok h.1.2.2.2.2.2.1) rfl)
    have big (x : Option (Party V.G → Fin k → Fq)) : (code x).size ≤ b := (size_some fun f => size_fn (b := 401) fun j => (nums_size (f j)).trans (by omega)).trans
      (le_trans (by unfold wide; nlinarith) hb)
    let name : Code := .pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd .fst)))
    have key (z : Val) : Ev lib (pair v z) (κ, i) (sized 522) (.comp name .fst) 15 := rd _ _ ⟨rfl, size_pair _⟩
    have set (z : Val) : Ev lib (pair v z) s.1.scored asSet (.comp (.comp .snd (.comp .snd noteAt)) .fst) 11 := rd _ _ hu.2.2
    have new (z : Val) : Ev lib (pair v z) { s.1 with scored := insert (κ, i) s.1.scored } notes _ _ :=
      ((rd (x := ()) (r := fun _ a => a = u.fst) (.comp (.comp .fst noteAt) .fst) 9 rfl).two ((rd (x := ()) (r := fun _ a => a = u.snd.fst) (.comp (.comp .fst (.comp .snd noteAt)) .fst) 11 rfl).two
        ((set z).insert (s' := insert (κ, i) s.1.scored) (key z) fun _ => Set.mem_insert_iff))).as fun _ ⟨_, _, e₁, e₂, _, _, e₃, e₄, e₅⟩ => by
          subst e₁ e₂ e₃ e₄; exact ⟨hu.1, hu.2.1, e₅⟩
    have go (x : Lot V.G → Party V.G → Dealt) := Ex.from ((rd (E := lib) (v := pair v (code x)) (x := ()) (r := fun _ a => a = pair (pair (code (κ, i)) (pair (code (rowsOf φ)) (code x))) (pair t rest))
      (.pair (.pair (.comp name .fst) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd)) (.comp deskAt .fst)) 39 rfl).two (new (code x)))
      fun _ ⟨_, a, e₁, e₂, e₃⟩ => by
        subst e₁ e₂; exact wrapped (n' := { s.1 with scored := insert (κ, i) s.1.scored }) (rest₀ := pair rest u) (one x) (Nat.zero_le _) big hd e₃
    rw [host_scores]
    exact (ex_opt (fun o : Option (Lot V.G → Party V.G → Dealt) => o.elim (pure (none, s)) fun x => if (κ, i) ∉ s.1.scored then
        ends { s.1 with scored := insert (κ, i) s.1.scored } <$> (pts (κ, i) >>= fun y => (fun t => some (scoresOf P φ x y t)) <$>
          StateT.lift (sample (unif ((Fin k → Fq) × (Fin V.G.f → Fin k → Fq))))) (s.1.shown, s.2) else pure (none, s))
      (Nilas.Core.code_maybe (ev_point (y := (κ, i)) hu (c := noteAt) (m := 5) rfl (c' := name) (m' := 13) rfl)) (fun _ => refused hs (big none) (c := .snd) (m := 1) rfl)
      fun x _ => ex_if (ev_not (evMem (h := set x.w) (h' := key x.w))) (fun _ => by rw [show x.w = _ from x.ok]; exact go x.a)
        fun _ => refused hs (big none) (c := .comp .snd .fst) (m := 3) rfl).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
section
variable [Data V.Γ.Sig] {W b Γ : ℕ} {f τ : Move V.G → ℕ} {ζ : Draw V.G → ℕ}
abbrev Mv (V : View F) [Data V.Γ.Sig] (W b : ℕ) (f τ : Move V.G → ℕ) (ζ : Draw V.G → ℕ) (Γ : ℕ) :=
  movePort (fun _ : Draw V.G => Blocks × (Fin 17 → Fq)) Move.isHash (Range.Fit W) Shows b f τ ζ Γ
omit [Roomy F] in
theorem ex_move (x : Move V.G) (hx : ¬ x.isHash) (h : Range.Fit W x) : Ex lib 0 (Mv V W b f τ ζ Γ) (code x) (call (R := Two Move.Reply (Answer (Y V k))) (.inl x))
    (fun r w => sized b (α := x.Reply) r w ∧ Shows x r) (.comp .ask (.pair (.num 0) .id)) (f x + W + Γ + 60) :=
  (Ex.after (c := .ask) (u := code (.inl x : Move V.G ⊕ Draw V.G)) (k := 3) (n := W + 2 + (f x + 50 + Γ)) ⟨Sim.ask (J := Mv V W b f τ ζ Γ) (x := .inl x) ⟨rfl, fun _ e => .inr (Sum.inl.inj e ▸ h)⟩
    fun r w hr => Sim.ret ⟨⟨hr.1, hr.2 hx⟩, by
      have := h.2
      change 1 + (code x).size + 1 + (0 + if x.isHash then _ else _) ≤ _; rw [if_neg hx]; omega⟩⟩ rfl).mono (fun _ _ => id) (by omega)
variable (K) in
theorem seedsMove_made (c : Code) : Made (c.size + 11700) fun c' => ∀ k P tabs W b f τ ζ Γ κ l (s : Noted V.G (Y V k)) w, (∀ t, Backs (plain (k := k) K P tabs t) c) → wide F ≤ b →
    Fit W (.seeds κ l : Full.Move V.G (Y V k)) → laid K P tabs s w → Ex lib 0 (Mv V W b f τ ζ Γ) (pair (code (.seeds κ l : Full.Move V.G (Y V k))) w) (hostOf P (.seeds κ l) s)
      (Left K P tabs b w) c' (f (.ask κ l .spares) + W + Γ + F.N * F.Λ * 2 ^ 39 + 400010000) := by
  obtain ⟨N₁, N, -⟩ := ranges (F := F)
  have : Sized c c.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun k P tabs W b f τ ζ Γ κ l s w hc hb hW ⟨t, rest, u, e, hd, hu⟩ => ?_, ?_⟩
  · have hs : laid K P tabs s w := ⟨t, rest, u, e, hd, hu⟩
    subst e
    let v := pair (code (.seeds κ l : Full.Move V.G (Y V k))) (pair t (pair rest u))
    have big (x : Option (Party V.G → Lot V.G → RangeKeys.Op)) : (code x).size ≤ b := (size_some fun g => size_fn (b := F.Λ * 427 + 1) fun j => size_fn fun a => op_size (g j a)).trans
      (le_trans (by unfold wide; nlinarith) hb)
    let name : Code := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst))))
    have go (z : Val) (x : Party V.G → Lot V.G → Dealt × Pair × RangeKeys.Op) (hx : ∀ i b, Little 24 (x i b).2.1) (d : Deal V.G) :=
      (wrapped (J := Mv V W b f τ ζ Γ) (rest₀ := pair rest u) ((sharing_made K c).spec k _ (plain K P tabs t) (hc t) (fun _ => trivial) κ l x d hx) le_rfl big hd hu).after
        (v := pair (pair (pair v z) (code x)) (code d)) (c' := .pair (.pair (.pair (.comp name (.comp .fst (.comp .fst .fst))) (.pair (.comp .snd .fst) .snd))
          (.comp deskAt (.comp .fst (.comp .fst .fst)))) (.comp noteAt (.comp .fst (.comp .fst .fst)))) (k := 57) rfl
    have dl (z z' : Val) : Ev lib (pair (pair v z) z') (s.1.deal κ l) (maybe asCode) _ _ := Nilas.Core.code_maybe
      (ev_get (f := fun y : Fin F.U × Fin F.N => s.1.deal y.1 y.2) (x := (κ, l)) (rd (.comp (.comp .fst (.comp .snd noteAt)) (.comp .fst .fst)) 13 hu.2.1)
        (rd (r := sized 522) (.comp name (.comp .fst .fst)) 21 ⟨rfl, size_pair _⟩))
    have ask := (ex_move (k := k) (b := b) (f := f) (τ := τ) (ζ := ζ) (Γ := Γ) (.ask κ l .spares) nofun ⟨trivial, (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans hW.2)⟩).after
      (v := v) (c' := .comp .snd .fst) (k := 3) rfl
    have after (o : Option (Party V.G → Lot V.G → Dealt × Pair × RangeKeys.Op)) (ho : ∀ x ∈ o, ∀ i b, Little 24 (x i b).2.1) :
        Ex lib 0 (Mv V W b f τ ζ Γ) (pair v (code o)) (seedsOn P κ l s o (s.1.deal κ l)) (Left K P tabs b (pair t (pair rest u))) _ (F.N * F.Λ * 2 ^ 39 + 400005000) :=
      (ex_opt (fun o => seedsOn P κ l s o (s.1.deal κ l)) (Nilas.Core.code_maybe (ev_snd rfl)) (fun _ => refused hs (big none) (c := .comp .snd .fst) (m := 3) rfl)
        fun x hx => ex_opt (fun o' => seedsOn P κ l s (some x.a) o') (dl _ _) (fun _ => refused hs (big none) (c := .comp .snd (.comp .fst .fst)) (m := 5) rfl)
          fun d _ => by rw [show x.w = _ from x.ok, show d.w = _ from d.ok]; exact go _ x.a (ho _ hx) d.a).mono (fun _ _ => id) (by omega)
    rw [host_seeds]
    exact (ex_then ask fun o => by rw [show o.w = _ from o.ok.1.1]; exact after o.a o.ok.2).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
omit [Roomy F] [Data V.Γ.Sig] in
theorem ev_else {x : α} {r : Rep α} {t e : Code} (h : run lib c v = pure (num 0, m)) (h' : Ev lib v x r e n) : Ev lib v x r (.ite c t e) (m + n + 1) :=
  let ⟨w, _, a, b, d⟩ := h'.out; ⟨w, _, run_else h a, b, by omega⟩
omit [Roomy F] [Data V.Γ.Sig] in
theorem ev_then {x : α} {r : Rep α} {t e : Code} {u : Val} (h : run lib c v = pure (u, m)) (hu : u ≠ num 0) (h' : Ev lib v x r t n) : Ev lib v x r (.ite c t e) (m + n + 1) :=
  let ⟨w, _, a, b, d⟩ := h'.out; ⟨w, _, run_then h hu a, b, by omega⟩
abbrev offThree : Code := ap .add (ap .sub (.num 3) (.comp .fst .fst)) (ap .sub (.comp .fst .fst) (.num 3))
/-- On ((the tag of a request, its field, the points in its reply), the session and party, the notes). -/
abbrev noteCode : Code := .ite (.comp .fst .fst) (.ite offThree (.comp .snd .snd)
    (.pair (.comp .fst (.comp .snd .snd)) (.pair (ap .put (.comp .fst (.comp .snd (.comp .snd .snd))) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .fst (.comp .snd .fst)))))
      (.comp .snd (.comp .snd (.comp .snd .snd))))))
  (.pair (ap .put (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd (.comp .snd .fst))))) (.comp .snd (.comp .snd .snd)))
/-- On ((the code of a move, the notes), the code of its reply): the notes that see the reply. -/
abbrev seeCode : Code := .ite (ap .sub (.num 3) (.comp .fst (.comp .fst .fst))) (.ite .snd (.comp noteCode
      (.pair (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd (.comp .snd .snd))))
        (.pair (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))) (.comp .snd .fst))))
    (.comp .snd .fst)) (.comp .snd .fst)
omit [Roomy F] [Data V.Γ.Sig] in
theorem run_off (j : ℕ) (hj : j < 16) (a b : Val) : ∃ m ≤ 60, run lib offThree (pair (pair (num j) a) b) = pure (num (3 - j + (j - 3)), m) :=
  ⟨Nat.size 3 + 1 + 3 + 1 + (Nat.size 3 + j.size + 1) + 1 + (3 + (Nat.size 3 + 1) + 1 + (j.size + Nat.size 3 + 1) + 1) + 1 + ((3 - j).size + (j - 3).size + 1) + 1, by
    have := Nat.size_le.2 (show j < 2 ^ 4 from hj); have := Nat.size_le.2 (show 3 - j < 2 ^ 4 by omega); have := Nat.size_le.2 (show j - 3 < 2 ^ 4 by omega)
    rw [show Nat.size 3 = 2 by decide]; omega, rfl⟩
theorem ev_see {n : Full.Notes V.G (Y V k)} {u : Val} (h : notes n u) (x : Move V.G) (hx : ¬ x.isHash) (y : x.Reply) :
    Ev lib (pair (pair (code x) u) (code y)) (n.see x y) notes seeCode 1300 := by
  have s3 : Nat.size 3 = 2 := by decide
  have tag (j : ℕ) (a b : Val) : run lib (ap .sub (.num 3) (.comp .fst (.comp .fst .fst))) (pair (pair (pair (num j) a) u) b) =
    pure (num (3 - j), Nat.size 3 + 1 + 5 + 1 + (Nat.size 3 + j.size + 1) + 1) := rfl
  obtain x | ⟨e, op⟩ | ⟨κ, l, x⟩ | ⟨i, m⟩ := x
  · exact absurd rfl hx
  · exact absurd rfl hx
  · have sz := size_pair (F := F) (κ, l)
    have pts (y) : table asCode (fun z : Fin F.U × Fin F.N => update n.points κ (update (n.points κ) l y) z.1 z.2) (u.fst.put (code (κ, l)).path (code y)) :=
      (update_pair n.points y).symm ▸ Nilas.Core.table_put (x := (κ, l)) h.1 rfl
    have dls (y) : table asCode (fun z : Fin F.U × Fin F.N => update n.deal κ (update (n.deal κ) l y) z.1 z.2) (u.snd.fst.put (code (κ, l)).path (code y)) :=
      (update_pair n.deal y).symm ▸ Nilas.Core.table_put (x := (κ, l)) h.2.1 rfl
    obtain _ | y := y
    · exact (ev_then (tag 2 _ _) (by simp) (ev_else (m := 1) rfl (rd (.comp .snd .fst) 3 (by cases x <;> exact h)))).le (by decide)
    have close {j : ℕ} {a : Val} {n' : Full.Notes V.G (Y V k)} (e : code x = pair (num j) a)
        (H : Ev lib (pair (pair (num j) (pair a (code y).snd)) (pair (code (κ, l)) u)) n' notes noteCode 1200) :
        Ev lib (pair (pair (code (.ask κ l x : Move V.G)) u) (code (some y))) n' notes seeCode 1300 :=
      (ev_then (tag 2 _ _) (by simp) (ev_then (m := 1) (u := code (some y)) rfl nofun (evAfter (k := 51) H (by
        change run lib _ (pair (pair (pair _ (pair _ (pair _ (code x)))) u) _) = _; rw [e]; rfl)))).le (by decide)
    have other {j : ℕ} {a b : Val} (h₀ : j ≠ 0) (h₃ : j ≠ 3) (hj : j < 16) : Ev lib (pair (pair (num j) a) (pair b u)) n notes noteCode 1200 :=
      let ⟨m, l, e⟩ := run_off j hj a (pair b u)
      (ev_then (m := 3) rfl (fun z => h₀ (num.inj z)) (ev_then e (fun z => by have := num.inj z; omega) (rd (.comp .snd .snd) 3 h))).le (by omega)
    have deal (a : Val) (x : Lot V.G → Party V.G → Dealt) : Ev lib (pair (pair (num 0) (pair a (code x))) (pair (code (κ, l)) u))
        { n with points := update n.points κ (update (n.points κ) l (some x)) } notes noteCode 1200 :=
      Ev.le (ev_else (m := 3) (n := 5 + (3 + (2 + 5 + 1) + 1) + 1 + 2 * (code (κ, l)).size + 1 + 5 + 1) rfl
        ⟨pair (u.fst.put (code (κ, l)).path (code (some x))) u.snd, _, rfl, ⟨pts _, h.2⟩, le_rfl⟩) (by omega)
    have echo (a : Val) (d : Deal V.G) : Ev lib (pair (pair (num 3) (pair (code d) a)) (pair (code (κ, l)) u))
        { n with deal := update n.deal κ (update (n.deal κ) l (some d)) } notes noteCode 1200 :=
      let ⟨m, l', e⟩ := run_off 3 (by decide) (pair (code d) a) (pair (code (κ, l)) u)
      Ev.le (ev_then (m := 3) (u := num 3) rfl nofun (ev_else (n := 5 + (7 + (3 + (2 + 5 + 1) + 1) + 1 + 2 * (code (κ, l)).size + 1 + 7 + 1) + 1) e
        ⟨pair u.fst (pair (u.snd.fst.put (code (κ, l)).path (code (some d))) u.snd.snd), _, rfl, ⟨h.1, dls _, h.2.2⟩, le_rfl⟩)) (by omega)
    cases x
    case deal => exact close rfl (deal _ y.2)
    case echoDeal d => exact close rfl (echo _ d)
    all_goals exact close rfl (other (by simp) (by simp) (by simp))
  · exact (ev_else (tag 3 _ _) (rd (.comp .snd .fst) 3 h)).le (by decide)
abbrev baseCode : Code := .comp (.pair .snd (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst)))
  (.comp seeCode (.pair (.pair (.comp .snd (.comp .fst .fst)) (.comp noteAt .fst)) .snd))))) (.pair .id (.comp (.comp .ask (.pair (.num 0) .id)) (.comp .snd .fst)))
theorem base_ex (x : Move V.G) (hx : ¬ x.isHash) (hW : Fit W (.base x : Full.Move V.G (Y V k))) {s : Noted V.G (Y V k)} {w} (hs : laid K P tabs s w) :
    Ex lib 0 (Mv V W b f τ ζ Γ) (pair (code (.base x : Full.Move V.G (Y V k))) w) (hostOf P (.base x) s) (Left (α := x.Reply) K P tabs b w) baseCode (f x + W + Γ + 1500) := by
  obtain ⟨t, rest, u, rfl, hd, hu⟩ := hs
  rw [host_base]
  refine (Ex.mapBy (m' := 1400) ((ex_move x hx ⟨hW.1, (Nat.le_add_left _ _).trans ((Nat.le_succ _).trans hW.2)⟩).after (c' := .comp .snd .fst) (k := 3) rfl) fun y => ?_).mono
    (fun _ _ => id) (by omega)
  obtain ⟨z, j, e, p, l⟩ := (evAfter (v := pair (pair (code (.base x : Full.Move V.G (Y V k))) (pair t (pair rest u))) y.w)
    (c' := .pair (.pair (.comp .snd (.comp .fst .fst)) (.comp noteAt .fst)) .snd) (k := 15) (ev_see hu x hx y.a) (by rw [y.ok.1.1]; rfl)).out
  exact ⟨pair y.w (pair t (pair rest z)), 1 + (5 + (7 + j + 1) + 1) + 1, by
    change Prog.bind (Prog.bind (Prog.bind (run lib (.comp seeCode _) _) _) _) _ = _; rw [e]; rfl,
    ⟨⟨y.ok.1, _, _, _, rfl, by cases x <;> first | exact hd | (rename_i x; obtain ⟨_ | _, _, _⟩ := y <;> cases x <;> exact hd), p⟩, trivial, 0, by omega, no_write _, trivial⟩, by omega⟩
end
theorem layerCode (F : Form) [Roomy F] (h : BackCode F) : LayerCode F := fun V _ _ P K k hk => by
  obtain ⟨tabs, start, c, s₁, s₂, hs, hc⟩ := h
  have : Sized start (2 ^ 17) := ⟨s₁⟩
  have : Sized c (2 ^ 16) := ⟨s₂⟩
  have : Sized (seedsMove_made K c).code (2 ^ 16 + 11700) := ⟨(Exists.choose_spec (seedsMove_made K c)).2.trans (by omega)⟩
  let cs : List Code := [baseCode, .num 0, (pointsMove_made K k hk).code, (seedsMove_made K c).code, (scoresMove_made K k hk P).code]
  refine ⟨laid K P tabs, ⟨.pair .id (.pair (.num 0) (.pair (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (wts_made P).code start))))) (.num 0))), .num 0,
    pick (.comp .fst .fst) cs 0, .fst⟩, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel),
    fun s w ⟨t, rest, u, e, hd, _⟩ => ⟨t, _, e, hd.1.1⟩, fun W b f τ ζ hb hi => ⟨fun i => ?_, fun Γ y s t hy hW hS => ?_, fun a s t _ => ex_pure (rd .fst 1 ⟨rfl, rfl⟩) |>.mono (fun _ _ => id) (by decide),
      fun s w ⟨t, rest, u, e, hd, _⟩ => e ▸ ⟨_, Nat.lt_succ_self _, cells_room hd.1, trivial⟩⟩⟩
  · obtain ⟨a, j, e₁, p₁, l₁⟩ := ((wts_made P).spec (code i)).out
    obtain ⟨a', j', e₂, p₂, l₂⟩ := (hs (code i)).out
    exact ex_pure ⟨pair (code i) (pair (num 0) (pair (pair (num 0) (pair (num 0) (pair (num 0) (pair (num 0) (pair a a'))))) (num 0))),
      1 + (1 + (1 + (1 + (1 + (1 + (j + j' + 1) + 1) + 1) + 1) + 1 + 1 + 1) + 1) + 1, by simp only [run, e₁, e₂]; rfl,
      ⟨⟨rfl, hi i⟩, _, _, _, rfl, ⟨cells_blank, fun _ => get_zero _, fun _ => get_zero _, fun _ => get_zero _, fun _ => get_zero _, p₁, p₂⟩,
        fun _ => get_zero _, fun _ => get_zero _, asSet_zero fun _ => id⟩, by dsimp only; omega⟩
  · have close {tag : ℕ} {d : Code} {n : ℕ} (ht : (code y).fst = num tag) (hd : cs[tag]? = some d) (h8 : tag ≤ 4)
        (H : Ex lib 0 (Mv V W b f τ ζ Γ) (pair (code y) t) (hostOf P y s) (Left K P tabs b t) d n)
        (fee : n + 100 ≤ sends f y + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + (if isSeeds y then F.N * F.Λ * 2 ^ 39 else 0) + 1 * Γ) :
        Ex lib 0 (Mv V W b f τ ζ Γ) (pair (code y) t) (hostOf P y s) (Left K P tabs b t) (pick (.comp .fst .fst) cs 0)
          (sends f y + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + (if isSeeds y then F.N * F.Λ * 2 ^ 39 else 0) + 1 * Γ) := by
      have st : tag.size ≤ 3 := Nat.size_le.2 (by omega)
      have := Nat.mul_le_mul (show tag + 1 ≤ 5 by omega) (show 3 + 3 * tag.size + 6 ≤ 18 by omega)
      exact (Ex.pick (k := tag) (m := 3) (by rw [← ht]; rfl) hd H).mono (fun _ _ => id) (by omega)
    rw [show (layer P (laid K P tabs)).host y s = hostOf P y s by unfold hostOf; rw [← held_eq]; rfl]
    obtain x | _ | ⟨κ, i⟩ | ⟨κ, l⟩ | ⟨κ, i, φ⟩ := y
    · exact close (tag := 0) rfl rfl (by decide) (base_ex x hy hW hS) (by simp only [sends]; omega)
    · exact absurd rfl hy
    · exact close (tag := 2) rfl rfl (by decide) ((pointsMove_made K k hk).spec P tabs _ b κ i s t hb hS) (by omega)
    · exact close (tag := 3) rfl rfl (by decide) ((seedsMove_made K c).spec k P tabs W b f τ ζ Γ κ l s t (fun _ Q R J e x w => hc Q R J V k e x w) hb hW hS)
        (by rw [if_pos (by rfl)]; simp only [sends]; omega)
    · exact close (tag := 4) rfl rfl (by decide) ((scoresMove_made K k hk P).spec tabs _ b κ i φ s t hb hS) (by omega)
end Cost.Range.Seeds
