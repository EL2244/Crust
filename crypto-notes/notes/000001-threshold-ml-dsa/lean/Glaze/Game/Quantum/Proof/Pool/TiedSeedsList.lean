import Glaze.Game.Quantum.Proof.Pool.TiedSeedsOpen
import Glaze.Game.Quantum.Proof.Pool.TiedFind
/-! # Step 2 of a pool -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (pooling sec)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {c : Clerk Γ} {b : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {u u' : Up Γ} {co co' : CoinSt Γ} {lo : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)}
  {own : Party Γ.ρ → Label Γ → Dig → Prop} {value : Label Γ → Ext} {listed : Set (Label Γ × Dig)} {h : Label Γ} {cm : Dig}
variable (g) in
/-- The clerk after it measured a commitment and made its stand-in. -/
def replaced (c : Clerk Γ) (i : Party Γ.ρ) (h : Label Γ) (cm : Dig) (r : Option (Ext × Option B32)) : Clerk Γ :=
  { c with found := update c.found (h, cm) (some r), stand := update c.stand (h, cm) (some (c.salt i h, g.tab (h, 0, c.salt i h))) }
theorem Marks.replace (m : Marks g C own c value listed) (kind : h.1 ≠ 2) (e : c.made h ≠ some cm) (li : (h, cm) ∈ listed) (ow : own i h cm) (r) :
    Marks g C own (replaced g c i h cm r) value listed := { m with
  found := fun h' cm' x => by
    by_cases y : (h', cm') = (h, cm)
    · cases y; exact ⟨li, e⟩
    · exact m.found h' cm' (by simpa only [replaced, update_of_ne y] using x)
  stands := fun h' cm' x => by
    by_cases y : (h', cm') = (h, cm)
    · cases y; simp [replaced]
    · simpa only [replaced, update_of_ne y] using m.stands h' cm' x
  stand := fun h' cm' y x => by
    by_cases v : (h', cm') = (h, cm)
    · cases v
      obtain rfl : _ = y := by simpa [replaced] using x
      refine ⟨kind, rfl, ?_, i, by simp [Lists.salt], ow⟩
      show (c.opened h).elim _ _
      rcases o : c.opened h with _ | z
      · exact fun j hj => by simp [Lists.salt, hj, o]
      · exact fun x => by simpa [Lists.salt, o] using congrFun x 1
    · exact m.stand h' cm' y (by simpa only [replaced, update_of_ne v] using x) }
theorem Later.replace (e : c.found (h, cm) = none) (e' : c.stand (h, cm) = none) (r) : Later c value co (replaced g c i h cm r) value co :=
  { (Later.refl : Later c value co c value co) with
    found := fun y x => update_of_ne (fun (v : y = (h, cm)) => x (v ▸ e)) ..
    stand := fun y x => update_of_ne (fun (v : y = (h, cm)) => x (v ▸ e')) .. }
theorem law_replace (kind : h.1 ≠ 2) (e : c.made h ≠ some cm) (e' : c.stand (h, cm) = none) (e'' : c.found (h, cm) = none) (s : Hall Γ) :
    lawWith (deskR g C K k D Qa Qs Qr) (c.replace i h cm) (d, s, ()) = (D.pick (h, cm) d).map fun r => (replaced g c i h cm (r.1.map (·.2)), r.2, s, ()) := by
  rw [Clerk.replace, if_neg (by simp [e, e']), lawWith_seq, law_inside, law_find _ (h, cm) (by simp [e, e'']), PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  obtain ⟨n, id, l⟩ := h
  obtain rfl | rfl : n = 0 ∨ n = 1 := by revert kind; dsimp only; omega
  · exact (gives_given (z := .tossCommit id l _) (gives_askR _)).then_eq _
  · exact (gives_given (z := .checkCommit id l _) (gives_askR _)).then_eq _
/-- The commitments of a list, party by party. -/
def pairsOf (id : B32) (ls : List (Party Γ.ρ)) (lines : Party Γ.ρ → Line) : List (Label Γ × Dig) :=
  ls.flatMap fun l => [((0, id, l), (lines l).2.1), ((1, id, l), (lines l).2.2)]
theorem fold_pairs (c : Clerk Γ) (ls : List (Party Γ.ρ)) (lines : Party Γ.ρ → Line) :
    ls.foldlM (fun (s : Clerk Γ) l => do (← s.replace (V := V) i (0, id, l) (lines l).2.1).replace i (1, id, l) (lines l).2.2) c =
      (pairsOf id ls lines).foldlM (fun s y => s.replace i y.1 y.2) c := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih => simp only [pairsOf, List.flatMap_cons, List.cons_append, List.nil_append, List.foldlM_cons, LawfulMonad.bind_assoc] at ih ⊢; simp only [ih]
theorem perm_pairs (ls : List (Party Γ.ρ)) (lines : Party Γ.ρ → Line) : List.Perm ((ls.map fun l => (((0, id, l), (lines l).2.1) : Label Γ × Dig)) ++
    ls.map fun l => ((1, id, l), (lines l).2.2)) (pairsOf id ls lines) := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih => exact .cons _ (List.perm_middle.trans (.cons _ ih))
/-- The bureau after both lists of commitments were measured. -/
def Bureau.heardAll (b : Bureau Γ) (id : B32) (S : Finset (Party Γ.ρ)) (lines : Party Γ.ρ → Line) (t : Lists Γ) : Bureau Γ :=
  (b.heard (S.toList.map fun l => ((0, id, l), (lines l).2.1)) t).heard (S.toList.map fun l => ((1, id, l), (lines l).2.2)) t
theorem law_holds (sw : D.Swaps) (S lines) (f : Bureau Γ → Coded Γ (Full V) α) (w) : lawWith (deskL g D)
    ((kit₂ C).raise (b.hold 6 0 id S fun l => (lines l).2.1) >>= fun b => (kit₂ C).raise (b.hold 6 1 id S fun l => (lines l).2.2) >>= f) w =
      (lawWith (deskM g D) (finds b.toLists (pairsOf id S.toList lines)) w).bind fun r => lawWith (deskL g D) (f (b.heardAll id S lines r.1)) r.2 := by
  rw [← law_finds_perm sw (perm_pairs ..), finds_append, lawWith_seq, lawWith_seq, law_hold, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [comp_apply, lawWith_seq, law_hold, PMF.bind_map]; rfl
variable (g C K k) in
/-- The states of both sides while a list is measured. -/
def Listing (own : Party Γ.ρ → Label Γ → Dig → Prop) (c : Clerk Γ) (u : Up Γ) (co : CoinSt Γ) (b : Bureau Γ) (s : Hall Γ) (r : Lists Γ × τ × Unit)
    (r' : Clerk Γ × τ × Hall Γ × Unit) : Prop := r'.2 = (r.2.1, s, ()) ∧ Base g C K k own (u, co, { b with toLists := r.1 }) r'.1 s.2 ∧
  Later c b.value co r'.1 b.value co ∧ r'.1.chair = c.chair ∧ r'.1.block = c.block ∧ r'.1.opened = c.opened ∧ r'.1.made = c.made
theorem finds_tied {s : Hall Γ} (B : Base g C K k own (u, co, b) c s.2) (ys : List (Label Γ × Dig))
    (ok : ∀ y ∈ ys, y.1.1 ≠ 2 ∧ y ∈ b.listed ∧ own i y.1 y.2) :
    Until (fun _ => False) (fun r r' => Listing g C K k own c u co b s r r' ∧ ∀ y ∈ ys, r'.1.made y.1 = some y.2 ∨ r'.1.stand y ≠ none)
      (lawWith (deskM g D) (finds b.toLists ys) (d, ()))
      (lawWith (deskR g C K k D Qa Qs Qr) (ys.foldlM (fun (s : Clerk Γ) y => s.replace i y.1 y.2) c) (d, s, ())) := by
  refine (until_fold (Bad := fun _ => False) (Done := fun y (c : Clerk Γ) => c.made y.1 = some y.2 ∨ c.stand y ≠ none) (fun _ _ x => x.elim) ys ?_
    (r := (b.toLists, d, ())) (r' := (c, d, s, ())) ⟨rfl, B, .refl, rfl, rfl, rfl, rfl⟩).mono fun _ _ _ x => ⟨x.1, x.2.1⟩
  rintro ⟨h, cm⟩ m ⟨t, d₁, ⟨⟩⟩ ⟨c₁, _⟩ ⟨rfl, B₁, l₁, e₁, e₂, e₃, e₄⟩
  obtain ⟨kind, li, ow⟩ := ok _ m
  obtain rfl : c₁.toLists = t := B₁.lists
  dsimp only at B₁ l₁ e₁ e₂ e₃ e₄ kind ow ⊢
  by_cases x : c₁.made h = some cm ∨ c₁.stand (h, cm) ≠ none
  · rw [Clerk.replace, if_pos x, Lists.find, if_pos (x.imp_right B₁.marks.seen)]
    exact .pure fun _ => ⟨⟨rfl, B₁, l₁, e₁, e₂, e₃, e₄⟩, x, fun _ y => y⟩
  obtain ⟨x, y⟩ := not_or.1 x
  have y := not_not.1 y
  have z := (B₁.marks.stands h cm kind).1 y
  rw [law_replace kind x y z, law_find _ (h, cm) (by simp [x, z])]
  refine .maps _ fun r _ _ => ?_
  have la : Later c₁ b.value co _ b.value co := .replace (g := g) (i := i) z y (r.1.map (·.2))
  have ma := B₁.marks.replace kind x li ow (r.1.map (·.2))
  exact ⟨⟨rfl, B₁.still la rfl rfl rfl rfl B₁.board B₁.joins B₁.tr B₁.tr' B₁.coins B₁.lam B₁.fit rfl B₁.keys B₁.key B₁.pair ma (B₁.pages.later la B₁.marks ma rfl),
    l₁.trans la, e₁, e₂, e₃, e₄⟩, .inr (by simp [replaced]), fun _ => la.held ma⟩
theorem gives_seen {σ} : Gives (lowL g C D σ) (· = (co, b, d, ())) (sec .seen) fun _ => none := .of_law ((law_restL ..).trans (PMF.pure_map ..))
theorem pooled2 (N : Γ.ρ.N ≤ 256) (sw : D.Swaps) (lines) : Pooled g C K k D Qa Qs Qr i run id (.pool2 id lines) := by
  rintro ⟨wl, u, co, b⟩ c ⟨lo, u', co', T⟩ d q p p' a e e' z one ch f
  have B := a.core
  dsimp only at e e' z B ⊢
  rw [Kit.middle, e, Option.elim_some, clerkPool, Clerk.before]
  dsimp only
  by_cases h : p.step = 1 ∧ lines i = p.own
  swap
  · rw [if_neg fun x => h x.2, if_neg (by rw [f.step, f.own]; exact fun x => h ⟨by omega, x.2⟩)]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, B, a.owed⟩
  have hq : q.step = 1 := by rw [f.step]; omega
  obtain ⟨-, -, -, -, -, mem, -⟩ := z.coins
  rw [if_pos ⟨z.honest, h⟩, if_pos ⟨hq, h.2.trans f.own.symm⟩, law_holds sw, LawfulMonad.bind_assoc, lawWith_seq, fold_pairs, f.set]
  have B₀ : Base g C K k (Owner (c.sit i id { q with step := 2, lines })) (u, co, b.heardAll id p.set lines b.toLists) c (u', co', T) :=
    { B.toBase with marks := { B.marks.owners (Owner.sit fun q₀ x y => by cases ch.symm.trans x; omega) with
        found := fun h cm x => ⟨.inr (.inr (B.marks.found h cm x).1), (B.marks.found h cm x).2⟩ } }
  refine Until.bind (finds_tied (s := (lo, u', co', T)) B₀ _ fun y hy => ?_) (fun _ x => x.elim) ?_
  · simp only [pairsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨l, hl, rfl | rfl⟩ := hy
    · exact ⟨show (0 : Fin 3) ≠ 2 by decide, .inr (.inl (List.mem_map_of_mem hl)), _, chair_sit .., le_rfl, rfl⟩
    · exact ⟨show (1 : Fin 3) ≠ 2 by decide, .inl (List.mem_map_of_mem hl), _, chair_sit .., le_rfl, rfl⟩
  rintro ⟨t, d₁, ⟨⟩⟩ ⟨c₁, _⟩ - ⟨⟨rfl, B₁, l₁, e₁, e₂, e₃, e₄⟩, held⟩
  dsimp only at B₁ l₁ e₁ e₂ e₃ e₄ held ⊢
  have first := z.first one
  rw [← e₄] at first
  have ch₁ : c₁.chair i id = some q := e₁ ▸ ch
  rw [pure_bind, lawWith_seq, law_throughPool (s := (u, co, b.heardAll id p.set lines t)) _ _ z.honest e B.tr, pooling, if_pos h]
  dsimp only
  rw [lawWith_seq, law_showL, PMF.pure_bind]
  dsimp only
  rw [lawWith_map, (completing_none (p := { p with step := 2, lines }) gives_seen mem _ _).law, lawWith_seq,
    law_passed rfl (by simp) z.honest e' B.tr', pooling, if_pos ⟨z.step.trans h.1, by
      simp only [h.2, Clerk.standing, B₁.marks.free first.1, B₁.marks.free first.2, Option.elim_none, z.own]⟩]
  dsimp only
  rw [(gives_showR _).then_eq, lawWith_map, (completing_none (i := i) (p := { p' with step := 2, lines := _ }) gives_seenR (z.set ▸ mem) _ _).law]
  simp only [PMF.pure_map, PMF.pure_bind, Option.getD_some, ch₁, Clerk.after, lawWith_map, PMF.map_comp]
  by_cases fine : ∀ j : Fin 32, j ≠ 0 → g.salt (0, id, i) j = 0
  · refine .bad _ fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_leaves ((kit₂ C).tosses_keeps (s := Bureau.shown _ (0, id, i) (g.salt (0, id, i))) (Or.inr fine) _ _ _) _ y hy
  obtain ⟨B₂, l₂⟩ := B₁.opening (h := (0, id, i)) (show (0 : Fin 3) ≠ 2 by decide) first.1 fine
  obtain ⟨_, x, z₂⟩ := B₂.seat e
  cases e'.symm.trans x
  rw [← f.own] at B₂ l₂ z₂
  have l₃ := (l₁.trans l₂).trans (.sit (q := { q with step := 2, lines }) fun x => (x (B₂.unmade ch₁ (by omega))).elim)
  have z₃ : Sits g C K (Clerk.sit { c₁ with opened := update c₁.opened (0, id, i) (some (g.salt (0, id, i), 0, q.own.2.1)) } i id { q with step := 2, lines })
      b.value co i id { p with step := 2, lines } { p' with
        step := 2, lines := fun l => ((lines l).1, (c₁.standing (0, id, l) (lines l).2.1 0).1, (c₁.standing (1, id, l) (lines l).2.2 0).1) } :=
    { z₂ with
      step := rfl, root := fun _ => rfl, free := fun _ => z₂.free (by omega), empty := fun x => absurd x (by simp)
      chair := fun _ => ⟨_, chair_sit .., { f with step := rfl, lines := rfl, share := fun x => absurd x (by simp) }⟩
      first := fun _ => z₂.first one, fifth := fun x => absurd x (by simp), seeded := fun x => absurd x (by simp), commits := fun x => absurd x (by simp)
      lines := fun _ l hl kind hk => by
        obtain rfl | rfl : kind = 0 ∨ kind = 1 := by omega
        · exact ⟨held ((0, id, l), (lines l).2.1) (List.mem_flatMap.2 ⟨l, mem_toList.2 hl, .head _⟩), rfl⟩
        · exact ⟨held ((1, id, l), (lines l).2.2) (List.mem_flatMap.2 ⟨l, mem_toList.2 hl, .tail _ (.head _)⟩), rfl⟩ }
  have B₃ {v v'} (s s' bo jo tr tr') := B₂.reseat (v := v) (v' := v') (own' := Owner (Clerk.sit { c₁ with
    opened := update c₁.opened (0, id, i) (some (g.salt (0, id, i), 0, q.own.2.1)) } i id { q with step := 2, lines })) s s' bo jo tr tr' z₃
    (B₂.unmade ch₁ (by omega)) (by simp only [Owner, Clerk.sit, e₁]; exact fun _ _ _ x => x)
  refine Until.map (Until.mono (tosses_tied N (B₃ rfl rfl ?_ B.joins rfl rfl)) ?_)
  · simp only [Up.sit, show u'.board = u.board from B.board, z.set]
  rintro ⟨b₃, _⟩ ⟨c₃, _⟩ - ⟨⟨rfl, T₃, rfl, B₃, m⟩, done⟩
  have m₃ := B₂.marks.sit (q := { q with step := 2, lines }) fun x => (x (B₂.unmade ch₁ (by omega))).elim
  refine ⟨rfl, rfl, .logged _ rfl _, ⟨m.owner ▸ B₃, fun j id' p₀ x => ?_, fun j id' p₀ x => ?_⟩,
    a.owed.sit (m.block.trans e₂) e (seats_sit ..) (fun j id' n => seats_sit_ne _ _ n) rfl rfl (by simp) (by simp)⟩
  · by_cases y : id' = id
    · subst y; exact done j p₀ x
    · rcases seat_cases (u := u) rfl x with ⟨-, y', -⟩ | ⟨-, x⟩
      · exact (y y').elim
      · exact (B.tossed' l₃ m₃ x fun l => by simp [Clerk.sit, y, e₃]).more m
  · rcases seat_cases (u := u) rfl x with ⟨rfl, rfl, rfl⟩ | ⟨-, x⟩
    · exact fun x => absurd x (by simp)
    · exact (B.checked' l₃ m₃ x fun l => by simp [Clerk.sit, e₃]).more m
theorem stepped_pool2 (N : Γ.ρ.N ≤ 256) (sw : D.Swaps) (lines) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool2 id lines))) :=
  stepped_pool rfl (by simp) (pooled2 N sw lines)
end Glaze.Game.Quantum.Pool
