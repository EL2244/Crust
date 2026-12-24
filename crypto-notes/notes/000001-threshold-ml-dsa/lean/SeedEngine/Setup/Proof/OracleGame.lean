import SeedEngine.Setup.Statement.Oracle
import SeedEngine.Setup.Proof.Marks
import SeedEngine.Setup.Proof.Unhash
import SeedEngine.Setup.Proof.Calls
/-! The game on marks in a form that asks the keyed function by calls, and the same game on whole tables. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Asking
open Finset Classical Common Common.Hop Setting Marking
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed (answering)
open scoped ENNReal

variable {G : Setting} {W : G.Wiring} {L L' α : Type} (z : Seeds W.κ G.H G.Slot) (t : G.Pairing G.Mark → G.K)

/-! ## Two kinds of links that give the same answers -/

/-- The box with keys from a table and links from a function. -/
def boxOf (k : G.Pairing G.Mark → L) : Box W (G.Call L) Call.Ans G.Mark L :=
  markBox z (fun y => pure (t y)) (fun y => pure (k y)) fun c => .ask c .ret

variable [Nonempty L] [Nonempty L'] {g : Fn G L} {g' : Fn G L'} {k : G.Pairing G.Mark → L} {k' : G.Pairing G.Mark → L'}

variable (g g') in
/-- The same kept marks, and related states. -/
def Twin (u : G.Kept G.Mark × G.State L) (u' : G.Kept G.Mark × G.State L') : Prop :=
  u.1 = u'.1 ∧ StateRel g g' u.2 u'.2 ∧ KeptOk u.1 u.2

theorem twin_step (ok : G.Ok) (same : ∀ y x w, g (k y, x, y.2.1, w) = g' (k' y, x, y.2.1, w)) (c u u') (i : Twin g g' u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Twin g g' r.2 r'.2) 1 0
      (under (onFixed g) (layer (boxOf z t k)) c u) (under (onFixed g') (layer (boxOf z t k')) c u') := by
  obtain ⟨e₀, s⟩ := u
  obtain ⟨_, s'⟩ := u'
  obtain ⟨rfl, h, ko⟩ := i
  dsimp only at h ko
  have pass {A : Type} {p : PMF (A × G.State L)} {p' : PMF (A × G.State L')} {e₁ : G.Kept G.Mark}
      (a : Alike g g' p p') (b : ∀ r ∈ p.support, KeptOk e₁ r.2) :
      Coupled (fun r r' : (A × G.Kept G.Mark) × _ => r.1.1 = r'.1.1 ∧ Twin g g' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
        (p.map fun r => ((r.1, e₁), r.2)) (p'.map fun r => ((r.1, e₁), r.2)) :=
    .map ((coupled_left a b).mono (fun _ _ e => ⟨e.1.1, rfl, e.1.2, e.2⟩) le_rfl le_rfl)
  have keeps (c : G.Call L) (n : ∀ m links, c ≠ .inl (.deal m links)) : ∀ r ∈ (fixed g (honest c s)).support,
      KeptOk e₀ r.2 := fun r hr => let ⟨_, mv⟩ := fixed_move _ hr; ko.move mv fun m l e => absurd e (n m l)
  refine Coupled.map ?_
  dsimp only
  rcases c with (_ | y | ⟨m, j, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact .pure ⟨rfl, rfl, h, ko⟩
  · exact .pure ⟨rfl, rfl, h, ko⟩
  · simp only [layer, boxOf, markBox, lawWith_map, law_ask]
    exact pass (alike_start h m j τ) (keeps (.inl (.start m j τ)) nofun)
  · rw [boxOf, boxOf, layer_name, layer_name, lawWith_seq, lawWith_seq, law_ask, law_ask]
    refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (coupled_left (alike_name h m salts) fun r hr => fixed_move _ hr) ?_).mono
      (fun _ _ e => e) (by simp) (by simp)
    rintro ⟨a, s₁⟩ ⟨_, s₁'⟩ ⟨⟨rfl, h₁⟩, U, mv⟩
    dsimp only at mv h₁ ⊢
    rcases move_name mv with ⟨rfl, rfl⟩ | ⟨j, τ, e, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, h₁, ko⟩
    · simp only [lawWith_map, lawWith_sends, PMF.map_comp]
      exact .map ((coupled_left (Coupled.refl _) (sends_marked z m _)).mono
        (fun a b d => d.1 ▸ ⟨rfl, rfl, h₁, ko.name e d.2⟩) le_rfl le_rfl)
  · cases e : e₀ m with
    | none => rw [boxOf, boxOf, layer_deal_none _ _ _ _ e, layer_deal_none _ _ _ _ e]; exact .pure ⟨rfl, rfl, h, ko⟩
    | some p =>
      obtain ⟨hd, mine⟩ := p
      obtain ⟨x, k1, k2, k3, k4⟩ := ko m hd mine e
      have pu {L : Type} (a : L) (f : G.H → G.Mark → L) : (fun l => (mine l).elim (pure a : Prog (G.Call L) Call.Ans L) fun e =>
        pure (f l e)) = fun l => pure ((mine l).elim a (f l)) := funext fun l => by cases mine l <;> rfl
      rw [boxOf, boxOf, layer_deal _ _ _ _ e, layer_deal _ _ _ _ e, pu, pu, eachOf_pure, eachOf_pure, pure_bind, pure_bind,
        lawWith_map, lawWith_map, law_ask, law_ask]
      refine pass (alike_deal h ok k1 (.mk _ _ _ _ _ fun l hl w => ?_)) fun r hr => let ⟨_, mv⟩ := fixed_move _ hr; ko.deal mv
      obtain ⟨a, ea, -⟩ := k4 l (k3 ▸ hl)
      have key (o : Option G.Mark) (e : o = some a) :
          g (o.elim (Classical.arbitrary L) fun e => k (entry z hd cts l e), x, s(hd.party, l), w) =
          g' (o.elim (Classical.arbitrary L') fun e => k' (entry z hd cts l e), x, s(hd.party, l), w) := by
        subst e; exact same (entry z hd cts l a) x w
      exact key _ ea
  · simp only [layer, boxOf, markBox, lawWith_map, law_ask]
    exact pass (alike_echo h ok m got) (keeps (.inl (.echo m got)) nofun)
  · simp only [layer, boxOf, markBox, lawWith_map, law_ask]
    exact pass (alike_finish h m macs) (keeps (.inl (.finish m macs)) nofun)
  · simp only [layer, boxOf, markBox, lawWith_map, law_ask]
    exact pass (alike_look h c) (keeps (.inr c) nofun)

variable (g k) in
/-- The chance of the event or of a name that is formed twice. -/
def chance (A : Network W Prop) : ℝ≥0∞ :=
  mean (lawWith (onFixed g) (A.serve (layer (boxOf z t k)) fun _ => none) (blank G _)) fun r => ind (r.1.1 ∨ r.2.Twice)

theorem twin_le (ok : G.Ok) (same : ∀ y x w, g (k y, x, y.2.1, w) = g' (k' y, x, y.2.1, w)) (A : Network W Prop) :
    chance z t g k A ≤ chance z t g' k' A := by
  rw [chance, chance, mean_lawWith_serve, mean_lawWith_serve]
  refine (run_rel (twin_step z t ok same) A (s := (fun _ => none, blank G _)) (t := (fun _ => none, blank G _))
    ⟨rfl, fun _ => .unused, nofun⟩ _ _ (fun _ => ind_le_one _) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero])
  exact ind_mono (Or.imp e.1.mp e.2.2.1.twice)

/-! ## The environment under a function -/

/-- The environment with its calls of the function answered, on the first wiring. -/
def given (A : Asker W α) (F : G.K → G.Known) : Network W α := A.via (answering fun y : G.K × G.Label => F y.1 y.2)

theorem serve_at (A : Asker W α) (F : G.K → G.Known) (s) :
    (A.at F).serve (layer (boxOf (W := W.under F) z t k)) s = (given A F).serve (layer (boxOf z t k)) s := by
  rw [Asker.at, given, serve_via, serve_via]
  congr 1
  funext c s
  rcases c with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> rfl

theorem at_calls {A : Asker W α} {q : ℕ} (h : A.Calls (Sum.elim Wire.isHash fun _ => false) q) (F : G.K → G.Known) :
    (A.at F).Calls Wire.isHash q := by
  rw [← Nat.one_mul q]
  refine Prog.Calls.via (fun c => ?_) h
  rcases c with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩

/-- The answers of links, where `r` serves honest pairs. -/
def byTable (r : (y : G.Keyed G.Origin) → y.Ans) : Fn G (G.Link G.Origin) := fun y =>
  if Quiet y.2.2.1 then r ((y.1.1, y.2.2.1), y.2.label) else y.1.2 y.2.label

theorem keyed_at (A : Asker W Prop) (F : G.K → G.Known) :
    (underKeys F).law (Setting.game (fun r => r.1 ∨ r.2.Twice) (inner (A.at F))) True =
    mean (whole (G.Origin × Sym2 G.H) G.K) fun κ => mean (seeds W.κ Slot.host) fun z => mean (whole (G.Pairing G.Mark) G.K) fun t =>
      chance z t (byTable fun y => F (κ y.1) y.2) (linkOf (W.under F) t) (given A F) :=
  (keyed_eq (W := W.under F) (A.at F)).trans <| mean_congr _ fun _ _ => mean_congr _ fun z _ => mean_congr _ fun t _ => by
    rw [chance, ← serve_at]; rfl

section Tables
variable {Z : Type} (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
/-- A uniform table. -/
def tables : PMF ((z : Z) → V z) := unif _
variable {V}
theorem ro_tables (p : Prog Z V α) (φ : α → ℝ≥0∞) : mean (lawWith (ro fun z => unif (V z)) p fun _ => none) (fun r => φ r.1) =
    mean (tables V) fun u => mean (fixed u p) φ := ro_eager p _ φ
end Tables

instance : Fintype G.Label := inferInstance
instance : Fintype (G.Origin × Sym2 G.H) := inferInstance
instance : Fintype (G.Keyed G.Origin) := inferInstance

theorem top_at (A : Asker W Prop) (F : G.K → G.Known) :
    mean (lawWith top (inner (A.at F)) (blank G _, fun _ => none)) (fun r => ind (r.1 ∨ r.2.1.Twice)) =
    mean (tables (Keyed.Ans (G := G) (O := G.Origin))) fun r => mean (seeds W.κ Slot.host) fun z =>
      mean (whole (G.Pairing G.Mark) G.K) fun t => chance z t (byTable r) (linkOf (W.under F) t) (given A F) := by
  rw [← mean_top (inner (A.at F)) fun r => ind (r.1.1 ∨ r.1.2.Twice), ro_tables _ fun r : Prop × G.State _ => ind (r.1 ∨ r.2.Twice)]
  refine mean_congr _ fun r _ => ?_
  have nd (y : G.Link G.Origin × G.Plain) : NoDraw (hashed y) := noDraw_ite (noDraw_call _) trivial
  have e : (fun y => eval r (hashed y)) = byTable r := by
    funext y; unfold hashed reach byTable; split_ifs <;> rfl
  rw [fixed_via _ nd, e, Setting.play, fixed_serve, Setting.inner, mean_lawWith_sample_seq]
  refine mean_congr _ fun z _ => ?_
  rw [aside_whole]
  refine mean_congr _ fun t _ => ?_
  have b : boxVia (onMarks (W := W.under F) z) (answering t) = boxOf (W := W.under F) z t (linkOf (W.under F) t) := by
    refine congrArg (markBox (W := W.under F) z _ · _) (funext fun y => ?_)
    unfold linkOf
    show Prog.via _ (if _ then _ else _) = _
    split_ifs <;> rfl
  rw [via_map, mean_lawWith_map, via_serve]
  simp only [layer_via, b, serve_at, chance]

/-! ## The game that asks -/

variable (G) in
/-- A call holds the name of a key of an honest pair or a key, and a label. -/
abbrev Point := ((G.Origin × Sym2 G.H) ⊕ G.K) × G.Label
/-- The answer. -/
abbrev Point.Ans (y : Point G) : Type := Label.Ans G y.2
instance : Fintype (Point G) := inferInstance

variable (G) in
/-- A link holds an origin and a key. -/
abbrev Held := G.Origin × G.K
/-- The link that an input of the hash gives. -/
def held (y : G.Pairing G.Mark) : Held G := ((y.1, y.2.2), t y)
/-- The call for a link and a plain input. -/
def point (y : Held G × G.Plain) : Point G := (if Quiet y.2.2.1 then .inl (y.1.1, y.2.2.1) else .inr y.1.2, y.2.label)
/-- The call itself. -/
def source (y : Held G × G.Plain) : Prog (Point G) Point.Ans y.2.Ans := .ask (point y) .ret
theorem noDraw_source (y : Held G × G.Plain) : NoDraw (source y) := fun _ => trivial

/-- The layer, beside calls of the function. -/
def upper : (c : (Wire W ⊕ G.Look) ⊕ G.K × G.Label) → G.Kept G.Mark →
    Prog (G.Call (Held G) ⊕ G.K × G.Label) (Two Call.Ans fun y => Label.Ans G y.2)
      (Two (Two Wire.Ans Look.Ans) (fun y => Label.Ans G y.2) c × G.Kept G.Mark)
  | .inl c, s => layer (markBox z (fun y => pure (t y)) (fun y => pure (held t y)) fun c => .ask (.inl c) .ret) c s
  | .inr y, s => .ask (.inr y) fun a => .ret (a, s)
/-- The honest parties, beside calls of the function. -/
def lower : (c : G.Call (Held G) ⊕ G.K × G.Label) → G.State (Held G) →
    Prog (Point G) Point.Ans (Two Call.Ans (fun y => Label.Ans G y.2) c × G.State (Held G))
  | .inl c, s => (honest c s).via source
  | .inr y, s => .ask (.inr y.1, y.2) fun a => .ret (a, s)
/-- The whole game. -/
def asks (A : Asker W α) : Prog (Point G) Point.Ans ((α × G.Kept G.Mark) × G.State (Held G)) :=
  (A.serve (upper z t) fun _ => none).serve lower (blank G _)

theorem fixed_asks (A : Asker W Prop) (u : (y : Point G) → y.Ans) :
    mean (fixed u (asks z t A)) (fun r => ind (r.1.1 ∨ r.2.Twice)) =
      chance z t (fun y => u (point y)) (held t) (given A fun k l => u (.inr k, l)) := by
  have a : (given A fun k l => u (.inr k, l)).serve (layer (boxOf z t (held t))) (fun _ => none) =
      (A.serve (upper z t) fun _ => none).via (answering fun y : G.K × G.Label => u (.inr y.1, y.2)) := by
    rw [given, serve_via, via_serve]
    congr 1; funext c s
    rcases c with c | y
    · refine (serve_call ..).trans ?_
      simp only [upper, layer_via]; rfl
    · rfl
  unfold chance
  rw [a, lawWith_via, asks, fixed_serve]
  congr 2; funext c s
  rcases c with c | y
  · exact (fixed_via u noDraw_source _).trans (lawWith_call (onFixed fun y => u (point y)) c s).symm
  · rfl

/-- A table for all calls, from one for honest pairs and a function. -/
def both (r : (y : G.Keyed G.Origin) → y.Ans) (F : G.K → G.Known) : (y : Point G) → y.Ans
  | (.inl h, l) => r (h, l)
  | (.inr k, l) => F k l

theorem both_point (r F) (y : G.Pairing G.Mark) (x w) :
    both r F (point (held t y, x, y.2.1, w)) = byTable r (linkOf (W.under F) t y, x, y.2.1, w) := by
  have a (l) (p h) (e : p = .inl h) : both r F (p, l) = r (h, l) := by subst e; rfl
  have b (l) (p k) (e : p = .inr k) : both r F (p, l) = F k l := by subst e; rfl
  have c (n : G.Link G.Origin) (e : n = linkOf (W.under F) t y) :
    byTable r (n, x, y.2.1, w) = byTable r (linkOf (W.under F) t y, x, y.2.1, w) := by subst e; rfl
  by_cases q : Quiet y.2.1
  · exact (a _ _ _ (if_pos q)).trans ((if_pos q).symm.trans (c _ (if_pos q).symm))
  · exact (b _ _ _ (if_neg q)).trans ((if_neg q).symm.trans (c _ (if_neg q).symm))

theorem asks_eq (ok : G.Ok) (A : Asker W Prop) (r F) : mean (fixed (both r F) (asks z t A)) (fun r => ind (r.1.1 ∨ r.2.Twice)) =
    chance z t (byTable r) (linkOf (W.under F) t) (given A F) := by
  rw [fixed_asks]
  exact le_antisymm (twin_le z t ok (both_point (W := W) t r F) _) (twin_le z t ok (fun y x w => (both_point (W := W) t r F y x w).symm) _)

end SeedEngine.Setup.Proof.Asking
