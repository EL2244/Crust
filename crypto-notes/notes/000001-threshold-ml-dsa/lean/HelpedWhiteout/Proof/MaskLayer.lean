import HelpedWhiteout.Proof.MaskBase
import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.LogInv
/-! # The layer from the sessions into the box of sums, and what ties the box's record to the sessions' record -/
noncomputable section
namespace HelpedWhiteout.Mask
open Common Common.Hop Classical Finset Function Sessions
variable {G : Setting} {w : ℕ} {α β : Type}

/-! ## The layer -/
abbrev Ask (G : Setting) := Sums.Call G.N (Share G) Place (Request G × Bytes)
abbrev Box (G : Setting) := Sums.State G.N (Share G) Place (Request G × Bytes)
abbrev Slot (G : Setting) := Sums.Cell G.N Place (Request G × Bytes)
abbrev UpAns (G : Setting) := Two (fun _ : Ask G => Option (Share G)) (Pt.Ans (G := G))
abbrev Up (G : Setting) := Prog (Ask G ⊕ Pt G) (UpAns G)
def ask (x : Ask G) : Up G (Share G) := (fun o : Option (Share G) => o.getD 0) <$> call (Sum.inl x)
/-- The code of the veiled game, with corrections and responses from the box. -/
def masked (i₀ : Given G) (F : Party G → Share G) : Sessions.Code G (Mid G) (UpAns G) where
  h y _ := second (onH y)
  com x sd K := second (onCom K.cells x sd)
  lend j β k K := second (cellPiece (β.rid, k, j)) >>= fun y =>
    (fun δ => ((enc G.b (image i₀.a.2 y), δ), K)) <$> ask (.lend (β.rid, k) (β.S \ G.C) ((β.M \ β.S) \ G.C) j (modp y.1))
  commit x K := second (shutting x K)
  bind _ i _ rq sent K := second (showing i₀.a.2 G.piece i rq sent K)
  answer i β rq sd K₀ := second ((looked i₀.a.2 β rq sd).run K₀) >>= fun r => r.1.elim (pure (none, r.2)) fun o =>
    if G.Peak o.2 then (fun z => (some (o.1, o.2, z), r.2)) <$> ask (.answer (rq.rid, rq.k) (β.S \ G.C) ((β.M \ β.S) \ G.C) i (rq, o.1)
      (modp (r.2.y (rq.rid, rq.k, i)).1 + scale o.2 (lagrange β.S i • F i)))
    else pure (some (o.1, o.2, 0), r.2)
def layer (G : Setting) (w : ℕ) : Layer (Given G) (Call.Reply (G := G)) (Output w) Unit (fun _ : Ask G => Option (Share G)) Bool where
  σ := (Given G × (Party G → Share G)) × Log G × Mid G
  Z := Pt G
  V := Pt.Ans
  ν := Pt.law
  first _ := (fun x => (x.1, x, .empty, .empty)) <$> sample dealt
  host x s := (fun r => (r.1, s.1, r.2)) <$> Sessions.step (masked s.1.1 s.1.2) x s.2
  last f s := second ((fun r => decide (unlost f r.1 r.2 s.1.1 s.2.1 s.2.2)) <$> verified onH (.of s.1.1.a s.1.1.t) f)
/-- The veiled code if b holds, and else the summed code. -/
def coded (b : Bool) (i₀ : Given G) (F : Party G → Share G) : CodeOn G (Mid G) := { veiled i₀ F with
  lend := bif b then (veiled i₀ F).lend else (summed i₀ F).lend
  answer := bif b then (veiled i₀ F).answer else (summed i₀ F).answer }

/-! ## Pads and masks as cells of the box -/
abbrev LowAns (G : Setting) := Two (Pt.Ans (G := G)) fun _ : Slot G => Share G
instance (z : Pt G ⊕ Slot G) : Countable (LowAns G z) := by rcases z with ((z | z) | z) | z <;> infer_instance
def spot : Pt G → Pt G ⊕ Slot G
  | .inl (.inl y) => .inl (.inl (.inl y))
  | .inl (.inr (.piece x)) => .inl (.inl (.inr (.piece x)))
  | .inl (.inr (.hand x i)) => .inr (.hand (x.1, x.2.1) x.2.2 i)
  | .inl (.inr (.mask rq ct lo hi)) => .inr (.mask (rq.rid, rq.k) (rq, ct) lo hi)
  | .inl (.inr (.word u)) => .inl (.inl (.inr (.word u)))
  | .inr z => .inl (.inr z)
def back : (z : Pt G) → LowAns G (spot z) → Pt.Ans z
  | .inl (.inl _) => id
  | .inl (.inr (.piece _)) => id
  | .inl (.inr (.hand ..)) => id
  | .inl (.inr (.mask ..)) => id
  | .inl (.inr (.word _)) => id
  | .inr _ => id
theorem spot_injective : Injective (spot (G := G)) := by
  refine LeftInverse.injective (g := fun
    | .inl z => z
    | .inr (.hand π j i) => .inl (.inr (.hand (π.1, π.2, j) i))
    | .inr (.mask _ θ lo hi) => .inl (.inr (.mask θ.1 θ.2 lo hi))) fun z => ?_
  rcases z with (y | x) | z
  · rfl
  · cases x <;> rfl
  · rfl
theorem back_law (z : Pt G) : (laws Pt.law (fun _ : Slot G => unif (Share G)) (spot z)).map (back z) = Pt.law z := by
  rcases z with (y | x) | z
  · exact PMF.map_id _
  · cases x <;> exact PMF.map_id _
  · exact PMF.map_id _

/-! ## Runs at a fixed table -/
variable (g : (z : Pt G ⊕ Slot G) → LowAns G z) (b : Bool)
/-- The table of the game. -/
abbrev whole : (z : Pt G) → Pt.Ans z := fun z => back z (g (spot z))
/-- The private table of the layer. -/
abbrev side : (z : Pt G) → Pt.Ans z := fun z => g (.inl z)
/-- The table of the box. -/
abbrev cells : Slot G → Share G := fun z => g (.inr z)
def boxHost (x : Ask G) (s : Box G) : Prog (Slot G) (fun _ => Share G) (Option (Share G) × Box G) :=
  if Sums.Ok s x then (fun z => (some z, s.after x z)) <$> (if b then Sums.real x else Sums.ideal s x) else pure (none, s)
/-- What answers the layer's calls. -/
def below (y : Ask G ⊕ Pt G) (t : Box G) : PMF (UpAns G y × Box G) := fixed g (Hop.under Pt.Ans (boxHost b) y t)
theorem below_second (p : On G α) (t : Box G) : lawWith (below g b) (second p) t = (fixed (side g) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem below_ask {x : Ask G} {t : Box G} (ok : Sums.Ok t x) : lawWith (below g b) (ask x) t =
    (fixed (cells g) (if b then Sums.real x else Sums.ideal t x)).map fun z => (z, t.after x z) := by
  rw [ask, lawWith_map, lawWith_call, below, Hop.under, fixed_second, boxHost, if_pos ok, fixed_map, PMF.map_comp]; rfl
variable {g b}
theorem link_side {p : On G α} {q : On G β} {C : α → β → Prop} (t : Box G) (h : Both (fixed (whole g) p) (fixed (side g) q) C) :
    Link (whole g) (below g b) p (second q) t fun x y t' => C x y ∧ t' = t := by
  rw [Link, below_second]; exact (h.mono fun _ _ c => ⟨c, rfl⟩).mapR
theorem link_ask {p : On G α} {x : Ask G} {t : Box G} {C : α → Share G → Prop} (ok : Sums.Ok t x)
    (h : Both (fixed (whole g) p) (fixed (cells g) (if b then Sums.real x else Sums.ideal t x)) C) :
    Link (whole g) (below g b) p (ask x) t fun y z t' => C y z ∧ t' = t.after x z := by
  rw [Link, below_ask g b ok]; exact (h.mono fun _ _ c => ⟨c, rfl⟩).mapR

/-! ## The two records -/
/-- The box's record follows the record of the sessions. -/
structure Tied (L : Log G) (t : Box G) : Prop where
  sets : ∀ π, ∀ e ∈ t.sets π, ∃ β ∈ L.shapes, β.rid = π.1 ∧ e = (β.S \ G.C, (β.M \ β.S) \ G.C)
  lent : ∀ π j, (π, j) ∈ t.lent ↔ (π.1, π.2, j) ∈ L.lent
  said : ∀ π i θ, (π, i, θ) ∈ t.said → ∃ u, L.token (π.1, π.2, i) = some u ∧ u.spent
variable {L : Log G} {t : Box G}
theorem Tied.keeps (h : Tied L t) {β : Shape G} (f : L.Fits β) (k : ℕ) :
    ∀ e ∈ t.sets (β.rid, k), e = (β.S \ G.C, (β.M \ β.S) \ G.C) := fun e m => by
  obtain ⟨β', m', r, rfl⟩ := h.sets _ e m
  rw [f.2.2.2 β' m' r]
theorem Tied.named (h : Tied L t) {β : Shape G} {l : List (Shape G)} (m : β ∈ l) (more : ∀ x ∈ L.shapes, x ∈ l) (k : ℕ)
    {d : DecidableEq Place} (π : Place) : ∀ e ∈ @update _ _ d t.sets (β.rid, k) (some (β.S \ G.C, (β.M \ β.S) \ G.C)) π,
      ∃ β ∈ l, β.rid = π.1 ∧ e = (β.S \ G.C, (β.M \ β.S) \ G.C) := fun e h' => by
  by_cases c : π = (β.rid, k)
  · subst c; rw [update_self] at h'; cases h'; exact ⟨β, m, rfl, rfl⟩
  · rw [update_of_ne c] at h'; obtain ⟨β', x, y⟩ := h.sets π e h'; exact ⟨β', more _ x, y⟩
/-- A spent token stays spent when a token is written that is new, or spent if the old one was. -/
theorem Tied.spent (h : Tied L t) {x : Label G} {v : Token G} (keep : ∀ u, L.token x = some u → u.spent → v.spent) :
    ∀ π i θ, (π, i, θ) ∈ t.said → ∃ u, update L.token x (some v) (π.1, π.2, i) = some u ∧ u.spent := fun π i θ m => by
  obtain ⟨u, e, s⟩ := h.said π i θ m
  by_cases c : (π.1, π.2, i) = x
  · subst c; exact ⟨v, update_self .., keep u e s⟩
  · exact ⟨u, (update_of_ne c ..).trans e, s⟩
theorem honest (few : #G.C < G.T) {β : Shape G} (f : L.Fits β) : (β.S \ G.C).Nonempty := by
  refine sdiff_nonempty.2 fun s => ?_
  have := card_le_card s
  have := f.2.1
  omega
/-- The game's state agrees with the layer's on what both read, and in the summed game with the box's record. -/
structure Near (b : Bool) (t : Box G) (K' K : Mid G) : Prop where
  (shut : K'.shut = K.shut) (known : K'.known = K.known) (seen : K'.seen = K.seen) (cells : K'.cells = K.cells)
  (lost : K'.lost = K.lost) (y : K'.y = K.y) (said : b = false → K'.said = t.said) (owed : b = false → K'.owed = t.owed)
theorem fixed_onCom (c x sd) : fixed (whole g) (onCom c x sd) = fixed (side g) (onCom c x sd) := by
  unfold onCom; cases c (x, sd) <;> rfl
theorem par_look (x sd) : Par (whole g) (side g) (Near b t) (look x sd) := fun K' K n => by
  simp only [StateT.run, look, fixed_map, fixed_onCom, n.cells]
  refine (Both.same _).mono (C' := fun a b => _) ?_ |>.map
  rintro v _ rfl
  exact ⟨rfl, n.shut, n.known, by rw [n.seen], rfl, by rw [n.lost, n.shut, n.known], n.y, n.said, n.owed⟩
theorem par_looked (A β rq sd) : Par (whole g) (side g) (Near b t) (looked A β rq sd) :=
  .challenged (g := whole g) A (hash := fun y K => (·, K) <$> onH y)
    (fun y K' K n => Both.pure (a := (side g (.inl (.inl y)), K')) (b := (side g (.inl (.inl y)), K)) ⟨rfl, n⟩) par_look _ _ _
theorem par_shutting (x) : Par (whole g) (side g) (Near b t) (shutting x) := fun K' K n => by
  simp only [StateT.run, shutting, fixed_map, fixed_sample]
  refine (Both.same _).mono (C' := fun a b => _) ?_ |>.map
  rintro v _ rfl
  exact ⟨rfl, by rw [n.shut], n.known, n.seen, n.cells, by rw [n.lost, n.seen], n.y, n.said, n.owed⟩
theorem par_showing (A piece i rq sent) : Par (whole g) (side g) (Near b t) (showing A piece i rq sent) := fun K' K n => by
  simp only [StateT.run, showing, fixed_bind, fixed_sample, fixed_pure]
  refine (Both.same _).bind ?_
  rintro y _ rfl
  refine (Both.same _).bind ?_
  rintro sd _ rfl
  exact .pure ⟨rfl, by rw [n.shut], by rw [n.known], n.seen, by rw [n.cells], n.lost, by rw [n.y], n.said, n.owed⟩
end HelpedWhiteout.Mask
