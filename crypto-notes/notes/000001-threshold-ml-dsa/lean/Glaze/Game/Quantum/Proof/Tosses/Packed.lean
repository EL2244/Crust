import Glaze.Game.Quantum.Proof.Tosses.Plan
import Common.Tools.OracleTable
import Common.Tools.Same
/-! # Points and bundles give one distribution -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses Sessions.Desks
variable {P : Plan}

/-- A point, read from its bundle. -/
def unpack : (x : Point P) → Prog (Bundle P) (Bundle.Ans P) x.Ans
  | .print a r => (·.1 r) <$> call (R := Bundle.Ans P) (.site a)
  | .pad a fp => (·.2 fp) <$> call (R := Bundle.Ans P) (.site a)
  | .toss s m => call (R := Bundle.Ans P) (.toss s m)
  | .crs m => call (R := Bundle.Ans P) (.crs m)
/-- The table of points that a table of bundles holds. -/
def unpacked (g : (x : Bundle P) → x.Ans) : (x : Point P) → x.Ans
  | .print a r => (g (.site a)).1 r | .pad a fp => (g (.site a)).2 fp | .toss s m => g (.toss s m) | .crs m => g (.crs m)
abbrev Part (P : Plan) : P.Rnd ⊕ P.Fp → Type := Two (fun _ => P.Fp) fun _ => P.W
instance (w : P.Rnd ⊕ P.Fp) : Fintype (Part P w) := by cases w <;> infer_instance
instance (w : P.Rnd ⊕ P.Fp) : Nonempty (Part P w) := by cases w <;> infer_instance
abbrev Other (P : Plan) : P.S × P.M ⊕ P.M → Type := Two (fun _ => P.V) fun _ => P.U
abbrev Other.law : (x : P.S × P.M ⊕ P.M) → PMF (Other P x) := laws (fun _ => P.μ) fun _ => P.ν
def toParts : Point P → (P.S × P.M ⊕ P.M) ⊕ (_ : P.S × P.Id) × (P.Rnd ⊕ P.Fp)
  | .print a r => .inr ⟨a, .inl r⟩ | .pad a fp => .inr ⟨a, .inr fp⟩ | .toss s m => .inl (.inl (s, m)) | .crs m => .inl (.inr m)
def ofParts : (x : Point P) → Two (Other P) (fun c : (_ : P.S × P.Id) × (P.Rnd ⊕ P.Fp) => Part P c.2) (toParts x) → x.Ans
  | .print .., y | .pad .., y | .toss .., y | .crs _, y => y
def joint : ((P.Rnd → P.Fp) × (P.Fp → P.W)) ≃ ((w : P.Rnd ⊕ P.Fp) → Part P w) := (Equiv.sumPiEquivProdPi (Part P)).symm
def toBundle : (P.S × P.M ⊕ P.M) ⊕ P.S × P.Id → Bundle P
  | .inl (.inl x) => .toss x.1 x.2 | .inl (.inr m) => .crs m | .inr a => .site a
def ofBundle : (x : (P.S × P.M ⊕ P.M) ⊕ P.S × P.Id) → (toBundle x).Ans → Two (Other P) (fun _ => (w : P.Rnd ⊕ P.Fp) → Part P w) x
  | .inl (.inl _), y | .inl (.inr _), y => y
  | .inr _, y => joint y
theorem embeds_parts : Embeds (Point.law P) (laws Other.law fun c : (_ : P.S × P.Id) × (P.Rnd ⊕ P.Fp) => Common.unif (Part P c.2)) toParts ofParts :=
  ⟨fun z z' e => by cases z <;> cases z' <;> simp_all [toParts], fun z => by cases z <;> exact PMF.map_id _⟩
theorem embeds_bundle : Embeds (laws (Other.law (P := P)) fun _ : P.S × P.Id => Common.unif ((w : P.Rnd ⊕ P.Fp) → Part P w)) (Bundle.law P) toBundle ofBundle :=
  ⟨fun z z' e => by rcases z with (z | z) | z <;> rcases z' with (z' | z') | z' <;> simp_all [toBundle, Prod.ext_iff], fun z => by
    rcases z with (z | z) | z
    iterate 2 exact PMF.map_id _
    simp only [toBundle, Bundle.law, laws]
    exact @unif_map_equiv _ _ (_) (_) (_) (_) joint⟩
/-- A program on points may read them from bundles. -/
theorem lazy_unpack {β : Type} (p : Prog (Point P) (Point.Ans P) β) :
    lazy (Bundle.law P) (p.via unpack) (fun _ => none) = lazy (Point.law P) p fun _ => none := by
  have b := tables.2.1 _ (P.S × P.Id) β (Other P) Other.law (fun _ => P.Rnd ⊕ P.Fp) (fun _ w => Part P w) (p.via (sent toParts ofParts))
  have e : p.via unpack = ((p.via (sent toParts ofParts)).via curried).via (sent toBundle ofBundle) := by
    clear b
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask z k ih => cases z <;> exact congrArg (Prog.ask _) (funext fun y => ih _)
  rw [e, embeds_bundle.keep, ← embeds_parts.keep p]
  convert b using 3
  exact funext fun _ => by congr!
theorem fixed_unpack (g : (x : Bundle P) → x.Ans) {β : Type} (p : Prog (Point P) (Point.Ans P) β) :
    fixed g (p.via unpack) = fixed (unpacked g) p := fixed_via (fun z => by cases z <;> rfl) p
theorem reads_bundles : Reads (Point.law P) (Bundle.law P) unpacked := fun p => ⟨_, lazy_unpack p, fun g => fixed_unpack g p⟩

/-! ## Code on any source -/
/-- The four reads of a source, as calls. -/
inductive Ask (P : Plan) | com (a : P.S × P.Id) (r : P.Rnd) | pad (a : P.S × P.Id) (fp : P.Fp) | toss (s : P.S) (m : P.M) | crs (m : P.M)
abbrev Ask.Ans : Ask P → Type | .com .. => P.Fp × P.W | .pad .. => P.W | .toss .. => P.V | .crs _ => P.U
def free (P : Plan) : Source P (Ask.Ans (P := P)) := let O (x : Ask P) := call (R := Ask.Ans) x
  ⟨fun a r => O (.com a r), fun a fp => O (.pad a fp), fun s m => O (.toss s m), fun m => O (.crs m)⟩
variable {Z : Type} {V : Z → Type}
def Source.route (σ : Source P V) : (x : Ask P) → Prog Z V x.Ans
  | .com a r => σ.com a r | .pad a fp => σ.pad a fp | .toss s m => σ.toss s m | .crs m => σ.crs m
theorem free_via (σ : Source P V) : (free P).via σ.route = σ := by
  simp only [Source.via, free, via_call]; rfl
/-- Two reads of one bundle are one read. -/
theorem route_bundles (x : Ask P) (T : Tab (Bundle.Ans P)) :
    lawWith (ro (Bundle.law P)) ((bundles P).route x) T = lawWith (ro (Bundle.law P)) (((points P).route x).via unpack) T := by
  cases x with
  | com a r =>
    show PMF.bind _ _ = PMF.bind _ _
    refine bind_congr_support _ fun y hy => ?_
    show _ = PMF.bind (ro (Bundle.law P) (.site a) y.2) _
    rw [ro_some _ (v := y.1) (by rw [(mem_ro _ hy).1, update_self]), PMF.pure_bind]; rfl
  | _ => rfl
theorem lazy_sources {β : Type} (p : Prog (Ask P) Ask.Ans β) : lazy (Bundle.law P) (p.via (bundles P).route) (fun _ => none) =
    lazy (Point.law P) (p.via (points P).route) fun _ => none := by
  have all (T : Tab (Bundle.Ans P)) : lawWith (ro (Bundle.law P)) (p.via (bundles P).route) T =
      lawWith (ro (Bundle.law P)) ((p.via (points P).route).via unpack) T := by
    induction p generalizing T with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext fun y => ih y T)
    | ask z k ih =>
      show lawWith _ (_ >>= _) T = lawWith _ (Prog.via _ (_ >>= _)) T
      rw [Common.via_bind, lawWith_seq, lawWith_seq, route_bundles]
      exact congrArg _ (funext fun y => ih _ _)
  rw [← lazy_unpack, lazy_eq_lawWith, lazy_eq_lawWith]
  exact congrArg _ (all _)
theorem box_sources {Q τ : Type} {R : Q → Type} (s : τ) (h : (x : Q) → τ → Prog (Ask P) Ask.Ans (R x × τ)) (ok : τ → Prop) (B : Caller R) :
    (Hop.box (Point.law P) s (fun x t => (h x t).via (points P).route) ok).chance B =
      (Hop.box (Bundle.law P) s (fun x t => (h x t).via (bundles P).route) ok).chance B := by
  rw [Moment.chance_box, Moment.chance_box, ← rest_via, ← rest_via, lazy_sources]
section
variable {Q σ β : Type} {R : Q → Type}
/-- The calls below are answered inside by `g`, and the private calls go on. -/
def inlined (g : (x : Q) → σ → PMF (R x × σ)) : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => sample (g x s)
  | .inr z, s => (·, s) <$> call z
theorem lawWith_aside (ν : (z : Z) → PMF (V z)) (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) β) (s : σ) :
    lawWith g (aside ν p) s = lazy ν (p.serve (inlined g) s) fun _ => none := by
  have all (T : Tab V) : lawWith g (Prod.fst <$> p.serve (keeps ν) T) s = lazy ν (p.serve (inlined g) s) T := by
    induction p generalizing T s with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext fun y => ih y s T)
    | ask y k ih =>
      rcases y with x | z
      · exact congrArg (g x s).bind (funext fun r => ih r.1 r.2 T)
      · show lawWith g (_ <$> (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)) s = lazy ν (.ask z fun v => (k v).serve (inlined g) s) T
        rw [keeps, lazy]
        cases T z with
        | some v => exact ih v s T
        | none => exact congrArg (ν z).bind (funext fun v => ih v s _)
  exact all _
/-- The reads of a source as private calls, beside calls below. -/
def Source.beside (τ : Source P V) (R : Q → Type) : (y : Q ⊕ Ask P) → Prog (Q ⊕ Z) (Two R V) (Two R Ask.Ans y)
  | .inl x => call (R := Two R V) (.inl x)
  | .inr x => (τ.route x).via fun z => call (R := Two R V) (.inr z)
theorem serve_beside (τ : Source P V) (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Ask P) (Two R Ask.Ans) β) (s : σ) :
    (p.via (τ.beside R)).serve (inlined g) s = (p.serve (inlined g) s).via τ.route := by
  have one {γ : Type} (q : Prog Z V γ) (s : σ) : (q.via fun z => call (R := Two R V) (.inr z)).serve (inlined g) s = (·, s) <$> q := by
    induction q with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun y => ih y s)
  | ask y k ih =>
    rcases y with x | x
    · exact congrArg (Prog.draw _) (funext fun r => ih r.1 r.2)
    · show Prog.serve _ (Source.beside τ R (.inr x) >>= _) s = τ.route x >>= fun v => ((k v).serve (inlined g) s).via τ.route
      rw [serve_seq, Source.beside, one, bind_map_left]
      exact congrArg _ (funext fun v => ih v s)
/-- **Points and bundles give one program**, beside any calls below. -/
theorem same_sources (p : Prog (Q ⊕ Ask P) (Two R Ask.Ans) β) :
    (aside (Point.law P) (p.via ((points P).beside R))).Same (aside (Bundle.law P) (p.via ((bundles P).beside R))) := fun _ g s => by
  rw [lawWith_aside, lawWith_aside, serve_beside, serve_beside, lazy_sources]
end
theorem packed : Packed := fun P a b B => by
  have := box_sources (.init P) (staged (free P) a b) (fun _ => True) B
  simp only [via_staged, free_via] at this
  exact this
theorem bundled : Bundled := fun P B => by
  have := box_sources (.init P) (host (free P) false) (fun _ => True) B
  simp only [via_host, free_via] at this
  exact this
end Glaze.Game.Quantum.Tossing
