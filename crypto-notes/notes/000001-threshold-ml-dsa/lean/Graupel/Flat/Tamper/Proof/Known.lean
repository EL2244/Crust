import Graupel.Flat.Proof.Fit.All
import Graupel.Flat.Proof.Known.All
import Graupel.Flat.Tamper.Proof.Tools
import Graupel.Proof.Tamper.Known
open Common.Hop
/-! # Flat Graupel after a choice and a change: from the ideal box under the sums to the ideal signer -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Up (Fix Part beside)
open Graupel.Tamper (Change Named Short any late after mm)
open Graupel.IdealKeygen (drawn before boxed)
open Keygen (fill blank)
open scoped ENNReal
namespace Stages
variable {I Q α I' Q' α' D D₀ τ τ' ρ β γ Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {V₀ : Z₀ → Type} {o : Q → Bool}
  {no : (x : Q) → R x} {no₁ : (x : Q ⊕ D) → Named R D x}

/-! ## Both stages at a fixed table -/
theorem chance_boxed (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (quiet : ∀ a t, Γ.last a t = pure a)
    (mv : D → L.σ → Prog _ _ (Bool × L.σ)) (first : I' → _) (choose : D₀ → τ → Option Bool × L.σ → Prog _ _ (ρ × _)) (B) :
    Γ.chance ((drawn (late L o no false mv) (onBelow o) no₁ first choose).run B) =
      Game.chance (drawn (boxed L Γ o no false mv) (onBelow o) no₁
        (fun i => right (Γ.first i) >>= fun y => (fun r => (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2)) <$>
          (first y.1).serve (Γ.inner L.V) y.2)
        fun c t s => (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (choose c t (s.1, s.2.1)).serve (Γ.inner L.V) s.2.2) B := by
  refine congrArg odds (congrFun ((IdealKeygen.run_drawn _ Γ _ _ _ _ B).trans (IdealKeygen.drawn_abs
    (fun s : Option Bool × L.σ × Γ.σ => ((s.1, s.2.1), s.2.2)) (IdealKeygen.late_host L Γ o _ false false _)
    (IdealKeygen.late_last L Γ o _ false false (fun a _ => a) quiet (fun _ => rfl) _) (fun i => ?_) (fun d t s => ?_) B)) ())
  · refine Eq.trans (bind_congr fun y => ?_) (Graupel.Tamper.mb ..).symm
    exact Eq.symm ((mm ..).trans rfl)
  · exact Eq.symm ((mm ..).trans rfl)
theorem worth_both {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv : D → Γ.σ → Prog _ _ (Bool × Γ.σ)} {first : Unit → _}
    {choose : D₀ → τ → Option Bool × Γ.σ → Prog _ _ (ρ × _)} (mv' : D → M.σ → PMF (Bool × M.σ))
    (start : PMF (I × τ × Option Bool × M.σ)) (choose' : D₀ → τ → Option Bool × M.σ → PMF (ρ × Option Bool × M.σ))
    (h : HEq (fun d s => fixed g (raise (mv d s))) mv') (h₀ : HEq (fixed g (raise (first ()))) start)
    (h₁ : HEq (fun c t s => fixed g (raise (choose c t s))) choose') (A) :
    (Game.fix (drawn (late Γ o no false mv) (onBelow o) no₁ first choose) g).worth A =
      avg start fun y => before (M.late o no mv') (onBelow o) no₁ choose' (A y.1) y.2.1 y.2.2 := by
  subst e; cases h; cases h₀; cases h₁
  refine (congrArg (Fix.worth · A) (IdealKeygen.fix_drawn ..)).trans ((IdealKeygen.worth_drawn ..).trans
    (congrArg _ (funext fun y => ?_)))
  have same {M M' : Fix I (Named R D) α} (e : M = M') {m m' s s'} (a : HEq m m') (b : HEq s s') :
      before (D := D₀) (ρ := ρ) M (onBelow o) no₁ m (A y.1) y.2.1 s = before M' (onBelow o) no₁ m' (A y.1) y.2.1 s' := by
    subst e; cases a; cases b; rfl
  exact same (Graupel.Tamper.fix_late Γ o no mv g) .rfl .rfl
/-- A program served by a game, at a fixed table. -/
theorem avg_served (Γ : Game I' R' α') (g : (z : Z₀ ⊕ Γ.Z) → Two V₀ Γ.V z) (q : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (s : Γ.σ) (F) :
    avg (fixed g (raise (q.serve (Γ.inner V₀) s))) F =
      val (beside (fun z => g (.inl z)) (Γ.fix fun z => g (.inr z)).host) (fun a t => F (a, t)) q s := by
  have e : (fun y t => fixed g (raise (Γ.inner V₀ y t))) = beside (fun z => g (.inl z)) (Γ.fix fun z => g (.inr z)).host := by
    funext y t; rcases y with x | z; exacts [Up.fixed_right .., rfl]
  rw [raise_serve, Up.fixed_serve, e]; rfl
theorem avg_mapped {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → γ) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) (F) :
    avg (fixed g (raise (f <$> p))) F = avg (fixed g (raise p)) fun b => F (f b) :=
  (congrArg (avg · F) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem avg_bound {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) β)
    (f : β → Prog (Empty ⊕ Z) (Two Nothing V) γ) (F) :
    avg (fixed g (raise (p >>= f))) F = avg (fixed g (raise p)) fun b => avg (fixed g (raise (f b))) F :=
  (congrArg (avg · F) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans (Hyb.avg_bind' ..)
variable {M : Fix I R α} {M' : Fix I' R α} {mv : D → M.σ → PMF (Bool × M.σ)} {mv' : D → M'.σ → PMF (Bool × M'.σ)}
theorem ora_late {s s'} (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F') (x F F')
    (hx : o x) (u : ∀ r, F (r, none, s) ≤ F' (r, none, s')) :
    avg ((M.late o no mv).host (.inl x) (none, s)) F ≤ avg ((M'.late o no mv').host (.inl x) (none, s')) F' := by
  refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_ (congrArg (avg · _) (if_pos (.inr hx)).symm))
  rw [Hyb.avg_map, Hyb.avg_map]
  exact ora x _ _ hx u
/-- From two states before the change. -/
theorem early_le {s s'} (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F')
    (moved : ∀ d q, avg (mv d s) (after M q) ≤ avg (mv' d s') (after M' q)) (p) :
    val (M.late o no mv).host (M.late o no mv).fin p (none, s) ≤ val (M'.late o no mv').host (M'.late o no mv').fin p (none, s') := by
  induction p with
  | ret b => exact (val_ret ..).trans_le zero_le
  | draw q f ih => rw [val_draw, val_draw]; exact Hyb.avg_mono _ ih
  | ask y f ih =>
    rcases y with x | d
    · rw [val_ask, val_ask]
      by_cases hx : o x
      · exact ora_late ora x _ _ hx ih
      · refine (congrArg (avg · _) (if_neg (by simpa using hx))).trans_le (le_of_le_of_eq ?_
          (congrArg (avg · _) (if_neg (by simpa using hx)).symm))
        rw [avg_pure, avg_pure]; exact ih _
    · rw [Graupel.Tamper.val_change, Graupel.Tamper.val_change]
      exact moved ..
end Stages

/-! ## The two games -/
namespace Knows
open Stages Graupel.Flat.Asks Graupel.Flat.Known
variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T : ℕ) (C : Finset Party) (g : (z : Top) → z.Ans)
abbrev upper := flooded T C g (Flood.ideal · caps.bits) F
abbrev lower := layered E caps T C F.name g
theorem ora (d : Dealt) (y : Table × (Party → RQ)) (k) (x F₁ F₂) (hx : Sums.Call.isOra x)
    (le : ∀ r, F₁ (r, (d, .start), (0 : Masked → ℕ)) ≤ F₂ (r, (y, .start), k, .start, ())) :
    avg ((upper F T C g).host x ((d, .start), (0 : Masked → ℕ))) F₁ ≤ avg ((lower F T C g).host x ((y, .start), k, .start, ())) F₂ := by
  rcases x with z | _ | _ | _ | _ | _ <;> try cases hx
  refine (flooded_host ..).trans_le (le_of_le_of_eq ?_ (layered_host ..).symm)
  have rd := reads_up g (Flood.ideal · caps.bits)
  have rd' := reads_below caps F.name g
  rw [Sums.val_ora rd, Sums.val_ora rd']; exact le _
variable {T C} in
theorem rest (few : #C < T) {d : Dealt} (tie : d.table.toTable = d.κ.table) (q) :
    val (upper F T C g).host (upper F T C g).fin q ((d, .start), (0 : Masked → ℕ)) ≤
      val (lower F T C g).host (lower F T C g).fin q (((d.table, d.z), .start), inside d, .start, ()) := by
  by_cases ok : Sound E d.κ
  · exact flooded_le fitted few ⟨ok, tie⟩ F _
  refine (val_le_falls (fun s => if Sound E s.1.1.κ then 1 else 0) ?_ ?_ _ _).trans ((if_neg ok).trans_le zero_le)
  · rintro o ⟨⟨d, t⟩, c⟩
    refine (flooded_fin ..).trans_le ?_
    split_ifs with e
    exacts [PMF.coe_le_one _ _, by simp [e]]
  · rintro x ⟨⟨d, t⟩, c⟩
    exact (flooded_host ..).trans_le (le_trans (by exact le_rfl) (avg_const ..).le)
/-- The parts of the layer and of the signer, in the form of run_both. -/
abbrev move (d : Change) (s : (Sums.toSigner E caps T C F.name).σ) :=
  (fun W => ((⟨F.name (d.table s.1.1.toTable).toPublished, seedOf (0, d.seed), d.gamma⟩ : Shift),
    (changed d s.1.1 W, fun j => d.share C 0 j (s.1.2 j)), s.2)) <$> Sums.below (.ora (.inr (place d F.name s.1.1)))
abbrev turn (d : Shift) (s : (Signer.sign caps F.name).σ) : Prog (Empty ⊕ Top) (Two Nothing Top.Ans) (Bool × (Signer.sign caps F.name).σ) :=
  (fun W => (true, d.move W s.1, s.2)) <$> call (Sum.inr (Sum.inr (Fixed.wMatrix d.place)))
abbrev start (_ : Unit) : Prog (Empty ⊕ Top) (Two Nothing Top.Ans) (Published × Keys × (Signer.sign caps F.name).σ) :=
  (fun κ => ((blank κ.2).toPublished, κ.1, (Signer.holderOf κ, seedOf κ.1.sk), Signer.Tries.start, ())) <$>
    keyGen (fun z => call (Sum.inr (Sum.inr z))) F.name
abbrev redraw (c : G.X) (κ : Keys) (s : (Signer.sign caps F.name).σ) :
    Prog (Empty ⊕ Top) (Two Nothing Top.Ans) (Bodies × (Signer.sign caps F.name).σ) :=
  (fun y => (y.1, ({ s.1.1 with Γ := y.2.1 }, seedOf (put κ y).sk), s.2)) <$> sample (G.draw c κ)
theorem sign_eq : sign G caps F.name = drawn (late (Signer.sign caps F.name) Signer.Call.isOra any false (turn F))
    (onBelow Signer.Call.isOra) any (fun i => (fun y => (y.1, y.2.1, none, y.2.2)) <$> start F i)
    fun x t s => (fun r => (r.1, s.1, r.2)) <$> redraw G F x t s.2 :=
  congrArg (drawn _ _ _ · _) (funext fun _ => Eq.symm ((mm ..).trans rfl))
theorem profile : (Sums.toSigner E caps T C F.name).Profile Sums.Call.isOra Signer.Call.isOra (max · 1) := fun x s hx => by
  rcases x with z | _ | _ | _ | _ | _ <;> try cases hx
  exact ⟨Sums.below (.ora z), rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
theorem upper_first (X) : let Γ := floods Top.dist (Flood.ideal · caps.bits)
    avg (fixed ((floodedPart T C (Flood.ideal · caps.bits) F).pull g) (raise (right (Γ.first ()) >>= fun y =>
      (fun r => (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2)) <$> ((fun y => (Prod.map blank id y.1, (), (none : Option Bool), y.2)) <$>
        (Flat.asks F T C).first y.1).serve (Γ.inner (Flat.asks F T C).V) y.2))) X =
    avg (fixed g (dealing F T call)) fun d => X ((blank d.table, d.z), (), none, (d, .start), (0 : Masked → ℕ)) := by
  intro Γ
  refine (avg_mapped ..).trans ((avg_served Γ ..).trans ((val_map ..).trans ((val_map ..).trans ?_)))
  refine (congrArg (fun u => val (beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  exact (reads_up g _).dealing ..
theorem lower_first (X) : avg (fixed ((layeredPart E caps T C F.name).pull g) (raise (right (start F ()) >>= fun y =>
      (fun r => (Prod.map blank id r.1.1, y.2.1, (none : Option Bool), r.1.2, r.2)) <$>
        ((Sums.toSigner E caps T C F.name).first y.1).serve ((Signer.sign caps F.name).inner _) y.2.2))) X =
    avg (fixed g (keyGen (fun z => call (Sum.inr z)) F.name)) fun κ => avg (zeroShares T) fun z =>
      let t := tableAt F.name g (blank κ.2).toPublished
      X ((blank t, z), κ.1, none, ((t, z), .start), (Signer.holderOf κ, seedOf κ.1.sk), .start, ()) := by
  refine (avg_bound ..).trans ((congrArg (avg · _) (Up.fixed_right ..)).trans ((avg_mapped ..).trans
    (congrArg₂ avg rfl (funext fun κ => ?_))))
  refine (avg_mapped ..).trans ((avg_served (Signer.sign caps F.name) ..).trans ?_)
  refine (congrArg (fun u => val (beside u _) _ _ _) (show _ = fun e => e.elim from funext fun e => e.elim)).trans ?_
  refine (expand_at _ g (fun z => (reads_below caps F.name g).yields _ _ (.inr z)) _ _).trans ((val_bind ..).trans ?_)
  exact (val_sample ..).trans (congrArg _ (funext fun z => val_pure ..))
theorem inside_eq (d : Change) (W y) (x : Dealt) : inside (moveDealt C d W (putDealt y x)) = Shift.move
    ⟨0, seedOf (0, d.seed), d.gamma⟩ W ({ Signer.holderOf (x.κ, x.table) with Γ := y.2.1 }, seedOf (put x.κ y).sk) :=
  congrArg (Prod.mk _) (Graupel.Tamper.seedOf_add (put x.κ y).sk d.seed)
theorem keyed_tied {κ : Keys × Table} (h : κ ∈ (fixed g (keyGen (fun z => call (Sum.inr z)) F.name)).support) :
    κ.2.toTable = κ.1.table := by
  iterate 9 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
end Knows
open Knows Stages Graupel.Flat.Asks Graupel.Flat.Known in
theorem known_holds : Known := fun G E F T C B few => by
  have := top_countable
  refine (chance_boxed (no := any) (no₁ := any) (Flat.asks F T C) (floods Top.dist (Flood.ideal · caps.bits)) (fun _ _ => rfl)
    _ _ _ B).trans_le ?_
  rw [sign_eq]
  refine le_of_le_of_eq ?_ (congrArg odds (congrFun (run_both (Sums.toSigner E caps T C F.name) (Signer.sign caps F.name) _ _ any any
    none false (profile F T C) (move F T C) (fun _ _ => ⟨rfl, fun _ => trivial⟩) (turn F) any any
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩⟩⟩) (fun _ _ => trivial)
    (Prod.map blank id) id (fun b s => ((fill b s.1.1, s.1.2), s.2)) (start F) (redraw G F) B) ())).symm
  refine Up.compare' (ν := Top.dist) (IdealKeygen.partDrawn ((floodedPart T C _ F).late ..) ..)
    (IdealKeygen.partDrawn ((layeredPart E caps T C F.name).late ..) ..) B B fun g => ?_
  refine (worth_both (flooded_eq T C g _ F) (fun d s => .pure (decide (Short (d.moved s.1.1.κ)),
    (moveDealt C d (g (.inr (place d F.name s.1.1.table))) s.1.1, s.1.2), s.2)) _
    (fun c _ s => (G.draw c s.2.1.1.κ).map fun y => (y.1, s.1, (putDealt y s.2.1.1, s.2.1.2), s.2.2)) .rfl .rfl .rfl B).trans_le
    (le_of_le_of_eq ?_ (worth_both (layered_eq caps T C F.name g) (fun d s => let W := g (.inr (place d F.name s.1.1.1))
      .pure (true, ((changed d s.1.1.1 W, fun j => d.share C 0 j (s.1.1.2 j)), s.1.2),
        Shift.move ⟨0, seedOf (0, d.seed), d.gamma⟩ W s.2.1, s.2.2)) _
      (fun c κ s => (G.draw c κ).map fun y => (y.1, s.1, ((fill y.1 s.2.1.1.1, s.2.1.1.2), s.2.1.2),
        ({ s.2.2.1.1 with Γ := y.2.1 }, seedOf (put κ y).sk), s.2.2.2)) .rfl .rfl .rfl B).symm)
  refine (upper_first F T C g _).trans_le (le_of_le_of_eq ?_ (lower_first F T C g _).symm)
  refine ((congrArg (avg · _) (fixed_bind ..)).trans (Hyb.avg_bind' ..)).trans_le (avg_le_avg fun κ hκ => ?_)
  refine (Hyb.avg_bind' ..).trans_le (Hyb.avg_mono _ fun z => (avg_pure ..).trans_le ?_)
  have tie := keyed_tied F g hκ
  obtain ⟨pub, e⟩ : ∃ pub, κ.2 = tableAt F.name g pub := ⟨_, (dealt_at _ g hκ).symm⟩
  obtain ⟨κ, _⟩ := κ
  subst e
  refine IdealKeygen.before_all _ _ (fun _ => rfl) (fun x F₁ F₂ hx le => ?_) (fun c q => ?_) _
  · rcases x with x | _
    swap; · cases hx
    exact ora_late (ora F T C g _ _ _) x _ _ hx le
  rw [Hyb.avg_map, Hyb.avg_map]
  refine Hyb.avg_mono _ fun y => early_le (ora F T C g _ _ _) (fun d q => ?_) _
  rw [avg_pure, avg_pure, after, after, if_pos rfl]
  split_ifs
  swap; · exact zero_le
  refine (rest F g few (d := moveDealt C d _ (putDealt y ⟨κ, _, z⟩)) (congrArg (fun t => d.table (IdealKeygen.fill y.1 t)) tie) q).trans_eq ?_
  exact congrArg (fun k => val (lower F T C g).host (lower F T C g).fin q (_, k, _)) (inside_eq C ..)
end Graupel.Flat.Tamper
