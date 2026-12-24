import Rime.Counted.Proof.Laws.Maps
import Rime.Counted.Proof.Laws.ReadyStill
import Rime.Counted.Proof.Plan
import Rime.Proof.Box.BuiltPass
import Rime.Proof.ExpandA.PatchKeep
import Rime.Proof.KeyGeneration.KemShape
import Rime.Proof.Sessions.CountShape
import Rime.Proof.Tools.All
open Common.Hop Rime.Counted.Library.Programs Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split split_host split_first Returns worth worth_each)
open Rime
open Common.Hop (leaves_true)
open Common (Bytes Mat Vec Fq Out Prog unif call)
open Rime.Shake (spot)
variable (x : Caps) {I' Q' α' : Type} {R' : Q' → Type} (r : ℕ)

theorem still_merged {X : Chain x I' R' α'} [Merges x X.V] {o} (h : Still X Sum.isLeft o) (z s) : Leaves (·.2 = s) ((merged x X).host (.inl z) s) :=
  (h.split _ _ (.inl z) s rfl).1
theorem yields_merged {X : Chain x I' R' α'} [m : Merges x X.V] {s A F z a} (h : Yields X s A (fun z => m.get z (F (m.at' z))) z a) :
    Yields (merged x X) s A F z a := Yields.split (fun _ => rfl) h
theorem still_up : Still (upChain x r) Sum.isLeft Keygen.Op.isOra := by
  refine Still.comp (o' := Rime.Call.isOra) (Still.limited ?_) (Still.limited fun z s e => ?_)
  · rintro (z | y) s e
    exacts [⟨fun _ => rfl, rfl, fun _ => trivial⟩, nomatch e]
  · cases z <;> first | exact ⟨fun _ => rfl, rfl, fun _ => trivial⟩ | cases e
theorem still_kem : Still (toKem x.T (Model.claim x.weak) x.U x.dl) Keygen.Op.isOra fun _ => false := fun z s e => by
  cases z <;> try cases e
  exact ⟨leaves_over (leaves_over (leaves_map _ fun _ => rfl)),
    Always.via (P := Sum.elim (fun _ => False) All) (fun | .inl _, c => c.elim | .inr _, _ => ⟨trivial, fun _ => trivial⟩) (Always.side _)⟩
theorem still_prf : Still (toPrf x.T (Model.claim x.weak) x.U x.dl) Keygen.Op.isOra fun _ => false := fun z s e => by
  cases z <;> try cases e
  rename_i z
  refine ⟨leaves_over (leaves_map _ fun _ => rfl), ?_⟩
  have e : (toPrf x.T (Model.claim x.weak) x.U x.dl).host (.pub z) s = (·, s) <$> kemSide (ask (T := x.T) x.U x.dl 10 (Data.box x.T (Box'.data s)) z) :=
    (via_map _ _ _).trans (congrArg (Functor.map (·, s)) (Kem.route_ten (T := x.T) (C' := x.U) (ld := x.dl) s z))
  exact e ▸ (Always.side _).map _
theorem still_lat : Still (latChain x r) Sum.isLeft Core.Call.isOra :=
  (((still_up x r).comp ((Still.of_profile Shape.bottom_profile).split _ _).limited).comp
    ((Still.of_profile (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Share.shape x.ρ x.W x.U).1).1).split _ _).limited).comp
    (Still.of_profile (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Core.passing.2 x.ρ x.W x.U).1).1).limited
theorem still_key (rho i) : Still (keyAt x rho i) Core.Call.isOra fun _ => true := fun z s e => by
  cases z <;> try cases e
  exact ⟨leaves_over (leaves_map _ fun _ => rfl), .all _ fun | .inl _ => rfl | .inr _ => trivial⟩
theorem still_sis (rho i) : Still (sisAt x rho i) Core.Call.isOra fun _ => true := fun z s e => by
  cases z <;> try cases e
  exact ⟨leaves_over (leaves_map _ fun _ => rfl), .all _ fun | .inl _ => rfl | .inr _ => trivial⟩
abbrev matOf (F : (p : Piece) → p.Ans x.L) (rho : Key) : Mat := fun r c => Wide.intt (Wide.rej (F (.xof (spot (rho, r, c)))))
theorem worth_mat (spare F rho) : worth F (boxWay x spare (.inl (.a rho))) = some (matOf x F rho) := worth_each fun _ => worth_each fun _ => rfl
theorem up_yields {A F s z a} (h : A (Keygen.Op.pub z) a) : Yields (upChain x r) s A F (.inl z) a :=
  Yields.comp (Yields.limited rfl (Returns.down (Yields.limited rfl (Returns.down h .ret)) .ret))
section
variable {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} (s : Box' T) (rho : Key)
theorem kem_mat : (toKem T c C' ld).host (.pub (.a rho)) s = .ask (.inr (.inl (.a rho))) fun v => .ret (v, s) := rfl
theorem prf_mat : (toPrf T c C' ld).host (.pub (.a rho)) s = .ask (.inr (.inl (.a rho))) fun v => .ret (v, s) := by
  simp only [toPrf, prfAnswer, Keygen.answer, ask]; rw [if_neg fun c => absurd c.1 (by omega)]; rfl
end
attribute [local irreducible] Leaves in
theorem ready_kem (j m i) : Ready x (kemChain x r j m) (fun _ => none) none 0 i All where
  first := leaves_true _
  moves _ _ _ := leaves_true _
  still := still_merged x (((still_up x r).comp ((still_kem x).split _ _).limited).comp (still_none (o' := fun _ => true)))
  kept _ _ := rfl
  mat rho s F _ := by
    rw [if_neg nofun]
    refine yields_merged x (Yields.comp (Yields.comp (up_yields x r (Yields.limited rfl ?_))))
    exact yields_one (L := toKem x.T (Model.claim x.weak) x.U x.dl) (x := .pub (.a rho)) (z := .inl (.a rho)) (fun v => v)
      (kem_mat _ rho) (worth_mat x false F rho)
attribute [local irreducible] Leaves in
theorem ready_prf (j i) : Ready x (prfChain x r j) (fun _ => none) none 0 i All where
  first := leaves_true _
  moves _ _ _ := leaves_true _
  still := still_merged x (((still_up x r).comp ((still_prf x).split _ _).limited).comp (still_none (o' := fun _ => true)))
  kept _ _ := rfl
  mat rho s F _ := by
    rw [if_neg nofun]
    refine yields_merged x (Yields.comp (Yields.comp (up_yields x r (Yields.limited rfl ?_))))
    exact yields_one (L := toPrf x.T (Model.claim x.weak) x.U x.dl) (x := .pub (.a rho)) (z := .inl (.a rho)) (fun v => v)
      (prf_mat _ rho) (worth_mat x false F rho)
def Holds (y : Key × Mat) (s : Keygen.Last x.T) : Prop := Wide.Patched.start s.1 = y
def BoxHolds (y : Key × Mat) (s : ((upChain x r).comp (bottomL x)).σ) : Prop := Holds x y s.2.2
def SumsHolds (y : Key × Mat) (s : (((upChain x r).comp (bottomL x)).comp (sumsL x)).σ) : Prop := BoxHolds x r y s.1
def LatHolds (y : Key × Mat) (s : (latChain x r).σ) : Prop := SumsHolds x r y s.1
theorem keeps_bottom (y : Key × Mat) : Keeps (bottomL x) fun s => Holds x y s.2 :=
  (Keeps.split (L := bottom x.T x.U x.dl) (Inv := Holds x y) Wide.Patched.finish_keeps _ _).limited
theorem keeps_lat (y : Key × Mat) : Keeps (latChain x r) (LatHolds x r y) := (((keeps_bottom x y).right _).left _).left _
theorem starts_box (d : Dealt.Input x.G) : Leaves (BoxHolds x r (d.1, d.2.1) ·.2) (((upChain x r).comp (bottomL x)).first d) :=
  starts_right (L := upChain x r) (M := bottomL x) (Inv := fun s => Holds x (d.1, d.2.1) s.2) (fun _ => rfl) (keeps_bottom x _)
theorem starts_sums (y : Key × Mat) : Leaves (SumsHolds x r y ·.2) ((((upChain x r).comp (bottomL x)).comp (sumsL x)).first y) :=
  starts_left (L := (upChain x r).comp (bottomL x)) (M := sumsL x) (Pre := fun d : Dealt.Input x.G => (d.1, d.2.1) = y) (Inv := BoxHolds x r y)
    (fun _ => rfl) fun d e => by subst e; exact starts_box x r d
theorem starts_lat (y : Key × Mat) : Leaves (LatHolds x r y ·.2) ((latChain x r).first y) :=
  starts_left (L := ((upChain x r).comp (bottomL x)).comp (sumsL x)) (M := idealL x) (Pre := (· = y)) (Inv := SumsHolds x r y) (fun _ => rfl)
    fun _ e => by subst e; exact starts_sums x r _
theorem bottom_mat {A F} {s : (bottomL x).σ} {rho₀ A₀} (c : Holds x (rho₀, A₀) s.2) (rho) :
    Yields (bottomL x) s A F (.pub (.a rho)) (if some rho₀ = some rho then A₀ else matOf x F rho) := by
  refine Yields.limited rfl ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
  have h : (bottom x.T x.U x.dl).host (.pub (.a rho)) s.2 =
    (·, s.2) <$> Keygen.side (if 11 ≤ 13 ∧ rho = s.2.1.rho₀ then pure s.2.1.A₀ else base (.a rho)) := rfl
  by_cases e : rho = s.2.1.rho₀
  · rw [if_pos ⟨by omega, e⟩] at h; rw [if_pos (by rw [e])]; exact yields_now (L := bottom x.T x.U x.dl) (x := .pub (.a rho)) h
  · rw [if_neg fun c => e c.2] at h; rw [if_neg fun c => e (Option.some.inj c).symm]
    exact yields_one (L := bottom x.T x.U x.dl) (x := .pub (.a rho)) (z := .inl (.a rho)) (fun v => v) h (worth_mat x true F rho)
@[reducible] def latMerges (M : Solve x I' R' α') [Merges x M.V] : Merges x ((latChain x r).comp M).V :=
  inferInstanceAs (Merges x (Two (Two (Boxed x) Nothing) M.V))
section
variable (M : Solve x I' R' α')
def EndHolds (y : Key × Mat) (s : ((latChain x r).comp M).σ) : Prop := LatHolds x r y s.1
theorem starts_end {y i} (f : Leaves (·.1 = y) (M.first i)) : Leaves (EndHolds x r M y ·.2) (((latChain x r).comp M).first i) :=
  starts_left (L := latChain x r) (M := M) (Pre := (· = y)) (Inv := LatHolds x r y) f fun _ e => by subst e; exact starts_lat x r _
theorem keeps_end (y) : Keeps ((latChain x r).comp M) (EndHolds x r M y) := (keeps_lat x r y).left M
theorem lat_mat {A F} {s : (latChain x r).σ} {rho₀ A₀} (c : LatHolds x r (rho₀, A₀) s) (rho) : Yields (latChain x r) s A F (.inl (.a rho))
    (if some rho₀ = some rho then A₀ else matOf x (fun p => F (.inl (.inl (.inr p)))) rho) :=
  Yields.comp (Yields.comp (Yields.comp (up_yields x r (bottom_mat x c rho))))
attribute [local irreducible] Leaves in
theorem ready_lat [Merges x M.V] {rho A i} (f : Leaves (·.1 = (rho, A)) (M.first i)) (t : Still M Core.Call.isOra fun _ => true) :
    @Ready x _ _ _ _ ((latChain x r).comp M) (latMerges x r M) (latRho x r) (some rho) A i (EndHolds x r M (rho, A)) := by
  let _ := latMerges x r M
  refine ⟨starts_split (starts_end x r M f) _ _, fun y => (keeps_end x r M _).split _ _ (.inr y), fun z s => ?_, fun _ c => ?_, fun rho' s F c => ?_⟩
  · exact still_merged x ((still_lat x r).comp t) z s
  · exact congrArg some (Prod.mk.inj c).1
  · exact yields_merged x (Yields.comp (lat_mat x r c rho'))
end
theorem ready_key (rho i) : ∃ Inv, Ready x (keyOn x r rho i) (latRho x r) (some rho) i.1 i Inv :=
  ⟨_, @ready_lat x _ _ _ _ r (endP x (split (keyAt x rho i) (Piece.law x.L) (fWay x))) (inferInstanceAs (Merges x (Piece.Ans x.L))) rho i.1 i rfl
    ((still_key x rho i).split _ _).limited⟩
theorem ready_sis (rho i) : ∃ Inv, Ready x (sisOn x r rho i) (latRho x r) (some rho) i.1 i Inv :=
  ⟨_, @ready_lat x _ _ _ _ r (endP x (sisAt x rho i)) (inferInstanceAs (Merges x Nothing)) rho i.1 i rfl (still_sis x rho i).limited⟩
end Rime.Counted.Laws
