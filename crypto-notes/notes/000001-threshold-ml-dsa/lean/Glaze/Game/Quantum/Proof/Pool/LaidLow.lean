import Glaze.Game.Quantum.Proof.Pool.LaidBase
import Glaze.Game.Proof.Sessions.Runs
/-! # At fixed tables, base and coins of the layered game answer as those of world zero -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Laying
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat SecSt BaseSt Point upper coinLayer calling base)
open Hybrid.Lay renaming Sim → Paired
open Hybrid.Lay (Cp Host Keys put put_self put_ne ro_eq TopSt)
open _root_.Quantum.Extract (Call)
open Sess (Runs)
variable {Γ : Setting} {α β γ δ Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ}

/-! ## The places of the tables among the oracles of a world -/
abbrev Spot (Γ : Setting) (Z : Type) := ((Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) ⊕ Cell₂ Γ
abbrev Spot.Ans (V : Z → Type) : Spot Γ Z → Type := Two (Ground V) fun _ => Dig
def keyed : Ora₂ Γ → Bool | .pads .. | .checkPad .. => true | _ => false
def masked : Ora Γ → Bool | .mask .. => true | _ => false
def copy : Bool → Ora₂ Γ → Mine₂ Γ | true, z => .inl (.inr z) | false, z => .inr z
def uncopy : (b : Bool) → (z : Ora₂ Γ) → Mine₂.Ans (copy b z) → z.Ans | true, _, v | false, _, v => v
def seat : Bool → Ora Γ → (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ | true, z => .inr (.inr (.inl (.inl z))) | false, z => .inl (.inr z)
def unseat : (b : Bool) → (z : Ora Γ) → Ground V (seat b z) → z.Ans | true, _, v | false, _, v => v
def place : Old Γ Z → Spot Γ Z
  | .ora z => .inl (seat (masked z) z) | .pub z => .inl (.inr (.inr (copy (keyed z) z))) | .toss z => .inl (.inr (.inr (copy (!keyed z) z)))
  | .com p => .inr (p.1, p.2.1, some p.2.2) | .hash y => .inl (.inl (.inl y)) | .own z => .inl (.inr (.inl z))
def fetched : (y : Old Γ Z) → Spot.Ans V (place y) → y.Ans V
  | .ora z, v => unseat _ z v | .pub z, v | .toss z, v => uncopy _ z v | .com _, v | .hash _, v | .own _, v => v
abbrev Values (V : Z → Type) (Γ : Setting) := (y : Spot Γ Z) → Spot.Ans V y
variable (g : Values V Γ) (K : Hybrid.Lay.Keys Γ)
/-- The fixed tables, as hosts of both sides. -/
def left : Host _ (Old.Ans (Γ := Γ) V) Unit := (Env.fixed fun y => fetched y (g (place y))).answer
def right : Host _ (Call.Reply (C := Cell₂ Γ) (T := Label Γ × Dig) Dig (Ground (Γ := Γ) V)) Unit
  | .hash c, _ => .pure (g (.inr c), ()) | .extract _, _ => .pure (none, ()) | .other x, _ => .pure (g (.inl x), ())
theorem left_old (y) : lawWith (left g) (old y) () = .pure (fetched y (g (place y)), ()) := lawWith_call ..
theorem right_ground (y) : lawWith (right g) (ground y) () = .pure (g (.inl y), ()) := lawWith_call ..

/-! ## The base -/
structure Even (s : SecSt Γ) (t : Bureau Γ) : Prop where
  (key : t.K = K) (salts : t.salts = s.names) (written : t.written = fun _ => none) (seeds : t.seeds = ∅) (opened : t.opened = fun _ => none) (good : ¬ t.bad)
variable {K} {s : SecSt Γ} {t : Bureau Γ}
theorem right_commitment (h : Even K s t) (a x y) : lawWith (right g) (lifted (t.commitment a x y)) () = .pure (g (.inr (a, x, some y)), ()) := by
  simp only [Lists.commitment, h.opened]; exact lawWith_call (right g) (.hash _) ()
/-- The value at a point of the pool's oracles. -/
def valueAt : (z : Ora₂ Γ) → z.Ans
  | .tossCommit id i x => g (.inr ((0, id, i), 0, some x)) | .checkCommit id i x => g (.inr ((1, id, i), 0, some x))
  | .shareCommit id i x y => g (.inr ((2, id, i), x, some y)) | z => g (.inl (.inr (.inr (.inl (.inr z)))))
theorem right_read (h : Even K s t) (z) : lawWith (right g) (lifted (t.read z)) () = .pure (valueAt g z, ()) := by
  cases z
  case tossCommit | checkCommit | shareCommit => exact right_commitment g h ..
  all_goals
    simp only [Lists.read, h.written, h.seeds, Set.mem_empty_iff_false, and_false, exists_false, if_false, Option.elim_none]
    exact right_ground g _
/-- The calls that both bases answer alike. -/
def Proper {X : Type} (C : Finset (Party Γ.ρ)) : X ⊕ Rest Γ → Prop
  | .inr (.inl (.pub z)) => keyed z
  | .inr (.inl (.known _ a b _)) => a ∈ C ∨ b ∈ C
  | .inr (.inr (.inl .seen)) | .inr (.inr (.inr (.ask (.tossCommit ..)))) | .inr (.inr (.inr (.ask (.checkCommit ..))))
  | .inr (.inr (.inr (.ask (.shareCommit ..)))) | .inr (.inr (.inr (.ask (.pads ..)))) | .inr (.inr (.inr (.ask (.checkPad ..)))) => False
  | _ => True
section
variable {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : Host Q R σ} {h' : Host Q' R' τ} {s s' : σ} {t t' : τ}
theorem sure {p : Prog Q R α} {q : Prog Q' R' β} {f : α → γ} {f' : β → δ} {a b P} (e : lawWith h p s = .pure (a, s')) (e' : lawWith h' q t = .pure (b, t'))
    (r : P (f a) s' (f' b) t') : Paired h h' (f <$> p) s (f' <$> q) t P := .map (.of_laws e e' (Cp.pure r))
theorem cells (N : Hybrid.Name Γ → Option B32) (a) : Paired h h' (cell N a (sample (Common.unif B32))) s (cell N a (sample (Common.unif B32))) t
    fun a s' b t' => a = b ∧ s' = s ∧ t' = t := .of_laws (law_cell ..) (law_cell ..) (Cp.maps _ fun _ _ => ⟨rfl, rfl, rfl⟩)
theorem runs {ok : Q → Prop} {P : α → Prop} {p : Prog Q R α} (e : Runs ok P p) : Hybrid.Lay.Runs ok P p := by
  induction p with
  | ret a => exact e
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
end
theorem even_desk (x) (ok : Proper C x) (h : Even K s t) : Paired (left g) (right g) (desk C K x s) () (Bureau.serve C 0 x t) ()
    fun a _ b _ => a.1 = b.1 ∧ Even K a.2 b.2 := by
  have pad (id a b n) : Paired (left g) (right g) ((·, s) <$> padded K (id, a, b, n)) ()
      (if a = b then pure (0, t) else t.pad C 0 a b (.pads · id (min a b) (max a b) n) fun _ => rfl) () fun a _ b _ => a.1 = b.1 ∧ Even K a.2 b.2 := by
    unfold padded Bureau.pad; dsimp only; split
    · exact .pure ⟨rfl, h⟩
    · rw [if_neg (by omega), Bureau.key, h.key]; exact sure (left_old g _) (right_read g h _) ⟨rfl, h⟩
  have ora (z) : Paired (left g) (right g) ((·, s) <$> old (.ora z)) () ((·, t) <$> Bureau.session z) () fun a _ b _ => a.1 = b.1 ∧ Even K a.2 b.2 := by
    cases z <;> exact sure (left_old g _) (right_ground g _) ⟨rfl, h⟩
  rcases x with ⟨id, a, b, n⟩ | x | x | x
  · exact pad ..
  · cases x <;> rw [desk, Bureau.serve]
    case ora => exact ora _
    case pub z => cases z <;> first | exact sure (left_old g _) (right_read g h _) ⟨rfl, h⟩ | cases ok
    case key => exact .pure ⟨by rw [Bureau.key, h.key], h⟩
    case mask => split; exacts [.pure ⟨rfl, h⟩, by rw [if_neg (by omega), Bureau.key, h.key]; exact ora (.mask ..)]
    case check =>
      split
      · exact .pure ⟨rfl, h⟩
      · rw [Bureau.pad, if_neg (by omega), Bureau.key, h.key]; exact sure (left_old g _) (right_read g h _) ⟨rfl, h⟩
    case known => rw [if_pos (by exact ok)]; exact pad ..
  · cases x <;> rw [desk, Bureau.serve]
    case ask => exact sure (left_old g _) (right_commitment g h ..) ⟨rfl, h.1, h.2, h.3, h.4, h.5, by simpa using h.6⟩
    case make =>
      rw [Bureau.make, if_neg (by omega), h.salts]
      refine .seq (cells ..) ?_
      rintro a _ _ _ ⟨rfl, rfl, rfl⟩
      exact sure (left_old g _) (right_commitment g h ..) ⟨rfl, h.1, rfl, h.3, h.4, h.5, h.6⟩
    case «show» =>
      rw [Bureau.show, h.salts]
      exact .map ((cells ..).mono fun _ _ _ _ e => ⟨by rw [e.1], h.1, by rw [e.1], h.3, h.4, by simpa using h.5, by simpa using h.6⟩)
    case seen => exact ok.elim
  · cases x <;> rw [desk, Bureau.serve]
    case ask z => cases z <;> first | exact ok.elim | exact sure (left_old g _) (right_read g h _) ⟨rfl, h⟩
    all_goals exact .pure ⟨rfl, h⟩

/-! ## The coins -/
variable (C K)
abbrev lowLeft := under (under (left g) (desk C K)) (coinLayer (R := Rest.Ans) C false)
abbrev lowRight := under (under (right g) (Bureau.serve C 0)) (coinLayer (R := Rest.Ans) C false)
def Level (s : CoinSt Γ × SecSt Γ × Unit) (t : CoinSt Γ × Bureau Γ × Unit) : Prop := s.1 = t.1 ∧ Even K s.2.1 t.2.1
variable {C K g}
theorem proper_coins (x) (ok : Proper C x) (c) : Runs (Proper C) (fun _ => True) (coinLayer (R := Rest.Ans) C false x c) := by
  have many {n} {f : Fin n → Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) Coin} (e : ∀ j, Runs (Proper C) (fun _ => True) (f j)) :
      Runs (Proper C) (fun _ => True) (each n f) := (Runs.each e).mono (fun _ => id) fun _ _ => trivial
  have part (p id i n) : Runs (Proper C) (fun _ => True) (Hybrid.part (R := Rest.Ans (Γ := Γ)) C p id i n) :=
    .map (many fun _ => .ite (fun _ => .call trivial) fun _ => trivial)
  rcases x with x | x
  · cases x <;> rw [coinLayer]
    case make | take => exact .map (.sample _)
    case touch => exact .map (.call trivial)
    case share => exact .elim (fun _ => trivial) fun _ _ => .ite (fun _ => .map (part ..)) fun _ => trivial
    case link => exact .elim (fun _ => trivial) fun _ _ => .ite (fun _ => .map (many fun _ => part ..)) fun _ => trivial
    case named => trivial
  · refine .map (.call ?_)
    rcases x with x | x | x <;> cases x <;> first | exact ok | (rename_i z; cases z <;> exact ok)
variable {s : CoinSt Γ × SecSt Γ × Unit} {t : CoinSt Γ × Bureau Γ × Unit}
theorem level_same {p : Hybrid.Low Γ α} {T} (e : Runs (Proper C) T p) (h : Level K s t) :
    Paired (lowLeft C g K) (lowRight C g) p s p t fun a s b t => a = b ∧ Level K s t := by
  refine (Hybrid.Lay.Sim.run (Inv := Level K) (fun x s t ok h => ?_) (runs e) h).mono fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  obtain ⟨c, s⟩ := s; obtain ⟨_, t⟩ := t; obtain ⟨rfl, h⟩ := h
  exact .under_left (.under_right ((Hybrid.Lay.Sim.run (Inv := fun s t => Even K s.1 t.1) (fun x s t ok h => .under_left (.under_right (even_desk g x ok h)))
    (runs (proper_coins x ok c)) h).mono fun _ _ _ _ e => ⟨by rw [e.1], congrArg Prod.snd e.1, e.2.2⟩))
theorem level_seq {p : Hybrid.Low Γ α} {f : α → Hybrid.Low Γ β} {f' : α → Hybrid.Low Γ β} {P} (h : Level K s t) (e : Runs (Proper C) (fun _ => True) p)
    (n : ∀ a s t, Level K s t → Paired (lowLeft C g K) (lowRight C g) (f a) s (f' a) t P) :
    Paired (lowLeft C g K) (lowRight C g) (p >>= f) s (p >>= f') t P := .seq (level_same e h) fun a s _ t e => e.1 ▸ n a s t e.2
theorem level_map {p : Hybrid.Low Γ α} {f : α → β} {f' : α → β} {P : β → _ → β → _ → Prop} (h : Level K s t) (e : Runs (Proper C) (fun _ => True) p)
    (n : ∀ a s t, Level K s t → P (f a) s (f' a) t) : Paired (lowLeft C g K) (lowRight C g) (f <$> p) s (f' <$> p) t P :=
  .map ((level_same e h).mono fun a s _ t e => e.1 ▸ n a s t e.2)
/-- The calls that read lists, or are made for them alone, move no state. -/
structure Quiet {σ : Type} (h : Host _ (Two (CoinOp.Ans (Γ := Γ)) (Rest.Ans (Γ := Γ))) σ) : Prop where
  seen : ∀ s, ∃ v, lawWith h (Hybrid.sec .seen) s = .pure (v, s)
  named : ∀ id s, ∃ v, lawWith h (Hybrid.coin (.named id)) s = .pure (v, s)
  fix : ∀ id tr l n off s, lawWith h (Hybrid.toss (.fix id tr l n off)) s = .pure ((), s)
  ready : ∀ id seed ok s, lawWith h (Hybrid.toss (.ready id seed ok)) s = .pure ((), s)
theorem named_pure {σ : Type} (h : Host _ (Two (fun _ : PadOp Γ => Coin) (Rest.Ans (Γ := Γ))) σ) (id s) :
    ∃ v, lawWith (under h (coinLayer (R := Rest.Ans) C false)) (Hybrid.coin (.named id)) s = .pure (v, s) :=
  ⟨_, (lawWith_call ..).trans (PMF.pure_map ..)⟩
theorem quiet_left : Quiet (lowLeft C g K) := by
  refine ⟨fun s => ⟨s.2.1.seen, ?_⟩, named_pure _, fun _ _ _ _ _ s => ?_, fun _ _ _ s => ?_⟩ <;> refine (lawWith_call ..).trans ?_ <;>
    simp only [under, coinLayer, desk, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map] <;> rfl
theorem quiet_right : Quiet (lowRight C g) := by
  refine ⟨fun s => ⟨fun _ => none, ?_⟩, named_pure _, fun _ _ _ _ _ s => ?_, fun _ _ _ s => ?_⟩ <;> refine (lawWith_call ..).trans ?_ <;>
    simp only [under, coinLayer, Bureau.serve, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map] <;> rfl
theorem Quiet.completing {σ : Type} {h : Host _ _ σ} (q : Quiet h) (tr id p) (u : Up Γ) (s) :
    ∃ L, lawWith h (Hybrid.completing C tr id p u) s = .pure ({ u with lists := L }, s) := by
  obtain ⟨v, e⟩ := q.seen s; obtain ⟨w, e'⟩ := q.named id s
  rw [Hybrid.completing, lawWith_seq, e, PMF.pure_bind]
  split
  · exact ⟨_, by rw [lawWith_seq, e', PMF.pure_bind, lawWith_seq, q.fix, PMF.pure_bind]; rfl⟩
  · exact ⟨u.lists, rfl⟩
/-- A call of an oracle on the left gives its value, and keeps the relation. -/
theorem left_oracle (z) (h : Level K s t) : ∃ s', lawWith (lowLeft C g K) (Hybrid.oracle z) s = .pure (valueAt g z, s') ∧ Level K s' t := by
  have look (p : Point Γ) : ∃ s', lawWith (lowLeft C g K) (Hybrid.sec (.ask p)) s = .pure (g (.inr (p.1, p.2.1, some p.2.2)), s') ∧ Level K s' t := by
    refine ⟨(s.1, { s.2.1 with seen := update s.2.1.seen p (some (g (.inr (p.1, p.2.1, some p.2.2)))) }, ()), (lawWith_call ..).trans ?_,
      h.1, h.2.1, h.2.2, h.2.3, h.2.4, h.2.5, h.2.6⟩
    simp only [under, coinLayer, desk, lawWith_map, lawWith_call, PMF.map_comp]
    exact (congrArg (PMF.map _) (left_old g (.com p))).trans (PMF.pure_map ..)
  cases z
  case tossCommit | checkCommit | shareCommit =>
    exact look _
  all_goals
    refine ⟨s, (lawWith_call ..).trans ?_, h⟩
    simp only [under, coinLayer, desk, lawWith_map, lawWith_call, PMF.map_comp]
    exact (congrArg (PMF.map _) (left_old g _)).trans (PMF.pure_map ..)

end Glaze.Game.Quantum.Pool.Laying
