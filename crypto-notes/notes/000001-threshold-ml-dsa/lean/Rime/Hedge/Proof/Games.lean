import Rime.Hedge.Proof.Steps
import Rime.Hedge.Proof.Late
import Common.Hops.Proof.Table
/-! # Both games as programs that read seeds through handles -/
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Hedge
open Classical Function Common Common.Hop Rime.Keygen.Seed Rime.Encoding
open Model (Tests Counts Move Output setting signer code)
variable {ρ : Row} {W : World ρ.n} {α β E : Type} (w : Wire (setting ρ W))

abbrev Low := Prog (Wide.Spot ⊕ Bytes) (Shared (fun _ => Wide.Stream) Bytes (B (code w).L))
abbrev Up (E : Type) := Prog ((Wide.Spot ⊕ Bytes) ⊕ E) (Both (fun _ => Wide.Stream) Bytes (B (code w).L) E)
/-- Uses of a seed in key generation and recovery, by party, head and rest, and uses in the hedge. -/
abbrev Uses (ρ : Row) := Fin ρ.n × Fin 4 × Bytes
abbrev Salts (ρ : Row) := Fin ρ.n × Key × Key
def head : Fin 4 → String := !["rime/keygen/identity", "rime/keygen/run", "rime/keygen/mac", "rime/keygen/box"]
def tail (l : List Bytes) : Bytes := l.flatMap fun x => le64 x.length ++ x
def spot (k : Key) (e : Uses ρ) : Bytes := padded (head e.2.1) ++ (le64 32 ++ k.bytes ++ e.2.2)
def spot' (k : Key) : Uses ρ ⊕ Salts ρ → Bytes | .inl e => spot k e | .inr e => input k e.2.1 e.2.2
def who' : Uses ρ ⊕ Salts ρ → Fin ρ.n | .inl e => e.1 | .inr e => e.1
def nameOf (y : Bytes) : Key := fun j => y.getD (72 + j) 0
theorem bytes_length {n : ℕ} (k : B n) : k.bytes.length = n := List.length_ofFn
theorem framed (s : String) (k : Key) (l) : Encoding.frame s (k.bytes :: l) = padded s ++ (le64 32 ++ k.bytes ++ tail l) := by
  rw [frame_eq, List.flatMap_cons, bytes_length]; rfl
theorem name_at {a : Bytes} (h : a.length = 64) (k : Key) (y) : nameOf (a ++ (le64 32 ++ k.bytes ++ y)) = k := funext fun j => by
  have l : (le64 32).length = 8 := by decide
  have j2 := j.2
  rw [nameOf, List.getD_append_right _ _ _ _ (by omega), List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    List.getD_append _ _ _ _ (by rw [bytes_length]; omega), show 72 + j.val - a.length - (le64 32).length = j by omega]
  rw [B.bytes, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j2), List.getElem_ofFn]
theorem head_length : ∀ t, (padded (head t)).length = 64 := by decide
theorem head_apart : (∀ t t', padded (head t) = padded (head t') → t = t') ∧ ∀ t, padded (head t) ≠ padded "rime/keygen/hedge" := by decide
theorem name_spot (k) (e : Uses ρ) : nameOf (spot k e) = k := name_at (head_length _) ..
theorem name_spot' (k) : ∀ e : Uses ρ ⊕ Salts ρ, nameOf (spot' k e) = k
  | .inl e => name_spot k e
  | .inr e => by rw [spot', input, framed]; exact name_at (by decide) ..
theorem spot_apart (k) (e e' : Uses ρ) (h : e.1 = e'.1) (u : spot k e = spot k e') : e = e' :=
  have := List.append_inj u ((head_length _).trans (head_length _).symm)
  Prod.ext h (Prod.ext (head_apart.1 _ _ this.1) (List.append_cancel_left this.2))
theorem spot_apart' (k) : ∀ e e' : Uses ρ ⊕ Salts ρ, who' e = who' e' → spot' k e = spot' k e' → e = e'
  | .inl e, .inl e', h, u => congrArg _ (spot_apart k e e' h u)
  | .inl e, .inr e', _, u => by
    rw [spot', spot', input, framed] at u; exact (head_apart.2 _ (List.append_inj u ((head_length _).trans (by decide))).1).elim
  | .inr e, .inl e', _, u => by
    rw [spot', spot', input, framed] at u; exact (head_apart.2 _ (List.append_inj u.symm ((head_length _).trans (by decide))).1).elim
  | .inr e, .inr e', h, u => by
    have l : (input k e.2.1 e.2.2).length < 2 ^ 64 := by
      simp only [input, frame_eq, List.flatMap_cons, List.flatMap_nil, List.length_append, bytes_length]; decide
    have := frame_parts l u
    simp only [List.cons.injEq, B.bytes, List.ofFn_inj, true_and, and_true] at this
    exact congrArg _ (Prod.ext h (Prod.ext this.1 this.2))

/-! ## Readings of the hash -/
def into : Wide.Spot ⊕ Bytes → (shakes w).Z | .inl p => .inl p | .inr y => .inr (.o y)
def back : (z : Wide.Spot ⊕ Bytes) → (shakes w).V (into w z) → Shared (fun _ => Wide.Stream) Bytes (B (code w).L) z
  | .inl _, v => v | .inr _, v => v
def out (z : Wide.Spot ⊕ Bytes) : Prog (shakes w).Z (shakes w).V (Shared (fun _ => Wide.Stream) Bytes (B (code w).L) z) := back w z <$> call (into w z)
def lift (z : Wide.Spot ⊕ Bytes) : Up w E (Shared (fun _ => Wide.Stream) Bytes (B (code w).L) z) := .ask (.inl z) .ret
def att : (z : Ora (signer ρ W)) → Up w E z.Ans
  | .a rho => Wide.expandA (fun p => lift w (.inl p)) rho
  | z => .ask (.inl (.inr ((code w).code z))) fun o => .ret ((code w).reading (Whole.stream o) z)
def own (i : Fin ρ.n) (t : Fin 4) (l : List Bytes) (z : Ora (signer ρ W)) : Up w (Uses ρ) z.Ans :=
  .ask (.inr (i, t, tail l)) fun o => .ret ((code w).reading (Whole.stream o) z)
def hon (i : Fin ρ.n) : (z : Ora (signer ρ W)) → Up w (Uses ρ) z.Ans
  | .h (.identity k) => own w i 0 [] (.h (.identity k))
  | .h (.run k V r) => own w i 1 [V.bytes, r.bytes] (.h (.run k V r))
  | .h (.mac k gid j x) => own w i 2 [gid.bytes, le16 j, x] (.h (.mac k gid j x))
  | .h (.box k m) => own w i 3 [m.bytes] (.h (.box k m))
  | z => att w z
def shown : (o : (shakes w).O) → Up w E ((shakes w).Rep o)
  | .inl p => lift w (.inl p)
  | .inr y => .ask (.inl (.inr y)) fun o => .ret (Whole.shown (code w) false y o)
/-- A call at the points pt, on the oracles of the game. -/
def down (pt : E → Bytes) (c : (Wide.Spot ⊕ Bytes) ⊕ E) := (early (VO := fun _ => Wide.Stream) (Y := B (code w).L) pt c).via (out w)
theorem att_down (pt : E → Bytes) (z) : (att w z).via (down w pt) = (shakes w).text z := by
  rcases z with x | rho | x | y
  case a =>
    refine Eq.trans ?_ (bind_pure (Wide.expandA Wide.shake rho)).symm
    simp only [att, Wide.expandA, Keygen.via_each, Hop.via_map]; rfl
  all_goals rfl
theorem shown_down (pt : E → Bytes) (o) : (shown w o).via (down w pt) = (shakes w).shown o := by cases o <;> rfl
theorem hon_down (g : Fin ρ.n → Key) (i z) : (hon w i z).via (down w (placed Prod.fst spot g)) = (put (g i) z).via (shakes w).text := by
  have one (t l) (z z' : Ora (signer ρ W)) (F : B (code w).L → z.Ans) (e : (code w).code z' = Encoding.frame (head t) ((g i).bytes :: l)) :
      (Prog.ask (.inr (i, t, tail l)) fun o => .ret (F o) : Up w (Uses ρ) z.Ans).via (down w (placed Prod.fst spot g)) =
        .ask (.inr (.o ((code w).code z'))) fun o => .ret (F o) := by rw [e, framed]; rfl
  rcases z with x | rho | x | y
  · cases x
    case identity k => exact one 0 [] _ (.h (.identity (g i))) _ rfl
    case run k V r => exact one 1 _ _ (.h (.run (g i) V r)) _ rfl
    case mac k gid j x => exact one 2 _ _ (.h (.mac (g i) gid j x)) _ rfl
    case box k m => exact one 3 _ _ (.h (.box (g i) m)) _ rfl
    all_goals rfl
  · exact (att_down w _ (.a rho)).trans (Keygen.via_call (shakes w).text (.a rho)).symm
  all_goals rfl

/-! ## The game with no hedge -/
def first : Up w (Uses ρ) (Model.Keys ρ W × Model.State ρ W) := do
  let xi ← each ρ.n fun j => if j ∉ W.C then some <$> hon w j (.h (.identity 0)) else pure none
  let vk := fun j => (xi j).map fun y : Key => (W.identity.gen y).1
  pure (vk, ⟨0, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩)
def plain : (y : (shakes w).O ⊕ Move ρ W) → Model.State ρ W → Up w (Uses ρ) (Model.Replies (shakes w) y × Model.State ρ W)
  | .inl o, s => (·, s) <$> shown w o
  | .inr y, s => (Model.answer checks y s).via (hon w (mover s y))
variable (k : Counts) (fewest : Prop) (weak : Bool)
def last (f : Output ρ W) (s : Model.State ρ W) : Up w E Bool := (Model.final k fewest weak (f, 0) s).via (att w)
theorem plain_down (g : Fin ρ.n → Key) (y s) (z : s.seed = 0) : Model.host checks (shakes w) y (seeded g s) =
    (fun r => (r.1, seeded g r.2)) <$> (plain w y s).via (down w (placed Prod.fst spot g)) := by
  cases y with
  | inl o => rw [plain, Hop.via_map, shown_down, Functor.map_map]; rfl
  | inr y => rw [plain, Model.host, answer_put _ g y s z, Hop.via_map, Keygen.via_via, Keygen.via_via]; simp only [hon_down]
theorem plain_keeps (y s) : Leaves (fun r => r.2.seed = s.seed) (plain w y s) := by
  cases y with
  | inl o => exact leaves_map _ fun _ => rfl
  | inr y => exact Keygen.leaves_via _ (Keygen.leaves_mono (answer_keeps _ y s) fun _ h => h.1)
theorem last_down (pt : E → Bytes) (g f s) :
    (Model.final k fewest weak (f, 0) (seeded g s)).via (shakes w).text = (last w k fewest weak f s).via (down w pt) := by
  rw [last, Keygen.via_via]; simp only [att_down]; rfl
theorem first_down : Model.setup.via (shakes w).text = sample (unif (Fin ρ.n → Key)) >>= fun g =>
    (fun r => (r.1, seeded g r.2)) <$> (first w).via (down w (placed Prod.fst spot g)) := by
  refine congrArg (Prog.draw _) (funext fun g => ?_)
  show Prog.via _ (each ρ.n _ >>= _) = _ <$> Prog.via _ (each ρ.n _ >>= _)
  rw [Hop.via_bind, Hop.via_bind, _root_.map_bind, Keygen.via_each, Keygen.via_each]
  refine congrArg₂ _ (congrArg _ (funext fun j => ?_)) rfl
  split
  · rw [Hop.via_map, hon_down]; rfl
  · rfl
/-- A game whose steps are those of a program on handles, at the seeds g. -/
theorem chance_down {Q : Type} {R : Q → Type} (who : E → Fin ρ.n) (at' : Key → E → Bytes) (ι : ∀ {γ : Type}, Up w (Uses ρ) γ → Up w E γ)
    (hι : ∀ g {γ : Type} (p : Up w (Uses ρ) γ), (ι p).via (down w (placed who at' g)) = p.via (down w (placed Prod.fst spot g)))
    (h : (y : Q) → Model.State ρ W → Prog (shakes w).Z (shakes w).V (R y × Model.State ρ W)) (h' : (y : Q) → Model.State ρ W → Up w E (R y × Model.State ρ W))
    (step : ∀ g y s, s.seed = 0 → h y (seeded g s) = (fun r => (r.1, seeded g r.2)) <$> (h' y s).via (down w (placed who at' g)))
    (keeps : ∀ y s, Leaves (fun r => r.2.seed = s.seed) (h' y s)) (zero : Leaves (fun r => r.2.seed = 0) (ι (first w)))
    (A : Model.Keys ρ W → Prog Q R (Output ρ W)) :
    (Game.on (shakes w).ν (Model.setup.via (shakes w).text) h fun f s => (Model.final k fewest weak (f, 0) s).via (shakes w).text).chance A =
      (((unif (Fin ρ.n → Key)).bind fun g => lazy (shared (fun _ => unif Wide.Stream) (unif _))
        ((play (ι (first w)) h' (last w k fewest weak) A).via (early (placed who at' g))) fun _ => none) true).toReal := by
  rw [chance_on, play, first_down, LawfulMonad.bind_assoc]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (PMF.bind _) (funext fun g => ?_))
  refine Eq.trans (congrArg (lazy _ · _) ?_) (Moment.tables.1 _ _ _ _ _ _ (shakes w).ν (into w) (back w) _
    (by rintro (_ | _) (_ | _) e <;> cases e <;> rfl) (by rintro (_ | _) <;> exact PMF.map_id _))
  refine Eq.trans ?_ (Keygen.via_via _ (out w) _).symm
  show (_ <$> _) >>= _ = Prog.via (down w _) _
  rw [via_play, play, ← hι, bind_map_left]
  refine Keygen.bind_congr_leaves (Keygen.leaves_via _ zero) fun y z => ?_
  exact serve_rel (seeded g) (fun s => s.seed = 0) (fun x s z => ⟨step g x s z,
    Keygen.leaves_via _ (Keygen.leaves_mono (keeps x s) fun _ h => h.trans z)⟩) (fun a s => last_down w k fewest weak _ g a s) _ _ z
theorem first_zero : Leaves (fun r => r.2.seed = 0) (first w) := leaves_bind (leaves_true _) fun _ _ => rfl

/-! ## The game with the hedge -/
def wide : (c : (Wide.Spot ⊕ Bytes) ⊕ Uses ρ) → Up w (Uses ρ ⊕ Salts ρ) (Both (fun _ => Wide.Stream) Bytes (B (code w).L) (Uses ρ) c)
  | .inl z => .ask (.inl z) .ret
  | .inr e => .ask (.inr (.inl e)) .ret
def hedged : (y : (shakes w).O ⊕ Move ρ W × Key) → Model.State ρ W → Up w (Uses ρ ⊕ Salts ρ) (Heard w y × Model.State ρ W)
  | .inl o, s => (plain w (.inl o) s).via (wide w)
  | .inr (.request m (.commit hd salt), x), s => (s.processes[m]?).elim (pure (none, s)) fun p =>
      .ask (.inr (.inr (p.2.i, salt, x))) fun o => (plain w (.inr (.request m (.commit hd (salted w o)))) s).via (wide w)
  | .inr (y, _), s => (plain w (.inr y) s).via (wide w)
theorem wide_down (g) (p : Up w (Uses ρ) α) : (p.via (wide w)).via (down w (placed who' spot' g)) = p.via (down w (placed Prod.fst spot g)) := by
  rw [Keygen.via_via]; congr 1; funext c; rcases c with (_ | _) | _ <;> rfl
def Commits (y : Move ρ W) : Prop := ∃ m hd salt, y = .request m (.commit hd salt)
theorem other {y : Move ρ W} (h : ¬ Commits y) (x s) :
    host w (.inr (y, x)) s = Model.host checks (shakes w) (.inr y) s ∧ hedged w (.inr (y, x)) s = (plain w (.inr y) s).via (wide w) := by
  rcases y with _ | _ | _ | _ | _ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩ <;> first | exact ⟨rfl, rfl⟩ | exact (h ⟨_, _, _, rfl⟩).elim
theorem hedged_down (g : Fin ρ.n → Key) (y s) (z : s.seed = 0) :
    host w y (seeded g s) = (fun r => (r.1, seeded g r.2)) <$> (hedged w y s).via (down w (placed who' spot' g)) := by
  rcases y with o | ⟨y, x⟩
  · exact (plain_down w g (.inl o) s z).trans (congrArg _ (wide_down w g _).symm)
  by_cases h : Commits y
  · obtain ⟨m, hd, salt, rfl⟩ := h
    rw [host, hedged, show (seeded g s).processes = s.processes from rfl]
    cases s.processes[m]? with
    | none => rfl
    | some p => exact congrArg (Prog.ask _) (funext fun o => (plain_down w g (.inr (.request m (.commit hd (salted w o)))) s z).trans
        (congrArg _ (wide_down w g _).symm))
  · rw [(other w h x _).1, (other w h x _).2]; exact (plain_down w g (.inr y) s z).trans (congrArg _ (wide_down w g _).symm)
theorem hedged_keeps (y s) : Leaves (fun r => r.2.seed = s.seed) (hedged w y s) := by
  rcases y with o | ⟨y, x⟩
  · exact Keygen.leaves_via _ (plain_keeps w (.inl o) s)
  by_cases h : Commits y
  · obtain ⟨m, hd, salt, rfl⟩ := h
    rw [hedged]
    cases s.processes[m]? with
    | none => rfl
    | some p => exact fun o => Keygen.leaves_via _ (plain_keeps w (.inr (.request m (.commit hd (salted w o)))) s)
  · rw [(other w h x _).2]; exact Keygen.leaves_via _ (plain_keeps w (.inr y) s)
end Rime.Hedge
