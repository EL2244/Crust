import MoulinMajority.Counted.Proof.Programs.LawTwin
open Cost Cost.Tight
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Tight
open Moulin.Engine (nth)
open Common (Layer)
open Quantum (Same)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

def Light (t : (x : Q) → R x → R x) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Light t (k b) | .ask x k => (∀ v, k (t x v) = k v) ∧ ∀ v, Light t (k v)
def ownPart (t : (z : Z) → V z → V z) : (x : Q' ⊕ Z) → Two R' V x → Two R' V x | .inl _, v => v | .inr z, v => t z v
variable {t : (z : Z) → V z → V z}
theorem Light.side {p : Prog Z V α} (h : Light t p) : Light (ownPart (R' := R') t) (p.via fun y => .ask (.inr y) .ret) := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨fun v => congrArg (Prog.via (R' := Two R' V) fun y => .ask (.inr y) .ret) (h.1 v), fun v => ih v (h.2 v)⟩
variable {ν : (z : Z') → PMF (V' z)} {route part : (z : Z) → Prog Z' V' (V z)} {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞}
theorem mean_light (H : ∀ F z, ∃ v, worth F (route z) = some v ∧ worth F (part z) = some (t z v))
    (k : α → Prog (Q' ⊕ Z') (Two R' V') γ) (p : Prog (Q' ⊕ Z) (Two R' V) α) (l : Light (ownPart t) p) : ∀ T s, Sound' ν T →
    mean' ν h φ ((p.via (through route)).bind k) T s = mean' ν h φ ((p.via (through part)).bind k) T s := by
  induction p with
  | ret => exact fun _ _ _ => rfl
  | draw q f ih => exact fun T s m => (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b (l b) T s m)).trans (mean_draw' ..).symm)
  | ask x f ih =>
    intro T s m
    rw [Prog.via, Prog.via, bind_bind, bind_bind]
    refine (_root_.Cost.Tight.mean_bind' (fun v => ih v (l.2 v)) _ T s m).trans ?_
    rcases x with x | z
    · rfl
    refine Eq.trans (congrArg (mean' ν h φ · T s) ?_) (mean_value' (p := t z <$> through route (.inr z)) (fun F _ => ?_) _ m)
    · exact (congrArg _ (funext fun v => congrArg (fun q => (Prog.via (through part) q).bind k) (l.1 v).symm)).trans
        (bind_bind (through route (.inr z)) (fun v => .ret (t z v)) fun v => (Prog.via (through part) (f v)).bind k).symm
    · obtain ⟨v, a, b⟩ := H F z
      exact ⟨_, ((Returns.side a).map _).value, (Returns.side b).value⟩
variable {L : Layer I R α I' R' α'} {m : Q → Bool} {cut : (z : Bool × L.Z) → Prog Z' V' (L.V z.2)}
theorem via_marks (b : Bool) (p : Prog (Q' ⊕ L.Z) (Two R' L.V) β) :
    (p.via (marks b)).via (through (V := fun z : Bool × L.Z => L.V z.2) cut) = p.via (through fun z => cut (b, z)) :=
  (_root_.Cost.via_via _ _ _).trans (congrArg (Prog.via · p) (funext fun x => by cases x <;> exact Sim.bind_ret _))
theorem marked_host (x s) : (split (marked L m) ν cut).host x s = (L.host x s).via (through fun z => cut (m x, z)) :=
  (split_host (L := marked L m) x s).trans (via_marks _ _)
theorem Yields.marked {A F F' s x r} (e : m x) (w : ∀ z, worth F' (cut (true, z)) = some (F z)) (h : Yields L s A F x r) :
    Yields (Programs.split (Programs.marked L m) ν cut) s A F' x r := by
  unfold Yields; rw [marked_host, e]; exact Returns.through w h
theorem marked_same {t : (z : L.Z) → L.V z → L.V z} (l : ∀ x s, m x = false → Light (ownPart t) (L.host x s))
    (H : ∀ F z, ∃ v, worth F (cut (true, z)) = some v ∧ worth F (cut (false, z)) = some (t z v)) (B : I → Prog Q R α) (i : I') :
    Same ((split L ν fun z => cut (true, z)).run B i) ((split (marked L m) ν cut).run B i) := by
  refine same_of_mean fun τ h φ s => ?_
  rw [split_first, split_first (L := marked L m), via_marks]
  refine _root_.Cost.Tight.mean_bind' (fun y T s u => ?_) _ _ s fun _ _ m => by cases m
  generalize B y.1 = p, y.2 = a
  induction p generalizing a T s with
  | ret b => exact congrArg (mean' ν h φ · T s) ((split_last (ν := ν) b a).trans ((split_last (ν := ν) (L := marked L m) b a).trans (via_marks _ _)).symm)
  | draw q k ih => exact (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b T s u a)).trans (mean_draw' ..).symm)
  | ask x k ih =>
    rw [Prog.serve, Prog.serve]
    refine (congrArg (mean' _ h φ · T s) (bind_bind _ _ _)).trans (Eq.trans ?_ (congrArg (mean' _ h φ · T s) (bind_bind _ _ _)).symm)
    refine (_root_.Cost.Tight.mean_bind' (fun (r : R x × L.σ) T s u => ih r.1 T s u r.2) _ T s u).trans ?_
    rw [split_host, marked_host]
    cases e : m x
    exacts [mean_light H _ _ (l x a e) T s u, rfl]

def trunc (u : Stream) : Stream := fun i => if i.val < 192 then u i else 0
theorem nth_trunc (u : Stream) {i : ℕ} (e : i < 192) : nth (trunc u) i = nth u i := by
  rw [nth, nth, dif_pos (by omega), dif_pos (by omega), trunc, if_pos e]
theorem read_trunc (u : Stream) {n : ℕ} (e : n ≤ 192 := by decide) : (trunc u).read 0 n = u.read 0 n :=
  List.map_congr_left fun i a => nth_trunc u (by have := List.mem_range.1 a; omega)
theorem xor_left (u v : Stream) : xor64 (trunc u) v = xor64 u v :=
  List.map_congr_left fun i a => by rw [nth_trunc u (by have := List.mem_range.1 a; omega)]
theorem xor_right (u v : Stream) : xor64 u (trunc v) = xor64 u v :=
  List.map_congr_left fun i a => by rw [nth_trunc v (by have := List.mem_range.1 a; omega)]
theorem worth_head (P : Z × Slot → Block) (z : Z) : worth P (headOf z) = some (trunc (streamAt P z)) :=
  (worth_map (worth_each (v := fun j : Fin 3 => P (z, ⟨j, by omega⟩)) fun _ => rfl) _).trans (congrArg some (funext fun i => by
    unfold trunc; split_ifs <;> rfl))
def funPart : (f : Fun) → f.Ans → f.Ans | .hash _, v => v | .g .., v => trunc v | .prf .., v => trunc v
def evenPart : (z : Fun ⊕ Place) → Even z → Even z | .inl f, v => funPart f v | .inr _, v => trunc v
theorem cut_even (P) : ∀ z, ∃ v, worth P (evenCut (true, z)) = some v ∧ worth P (evenCut (false, z)) = some (evenPart z v)
  | .inl (.hash _) => ⟨_, rfl, rfl⟩ | .inl (.g ..) => ⟨_, worth_whole _ _, worth_head _ _⟩
  | .inl (.prf ..) => ⟨_, worth_whole _ _, worth_head _ _⟩ | .inr _ => ⟨_, worth_whole _ _, worth_head _ _⟩
variable {G : Setup} (k : Kit G)
theorem safe_light (x : SecretCall G) (s : Safe G) (e : heavy x = false) : Light (ownPart funPart) ((safe k false).host x s) := by
  cases x
  case ask | onlinePad | draws | dither | wideMask | refused => cases e
  case hash => exact ⟨fun _ => rfl, fun _ => trivial⟩
  case hedge | source | disclose => trivial
  case nonce | seed => exact fun _ => trivial
  case enc h =>
    cases h
    · exact fun _ => ⟨fun _ => rfl, fun r => by cases r <;> trivial⟩
    · exact fun _ => trivial
  case pair => exact ⟨fun _ => rfl, fun _ => ⟨fun u => congrArg (Prog.ask _) (funext fun v => by simp only [ownPart, funPart, xor_left]),
    fun u => ⟨fun v => congrArg (fun y => Prog.ret (s.pairs.length, ({ s with pairs := s.pairs ++ [y] } : Safe G))) (xor_right u v), fun _ => trivial⟩⟩⟩
  case outside => exact ⟨fun _ => rfl, fun _ => ⟨fun u => congrArg (fun y => Prog.ret (y, s)) (read_trunc u), fun _ => trivial⟩⟩
  case run => exact ⟨fun u => congrArg (fun y => Prog.ret (s.names.length, ({ s with names := s.names ++ [y] } : Safe G))) (read_trunc u), fun _ => trivial⟩
  case tag | commitHash => exact ⟨fun u => congrArg (fun y => Prog.ret (y, s)) (read_trunc u), fun _ => trivial⟩
  case check τ => exact ⟨fun u => congrArg (fun y => Prog.ret (decide (τ = y), s)) (read_trunc u), fun _ => trivial⟩
def Once (p : Sp Stream) : Prop := ∀ (α : Type) (f : Stream → α), (∀ u, f (trunc u) = f u) → Light evenPart (f <$> p)
theorem once_cell (x) : Once (Shelf.cell x) := fun _ _ e => ⟨fun u => congrArg Prog.ret (e u), fun _ => trivial⟩
theorem once_own (t : Shelf G) (x) : Once (t.own x) := by
  unfold Shelf.own; cases t.held x
  exacts [once_cell _, fun _ _ _ => trivial]
theorem once_prf (kind e w y) : Once (Shelf.prfAt kind e w y) := by
  cases e
  exacts [once_cell _, fun _ _ e => ⟨fun u => congrArg Prog.ret (e u), fun _ => trivial⟩]
theorem once_g (t : Shelf G) (e w y) : Once (t.gAt e w y) := by
  cases e with
  | inl c => exact once_own _ _
  | inr b =>
    simp only [Shelf.gAt, Sum.elim_inr, Shelf.ask]
    cases t.nameOf w (encode (b :: y))
    exacts [fun _ _ e => ⟨fun u => congrArg Prog.ret (e u), fun _ => trivial⟩, once_own _ _]
theorem shelf_light (x : SecretCall G) (t : Shelf G) (e : heavier (.inr x) = false) : Light evenPart (t.answer k x) := by
  cases x
  case ask | onlinePad | draws | dither | wideMask | disclose | refused => cases e
  case hash => exact ⟨fun _ => rfl, fun _ => trivial⟩
  case hedge | source | seed => trivial
  case nonce => exact fun _ => trivial
  case enc h =>
    cases h
    · simp only [Shelf.answer]; split_ifs; exacts [fun _ => trivial, trivial]
    · exact fun _ => trivial
  case pair h ct n x y =>
    simp only [Shelf.answer]
    cases (t.kems n).getD (.inr []) with
    | inl a => trivial
    | inr a => exact ⟨fun u => congrArg (Prog.bind (Shelf.prfAt ..)) (funext fun v => congrArg (fun y => Prog.ret (t.npairs, t.pair (.inr y))) (xor_left u v)),
        fun u => once_prf _ _ _ _ _ (fun v => (t.npairs, t.pair (.inr (xor64 u v)))) fun v => by rw [xor_right]⟩
  case outside | tag => exact once_prf _ _ _ _ _ _ fun u => by rw [read_trunc]
  case commitHash => exact once_g _ _ _ _ _ _ fun u => by rw [read_trunc]
  case run n y =>
    simp only [Shelf.answer]
    cases (t.pairs n).getD (.inr []) with
    | inl a => trivial
    | inr a => exact ⟨fun u => congrArg (fun y => Prog.ret (_, t.name (.inr y))) (read_trunc u), fun _ => trivial⟩
  case check =>
    simp only [Shelf.answer]; split_ifs
    exacts [once_prf _ _ _ _ _ _ fun u => by rw [read_trunc], trivial]
theorem relay_light : ∀ x (t : Shelf G), heavier x = false → Light (ownPart evenPart) ((relay' k α).host x t)
  | .inr x, t, e => (shelf_light k x t e).side
end MoulinMajority.Counted.Programs
