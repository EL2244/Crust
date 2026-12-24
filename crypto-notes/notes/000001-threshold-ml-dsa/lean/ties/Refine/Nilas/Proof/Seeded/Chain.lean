import Refine.Nilas.Proof.Seeded.Quantum
import Refine.Nilas.Proof.Game.Ready
/-! # The model's reductions around both steps, as quantum programs -/
noncomputable section
namespace Refine.Nilas.Seeded
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Function Rust
open _root_.Nilas hiding Move Adversary Output State Solves Solvers
open _root_.Nilas.Plan _root_.Nilas.Layers _root_.Nilas.Steps
open Refine.Nilas.Code (Setting Kept Fresh toModel calls_up run_layer)
variable {Y : Setting} (weak : Bool) (mat : Rho × Mat → Rho → Mat) {n qI : ℕ}

def onPoint' {Q : Type} {R : Q → Type} (f : (x : Point Bytes Y.row.b) → Prog Q R x.Ans) : (x : Code.Move Y) → Prog Q R x.Reply
  | .point x => f x
  | .offer .. => pure none | .open .. => pure none | .commit _ => pure none | .finish .. => pure none
  | .reveal .. => pure none | .answer .. => pure none | .other .. => pure none | .corrupt _ => pure none
theorem calls_up_all {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (h : Law.Calls o p m) :
    Law.Calls (Sum.elim o fun _ => true) (Code.up p) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {X : α → Prop} {p : Prog Q R α} (hp : Leaves X p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => X r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Hop.leaves_bind (leaves_true (h x s)) fun r _ => ih r.1 (hp r.1) r.2
theorem above_model (j : ℕ) : ShapedAbove (Code.layer mat) (Code.Move.isOracle (Y := Y)) Nilas.Move.isOracle
    (fun _ => ()) (fun _ : Unit => True) id 0 1 j False := by
  refine ⟨fun _ => onPoint' fun x => call (R := Two (Nilas.Move.Reply (P := Y.P) (I := Y.I)) Nothing) (.inl (.point x)), fun _ => True,
    ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_up_all ?_) (leaves_true _), fun _ _ _ => trivial⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_up ?_) (leaves_true _), fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  · cases x <;> first | rfl | cases hx
  · cases x <;> cases hx
    exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact Law.calls_mono (Code.noting_oracle x s) (by simp [Bool.not_eq_true _ ▸ hx])
  · exact Law.calls_map.2 ((Code.relay_calls (fun x => !x.isOracle) (fun x => !x.isOracle) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) x s.1).mono
      (by simpa using Bool.toNat_le _)).law
theorem above_back (j : ℕ) : ShapedAbove (back (Y := Y) weak) Move.isOracle Code.Move.isOracle (fun B : Book => (B.shown, B.set))
    (fun _ => True) (max · 1) 1 1 j False :=
  ⟨oracleAnswer weak, fun _ => True, back_reads weak, back_steps' weak,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (((relay_calls' weak x s).mono
      ((cost_move x).trans (by split <;> omega))).law) (leaves_true _), fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
theorem right_twice {G Z₁ Z₀ Z β σ₁ σ₂ σ₃ : Type} {RG : G → Type} {V₁ : Z₁ → Type} {V₀ : Z₀ → Type} {V : Z → Type}
    (p : Prog (G ⊕ Z) (Two RG V) β) (s₁ : σ₁) (s₂ : σ₂) (s₃ : σ₃) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right (V₀ := V₁) ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (V₀ := V₀) ((·, s₃) <$> p)) fun r =>
        Prog.ret ((r.1, s₂), r.2))) (fun r => Prog.ret ((r.1, s₁), r.2)) = (·, s₁, s₂, s₃) <$> right (right p) := by
  induction p with
  | ret x => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
theorem solves_chain {I' Q α' T : Type} {R : Q → Type}
    (L : Layer ((Rho × Mat) × List Bytes) (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) I' R α') (data : L.σ → T)
    {route o' F fits} (pin : ∀ x s, L.host (.point x) s = (·, s) <$> route (data s) x) {c : ℕ → ℕ} {adds : Prop} {k w : ℕ}
    (hk : 1 ≤ k) (h : Shaped L Nilas.Move.isOracle o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k)
    (u : Uniform L.ν (kinds Y.P)) (sm : Hop.Small o' R) : Solves weak mat L.ν o' F fits route k w := by
  have h' : Shaped L Nilas.Move.isOracle o' data fits c w k False :=
    let ⟨ans, Inv, r, s, f, _⟩ := h; ⟨ans, Inv, r, s, f, False.elim⟩
  obtain ⟨ans, Inv, r, s, f, -⟩ := (Shaped.comp hk (above_back weak k) (Shaped.comp hk (above_model mat k) h')).mono
    (w' := k + 4 * w) (fits' := fun t : Data × Unit × T => fits t.2.2) (by simp only [id, hc, max_eq_right hk]; omega) fun _ h => h.2.2
  have g := Hop.grows _ _ _ _ _ _ _ _ _ ((back (Y := Y) weak).comp ((Code.layer mat).comp L)) Move.isOracle o' _
    (fun N (t : Data × Unit × T) => Slim N t.1 ∧ fits t.2.2) ans (Fresh :: kinds Y.P) _ (fun N => (k + 4 * w) * (N + 2)) (2 * k) r
    (counted_grow (fun s k => Tidy weak s.1 k) s
      (fun i => Hop.leaves_bind (leaves_true _) fun y _ => tidy_start)
      (fun x t k hx j => Hop.leaves_bind (served (tidy_relay x hx j) _ _) fun _ l => l)
      fun t k N l hs j => ⟨j.short l, f t hs⟩)
    ⟨fun z => by rcases z with z | z | z; exacts [uniform_cells.1 z, z.elim, u.1 z],
      fun z => by rcases z with z | z | z; exacts [.head _, z.elim, .tail _ (u.2 z)]⟩
    small_seeded sm (.inl (by simp only [id, hc, max_eq_left hk]; omega))
  simp only [id, hc, max_eq_left hk] at g
  refine ⟨_, _, _, _, _, ans, fun x t => ?_, fun z t => ?_, (show (fun A => F (toModel mat (toCode weak A))) = _ from
    funext fun A => by rw [hF, ← run_layer, toCode, ← composes, ← composes]) ▸ g⟩
  · have e : ((back (Y := Y) weak).comp ((Code.layer mat).comp L)).host (.code (.point x)) t = (fun r => (r.1.1, r.1.2, r.2)) <$>
        Prog.bind (right ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (L.host (.point x) t.2.2)) fun r =>
          Prog.ret ((r.1, t.2.1), r.2))) fun r => Prog.ret ((r.1, t.1), r.2) := rfl
    refine e.trans ?_
    rw [pin]
    exact right_twice ..
  · show _ <$> Prog.serve _ (_ <$> fromBook weak own _ z) _ = _
    unfold fromBook
    dsimp only
    split
    · cases List.find? _ t.1.set <;> rfl
    · rfl
theorem solves_of {I' Q α' T Z : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o' : Q → Bool}
    {F : Nilas.Adversary Y.P Y.I → I' → Prog Q R α'} {fits : T → Prop} {route k w} (h : Ready.Prepared ν o' F fits route k w) :
    Solves weak mat ν o' F fits route k w :=
  let ⟨_, _, _, _, data, _, pin, hk, s, hF, hc, u, sm⟩ := h; solves_chain weak mat _ data pin hk s hF hc u sm
open Ready in
theorem solvers : Solvers := fun _ weak mat W σ0 _ U w _ hI =>
  ⟨fun p => solves_of weak mat (around_euf hI p), solves_of weak mat (around_msis hI w), fun u =>
    ⟨solves_of weak mat (around_lattice hI U u (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by simp; omega))
      fun i out st => (calls_keyEnd w i out st).mono (by omega)),
    solves_of weak mat (around_lattice hI U u (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by simp; omega))
      fun i out st => (calls_sisEnd w i out st).mono (by omega))⟩, fun u => solves_of weak mat (around_keyT hI W σ0 U w u),
    fun g => solves_of weak mat (around_sis hI W U w g),
    fun Λ G p => ⟨solves_of weak mat (around_forgers hI Λ G p).1, solves_of weak mat (around_forgers hI Λ G p).2⟩⟩
end Refine.Nilas.Seeded
