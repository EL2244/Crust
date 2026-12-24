import Common.Channels.Statement.Apart
import Common.Channels.Proof.Open
import Common.Channels.Proof.LayerBase
/-! # The names of readers change nothing else -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Prog
variable {τ : Types} [LinearOrder τ.Id] {O X α β : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ}

theorem Only.calls {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R β} (h : Only (o · = false) p) : p.Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨by rw [h.1]; rfl, fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r)⟩
/-- A stream that party `i` may read. -/
def Reads (i : τ.Id) : Γ.Prim → Prop | .stream j x => Point.Fits (some i, Γ.handle i j x, x) | _ => True
theorem reads_list (i : τ.Id) (T : Finset τ.Id) {f : τ.Id → Γ.Stream → β} {x : τ.Id → Γ.Input}
    (h : ∀ j ≠ i, Reads i (.stream j (x j))) : Only (Reads i) (((T.erase i).sort (· ≤ ·)).mapM fun j => f j <$> stream j (x j)) :=
  Only.mapM fun j hj => Only.map _ ⟨h j (ne_of_mem_erase ((mem_sort _).1 hj)), fun _ => trivial⟩
theorem reads_to (i : τ.Id) (l v T) : Only (Reads i) (tagsTo (Γ := Γ) i l v T) :=
  reads_list i T (f := fun _ => (·.2.2)) fun _ h => ⟨rfl, h.symm, .inl rfl⟩
theorem reads_from (i : τ.Id) (l v t) : Only (Reads i) (tagged (Γ := Γ) i l v t) :=
  Only.map _ (reads_list i _ (f := fun _ => (·.2.2)) fun j h => ⟨by simp only [handle, min_comm j, max_comm j], h, .inr rfl⟩)
theorem reads_hear (i : τ.Id) (l : Γ.Local) (e) : Only (Reads i) (hear i l e) := by
  cases e <;> simp only [hear]
  · trivial
  · split
    · split_ifs; exacts [trivial, (reads_from ..).bind fun _ => trivial]
    · trivial
  · split
    · split_ifs
      exacts [trivial, (reads_from ..).bind fun _ => (Only.mapM fun _ _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ => trivial]
    · trivial
  · split_ifs; exacts [trivial, (reads_from ..).map _]
theorem reads_emit (i : τ.Id) (n e) (l : Γ.Local) (x) : Only (Reads i) (emit i n e l x) := by
  have z {M : Type} [AddCommGroup M] (read : Γ.Stream → M) (l v T) : Only (Reads i) (zeroShare i read l v T) :=
    Only.map _ (reads_list i T (f := fun j y => if i < j then read y else -read y) fun j h => by
      rcases lt_or_gt_of_ne h with c | c <;> simp [Reads, Point.Fits, handle, c.le, c.ne, c.ne'])
  cases x <;> simp only [emit]
  · split_ifs; exacts [(z ..).map _, trivial]
  · split_ifs; exacts [(z ..).bind fun _ _ => ⟨trivial, fun _ => (reads_to ..).bind fun _ => trivial⟩, trivial]
  · split; exacts [(reads_to ..).map _, trivial]
  · split_ifs; exacts [(reads_to ..).map _, trivial]
  · trivial
theorem reads_all (i : τ.Id) (n e) : ∀ (t : List (Act ρ ρ.V ρ.D)) (l : Γ.Local), Only (Reads i) (emitAll (emit i n e) t l)
  | [], _ => trivial
  | _ :: t, _ => (reads_emit ..).bind fun _ => (reads_all i n e t _).bind fun _ => trivial
theorem Only.served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
    {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hh : ∀ x s, G' x → Only G (h x s)) {p : Prog Q' R' α} (hp : Only G' p) (s : σ) :
    Only G (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (hh x s hp.1).bind fun r => ih _ (hp.2 _) _
/-- The streams that a move reads fit the party that moves. -/
def ReadBy (c : Option τ.Id) : Opened O Γ → Prop | .inl _ => True | .inr y => Point.Fits (c, y)
theorem named_left (c) (p : Prog O RO β) : Only (ReadBy (Γ := Γ) c) (p.via oraL) :=
  Only.via (G' := fun _ => True) (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all p)
theorem named_ideal (bad : τ.Id → Prop) (c d) (y : (OpenS P Γ).Ask) (z)
    (h : ∀ i ∈ c, ¬ bad i → d = some i ∧ ∀ x, y = .inr x → Reads i x) : Only (ReadBy d) ((OpenS P Γ).ideal bad c y z) := by
  rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · exact (named_left ..).map _
  · cases c with
    | none => trivial
    | some i =>
      simp only [Suite.serve]; split_ifs with b
      exacts [trivial, trivial, ⟨(h i rfl b).1 ▸ (h i rfl b).2 _ rfl, fun _ => trivial⟩]
  · refine Only.map _ (Only.map _ ?_)
    unfold lookup; split; exacts [trivial, fun _ => trivial]
  · trivial
theorem named_move (M : Model P.onBoard) (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) :
    Only (ReadBy (mover x)) ((carry x).serve (wired M).answer g) := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · rw [carry_step, Model.answer]; split_ifs
    swap; · trivial
    let G : Opened O Γ ⊕ P.Ask ⊕ Γ.Prim → Prop := fun | .inl (.inr _) => False | .inr (.inr y) => Reads i y | _ => True
    have code {β : Type} {p : Γ.Code β} (h : Only (Reads i) p) : Only G (P.code Γ (RO' := OpenedAns RO Γ) p) :=
      Only.via (fun _ h => by exact ⟨h, fun _ => trivial⟩) h
    refine (Only.sample _).bind fun c => Only.bind (Only.served (G' := G) (fun y z h => ?_) ((code (reads_hear ..)).bind fun _ =>
      (Only.serve (fun y _ => ?_) _ _).bind fun _ => (code (reads_all ..)).bind fun _ => .pure _) _) fun _ => .pure _
    · rcases y with (y | y) | y
      · exact ⟨trivial, fun _ => trivial⟩
      · exact h.elim
      · exact named_ideal _ _ _ _ _ fun j e _ => by cases e; exact ⟨rfl, fun x e => by cases e; exact h⟩
    · rcases y with (y | y) | y
      exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial]
  · trivial
  · rw [carry_ideal, Model.answer]; split_ifs with b
    exacts [(named_ideal _ _ _ _ _ fun i e n => absurd (b i e) n).map _, trivial]
theorem readers : Readers := fun τ _ O X α RO RX ρ P Γ M C win => by
  refine ⟨fun A g => ?_, fun A => Only.calls ?_⟩
  · show _ = ((_ <$> P.setup.via oraL) >>= _) >>= _
    rw [readGame, via_bind, via_via, bind_map_left, LawfulMonad.bind_assoc]
    refine congrArg (P.setup.via oraL >>= ·) (funext fun r => ?_)
    dsimp only
    rw [via_bind, via_serve, serve_via, serve_via]
    congr 1
    · congr 1
      · funext x c
        erw [serve_call, reading, via_via]
        refine (congrArg (Prog.via · _) (funext fun y => ?_)).trans (via_self _)
        rcases y with y | y <;> rfl
      · congr; funext i; congr
    · funext r; exact via_via ..
  · have left {β : Type} (p : Prog O RO β) : Only (fun y => Sum.elim (fun _ => false) (fun y : Point Γ => decide ¬ y.Fits) y = false)
        (p.via fun y => .ask (.inl (.inl y)) .ret : Reading RO RX Γ β) :=
      Only.via (G' := fun _ => True) (fun _ _ => by exact ⟨rfl, fun _ => trivial⟩) (.all p)
    refine (left _).bind fun _ => (Only.serve (fun x g => ?_) _ _).bind fun _ => left _
    rcases x with x | x
    · refine Only.via (fun y h => ?_) (named_move M x g)
      rcases y with y | y
      exacts [⟨rfl, fun _ => trivial⟩, ⟨decide_eq_false (not_not.2 h), fun _ => trivial⟩]
    · exact ⟨rfl, fun _ => trivial⟩
end Common.Channels
